/* One-line lookahead. Indented constructor blocks retain their layout. */
static char pending[LINE];
static unsigned physical, start, comment_depth;
#include "unicode_ranges.h"
static bool forbidden_scalar(uint32_t cp) {
    size_t lo=0,hi=sizeof forbidden_ranges/sizeof forbidden_ranges[0];
    while(lo<hi) {
        size_t mid=lo+(hi-lo)/2;
        if(cp<forbidden_ranges[mid][0]) hi=mid;
        else if(cp>forbidden_ranges[mid][1]) lo=mid+1;
        else return true;
    }
    return false;
}
/* Validate bytes before removing comments or interpreting escapes.
   C0 controls have already been rejected by the input loop. */
static void validate_source(const unsigned char *s,size_t n) {
    for(size_t i=0;i<n;) {
        uint32_t cp=s[i++];
        if(cp<0x7f) continue;
        if(cp>=0x80) {
            if(cp<0xc2 || cp>0xf4) goto malformed;
            unsigned extra=cp<0xe0 ? 1 : cp<0xf0 ? 2 : 3;
            cp &= 0x7fU>>(extra+1);
            for(unsigned j=0;j<extra;j++) {
                if(i==n || (s[i]&0xc0)!=0x80) goto malformed;
                cp=(cp<<6)|(s[i++]&0x3f);
            }
            if((extra==2 && cp<0x800) || (extra==3 && cp<0x10000) ||
               (cp>=0xd800 && cp<=0xdfff) || cp>0x10ffff) goto malformed;
        }
        if(forbidden_scalar(cp))
            fail_at("Parse",__func__,physical,"","forbidden source character");
    }
    return;
malformed:
    fail_at("Parse",__func__,physical,"","invalid UTF-8");
}
static bool read_source(void) {
    static char raw[LINE];
    for(;;) {
        size_t n=0, out=0;
        int c;
        while((c=getchar())!=EOF && c!='\n') {
            if(c<32) fail_at("Parse",__func__,physical+1,"","bad input line");
            if(n>=LINE-1) fail("input line limit");
            raw[n++]=(char)c;
        }
        if(ferror(stdin)) fail("input error");
        if(!n && c==EOF) {
            if(comment_depth) fail_at("Parse",__func__,physical,"","unterminated block comment");
            pending[0]=0;
            return false;
        }
        ++physical;
        validate_source((const unsigned char *)raw,n);
        raw[n]=0;
        bool in_str=false;
        for(size_t i=0;i<n;) {
            if(comment_depth) {
                if(i+1<n && raw[i]=='{' && raw[i+1]=='-') { ++comment_depth; i+=2; }
                else if(i+1<n && raw[i]=='-' && raw[i+1]=='}') { --comment_depth; i+=2; }
                else ++i;
                continue;
            }
            if(in_str) {
                if(out>=LINE-1) fail("bad input line");
                pending[out++]=raw[i];
                if(raw[i]=='\\' && i+1<n) {
                    if(out>=LINE-1) fail("bad input line");
                    pending[out++]=raw[i+1];
                    i+=2;
                    continue;
                }
                if(raw[i]=='"') in_str=false;
                ++i;
                continue;
            }
            if(raw[i]=='"') {
                in_str=true;
                if(out>=LINE-1) fail("bad input line");
                pending[out++]=raw[i++];
                continue;
            }
            if(i+1<n && raw[i]=='-' && raw[i+1]=='-') break;
            if(i+1<n && raw[i]=='{' && raw[i+1]=='-') {
                comment_depth=1;
                if(out>=LINE-1) fail("bad input line");
                pending[out++]=' ';
                i+=2;
                continue;
            }
            if(out>=LINE-1) fail("bad input line");
            pending[out++]=raw[i++];
        }
        pending[out]=0;
        if(pending[strspn(pending," ")]) return true;
    }
}
/* A header can span several physical lines. Stop before the first
   constructor or record field once the final keyword has been read. */
static bool ends_where(size_t n) {
    while(n && buf[n-1]==' ') --n;
    return n>5 && buf[n-6]==' ' && !memcmp(buf+n-5,"where",5);
}
static bool read_line(void) {
    if(!pending[0] && !read_source()) return false;
    start=physical;
    strcpy(buf,pending);
    size_t lead=strspn(buf," ");
    bool public_data=!strncmp(buf,"pub data ",9);
    bool public_record=!strncmp(buf,"pub record ",11);
    bool header=!strncmp(buf,"data ",5) || !strncmp(buf,"record ",7) ||
                public_data || public_record;
    bool join=buf[0]!=' ' && !public_data && !public_record &&
              strncmp(buf,"data ",5) && strncmp(buf,"record ",7) && buf[0]!='|';
    size_t n=strlen(buf);
    while(read_source() && (((join || (header && !ends_where(n))) && pending[0]==' ') || (lead>0 && strspn(pending," ")>lead))) {
        size_t len=strlen(pending);
        if(n+len>=LINE) fail("declaration limit");
        memcpy(buf+n,pending,len+1);
        n+=len;
    }
    line=start;
    pos=buf;
    next();
    return true;
}
