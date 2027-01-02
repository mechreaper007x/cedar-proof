/* One-line lookahead. Indented constructor blocks retain their layout. */
static char pending[LINE];
static unsigned physical, start, comment_depth;
/* Lookahead can cross a dedent while we still need the current scope. */
static unsigned pending_depth;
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
/* The surface prelude has its own EOF. Never let lookahead borrow
   a user declaration as a constructor or body of a built-in. */
static const char *prelude_source;
static int source_byte(void) {
    if(!prelude_source) return getchar();
    if(!*prelude_source) return EOF;
    return (unsigned char)*prelude_source++;
}
static bool read_source(void) {
    static char raw[LINE];
    for(;;) {
        size_t n=0, out=0;
        int c;
        while((c=source_byte())!=EOF && c!='\n') {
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
        size_t indent=strspn(pending," ");
        if(!pending[indent]) continue;
        pending_depth=module_depth;
        while(pending_depth && indent<modules[pending_depth-1].indent) --pending_depth;
        size_t remove=pending_depth ? modules[pending_depth-1].indent : 0;
        if(pending_depth!=module_depth && indent!=remove)
            parse_error("inconsistent module indentation");
        if(remove) memmove(pending,pending+remove,strlen(pending+remove)+1);
        return true;
    }
}
/* A header can span several physical lines. Stop before the first
   constructor or record field once the final keyword has been read. */
static bool ends_where(size_t n) {
    while(n && buf[n-1]==' ') --n;
    return n>5 && buf[n-6]==' ' && !memcmp(buf+n-5,"where",5);
}
/* Buffer a surface block until all sort headers are known. Replay
   constructors in source order with their declared sort and line. */
static char block_text[LINE],block_header[LINE],block_params[LINE];
static unsigned block_line[CASES],block_sort[CASES],block_count,block_next;
static size_t block_offset;
static unsigned declared_owner=MAX_GROUP_SORTS;
static void mutual_data_block(void) {
    unsigned sorts=0;
    size_t indent=0,field_indent=0,bytes=0;
    block_count=block_next=0;
    block_offset=0;
    block_header[0]=0;
    /* The first member is already in lookahead, so the caller can
       distinguish functions from data before changing the layout. */
    for(;pending[0]==' ';read_source()) {
        line=physical;
        size_t lead=strspn(pending," ");
        if(!indent) indent=lead;
        if(lead<indent) parse_error("inconsistent mutual indentation");
        if(lead>indent) {
            if(field_indent && lead!=field_indent) parse_error("unsupported constructor layout");
            field_indent=lead;
            size_t len=strlen(pending+lead)+1;
            if(block_count>=CASES || len>LINE-bytes) fail("mutual block limit");
            memcpy(block_text+bytes,pending+lead,len);
            bytes+=len;
            block_line[block_count]=physical;
            block_sort[block_count++]=sorts-1;
            continue;
        }
        if(sorts>=MAX_GROUP_SORTS) fail("mutual sort limit");
        field_indent=0;
        strcpy(buf,pending+lead);
        size_t n=strlen(buf);
        while(n && buf[n-1]==' ') --n;
        if(!ends_where(n)) parse_error("expected mutual data header");
        buf[n-6]=0;
        pos=buf;
        next();
        (void)take("pub");
        need("data");
        if(!identifier()) parse_error("expected mutual sort");
        Name key;
        strcpy(key,tok);
        char *params=pos;
        while(*params==' ') ++params;
        next();
        while(is("(") || is("{")) {
            unsigned nesting=1;
            next();
            while(nesting) {
                if(!tok[0]) parse_error("incomplete mutual parameters");
                if(is("(") || is("{")) ++nesting;
                if(is(")") || is("}")) --nesting;
                next();
            }
        }
        if(!is(":")) parse_error("expected mutual sort type");
        char *colon=pos-1;
        *colon=0;
        if(!sorts) strcpy(block_params,params);
        else if(strcmp(block_params,params)) fail("mutual parameter lists differ");
        for(next();tok[0];next())
            if(is("|") || is("where")) parse_error("unsupported mutual header");
        size_t used_len=strlen(block_header);
        int wrote=snprintf(block_header+used_len,LINE-used_len,"%s%s %s: %s",
            sorts ? " | " : "data ",key,sorts ? "" : block_params,colon+1);
        if(wrote<0 || (size_t)wrote>=LINE-used_len) fail("mutual header limit");
        ++sorts;
    }
    if(!sorts) parse_error("empty mutual block");
    if(strlen(block_header)+7>LINE) fail("mutual header limit");
    strcpy(buf,block_header);
    strcat(buf," where");
    line=start;
    pos=buf;
    next();
}
/* Leave a standalone local block in lookahead until its clause has
   established the parameter scope. */
static size_t where_indent(void) {
    size_t n=strspn(pending," ");
    if(!n || strncmp(pending+n,"where",5)) return 0;
    return pending[n+5+strspn(pending+n+5," ")] ? 0 : n;
}
static bool read_line(void) {
    declared_owner=MAX_GROUP_SORTS;
    if(block_next<block_count) {
        line=start=block_line[block_next];
        declared_owner=block_sort[block_next++];
        buf[0]=' ';
        strcpy(buf+1,block_text+block_offset);
        block_offset+=strlen(buf);
        pos=buf;
        next();
        return true;
    }
    if(!pending[0] && !read_source()) return false;
    while(module_depth>pending_depth) {
        --module_depth;
        surface_fixity_count=modules[module_depth].fixities;
        open_alias_count=modules[module_depth].opens;
    }
    module_arity=module_depth ? modules[module_depth-1].arity : 0;
    start=physical;
    if(surface) {
        const char *key=pending;
        bool abbrev=!strncmp(key,"abbrev ",7);
        if(abbrev) key+=7+strspn(key+7," ");
        if(!strncmp(key,"mutual",6) && !key[6+strspn(key+6," ")]) {
            strcpy(buf,pending);
            if(!read_source() || pending[0]!=' ') parse_error("empty mutual block");
            const char *member=pending+strspn(pending," ");
            if(!abbrev && (!strncmp(member,"data ",5) || !strncmp(member,"pub data ",9)))
                mutual_data_block();
            else {
                line=start;
                pos=buf;
                next();
            }
            return true;
        }
    }
    strcpy(buf,pending);
    size_t lead=strspn(buf," ");
    bool public_data=!strncmp(buf,"pub data ",9);
    bool public_record=!strncmp(buf,"pub record ",11);
    bool header=!strncmp(buf,"data ",5) || !strncmp(buf,"record ",7) ||
                public_data || public_record;
    bool join=buf[0]!=' ' && !public_data && !public_record &&
              !(surface && !strncmp(buf,"mod ",4)) &&
              strncmp(buf,"data ",5) && strncmp(buf,"record ",7) && buf[0]!='|';
    size_t n=strlen(buf);
    while(read_source() && (((join || (header && !ends_where(n))) && pending[0]==' ') || (lead>0 && strspn(pending," ")>lead))) {
        if(surface && join && (where_indent() || ends_where(n))) break;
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
