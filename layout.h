/* One-line lookahead. Indented constructor blocks retain their layout. */
static char pending[LINE];
static unsigned physical, start;
static bool read_source(void) {
    for(;;) {
        size_t n=0;
        int c;
        while((c=getchar())!=EOF && c!='\n') {
            if(c<32 || n>=LINE-1) fail("bad input line");
            pending[n++]=(char)c;
        }
        if(ferror(stdin)) fail("input error");
        if(!n && c==EOF) { pending[0]=0; return false; }
        ++physical;
        pending[n]=0;
        char *comment=strstr(pending,"--");
        if(comment) *comment=0;
        if(pending[strspn(pending," ")]) return true;
    }
}
static bool read_line(void) {
    if(!pending[0] && !read_source()) return false;
    start=physical;
    strcpy(buf,pending);
    size_t lead=strspn(buf," ");
    bool join=buf[0]!=' ' && strncmp(buf,"data ",5) && strncmp(buf,"record ",7) && buf[0]!='|';
    size_t n=strlen(buf);
    while(read_source() && ((join && pending[0]==' ') || (lead>0 && strspn(pending," ")>lead))) {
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
