/* A product telescope is flat unless parenthesized. The scope of a
   component name ends at the arrow following the whole product. */
static bool named_component(bool tail) {
    if(!is("(")) return false;
    char *saved=pos;
    next();
    bool yes=identifier();
    if(yes) { next(); yes=is(":"); }
    if(yes && !tail) {
        unsigned nesting=1;
        while(tok[0] && nesting) {
            if(is("(")) ++nesting;
            if(is(")")) --nesting;
            next();
        }
        yes=is("×");
    }
    pos=saved;
    strcpy(tok,"(");
    return yes;
}
static Id component(unsigned env,unsigned d,Name binder) {
    step(d);
    if(env>=DEPTH) fail("component limit");
    binder[0]=0;
    if(named_component(true)) {
        need("(");
        if(!take("_")) name(binder);
        need(":");
        Id type=expr(env,d+1);
        need(")");
        if(is("→")) parse_error("ambiguous product before arrow");
        return type;
    }
    return spine(env,d);
}
static Id product(unsigned env,unsigned d,Id first,const char *binder) {
    Id result=node(ROW,0,0), end=result;
    Name bound;
    strcpy(bound,binder);
    unsigned i=0;
    for(;;) {
        if(env>=DEPTH) fail("product limit");
        char index[16];
        snprintf(index,sizeof index,"%u",i++);
        Id key=intern_label(index);
        t[end].a=node(FIELD,first,key);
        t[end].b=node(ROW,0,0);
        end=t[end].b;
        if(!take("×")) break;
        strcpy(local[env++],bound);
        first=component(env,d+1,bound);
    }
    return result;
}
