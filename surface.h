static void pattern_variable(unsigned n) {
    if(take("_")) { local[n][0]=0; return; }
    name(local[n]);
    for(unsigned i=0;i<count;i++)
        if(t[globals[i]].k==CTOR && !strcmp(names[i],local[n]))
            fail("nested constructor pattern");
    for(unsigned i=0;i<n;i++)
        if(!strcmp(local[i],local[n])) fail("duplicate pattern variable");
}

/* Split on a monomorphic inductive argument. Every branch is a closed
   method, with an extra induction hypothesis after each recursive field.
   No reference to the definition being checked enters the kernel. */
static Id surface_cases(Id type,Id sort,MutualGroup *g) {
    Data *s=&data[t[sort].b];
    if(g->nsorts!=1 || s->nparam || s->nlevel || s->nindex || !g->nctors)
        fail("unsupported pattern family");
    Id methods[CASES]={0};
    for(unsigned row=0;row<g->nctors;row++) {
        if(row) {
            if(!read_line() || buf[0]==' ') fail("missing constructor clause");
            Name fn;
            name(fn);
            if(strcmp(fn,names[count])) fail("missing constructor clause");
        }
        bool paren=take("(");
        Name key;
        name(key);
        unsigned ci=0;
        while(ci<g->nctors && strcmp(names[g->ctors[ci]],key)) ++ci;
        if(ci==g->nctors) fail("wrong constructor in clause");
        if(methods[ci]) fail("duplicate constructor clause");
        Data *c=&data[g->ctors[ci]];
        if(c->ndim || (c->fields && !paren)) fail("unsupported constructor pattern");
        unsigned n=0;
        for(unsigned f=0;f<c->fields;f++) {
            if(n+2>DEPTH) fail("pattern depth limit");
            pattern_variable(n);
            recursive_slot[n]=false;
            if(recursive_field_group(c,g,f)) {
                if(c->domain[f]!=sort) fail("unsupported recursive field");
                recursive_slot[n]=true;
                local[++n][0]=0;
                recursive_slot[n]=false;
            }
            ++n;
        }
        if(paren) need(")");
        /* The motive includes the remaining telescope. The induction
           hypothesis therefore accepts the same trailing arguments as
           the function. Only ordinary term binders are supported here. */
        recursive_slots=n;
        Id rest=t[type].b;
        while(!is("=")) {
            if(n>=DEPTH) fail("clause depth limit");
            if(t[rest].k!=PI || dom_sort(t[rest].a)!=DOM_TERM)
                fail("expected ordinary clause argument");
            pattern_variable(n);
            ++n;
            rest=t[rest].b;
        }
        need("=");
        Id method=expr(n,0);
        recursive_slots=0;
        if(tok[0]) fail("extra clause input");
        while(n) { --n; method=node(LAM,0,method); }
        methods[ci]=method;
    }
    Id saved=ctx[0];
    ctx[0]=sort;
    CofCtx outer=cof_push_env(0);
    unsigned level=formation(t[type].b,1,0);
    cur_cof=outer;
    ctx[0]=saved;
    if(level==LARGE) fail("unsupported elimination motive");
    Id motive=node(LAM,0,t[type].b);
    Id result=app(eliminator(sort,level),motive);
    for(unsigned i=0;i<g->nctors;i++) result=app(result,methods[i]);
    return node(LAM,0,app(result,var(0)));
}
/* Elaborate one variable-only clause against its declared telescope.
   De Bruijn indices include unnameable proof slots. A face in a proof
   domain is already scoped over exactly the preceding binders. */
static Id surface_clause(Id expected) {
    if(t[expected].k==PI && t[t[expected].a].k==SORT) {
        Id sort=t[expected].a;
        Data *s=&data[t[sort].b];
        if(s->group_id) {
            MutualGroup *g=&groups[s->group_id-1];
            for(unsigned i=0;i<g->nctors;i++)
                if(is("(") || is(names[g->ctors[i]]))
                    return surface_cases(expected,sort,g);
        }
    }
    Id domains[DEPTH];
    unsigned n=0;
    for(;;) {
        if(is("=") && t[expected].k!=PI) break;
        Term p=t[expected];
        if(p.k!=PI) fail("too many clause parameters");
        enum DomSort sort=dom_sort(p.a);
        if(sort!=DOM_PROOF && is("=")) break;
        if(n>=DEPTH) fail("parameter limit");
        domains[n]=p.a;
        if(sort==DOM_PROOF) local[n][0]=0;
        else pattern_variable(n);
        ++n;
        expected=p.b;
    }
    need("=");
    Id body=expr(n,0);
    if(tok[0]) fail("extra body input");
    while(n) {
        --n;
        enum DomSort sort=dom_sort(domains[n]);
        Id hint=local[n][0] ? intern_label(local[n])+1 : 0;
        if(sort==DOM_PROOF) body=node(ENDS,t[domains[n]].a,body);
        body=node(LAM,4*hint+sort,body);
    }
    return body;
}
