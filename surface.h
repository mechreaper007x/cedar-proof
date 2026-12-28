/* Elaborate one variable-only clause against its declared telescope.
   De Bruijn indices include unnameable proof slots. A face in a proof
   domain is already scoped over exactly the preceding binders. */
static Id surface_clause(Id expected) {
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
        if(sort==DOM_PROOF || take("_")) local[n][0]=0;
        else {
            name(local[n]);
            for(unsigned i=0;i<count;i++)
                if(t[globals[i]].k==CTOR && !strcmp(names[i],local[n]))
                    fail("constructor pattern needs clause elaboration");
            for(unsigned i=0;i<n;i++)
                if(!strcmp(local[i],local[n])) fail("duplicate clause variable");
        }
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
