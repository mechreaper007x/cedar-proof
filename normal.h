/* Normalize on demand while rendering. Refuse unsupported forms instead
   of substituting a placeholder that could be mistaken for a result. */
static Name scope[DEPTH];
static void render(Id id,unsigned env,unsigned precedence,unsigned d) {
    step(d);
    id=head(id,0);
    Term e=t[id];
    switch(e.k) {
    case U: printf("Type %u",e.a); return;
    case CTOR: case SORT: case PARAM:
        for(unsigned i=0;i<env;i++)
            if(!strcmp(names[e.b],scope[i])) fail("captured name while rendering");
        fputs(names[e.b],stdout);
        return;
    case VAR:
        if(e.a>=env) fail("unbound normal form");
        fputs(scope[env-1-e.a],stdout);
        return;
    case LAM:
        if(precedence) putchar('(');
        fputs("λ",stdout);
        while(e.k==LAM) {
            step(d);
            if(env>=DEPTH || (e.a&1u)) fail("unsupported normal binder");
            if(e.a>>1) strcpy(scope[env],labels[(e.a>>1)-1]);
            else snprintf(scope[env],sizeof(Name),"v%u",env);
            for(unsigned i=0;i<env;i++)
                if(!strcmp(scope[i],scope[env])) fail("shadowing in normal form");
            printf(" %s",scope[env++]);
            id=head(e.b,0);
            e=t[id];
        }
        fputs(". ",stdout);
        render(id,env,0,d+1);
        if(precedence) putchar(')');
        return;
    case APP:
        if(precedence>1) putchar('(');
        render(e.a,env,1,d+1);
        putchar(' ');
        render(e.b,env,2,d+1);
        if(precedence>1) putchar(')');
        return;
    case PROJ:
        render(e.a,env,2,d+1);
        printf(".%s",labels[e.b]);
        return;
    case REC:
        fputs("record {",stdout);
        for(Id r=id;t[r].a;r=t[r].b) {
            Term field=t[t[r].a];
            if(r!=id) fputs("; ",stdout);
            printf("%s = ",labels[field.b]);
            render(field.a,env,0,d+1);
        }
        putchar('}');
        return;
    default: fail("unsupported normal form");
    }
}
static void print_nf(const char *key) {
    fuel=1000000;
    for(unsigned i=0;i<count;i++) {
        if(strcmp(names[i],key)) continue;
        if(t[globals[i]].k!=GLOBAL) fail("normalization requires a definition");
        render(globals[i],0,0,0);
        putchar('\n');
        if(fflush(stdout)||ferror(stdout)) fail("normal form write error");
        return;
    }
    fail("unknown normalization target");
}
