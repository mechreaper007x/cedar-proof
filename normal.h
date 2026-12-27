/* Normalize on demand while rendering. Refuse unsupported forms instead
   of substituting a placeholder that could be mistaken for a result. */
static Name scope[DEPTH];
static void pick_named(Id node_id,unsigned env,const char *fallback,Name out) {
    uint16_t h=node_hint[node_id];
    const char *base=h==0xFFFFu ? "x" : h==0xFFFEu ? "w" : h ? labels[h-1] : fallback;
    snprintf(out,sizeof(Name),"%s",base);
    for(unsigned primes=0;primes<8;primes++) {
        bool taken=false;
        for(unsigned j=0;j<env;j++) if(!strcmp(scope[j],out)) { taken=true; break; }
        if(!taken) return;
        size_t len=strlen(out);
        if(len+1<sizeof(Name)) { out[len]='\''; out[len+1]=0; }
    }
    snprintf(out,sizeof(Name),"i%u",env);
}
static void pick_dim_name(Id node_id,unsigned env,Name out) {
    pick_named(node_id,env,"z",out);
}
static void render(Id id,unsigned env,unsigned precedence,unsigned d) {
    step(d);
    for(;;) {
        id=head(id,0);
        Id ep=endpoint_step(id,env,0);
        if(ep==id) break;
        id=ep;
    }
    Term e=t[id];
    switch(e.k) {
    case U:
        if(levels[e.a].n) fail("unsupported normal form");
        printf("Type %u",levels[e.a].c);
        return;
    case PI: {
        Id zero=0;
        if(t[e.a].k==INTERVAL || scan_vars_set(e.b,0,&zero,1,0)) fail("unsupported normal form");
        if(precedence) putchar('(');
        render(e.a,env,1,d+1);
        fputs(" → ",stdout);
        render(walk(e.b,0,true,0,0),env,0,d+1);
        if(precedence) putchar(')');
        return;
    }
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
        if((e.a&3u)==DOM_DIM) {
            step(d);
            if(env>=DEPTH) fail("unsupported normal binder");
            if(e.a>>2) strcpy(scope[env],labels[(e.a>>2)-1]);
            else snprintf(scope[env],sizeof(Name),"v%u",env);
            for(unsigned i=0;i<env;i++)
                if(!strcmp(scope[i],scope[env])) fail("shadowing in normal form");
            Id saved=ctx[env];
            CofCtx saved_cof=cof_push_env(env);
            ctx[env]=0;
            printf(" (%s : 𝕀). ",scope[env++]);
            render(e.b,env,0,d+1);
            cur_cof=saved_cof;
            ctx[--env]=saved;
            if(precedence) putchar(')');
            return;
        }
        if((e.a&3u)==DOM_PROOF) fail("unsupported normal form");
        Id saved_ctx[DEPTH];
        CofCtx saved_cof=cur_cof;
        unsigned base_env=env;
        while(e.k==LAM && (e.a&3u)==DOM_TERM) {
            step(d);
            if(env>=DEPTH) fail("unsupported normal binder");
            if(e.a>>2) strcpy(scope[env],labels[(e.a>>2)-1]);
            else if(node_hint[id]) pick_named(id,env,"x",scope[env]);
            else snprintf(scope[env],sizeof(Name),"v%u",env);
            for(unsigned i=0;i<env;i++)
                if(!strcmp(scope[i],scope[env])) fail("shadowing in normal form");
            saved_ctx[env-base_env]=ctx[env];
            (void)cof_push_env(env);
            ctx[env]=nondim_id;
            printf(" %s",scope[env++]);
            id=head(e.b,0);
            e=t[id];
        }
        fputs(". ",stdout);
        render(id,env,0,d+1);
        cur_cof=saved_cof;
        while(env>base_env) { --env; ctx[env]=saved_ctx[env-base_env]; }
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
    case INTERVAL: fputs("𝕀",stdout); return;
    case POINT: printf("%u",e.a); return;
    case PLAM: case CUBE: {
        if(precedence) putchar('(');
        if(e.k==PLAM) fputs("⟨",stdout);
        else fputs("Ext (",stdout);
        unsigned base_env=env;
        Id saved_ctx[DEPTH];
        CofCtx saved_cof=cur_cof;
        for(unsigned i=0;i<=e.a;i++) {
            step(d);
            if(env>=DEPTH) fail("normal binder limit");
            if(e.k==PLAM && e.a==0 && node_hint[id]) pick_dim_name(id,env,scope[env]);
            else if(i<18) snprintf(scope[env],sizeof(Name),"%c",'i'+(int)i);
            else snprintf(scope[env],sizeof(Name),"i%u",i);
            for(unsigned j=0;j<env;j++)
                if(!strcmp(scope[j],scope[env])) fail("shadowing in normal form");
            if(i) putchar(' ');
            saved_ctx[env-base_env]=ctx[env];
            (void)cof_push_env(env);
            ctx[env]=0;
            fputs(scope[env++],stdout);
        }
        if(e.k==PLAM) fputs("⟩ ",stdout);
        else fputs(". ",stdout);
        render(e.b,env,0,d+1);
        cur_cof=saved_cof;
        while(env>base_env) { --env; ctx[env]=saved_ctx[env-base_env]; }
        if(e.k==CUBE) fputs(") []",stdout);
        if(precedence) putchar(')');
        return;
    }
    case PATH: {
        Term ends=t[e.b];
        if(!ends.a && !ends.b) {
            if(precedence) putchar('(');
            fputs("Ext (",stdout);
            step(d);
            if(env>=DEPTH) fail("normal binder limit");
            for(unsigned j=0;j<env;j++)
                if(!strcmp(scope[j],"i")) fail("shadowing in normal form");
            fputs("i. ",stdout);
            strcpy(scope[env],"i");
            Id saved=ctx[env];
            CofCtx saved_cof=cof_push_env(env);
            ctx[env]=0;
            render(e.a,env+1,0,d+1);
            cur_cof=saved_cof;
            ctx[env]=saved;
            fputs(") []",stdout);
            if(precedence) putchar(')');
            return;
        }
        if(precedence) putchar('(');
        fputs("Path ",stdout);
        {
            step(d);
            if(env>=DEPTH) fail("normal binder limit");
            for(unsigned j=0;j<env;j++)
                if(!strcmp(scope[j],"i")) fail("shadowing in normal form");
            strcpy(scope[env],"i");
            Id saved=ctx[env];
            CofCtx saved_cof=cof_push_env(env);
            ctx[env]=0;
            render(e.a,env+1,2,d+1);
            cur_cof=saved_cof;
            ctx[env]=saved;
        }
        putchar(' ');
        render(ends.a,env,2,d+1);
        putchar(' ');
        render(ends.b,env,2,d+1);
        if(precedence) putchar(')');
        return;
    }
    case AT: {
        if(precedence>1) putchar('(');
        render(e.a,env,1,d+1);
        fputs(" @ ",stdout);
        Id coords[DEPTH];
        unsigned n=0;
        if(t[e.b].k==ENDS) {
            for(Id c=e.b;t[c].k==ENDS;c=t[c].b) {
                if(n>=DEPTH) fail("coordinate limit");
                coords[n++]=t[c].a;
            }
            for(unsigned i=n;i--;) {
                if(i!=n-1) putchar(' ');
                render(coords[i],env,2,d+1);
            }
        } else render(e.b,env,2,d+1);
        if(precedence>1) putchar(')');
        return;
    }
    case LAPPLY:
        render(e.a,env,precedence,d+1);
        return;
    case COF_TOP: fputs("⊤",stdout); return;
    case COF_BOT: fputs("⊥",stdout); return;
    case COF_EQ:
        render(e.a,env,2,d+1);
        fputs(" = ",stdout);
        render(e.b,env,2,d+1);
        return;
    case COF_AND:
        render(e.a,env,1,d+1);
        fputs(" ∧ ",stdout);
        render(e.b,env,1,d+1);
        return;
    case COF_OR:
        render(e.a,env,0,d+1);
        fputs(" ∨ ",stdout);
        render(e.b,env,0,d+1);
        return;
    case HCOM: {
        if(precedence>1) putchar('(');
        fputs("hcom ",stdout);
        Term rs=t[e.a], a_sc=t[e.b], sc=t[a_sc.b];
        render(rs.a,env,2,d+1);
        putchar(' ');
        render(rs.b,env,2,d+1);
        putchar(' ');
        render(a_sc.a,env,2,d+1);
        fputs(" [",stdout);
        bool first=true;
        for(Id cur=sc.a;cur;cur=t[cur].b) {
            if(!first) fputs(" | ",stdout);
            Term pb=t[t[cur].a];
            render(pb.a,env,0,d+1);
            fputs(" ↦ ",stdout);
            step(d);
            if(env>=DEPTH) fail("normal binder limit");
            pick_named(cur,env,"w",scope[env]);
            Id saved=ctx[env];
            CofCtx saved_cof=cof_push_env(env);
            ctx[env]=0;
            printf("%s. ",scope[env]);
            render(pb.b,env+1,0,d+1);
            cur_cof=saved_cof;
            ctx[env]=saved;
            first=false;
        }
        fputs("] ",stdout);
        render(sc.b,env,2,d+1);
        if(precedence>1) putchar(')');
        return;
    }
    case COE: case FCOE: {
        if(precedence>1) putchar('(');
        fputs(e.k==COE ? "coe " : "fcoe ",stdout);
        Term rs=t[e.a], ba=t[e.b];
        render(rs.a,env,2,d+1);
        putchar(' ');
        render(rs.b,env,2,d+1);
        fputs(" (",stdout);
        step(d);
        if(env>=DEPTH) fail("normal binder limit");
        pick_dim_name(id,env,scope[env]);
        Id saved=ctx[env];
        CofCtx saved_cof=cof_push_env(env);
        ctx[env]=0;
        printf("%s. ",scope[env]);
        render(ba.a,env+1,0,d+1);
        cur_cof=saved_cof;
        ctx[env]=saved;
        fputs(") ",stdout);
        render(ba.b,env,2,d+1);
        if(precedence>1) putchar(')');
        return;
    }
    case TCOE: {
        if(precedence>1) putchar('(');
        fputs("tcoe ",stdout);
        Term rs=t[e.a], sa=t[e.b], si=t[sa.a];
        render(rs.a,env,2,d+1);
        putchar(' ');
        render(rs.b,env,2,d+1);
        fputs(" (",stdout);
        step(d);
        if(env>=DEPTH) fail("normal binder limit");
        pick_dim_name(id,env,scope[env]);
        Id saved=ctx[env];
        CofCtx saved_cof=cof_push_env(env);
        ctx[env]=0;
        printf("%s. ",scope[env]);
        render(si.a,env+1,0,d+1);
        cur_cof=saved_cof;
        ctx[env]=saved;
        fputs(") ⟨",stdout);
        bool first=true;
        unsigned ip=(si.b && !t[si.b].b) ? 0 : 2;
        for(Id cur=si.b;cur;cur=t[cur].b) {
            if(!first) putchar(' ');
            render(t[cur].a,env,ip,d+1);
            first=false;
        }
        fputs("⟩ ",stdout);
        render(sa.b,env,2,d+1);
        if(precedence>1) putchar(')');
        return;
    }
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
    cof_init(&cur_cof,0);
    for(unsigned i=0;i<count;i++) {
        if(strcmp(names[i],key)) continue;
        if(t[globals[i]].k!=GLOBAL) fail("normalization requires a definition");
        Id id=head(globals[i],0);
        Id ty=t[globals[i]].a;
        unsigned env=0;
        memset(ctx,0,sizeof ctx);
        Term e=t[id];
        if(e.k==LAM && (e.a&3u)==DOM_TERM) {
            fputs("λ",stdout);
            while(e.k==LAM && (e.a&3u)==DOM_TERM) {
                step(0);
                if(env>=DEPTH) fail("unsupported normal binder");
                if(e.a>>2) strcpy(scope[env],labels[(e.a>>2)-1]);
                else snprintf(scope[env],sizeof(Name),"v%u",env);
                for(unsigned j=0;j<env;j++)
                    if(!strcmp(scope[j],scope[env])) fail("shadowing in normal form");
                Id dom=nondim_id;
                if(ty) {
                    Id hty=head(ty,0);
                    if(t[hty].k==PI) {
                        dom=t[t[hty].a].k==INTERVAL ? 0 : t[hty].a;
                        ty=t[hty].b;
                    } else ty=0;
                }
                ctx[env]=dom;
                cof_push_env(env);
                printf(" %s",scope[env++]);
                id=head(e.b,0);
                e=t[id];
            }
            fputs(". ",stdout);
        }
        render(id,env,0,0);
        putchar('\n');
        if(fflush(stdout)||ferror(stdout)) fail("normal form write error");
        return;
    }
    fail("unknown normalization target");
}
