/* Normalize on demand while rendering. Refuse unsupported forms instead
   of substituting a placeholder that could be mistaken for a result. */
static Name scope[DEPTH];
/* A bare name must be one complete lexer identifier and must not be
   interpreted as syntax before lookup. Keep this predicate in step with
   next(), identifier(), name(), and simple(). All other names round-trip
   through decode_name's quoted representation. */
static bool bare_normal_name(const char *s) {
    if(surface && (!strcmp(s,"[]") || surface_fixity_for_name(s)>=0)) return true;
    static const char *const reserved[]={
        "_","Type","in","let","the","elim","record","Sub","in_s","out_s",
        "Ext","Path","PathP","coe","fcoe","tcoe","V","vin","vproj","box",
        "cap","hcom","data","symbol","sealed","axiom","where","Prim",NULL
    };
    for(unsigned i=0;reserved[i];i++) if(!strcmp(s,reserved[i])) return false;
    if(!strncmp(s,"λ",2) || !strncmp(s,"Υ",2)) return false;
    static const char *const atomic[]={"ℕ","ℤ","ℓ","𝔹",NULL};
    for(unsigned i=0;atomic[i];i++)
        if(!strncmp(s,atomic[i],strlen(atomic[i]))) return !strcmp(s,atomic[i]);
    const char *p=s;
    unsigned n;
    if(letter((unsigned char)*p)) ++p;
    else if(greek_at(p)) p+=2;
    else if((n=extra_letter_len(p))) p+=n;
    else return false;
    while(*p) {
        if(letter((unsigned char)*p) || isdigit((unsigned char)*p) ||
           *p=='\'' || (*p=='-' && p[1]!='-')) ++p;
        else if(greek_at(p) && strncmp(p,"Υ",2)) p+=2;
        else if((n=extra_letter_len(p)) || (n=sup_len(p))) p+=n;
        else return false;
    }
    return true;
}
static size_t printed_name_len(const char *s) {
    if(bare_normal_name(s)) return strlen(s);
    size_t n=2;
    for(const unsigned char *p=(const unsigned char*)s;*p;++p) {
        unsigned c=*p;
        if(c==1) {
            if(p[1]=='E' && !p[2]) break;
            if(p[1]!='0' && p[1]!='1') fail("invalid encoded name");
            c=*++p-'0';
        }
        n+=(c<32 || c==127) ? (c<16 ? 5u : 6u) :
            (c=='"' || c=='\\') ? 2u : 1u;
    }
    return n;
}
/* Invert decode_name for binders and occurrences. */
static void fprint_name(const char *s) {
    bool quote=!bare_normal_name(s);
    if(!quote) { fputs(s,stdout); return; }
    putchar('"');
    for(const unsigned char *p=(const unsigned char *)s; *p; ++p) {
        unsigned c=*p;
        if(c==1) {
            if(p[1]=='E' && !p[2]) break;
            if(p[1]!='0' && p[1]!='1') fail("invalid encoded name");
            c=*++p-'0';
        }
        if(c<32 || c==127) printf("\\u{%x}",c);
        else {
            if(c=='"' || c=='\\') putchar('\\');
            putchar((int)c);
        }
    }
    putchar('"');
}

static void pick_named(Id node_id,unsigned env,const char *fallback,Name out) {
    uint16_t h=t[node_id].hint;
    const char *base=h==0xFFFFu ? "x" : h==0xFFFEu ? "w" : h==0xFFFDu ? "y" : h==0xFFFCu ? "j" : h ? labels[h-1] : fallback;
    snprintf(out,sizeof(Name),"%s",base);
    for(unsigned primes=0;primes<8;primes++) {
        bool taken=false;
        for(unsigned j=0;j<env;j++) if(!strcmp(scope[j],out)) { taken=true; break; }
        if(!taken) return;
        /* The encoded empty name is a complete token. Appending a
           prime would leave an invalid escape in the middle. */
        if(out[0]==1 && out[1]=='E' && !out[2]) {
            snprintf(out,sizeof(Name),"%s",fallback);
            continue;
        }
        size_t len=strlen(out);
        if(len+1<sizeof(Name)) { out[len]='\''; out[len+1]=0; }
    }
    snprintf(out,sizeof(Name),"i%u",env);
}
/* The new type binders must not hide a printable free/global name. */
static bool render_name_taken(const char *name,unsigned env) {
    for(unsigned j=0;j<env;j++) if(!strcmp(scope[j],name)) return true;
    for(unsigned j=0;j<count;j++) if(!strcmp(names[j],name)) return true;
    return false;
}
static void pick_type_name(Id node_id,unsigned env,const char *fallback,Name out) {
    pick_named(node_id,env,fallback,out);
    if(!render_name_taken(out,env) && printed_name_len(out)<sizeof(Name)) return;
    for(unsigned j=0;j<=DEFINITIONS+DEPTH;j++) {
        snprintf(out,sizeof(Name),"v%u_%u",env,j);
        if(!render_name_taken(out,env)) return;
    }
    fail("normal binder name limit");
}
static void pick_dim_name(Id node_id,unsigned env,Name out) {
    pick_named(node_id,env,"z",out);
}
static void cof_clause_print(const CofCtx *c,unsigned env) {
    bool first=true;
    for(unsigned lvl=0;lvl<env && lvl<DEPTH;lvl++) {
        if(!ctx[lvl]) {
            unsigned rep=cof_find((CofCtx*)c,2+lvl);
            if(rep!=2+lvl) {
                if(!first) fputs(" ∧ ",stdout);
                fprint_name(scope[lvl]);
                fputs(" = ",stdout);
                if(rep<2) printf("%u",rep);
                else fprint_name(scope[rep-2]);
                first=false;
            }
        }
        if(cof_is_assumed(c,lvl)) {
            if(!first) fputs(" ∧ ",stdout);
            fprint_name(scope[lvl]);
            first=false;
        }
    }
    if(first) fputs("⊤",stdout);
}
static Id cof_dim_rep(Id x,unsigned env) {
    x=head(x,0);
    if(t[x].k==VAR && x && t[x].a<env && !ctx[env-1-t[x].a] && cur_cof.active && cur_cof.env==env) {
        unsigned lvl=env-1-t[x].a;
        unsigned rep=cof_find(&cur_cof,2+lvl);
        if(rep<2) return node(POINT,rep,0);
        if(rep!=2+lvl) return var(env-1-(rep-2));
    }
    return x;
}
/* In surface syntax only records with two or more consecutive
   numeric labels can use a tuple. Preserve names on all other rows. */
static bool numeric_tuple(Id id) {
    unsigned n=0;
    for(Id r=id;t[r].a;r=t[r].b) {
        char label_text[16];
        snprintf(label_text,sizeof label_text,"%u",n++);
        if(strcmp(labels[t[t[r].a].b],label_text)) return false;
    }
    return n>=2;
}
static void render(Id id,unsigned env,unsigned precedence,unsigned d);
/* A hidden argument is redundant only if the displayed form of a
   later explicit field can synthesize the relevant index on its own.
   A point constructor with uniform parameters needs an expected type. */
static bool printable_inference(Data *c,Id *args,unsigned i,unsigned env) {
    for(unsigned j=i+1;j<c->fields;j++) {
        if(c->hidden[j]) continue;
        Id field=head(args[j],0),root=field;
        while(t[root].k==APP) root=t[root].a;
        if(t[root].k!=CTOR) continue;
        Data *other=&data[t[root].b];
        Data *sort=&data[t[other->owner].b];
        if(other->ndim || sort->nparam || sort->nlevel) continue;
        Id found=rigid_candidate(c->domain[j],operand_type(field,env),j-1-i,0);
        if(found && same_pattern_term(head(found,0),head(args[i],0),0)) return true;
    }
    return false;
}
static bool render_point(Id term,unsigned env,unsigned precedence,unsigned d) {
    Id root=term;
    unsigned n=0;
    while(t[root].k==APP && n<MEMBER_LIMIT) { ++n; root=t[root].a; }
    Id ctor=t[root].k==LAPPLY ? t[root].a : root;
    if(t[ctor].k!=CTOR) return false;
    Data *c=&data[t[ctor].b];
    if(c->ndim || c->fields!=n) return false;
    unsigned k=0;
    while(k<n && !c->hidden[k]) ++k;
    if(k==n) return false;
    Id args[MEMBER_LIMIT];
    for(unsigned i=n;i;i--) { args[i-1]=t[term].b; term=t[term].a; }
    if(precedence>1) putchar('(');
    render(root,env,1,d+1);
    for(unsigned i=0;i<n;i++) {
        if(c->hidden[i] && printable_inference(c,args,i,env)) continue;
        putchar(' ');
        if(c->hidden[i]) {
            unsigned hint=t[binder_at(t[ctor].a,i)].hint;
            putchar('{');
            if(hint && hint<=label_count) {
                fprint_name(labels[hint-1]);
                fputs(" = ",stdout);
            }
            render(args[i],env,0,d+1);
            putchar('}');
        } else render(args[i],env,2,d+1);
    }
    if(precedence>1) putchar(')');
    return true;
}
static int binary_constructor(Id term) {
    if(t[term].k!=APP || t[t[term].a].k!=APP) return -1;
    Id fn=t[t[term].a].a;
    if(t[fn].k!=CTOR) return -1;
    Data *c=&data[t[fn].b];
    if(c->fields!=2 || c->ndim || c->hidden[0] || c->hidden[1]) return -1;
    return surface_fixity_for_name(names[t[fn].b]);
}
static void render_operand(Id term,SurfaceFixity parent,unsigned side,unsigned env,unsigned d) {
    int idx=binary_constructor(head(term,0));
    /* Ordinary applications bind more tightly than an infix operator.
       Equal precedence may omit parentheses on the associative side. */
    unsigned prec=1;
    if(idx>=0) {
        SurfaceFixity child=surface_fixities[idx];
        if(child.precedence<parent.precedence ||
           (child.precedence==parent.precedence &&
            (parent.associativity!=side || child.associativity!=side))) prec=2;
    }
    render(term,env,prec,d+1);
}
static void render_v_face(Id axis,Id term,unsigned env,unsigned d) {
    unsigned coord;
    if(!dim_to_node(axis,env,&coord)) fail("invalid V dimension");
    CofCtx saved=cur_cof;
    if(!cof_add_eq(&cur_cof,coord,0)) fail("unreachable V face");
    render(term,env,2,d+1);
    cur_cof=saved;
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
    case ROW:
        if(e.a) fail("unsupported normal form");
        fputs("{}",stdout);
        return;
    case U:
        if(levels[e.a].n) fail("unsupported normal form");
        printf("Type %" PRIu64,levels[e.a].c);
        return;
    case PI: {
        Id zero=0;
        bool dependent=scan_vars_set(e.b,0,&zero,1,0);
        if(precedence) putchar('(');
        if(dependent) {
            if(env>=DEPTH) fail("normal binder limit");
            Id dom=head(e.a,0);
            enum DomSort ds=dom_sort(dom);
            if(ds==DOM_PROOF) fail("unsupported normal form");
            Name binder;
            pick_type_name(id,env,"x",binder);
            putchar('(');
            fprint_name(binder);
            fputs(" : ",stdout);
            render(e.a,env,0,d+1);
            fputs(") → ",stdout);
            strcpy(scope[env],binder);
            Id saved=ctx[env];
            CofCtx saved_cof=cof_push_env(env);
            ctx[env]=(ds==DOM_DIM) ? 0 : e.a;
            render(e.b,env+1,0,d+1);
            ctx[env]=saved;
            cur_cof=saved_cof;
        } else {
            render(e.a,env,1,d+1);
            fputs(" → ",stdout);
            render(walk(e.b,0,true,0,0),env,0,d+1);
        }
        if(precedence) putchar(')');
        return;
    }
    case ELIM: {
        fputs("elim ",stdout);
        for(unsigned i=0;i<env;i++)
            if(!strcmp(names[e.b],scope[i])) fail("captured name while rendering");
        fprint_name(names[e.b]);
        Data *sd=&data[e.b];
        Id mt=e.a;
        for(unsigned j=0;j<sd->nparam && t[mt].k==PI;j++) mt=t[mt].b;
        if(t[mt].k==PI) {
            Id mdom=t[mt].a;
            for(unsigned j=0;j<=sd->nindex && t[mdom].k==PI;j++) mdom=t[mdom].b;
            mdom=head(mdom,0);
            if(t[mdom].k==U && !levels[t[mdom].a].n) printf(" {%" PRIu64 "}",levels[t[mdom].a].c);
        }
        return;
    }
    case CTOR: {
        bool dup=false;
        for(unsigned i=0;i<count;i++)
            if(i!=e.b && t[globals[i]].k==CTOR && !strcmp(names[i],names[e.b])) { dup=true; break; }
        if(dup) {
            Id owner=data[e.b].owner;
            const char *owner_name=names[t[owner].b];
            for(unsigned i=0;i<env;i++)
                if(!strcmp(owner_name,scope[i])) fail("captured name while rendering");
            fprint_name(owner_name);
            putchar('.');
            fprint_name(names[e.b]);
            return;
        }
        for(unsigned i=0;i<env;i++)
            if(!strcmp(names[e.b],scope[i])) fail("captured name while rendering");
        fprint_name(names[e.b]);
        return;
    }
    case SORT: case PARAM: case SEALED:
        for(unsigned i=0;i<env;i++)
            if(!strcmp(names[e.b],scope[i])) fail("captured name while rendering");
        fprint_name(names[e.b]);
        return;
    case VAR: {
        if(e.a>=env) fail("unbound normal form");
        Id rep=cof_dim_rep(id,env);
        if(t[rep].k==POINT) { printf("%u",t[rep].a); return; }
        fprint_name(scope[env-1-t[rep].a]);
        return;
    }
    case LAM:
        if(precedence) putchar('(');
        fputs("λ",stdout);
        if((e.a&3u)==DOM_DIM) {
            Id saved_ctx[DEPTH];
            CofCtx saved_cof=cur_cof;
            unsigned base_env=env;
            while(e.k==LAM && (e.a&3u)==DOM_DIM) {
                step(d);
                if(env>=DEPTH) fail("unsupported normal binder");
                if(e.a>>2) strcpy(scope[env],labels[(e.a>>2)-1]);
                else snprintf(scope[env],sizeof(Name),"v%u",env);
                for(unsigned i=0;i<env;i++)
                    if(!strcmp(scope[i],scope[env])) fail("shadowing in normal form");
                saved_ctx[env-base_env]=ctx[env];
                (void)cof_push_env(env);
                ctx[env]=0;
                { fputs(" (",stdout); fprint_name(scope[env++]); fputs(" : 𝕀)",stdout); }
                id=head(e.b,0);
                e=t[id];
            }
            fputs(". ",stdout);
            render(id,env,0,d+1);
            cur_cof=saved_cof;
            while(env>base_env) { --env; ctx[env]=saved_ctx[env-base_env]; }
            if(precedence) putchar(')');
            return;
        }
        if((e.a&3u)==DOM_PROOF) {
            Id lphi=t[e.b].a, lbody=t[e.b].b;
            fputs(" [",stdout);
            render(lphi,env,0,d+1);
            fputs("]. ",stdout);
            unsigned cmark=cof_used;
            CofCtx saved_cof=cur_cof;
            Id saved_ctx=ctx[env];
            CofCtx *clauses=cof_alloc(MAX_DNF);
            unsigned nc=cof_dnf(&saved_cof,lphi,env,clauses,MAX_DNF,d+1);
            ctx[env]=nondim_id;
            if(nc==0) {
                fputs("[]",stdout);
            } else if(nc==1) {
                cur_cof=clauses[0];
                (void)cof_push_env(env);
                render(lbody,env+1,0,d+1);
            } else {
                putchar('[');
                for(unsigned ci=0;ci<nc;ci++) {
                    if(ci) fputs(" | ",stdout);
                    cof_clause_print(&clauses[ci],env);
                    fputs(" ↦ ",stdout);
                    cur_cof=clauses[ci];
                    (void)cof_push_env(env);
                    render(lbody,env+1,0,d+1);
                }
                putchar(']');
            }
            ctx[env]=saved_ctx;
            cur_cof=saved_cof;
            cof_used=cmark;
            if(precedence) putchar(')');
            return;
        }
        Id saved_ctx[DEPTH];
        CofCtx saved_cof=cur_cof;
        unsigned base_env=env;
        while(e.k==LAM && ((e.a&3u)==DOM_TERM || (e.a&3u)==DOM_COF)) {
            step(d);
            if(env>=DEPTH) fail("unsupported normal binder");
            if(e.a>>2) strcpy(scope[env],labels[(e.a>>2)-1]);
            else if(t[id].hint) pick_named(id,env,"x",scope[env]);
            else snprintf(scope[env],sizeof(Name),"v%u",env);
            for(unsigned i=0;i<env;i++)
                if(!strcmp(scope[i],scope[env])) fail("shadowing in normal form");
            saved_ctx[env-base_env]=ctx[env];
            (void)cof_push_env(env);
            ctx[env]=nondim_id;
            putchar(' ');
            fprint_name(scope[env++]);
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
        if(surface) {
            int index=binary_constructor(id);
            if(index>=0) {
                SurfaceFixity op=surface_fixities[index];
                if(precedence>1) putchar('(');
                render_operand(t[e.a].b,op,1,env,d);
                printf(" %s ",op.token);
                render_operand(e.b,op,2,env,d);
                if(precedence>1) putchar(')');
                return;
            }
            if(render_point(id,env,precedence,d)) return;
        }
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
        if(e.k==PLAM) fputs(surface ? "λ " : "⟨",stdout);
        else fputs("Ext (",stdout);
        unsigned base_env=env;
        Id saved_ctx[DEPTH];
        CofCtx saved_cof=cur_cof;
        unsigned cur_idx=0;
        if(e.k==PLAM) {
            Id body=id;
            while(t[body].k==PLAM) {
                Term pe=t[body];
                for(unsigned i=0;i<=pe.a;i++) {
                    step(d);
                    if(env>=DEPTH) fail("normal binder limit");
                    if(pe.a==0 && t[body].hint) pick_dim_name(body,env,scope[env]);
                    else if(pe.a==0 && cur_idx==0 && t[head(pe.b,0)].k!=PLAM && env>0) pick_named(body,env,"x",scope[env]);
                    else if(cur_idx<18) snprintf(scope[env],sizeof(Name),"%c",'i'+(int)cur_idx);
                    else snprintf(scope[env],sizeof(Name),"i%u",cur_idx);
                    for(unsigned j=0;j<env;j++)
                        if(!strcmp(scope[j],scope[env])) fail("shadowing in normal form");
                    if(cur_idx) putchar(' ');
                    saved_ctx[env-base_env]=ctx[env];
                    (void)cof_push_env(env);
                    ctx[env]=0;
                    fprint_name(scope[env++]);
                    ++cur_idx;
                }
                body=head(pe.b,0);
            }
            fputs(surface ? ". " : "⟩ ",stdout);
            render(body,env,0,d+1);
            cur_cof=saved_cof;
            while(env>base_env) { --env; ctx[env]=saved_ctx[env-base_env]; }
            if(precedence) putchar(')');
            return;
        }
        for(unsigned i=0;i<=e.a;i++) {
            step(d);
            if(env>=DEPTH) fail("normal binder limit");
            if(i<18) snprintf(scope[env],sizeof(Name),"%c",'i'+(int)i);
            else snprintf(scope[env],sizeof(Name),"i%u",i);
            for(unsigned j=0;j<env;j++)
                if(!strcmp(scope[j],scope[env])) fail("shadowing in normal form");
            if(i) putchar(' ');
            saved_ctx[env-base_env]=ctx[env];
            (void)cof_push_env(env);
            ctx[env]=0;
            fprint_name(scope[env++]);
        }
        fputs(". ",stdout);
        render(t[e.b].a,env,0,d+1);
        fputs(") ",stdout);
        if(t[e.b].b) render(t[e.b].b,env,0,d+1);
        else fputs("[]",stdout);
        cur_cof=saved_cof;
        while(env>base_env) { --env; ctx[env]=saved_ctx[env-base_env]; }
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
            pick_type_name(id,env,"i",scope[env]);
            fprint_name(scope[env]);
            fputs(". ",stdout);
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
        if(!ends.a || !ends.b) fail("unsupported normal form");
        if(precedence) putchar('(');
        Id zero=0;
        if(scan_vars_set(e.a,0,&zero,1,0)) {
            fputs("PathP (",stdout);
            step(d);
            if(env>=DEPTH) fail("normal binder limit");
            pick_type_name(id,env,"i",scope[env]);
            fprint_name(scope[env]);
            fputs(". ",stdout);
            Id saved=ctx[env];
            CofCtx saved_cof=cof_push_env(env);
            ctx[env]=0;
            render(e.a,env+1,0,d+1);
            cur_cof=saved_cof;
            ctx[env]=saved;
            putchar(')');
        } else {
            fputs("Path ",stdout);
            render(walk(e.a,0,true,0,0),env,2,d+1);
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
        fputs(surface ? " " : " @ ",stdout);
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
        if(t[e.a].k==ELIM) {
            fputs(" {",stdout);
            unsigned lvls[FIELDS];
            unsigned nl=collect_levels(e.b,lvls,FIELDS);
            for(unsigned i=0;i<nl;i++) {
                if(i) fputs(", ",stdout);
                if(levels[lvls[i]].n) fail("unsupported normal form");
                printf("%" PRIu64,levels[lvls[i]].c);
            }
            putchar('}');
        }
        return;
    case COF_TOP: fputs("⊤",stdout); return;
    case COF_BOT: fputs("⊥",stdout); return;
    case STAR: fputc('*',stdout); return;
    case COF_EQ: {
        Id ra=cof_dim_rep(e.a,env), rb=cof_dim_rep(e.b,env);
        if(t[ra].k==POINT && t[rb].k==VAR && t[ra].a==0) { Id tmp=ra; ra=rb; rb=tmp; }
        if(precedence>1) putchar('(');
        render(ra,env,2,d+1);
        fputs(" = ",stdout);
        render(rb,env,2,d+1);
        if(precedence>1) putchar(')');
        return;
    }
    case SYS:
        putchar('[');
        for(Id cur=id;cur && t[cur].k==SYS && t[cur].a;cur=t[cur].b) {
            if(cur!=id) fputs(" | ",stdout);
            Term pb=t[t[cur].a];
            render(pb.a,env,0,d+1);
            fputs(" ↦ ",stdout);
            render(pb.b,env,0,d+1);
        }
        putchar(']');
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
    case VTYPE: {
        if(precedence>1) putchar('(');
        Term ra=t[e.a], be=t[e.b];
        fputs("V ",stdout);
        render(ra.a,env,2,d+1);
        putchar(' ');
        render_v_face(ra.a,ra.b,env,d);
        putchar(' ');
        render(be.a,env,2,d+1);
        putchar(' ');
        render_v_face(ra.a,be.b,env,d);
        if(precedence>1) putchar(')');
        return;
    }
    case VIN: {
        if(precedence>1) putchar('(');
        Term ra=t[e.a], b_eu=t[e.b], e_uv=t[b_eu.b], uv=t[e_uv.b];
        fputs("vin ",stdout);
        render(ra.a,env,2,d+1);
        putchar(' ');
        render_v_face(ra.a,ra.b,env,d);
        putchar(' ');
        render(b_eu.a,env,2,d+1);
        putchar(' ');
        render_v_face(ra.a,e_uv.a,env,d);
        putchar(' ');
        render_v_face(ra.a,uv.a,env,d);
        putchar(' ');
        render(uv.b,env,2,d+1);
        if(precedence>1) putchar(')');
        return;
    }
    case VPROJ: {
        if(precedence>1) putchar('(');
        Term ra=t[e.a], b_ep=t[e.b], ep=t[b_ep.b];
        fputs("vproj ",stdout);
        render(ra.a,env,2,d+1);
        putchar(' ');
        render_v_face(ra.a,ra.b,env,d);
        putchar(' ');
        render(b_ep.a,env,2,d+1);
        putchar(' ');
        render_v_face(ra.a,ep.a,env,d);
        putchar(' ');
        render(ep.b,env,2,d+1);
        if(precedence>1) putchar(')');
        return;
    }
    case CAP: {
        if(precedence>1) putchar('(');
        fputs("cap ",stdout);
        Term rs=t[e.a], a_sc=t[e.b], sc=t[a_sc.b];
        render(rs.a,env,2,d+1);
        putchar(' ');
        render(rs.b,env,2,d+1);
        putchar(' ');
        render(a_sc.a,env,2,d+1);
        fputs(" [",stdout);
        bool first=true;
        for(Id cur=sc.a;cur;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            unsigned cmark=cof_used;
            CofCtx *cl=cof_alloc(MAX_DNF);
            unsigned nc=cof_dnf(&cur_cof,pb.a,env,cl,MAX_DNF,d+1);
            cof_used=cmark;
            if(!nc) continue;
            if(!first) fputs(" | ",stdout);
            render(pb.a,env,0,d+1);
            fputs(" ↦ ",stdout);
            step(d);
            if(env>=DEPTH) fail("normal binder limit");
            pick_named(cur,env,"w",scope[env]);
            Id saved=ctx[env];
            CofCtx saved_cof=cof_push_env(env);
            ctx[env]=0;
            fprint_name(scope[env]); fputs(". ",stdout);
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
    case BOX: {
        if(precedence>1) putchar('(');
        fputs("box ",stdout);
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
            Term pbu=t[t[cur].a], bu=t[pbu.b];
            render(pbu.a,env,0,d+1);
            fputs(" ↦ (",stdout);
            step(d);
            if(env>=DEPTH) fail("normal binder limit");
            pick_named(cur,env,"w",scope[env]);
            Id saved=ctx[env];
            CofCtx saved_cof=cof_push_env(env);
            ctx[env]=0;
            fprint_name(scope[env]); fputs(". ",stdout);
            render(bu.a,env+1,0,d+1);
            cur_cof=saved_cof;
            ctx[env]=saved;
            fputs(") ",stdout);
            render(bu.b,env,2,d+1);
            first=false;
        }
        fputs("] ",stdout);
        render(sc.b,env,2,d+1);
        if(precedence>1) putchar(')');
        return;
    }
    case HCOM: {
        if(precedence>1) putchar('(');
        fputs("hcom ",stdout);
        Term rs=t[e.a], a_sc=t[e.b], sc=t[a_sc.b];
        render(rs.a,env,2,d+1);
        putchar(' ');
        render(rs.b,env,2,d+1);
        putchar(' ');
        render(surface ? sc.b : a_sc.a,env,2,d+1);
        fputs(surface ? " [ " : " [",stdout);
        bool first=true;
        for(Id cur=sc.a;cur;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            unsigned cmark=cof_used;
            CofCtx *cl=cof_alloc(MAX_DNF);
            unsigned nc=cof_dnf(&cur_cof,pb.a,env,cl,MAX_DNF,d+1);
            cof_used=cmark;
            if(!nc) continue;
            if(!first) fputs(" | ",stdout);
            render(pb.a,env,0,d+1);
            fputs(" ↦ ",stdout);
            step(d);
            if(env>=DEPTH) fail("normal binder limit");
            pick_named(cur,env,"w",scope[env]);
            Id saved=ctx[env];
            CofCtx saved_cof=cof_push_env(env);
            ctx[env]=0;
            fprint_name(scope[env]); fputs(". ",stdout);
            render(pb.b,env+1,0,d+1);
            cur_cof=saved_cof;
            ctx[env]=saved;
            first=false;
        }
        if(surface && !first) putchar(' ');
        putchar(']');
        if(!surface) {
            putchar(' ');
            render(sc.b,env,2,d+1);
        }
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
        fprint_name(scope[env]); fputs(". ",stdout);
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
        fprint_name(scope[env]); fputs(". ",stdout);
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
    case REC: {
        bool tuple=surface && numeric_tuple(id);
        fputs(tuple ? "(" : "record {",stdout);
        for(Id r=id;t[r].a;r=t[r].b) {
            Term field=t[t[r].a];
            if(r!=id) fputs(tuple ? ", " : "; ",stdout);
            if(!tuple) printf("%s = ",labels[field.b]);
            render(field.a,env,0,d+1);
        }
        putchar(tuple ? ')' : '}');
        return;
    }
    default: fail("unsupported normal form");
    }
}
static void print_nf(const char *key) {
    fuel=STEP_LIMIT;
    cof_init(&cur_cof,0);
    /* Display runs after the last judgment. Surface normal forms
       compute through abstract definitions, including the target. */
    if(surface) for(unsigned j=0;j<sym_count;j++) cof_assume_sym(&cur_cof,j);
    for(unsigned j=count;j;j--) {
        unsigned i=j-1;
        if(strcmp(names[i],key)) continue;
        if(t[globals[i]].k!=GLOBAL && !(surface && t[globals[i]].k==SEALED))
            fail("normalization requires a definition");
        Id id=head(globals[i],0);
        Id ty=t[globals[i]].a;
        unsigned env=0;
        memset(ctx,0,sizeof ctx);
        Term e=t[id];
        while(e.k==LAM && (e.a&3u)!=DOM_PROOF) {
            bool is_dim=((e.a&3u)==DOM_DIM);
            fputs("λ",stdout);
            while(e.k==LAM && (((e.a&3u)==DOM_DIM)==is_dim) && (e.a&3u)!=DOM_PROOF) {
                step(0);
                if(env>=DEPTH) fail("unsupported normal binder");
                if(e.a>>2) strcpy(scope[env],labels[(e.a>>2)-1]);
                else snprintf(scope[env],sizeof(Name),"v%u",env);
                for(unsigned j=0;j<env;j++)
                    if(!strcmp(scope[j],scope[env])) fail("shadowing in normal form");
                Id dom=is_dim ? 0 : nondim_id;
                if(ty) {
                    Id hty=head(ty,0);
                    if(t[hty].k==PI) {
                        enum DomSort ds=dom_sort(t[hty].a);
                        dom=(ds==DOM_DIM) ? 0 : t[hty].a;
                        ty=t[hty].b;
                    } else ty=0;
                }
                ctx[env]=dom;
                (void)cof_push_env(env);
                if(is_dim) { fputs(" (",stdout); fprint_name(scope[env++]); fputs(" : 𝕀)",stdout); }
                else { putchar(' '); fprint_name(scope[env++]); }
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
