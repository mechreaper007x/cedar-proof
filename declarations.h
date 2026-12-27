static void fresh_name(void) {
    if(count==DEFINITIONS) fail("definition limit");
    name(names[count]);
    for(unsigned i=0;i<count;i++)
        if(!strcmp(names[i],names[count])) fail("duplicate definition");
}
/* Prenex level binders {l k}: fresh atoms, names in scope for the
   whole declaration, no duplicates. The caller restores lvlcount. */
static void level_binders(Data *s,unsigned *saved) {
    *saved=lvlcount;
    s->nlevel=0;
    if(!take("{")) return;
    if(is("}")) fail("empty level parameter list");
    for(;;) {
        if(lvlcount>=64 || s->nlevel>=FIELDS) fail("level parameter limit");
        Name nm;
        name(nm);
        for(unsigned i=*saved;i<lvlcount;i++)
            if(!strcmp(lvlname[i],nm)) fail("duplicate level parameter");
        strcpy(lvlname[lvlcount],nm);
        s->levelatom[s->nlevel]=fresh_level_atom();
        lvlatom[lvlcount]=s->levelatom[s->nlevel];
        ++lvlcount;
        ++s->nlevel;
        if(take("}")) break;
        if(take(",") && is("}")) fail("trailing comma in level parameter list");
    }
}
static Id wrap_sort_levels_group(Id x,MutualGroup *g,unsigned d) {
    step(d);
    if(t[x].k==APP) {
        Id a=wrap_sort_levels_group(t[x].a,g,d+1);
        return a==t[x].a ? x : node(APP,a,t[x].b);
    }
    if(g->nlevel && t[x].k==SORT) {
        for(unsigned j=0;j<g->nsorts;j++) {
            if(t[x].b==g->sorts[j]) {
                Id chain=0;
                for(unsigned i=g->nlevel;i--;)
                    chain=node(ENDS,node(LEVEL,level_var(g->levelatom[i]),0),chain);
                return node(LAPPLY,x,chain);
            }
        }
    }
    return x;
}
static Id wrap_field_levels_group(Id x,MutualGroup *g,unsigned d) {
    step(d);
    if(t[x].k==PI) {
        Id b=wrap_field_levels_group(t[x].b,g,d+1);
        return b==t[x].b ? x : node(PI,t[x].a,b);
    }
    return wrap_sort_levels_group(x,g,d+1);
}
/* Parse uniform parameters into paramtype/local/ctx starting at nparam. */
static void parse_data_params(Id *paramtype,unsigned *nparam) {
    while(is("(")) {
        next();
        Name group[DEPTH];
        unsigned m=0;
        for(;;) {
            if(m>=DEPTH) fail("parameter limit");
            if(is("_")) fail("anonymous data parameter");
            name(group[m]);
            ++m;
            if(is(":")) break;
        }
        need(":");
        unsigned before=*nparam;
        Id type=expr(before,0);
        need(")");
        for(unsigned j=0;j<before;j++)
            for(unsigned k=0;k<m;k++)
                if(!strcmp(local[j],group[k])) fail("duplicate parameter name");
        for(unsigned j=0;j<m;j++)
            for(unsigned k=j;k;k--)
                if(!strcmp(group[k-1],group[j])) fail("duplicate parameter name");
        if(before+m>FIELDS) fail("parameter limit");
        if(formation(type,before,0)==LARGE) fail("dimension parameter type");
        for(unsigned j=0;j<m;j++) {
            strcpy(local[*nparam],group[j]);
            paramtype[*nparam]=type;
            ctx[*nparam]=type;
            cof_push_env(*nparam);
            ++(*nparam);
        }
    }
}
/* One or more mutual sorts sharing level binders, uniform parameters
   and one declared universe level, with per-sort index telescopes.
   Both `data A | B (ps) : T where` and `data A (ps) : T1 | B : T2 where`
   are accepted. All sorts are registered before any constructor is
   checked, and strict positivity / universe bounds are enforced across
   the entire mutual group. */
static bool datatype(void) {
    if(group_count>=MAX_GROUPS) fail("group limit");
    unsigned gid=group_count+1;
    MutualGroup *g=&groups[group_count];
    g->nsorts=0; g->nctors=0; g->nlevel=0;
    unsigned savedLvl=lvlcount;
    CofCtx saved_decl_cof=cur_cof;
    Name snames[MAX_GROUP_SORTS];
    unsigned snindex[MAX_GROUP_SORTS];
    Id sindextype[MAX_GROUP_SORTS][FIELDS];
    unsigned slevel[MAX_GROUP_SORTS];
    Id paramtype[FIELDS];
    Name param_local[FIELDS];
    unsigned nparam=0;
    bool has_params=false;
    bool has_level=false;
    unsigned shared_level=0;
    unsigned pending_start=0;
    bool used_shared=false;
    for(;;) {
        if(g->nsorts>=MAX_GROUP_SORTS) fail("mutual sort limit");
        if(count+g->nsorts>=DEFINITIONS) fail("definition limit");
        Name nm;
        name(nm);
        for(unsigned i=0;i<count;i++)
            if(!strcmp(names[i],nm)) fail("duplicate definition");
        for(unsigned i=0;i<g->nsorts;i++)
            if(!strcmp(snames[i],nm)) fail("duplicate definition");
        strcpy(snames[g->nsorts],nm);
        if(g->nsorts==0 && is("{")) {
            Data tmp;
            tmp.nlevel=0;
            level_binders(&tmp,&savedLvl);
            g->nlevel=tmp.nlevel;
            for(unsigned i=0;i<g->nlevel;i++) g->levelatom[i]=tmp.levelatom[i];
        }
        if(is("(")) {
            if(has_params) fail("duplicate parameter list in mutual declaration");
            parse_data_params(paramtype,&nparam);
            for(unsigned j=0;j<nparam;j++) strcpy(param_local[j],local[j]);
            has_params=true;
        }
        if(take("|")) {
            used_shared=true;
            snindex[g->nsorts]=0;
            slevel[g->nsorts]=0;
            ++g->nsorts;
            continue;
        }
        need(":");
        if(has_params) {
            for(unsigned j=0;j<nparam;j++) {
                strcpy(local[j],param_local[j]);
                ctx[j]=paramtype[j];
            }
        }
        unsigned ni=0;
        for(;;) {
            if(is("Type")) break;
            unsigned env=nparam+ni;
            if(ni>=FIELDS || env>=DEPTH) fail("index limit");
            char *saved=pos;
            Name savedTok;
            strcpy(savedTok,tok);
            bool named=false;
            Name group[DEPTH];
            unsigned m=0;
            if(is("(")) {
                next();
                char *probe=pos;
                Name probeTok;
                strcpy(probeTok,tok);
                while(identifier() && !is("Type") && !is("in") && !is("let") && !is("the") && !is("elim")) {
                    if(m>=DEPTH) fail("index limit");
                    strcpy(group[m++],tok);
                    next();
                }
                if(is(":") && m) named=true;
                else { pos=probe; strcpy(tok,probeTok); }
            }
            if(named) {
                need(":");
                Id type=expr(env,0);
                need(")");
                if(formation(type,env,0)==LARGE) fail("dimension index type");
                for(unsigned j=0;j<m;j++) {
                    strcpy(local[env+j],group[j]);
                    sindextype[g->nsorts][ni]=type;
                    ctx[env+j]=type;
                    ++ni;
                }
            } else {
                pos=saved;
                strcpy(tok,savedTok);
                Id type=spine(env,0);
                local[env][0]=0;
                sindextype[g->nsorts][ni]=type;
                ctx[env]=type;
                ++ni;
            }
            if(!take("→") && !is("Type")) fail("unexpected index input");
        }
        need("Type");
        unsigned lv_cur=level_expr();
        if(!has_level) { shared_level=lv_cur; has_level=true; }
        else if(lv_cur!=shared_level) fail("mutual sort level mismatch");
        for(unsigned k=0;k<ni;k++) {
            unsigned lv=formation(sindextype[g->nsorts][k],nparam+k,0);
            if(lv==LARGE || !level_leq(lv,lv_cur)) fail("index universe too large");
        }
        snindex[g->nsorts]=ni;
        slevel[g->nsorts]=lv_cur;
        /* Backfill any preceding shared-header sorts (data A | B (ps) : T). */
        for(unsigned p=pending_start;p<g->nsorts;p++) {
            snindex[p]=ni;
            slevel[p]=lv_cur;
            for(unsigned k=0;k<ni;k++) sindextype[p][k]=sindextype[g->nsorts][k];
        }
        ++g->nsorts;
        pending_start=g->nsorts;
        if(take("|")) {
            if(used_shared) fail("mixed mutual declaration forms");
            continue;
        }
        need("where");
        break;
    }
    if(tok[0]) fail("unexpected data header");
    if(pending_start!=g->nsorts) fail("missing mutual sort type");
    ++group_count;
    for(unsigned si=0;si<g->nsorts;si++) {
        strcpy(names[count],snames[si]);
        Data *s=&data[count];
        s->first=0; s->cases=0; s->fields=0; s->owner=0; s->result=0;
        s->ndim=0; s->boundary=0;
        s->nparam=nparam;
        for(unsigned j=0;j<nparam;j++) s->paramtype[j]=paramtype[j];
        s->nindex=snindex[si];
        for(unsigned k=0;k<snindex[si];k++) s->indextype[k]=sindextype[si][k];
        s->nlevel=g->nlevel;
        for(unsigned i=0;i<g->nlevel;i++) s->levelatom[i]=g->levelatom[i];
        s->sortlevel=slevel[si];
        s->group_id=gid;
        s->sort_pos=si;
        Id kind=node(U,slevel[si],0);
        for(unsigned k=snindex[si];k;k--) kind=pi(sindextype[si][k-1],kind);
        for(unsigned j=nparam;j;j--) kind=pi(paramtype[j-1],kind);
        g->sorts[si]=count;
        globals[count]=node(SORT,kind,count);
        ++count;
    }
    /* Restore uniform parameter names/types for constructor checking. */
    cur_cof=saved_decl_cof;
    for(unsigned j=0;j<nparam;j++) {
        strcpy(local[j],param_local[j]);
        ctx[j]=paramtype[j];
        (void)cof_push_env(j);
    }
    unsigned level=shared_level;
    size_t indent=0;
    while(read_line()) {
        if(buf[0]!=' ') { lvlcount=savedLvl; cur_cof=saved_decl_cof; return true; }
        size_t spaces=strspn(buf," ");
        if(indent && spaces!=indent) fail("inconsistent constructor indentation");
        indent=spaces;
        if(g->nctors>=CASES) fail("constructor limit");
        fresh_name();
        need(":");
        Data *c=&data[count];
        c->first=0; c->owner=0; c->fields=0; c->cases=0;
        c->nparam=0; c->nindex=0; c->result=0;
        c->nlevel=0; c->sortlevel=0; c->group_id=gid; c->sort_pos=0;
        c->ndim=0; c->boundary=0;
        CofCtx ctor_saved_cof=cur_cof;
        Id type=expr(nparam,0);
        Id boundary=0;
        Id result=type;
        bool seen_dim=false;
        while(t[result].k==PI) {
            Id field=t[result].a;
            unsigned f=c->fields;
            if(f==FIELDS) fail("field limit");
            if(t[head(field,0)].k==INTERVAL) {
                seen_dim=true;
                ++c->ndim;
                ctx[nparam+f]=0;
                (void)cof_push_env(nparam+f);
                c->domain[c->fields++]=field;
                result=t[result].b;
                continue;
            }
            if(seen_dim) fail("dimension parameter must be last");
            Id bad[FIELDS];
            unsigned nbad=0;
            for(unsigned e=0;e<f;e++)
                if(recursive_field_group(c,g,e)) bad[nbad++]=f-1-e;
            Id target=0;
            unsigned tpos=0;
            unsigned ra=rec_field_group(field,g,&target,&tpos);
            if(ra) {
                Data *ts=&data[g->sorts[tpos]];
                unsigned k=ra-1;
                if(k>=DEPTH-(nparam+f)) fail("field binder limit");
                Id doms[DEPTH];
                Id cur=field;
                for(unsigned i=0;i<k;i++) {
                    doms[i]=t[cur].a;
                    cur=t[cur].b;
                }
                for(unsigned i=0;i<k;i++) {
                    if(mentions_group(doms[i],g,0))
                        fail("field mentions its own sort");
                    if(scan_vars_set(doms[i],i,bad,nbad,0))
                        fail("external field mentions recursive field");
                    unsigned lv=formation(doms[i],nparam+f+i,0);
                    if(lv==LARGE || !level_leq(lv,level)) fail("field universe too large");
                    ctx[nparam+f+i]=doms[i];
                }
                Id fargs[2*FIELDS];
                Id fhead;
                unsigned fn=appl_args(target,fargs,2*FIELDS,&fhead,NULL);
                if(fn!=nparam+ts->nindex) fail("wrong sort application");
                unsigned lvx[FIELDS];
                unsigned nlvx=0;
                if(level_chain(target,lvx,&nlvx,FIELDS)) {
                    if(nlvx!=g->nlevel) fail("level argument arity");
                    for(unsigned i=0;i<nlvx;i++)
                        if(lvx[i]!=level_var(g->levelatom[i]))
                            fail("level argument is not the declared parameter");
                }
                for(unsigned j=0;j<nparam;j++)
                    if(t[fargs[j]].k!=VAR || t[fargs[j]].a!=k+f+nparam-1-j)
                        fail("non-uniform parameter argument");
                for(unsigned m=0;m<ts->nindex;m++) {
                    if(scan_vars_set(fargs[nparam+m],k,bad,nbad,0))
                        fail("index mentions recursive field");
                    if(mentions_group(fargs[nparam+m],g,0))
                        fail("index mentions its own sort");
                }
                if(formation(target,nparam+f+k,0)==LARGE) fail("recursive field is a pretype");
                field=wrap_field_levels_group(field,g,0);
            } else {
                if(mentions_group(field,g,0)) fail("field mentions its own sort");
                if(scan_vars_set(field,0,bad,nbad,0))
                    fail("external field mentions recursive field");
                unsigned lv=formation(field,nparam+f,0);
                if(lv==LARGE || !level_leq(lv,level)) fail("field universe too large");
            }
            ctx[nparam+f]=field;
            (void)cof_push_env(nparam+f);
            c->domain[c->fields++]=field;
            result=t[result].b;
        }
        if(take("[")) {
            if(!c->ndim) fail("boundary on point constructor");
            unsigned env=nparam+c->fields;
            Id *btail=&boundary;
            Id prev_phi[MAX_DNF], prev_m[MAX_DNF];
            unsigned nprev=0;
            if(!take("]")) {
                do {
                    Id phi=cof_expr(env,0);
                    need("↦");
                    Id mk=expr(env,0);
                    check_cof(phi,env,0);
                    if(mentions_ctor_from(mk,g,g->nctors,0)) fail("boundary mentions later constructor");
                    unsigned cmark=cof_used;
                    CofCtx bsaved=cur_cof;
                    CofCtx *clauses=cof_alloc(MAX_DNF);
                    unsigned nc=cof_dnf(&bsaved,phi,env,clauses,MAX_DNF,0);
                    if(!nc) walk_raw(mk,env,false,0);
                    for(unsigned ci=0;ci<nc;ci++) {
                        cur_cof=clauses[ci];
                        check(mk,result,env,0);
                        for(unsigned pj=0;pj<nprev;pj++) {
                            unsigned omark=cof_used;
                            CofCtx *ov=cof_alloc(MAX_DNF);
                            unsigned no=cof_dnf(&clauses[ci],prev_phi[pj],env,ov,MAX_DNF,0);
                            for(unsigned oi=0;oi<no;oi++) {
                                cur_cof=ov[oi];
                                if(!equal_at(prev_m[pj],mk,result,env,0)) fail("path boundary mismatch");
                            }
                            cof_used=omark;
                        }
                    }
                    cur_cof=bsaved;
                    cof_used=cmark;
                    if(nprev<MAX_DNF) { prev_phi[nprev]=phi; prev_m[nprev]=mk; ++nprev; }
                    *btail=node(SYS,node(ENDS,phi,mk),0);
                    btail=&t[*btail].b;
                } while(take("|"));
                need("]");
            }
        }
        if(tok[0]) fail("unexpected constructor input");
        c->boundary=boundary;
        cur_cof=ctor_saved_cof;
        {
            Id rargs[2*FIELDS];
            Id rhead;
            unsigned rn=appl_args(result,rargs,2*FIELDS,&rhead,NULL);
            unsigned owner_pos=g->nsorts;
            for(unsigned si=0;si<g->nsorts;si++)
                if(rhead==globals[g->sorts[si]]) { owner_pos=si; break; }
            if(owner_pos>=g->nsorts) fail("wrong constructor result");
            Data *os=&data[g->sorts[owner_pos]];
            unsigned f=c->fields;
            if(rn!=nparam+os->nindex) fail("wrong constructor result");
            {
                unsigned lvx[FIELDS];
                unsigned nlvx=0;
                if(level_chain(result,lvx,&nlvx,FIELDS)) {
                    if(nlvx!=g->nlevel) fail("level argument arity");
                    for(unsigned i=0;i<nlvx;i++)
                        if(lvx[i]!=level_var(g->levelatom[i]))
                            fail("level argument is not the declared parameter");
                }
            }
            for(unsigned j=0;j<nparam;j++)
                if(t[rargs[j]].k!=VAR || t[rargs[j]].a!=f+nparam-1-j)
                    fail("non-uniform parameter argument");
            Id bad[FIELDS];
            unsigned nbad=0;
            for(unsigned e=0;e<f;e++)
                if(recursive_field_group(c,g,e)) bad[nbad++]=f-1-e;
            for(unsigned m=0;m<os->nindex;m++) {
                if(scan_vars_set(rargs[nparam+m],0,bad,nbad,0))
                    fail("result index mentions recursive field");
                if(c->ndim) {
                    Id dbad[FIELDS];
                    for(unsigned k=0;k<c->ndim;k++) dbad[k]=k;
                    if(scan_vars_set(rargs[nparam+m],0,dbad,c->ndim,0))
                        fail("result index mentions dimension");
                }
                if(mentions_group(rargs[nparam+m],g,0))
                    fail("result index mentions its own sort");
            }
            if(formation(result,nparam+f,0)==LARGE) fail("wrong constructor result");
            c->owner=globals[g->sorts[owner_pos]];
            c->result=wrap_sort_levels_group(result,g,0);
            unsigned ci=g->nctors++;
            g->ctors[ci]=count;
            g->ctor_owner[ci]=owner_pos;
            if(!os->cases) os->first=count;
            ++os->cases;
        }
        globals[count]=node(CTOR,type,count);
        ++count;
    }
    lvlcount=savedLvl;
    cur_cof=saved_decl_cof;
    return false;
}

/* Nominal record: fields are checked over the uniform parameters and
   earlier fields before the record name exists, so a record cannot
   mention itself. Each field universe must be absorbed by the
   declared one: l_A <= l. No parameter or field name repeats, and a
   field may not reuse a parameter name. Anonymous parameters are
   refused rather than guessed at. */
static bool record_decl(void) {
    fresh_name();
    Data *s=&data[count];
    s->first=0; s->cases=0; s->fields=0; s->owner=0; s->result=0;
    s->nparam=0; s->nindex=0; s->sortlevel=0;
    s->ndim=0; s->boundary=0;
    CofCtx saved_rec_cof=cur_cof;
    unsigned savedLvl;
    level_binders(s,&savedLvl);
    while(is("(")) {
        next();
        Name group[DEPTH];
        unsigned m=0;
        for(;;) {
            if(m>=DEPTH) fail("parameter limit");
            if(is("_")) fail("anonymous record parameter");
            name(group[m]);
            ++m;
            if(is(":")) break;
        }
        need(":");
        unsigned before=s->nparam;
        Id type=expr(before,0);
        need(")");
        for(unsigned j=0;j<before;j++)
            for(unsigned k=0;k<m;k++)
                if(!strcmp(local[j],group[k])) fail("duplicate parameter name");
        for(unsigned j=0;j<m;j++)
            for(unsigned k=j;k;k--)
                if(!strcmp(group[k-1],group[j])) fail("duplicate parameter name");
        if(before+m>FIELDS) fail("parameter limit");
        if(formation(type,before,0)==LARGE) fail("dimension parameter type");
        for(unsigned j=0;j<m;j++) {
            strcpy(local[s->nparam],group[j]);
            s->paramtype[s->nparam]=type;
            ctx[s->nparam]=type;
            cof_push_env(s->nparam);
            ++s->nparam;
        }
    }
    need(":");
    need("Type");
    unsigned level=level_expr();
    s->sortlevel=level;
    need("where");
    if(tok[0]) fail("unexpected record header");
    size_t indent=0;
    bool more=false;
    while(read_line()) {
        if(buf[0]!=' ') { more=true; break; }
        size_t spaces=strspn(buf," ");
        if(indent && spaces!=indent) fail("inconsistent field indentation");
        indent=spaces;
        if(s->fields==FIELDS) fail("field limit");
        Name field;
        name(field);
        unsigned env=s->nparam+s->fields;
        for(unsigned j=0;j<env;j++)
            if(!strcmp(local[j],field)) fail("duplicate record name");
        need(":");
        Id type=expr(env,0);
        if(tok[0]) fail("unexpected field input");
        unsigned field_level=formation(type,env,0);
        if(field_level==LARGE || !level_leq(field_level,level)) fail("field universe too large");
        strcpy(local[env],field);
        ctx[env]=type;
        s->reclabel[s->fields]=intern_label(field);
        s->domain[s->fields++]=type;
    }
    Id kind=node(U,level,0);
    for(unsigned k=s->nparam;k;k--) kind=pi(s->paramtype[k-1],kind);
    globals[count]=node(RSORT,kind,count);
    ++count;
    lvlcount=savedLvl;
    cur_cof=saved_rec_cof;
    return more;
}
