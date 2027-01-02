static void fresh_name(void) {
    if(count==DEFINITIONS) fail("definition limit");
    name(names[count]);
    checking=names[count];
    if(!strcmp(names[count],"hcom:V")) fail("duplicate definition");
    for(unsigned i=prelude_count;i<count;i++)
        if(!strcmp(names[i],names[count])) fail("duplicate definition");
}
/* Prenex level binders {l k}: fresh atoms, names in scope for the
   whole declaration, no duplicates. The caller restores lvlcount. */
static void level_binders(Data *s,unsigned *saved) {
    *saved=lvlcount;
    s->nlevel=lvlcount;
    for(unsigned i=0;i<lvlcount;i++) s->levelatom[i]=lvlatom[i];
    if(!take("{")) return;
    if(is("}")) parse_error("empty level parameter list");
    for(;;) {
        if(lvlcount>=64 || s->nlevel>=FIELDS) fail("level parameter limit");
        Name nm;
        name(nm);
        for(unsigned i=0;i<lvlcount;i++)
            if(!strcmp(lvlname[i],nm)) parse_error("duplicate level parameter");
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
                return at_group_levels(x,g);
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
static bool face_eq_canon(Id phi,unsigned ndim,unsigned *oa,unsigned *ob) {
    if(t[phi].k!=COF_EQ) return false;
    Id ea=t[phi].a, eb=t[phi].b;
    unsigned ca, cb;
    if(t[ea].k==POINT && t[ea].a<=1) ca=t[ea].a;
    else if(t[ea].k==VAR && ea && t[ea].a<ndim) ca=2+t[ea].a;
    else return false;
    if(t[eb].k==POINT && t[eb].a<=1) cb=t[eb].a;
    else if(t[eb].k==VAR && eb && t[eb].a<ndim) cb=2+t[eb].a;
    else return false;
    if(ca<2 && cb<2) return false;
    if(ca==cb) return false;
    if(ca>cb) { unsigned tmp=ca; ca=cb; cb=tmp; }
    *oa=ca; *ob=cb;
    return true;
}
static void check_face_eq(Id phi,unsigned ndim,Id *prev,unsigned nprev) {
    unsigned ca=0, cb=0;
    if(!face_eq_canon(phi,ndim,&ca,&cb)) fail("invalid boundary face");
    for(unsigned j=0;j<nprev;j++) {
        unsigned pa=0, pb=0;
        if(face_eq_canon(prev[j],ndim,&pa,&pb) && pa==ca && pb==cb)
            fail("duplicate boundary face");
    }
}
/* De Bruijn index zero is the newest boundary binder. Preserve its
   sort across the full context, including crossings of word boundaries. */
typedef struct { uint64_t words[(DEPTH+63)/64]; } BoundaryScope;
static BoundaryScope boundary_push(BoundaryScope scope,bool is_term) {
    uint64_t carry=is_term;
    for(unsigned i=0;i<sizeof scope.words/sizeof scope.words[0];i++) {
        uint64_t next=scope.words[i]>>63;
        scope.words[i]=(scope.words[i]<<1)|carry;
        carry=next;
    }
    return scope;
}
static bool boundary_term_at(BoundaryScope scope,unsigned i) {
    if(i>=DEPTH) fail("boundary depth limit");
    return ((scope.words[i/64]>>(i%64))&1u)!=0;
}
static void check_b_ext(Id x,MutualGroup *g,Id *bad_rec,unsigned nbad_rec,unsigned env_under,unsigned ndim,BoundaryScope term_mask) {
    if(t[x].k==POINT) fail("dimension used as external term in boundary");
    if(t[x].k==VAR) {
        if(t[x].a<env_under) {
            if(!boundary_term_at(term_mask,t[x].a)) fail("dimension used as external term in boundary");
        } else if(t[x].a<env_under+ndim) {
            fail("dimension used as external term in boundary");
        }
    }
    if(mentions_group(x,g,0)) fail("boundary external term mentions sort");
    if(mentions_ctor_from(x,g,0,0)) fail("boundary external term mentions constructor");
    if(nbad_rec && scan_vars_set(x,env_under+ndim,bad_rec,nbad_rec,0))
        fail("boundary external term mentions recursive field");
}
static void check_b_dim(Id x,unsigned ndim,unsigned env_under,BoundaryScope term_mask,bool tube_face) {
    if(t[x].k==POINT && t[x].a<=1) return;
    if(t[x].k==VAR) {
        if(t[x].a<env_under) {
            if(!boundary_term_at(term_mask,t[x].a)) return;
        }
        if(t[x].a<env_under+ndim) return;
    }
    fail_at(tube_face ? "IllSorted" : "InvalidSignature",__func__,line,checking,"expected dimension in boundary");
}
/* B5 permits compound tube faces. The ordinary HCOM checker still
   checks each tube against the cap and against overlapping tubes. */
static void check_tube_face(Id phi,unsigned ndim,unsigned under,BoundaryScope mask,unsigned d) {
    step(d);
    Term f=t[phi];
    switch(f.k) {
    case COF_AND: case COF_OR:
        check_tube_face(f.a,ndim,under,mask,d+1);
        check_tube_face(f.b,ndim,under,mask,d+1);
        return;
    case COF_EQ:
        check_b_dim(f.a,ndim,under,mask,true);
        check_b_dim(f.b,ndim,under,mask,true);
        return;
    case COF_TOP: case COF_BOT: return;
    default: fail("invalid boundary tube face");
    }
}
static bool is_exact_param_var(Id x,unsigned param_idx,unsigned nparam,unsigned nterm,unsigned ndim,unsigned env_under) {
    return t[x].k==VAR && t[x].a==env_under+ndim+nterm+(nparam-1-param_idx);
}
/* Enforce CH Def. 3.1 / B1..B6 closed boundary grammar (also on dead faces). */
static void check_boundary_term(Id m,Id expected_ty,Data *c,MutualGroup *g,unsigned nparam,unsigned nterm,unsigned ndim,Id *bad_rec,unsigned nbad_rec,unsigned env_under,BoundaryScope term_mask,unsigned d) {
    step(d);
    if(!m) fail("invalid boundary term");
    Term e=t[m];
    if(e.k==LAM) {
        if(t[expected_ty].k!=PI) fail("unexpected lambda in boundary");
        if((e.a&3u)!=DOM_TERM && (e.a&3u)!=DOM_DIM) fail("invalid lambda binder in boundary");
        BoundaryScope nmask=boundary_push(term_mask,(e.a&3u)==DOM_TERM);
        check_boundary_term(e.b,t[expected_ty].b,c,g,nparam,nterm,ndim,bad_rec,nbad_rec,env_under+1,nmask,d+1);
        return;
    }
    Id exp_base=expected_ty;
    unsigned exp_pi=0;
    while(t[exp_base].k==PI) { exp_base=t[exp_base].b; ++exp_pi; }
    Id targs[2*FIELDS], thead=0;
    appl_args(exp_base,targs,2*FIELDS,&thead,NULL);
    if(t[thead].k!=SORT) fail("invalid boundary target");
    unsigned want_sort=t[thead].b;
    if(e.k==HCOM) {
        if(exp_pi) fail("expected function in boundary");
        Term rs=t[e.a], a_sc=t[e.b], sc=t[a_sc.b];
        check_b_dim(rs.a,ndim,env_under,term_mask,false);
        check_b_dim(rs.b,ndim,env_under,term_mask,false);
        Id hargs[2*FIELDS], hhead=0;
        unsigned hn=appl_args(a_sc.a,hargs,2*FIELDS,&hhead,NULL);
        if(t[hhead].k!=SORT || t[hhead].b!=want_sort) fail("invalid boundary hcom sort");
        Data *hs=&data[t[hhead].b];
        if(hn!=nparam+hs->nindex) fail("invalid boundary hcom arity");
        for(unsigned j=0;j<nparam;j++)
            if(!is_exact_param_var(hargs[j],j,nparam,nterm,ndim,env_under))
                fail("boundary hcom parameter mismatch");
        for(unsigned k=0;k<hs->nindex;k++)
            check_b_ext(hargs[nparam+k],g,bad_rec,nbad_rec,env_under,ndim,term_mask);
        for(Id cur=sc.a;cur;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            check_tube_face(pb.a,ndim,env_under,term_mask,d+1);
            check_boundary_term(pb.b,expected_ty,c,g,nparam,nterm,ndim,bad_rec,nbad_rec,env_under+1,boundary_push(term_mask,false),d+1);
        }
        check_boundary_term(sc.b,expected_ty,c,g,nparam,nterm,ndim,bad_rec,nbad_rec,env_under,term_mask,d+1);
        return;
    }
    if(e.k==FCOE) {
        if(exp_pi) fail("expected function in boundary");
        Term rs=t[e.a], ba=t[e.b];
        check_b_dim(rs.a,ndim,env_under,term_mask,false);
        check_b_dim(rs.b,ndim,env_under,term_mask,false);
        Id fargs[2*FIELDS], fhead=0;
        unsigned fn=appl_args(ba.a,fargs,2*FIELDS,&fhead,NULL);
        if(t[fhead].k!=SORT || t[fhead].b!=want_sort) fail("invalid boundary fcoe sort");
        Data *fs=&data[t[fhead].b];
        if(fn!=nparam+fs->nindex) fail("invalid boundary fcoe arity");
        for(unsigned j=0;j<nparam;j++)
            if(!is_exact_param_var(fargs[j],j,nparam,nterm,ndim,env_under+1))
                fail("boundary fcoe parameter mismatch");
        for(unsigned k=0;k<fs->nindex;k++)
            check_b_ext(fargs[nparam+k],g,bad_rec,nbad_rec,env_under+1,ndim,boundary_push(term_mask,false));
        check_boundary_term(ba.b,expected_ty,c,g,nparam,nterm,ndim,bad_rec,nbad_rec,env_under,term_mask,d+1);
        return;
    }
    if(e.k==VAR || e.k==APP || e.k==CTOR || e.k==LAPPLY) {
        Id args[2*FIELDS], hd=0,levels=0;
        unsigned n=appl_args(m,args,2*FIELDS,&hd,&levels);
        if(t[hd].k==VAR) {
            if(t[hd].a<env_under+ndim) fail("invalid variable in boundary");
            unsigned rel=t[hd].a-(env_under+ndim);
            if(rel>=nterm) fail("invalid variable in boundary");
            unsigned f=nterm-1-rel;
            Id target=0;
            unsigned tpos=0;
            unsigned ra=rec_field_group(c->domain[f],g,&target,&tpos);
            if(!ra) fail("external variable used as boundary term");
            unsigned k=ra-1;
            if(n+exp_pi!=k) fail("recursive field arity in boundary");
            if(g->sorts[tpos]!=want_sort) fail("recursive field sort mismatch in boundary");
            for(unsigned i=0;i<n;i++)
                check_b_ext(args[i],g,bad_rec,nbad_rec,env_under,ndim,term_mask);
            return;
        }
        if(t[hd].k==CTOR) {
            if(exp_pi) fail("expected function in boundary");
            unsigned cj=g->nctors;
            for(unsigned j=0;j<g->nctors;j++) if(g->ctors[j]==t[hd].b) { cj=j; break; }
            if(cj>=g->nctors) fail("boundary mentions unknown or later constructor");
            Data *c2=&data[g->ctors[cj]];
            if(g->sorts[g->ctor_owner[cj]]!=want_sort) fail("boundary constructor sort mismatch");
            unsigned off=c2->ndim ? nparam : 0;
            if(n!=off+c2->fields) fail_at(c2->ndim ? "ConstructorArity" : "InvalidSignature",__func__,line,checking,"boundary constructor arity");
            if(levels) {
                unsigned actual[FIELDS];
                unsigned nl=collect_levels(levels,actual,FIELDS);
                if(nl!=g->nlevel) fail_at("InvalidSignature",__func__,line,checking,"boundary level arity");
                for(unsigned j=0;j<nl;j++)
                    if(actual[j]!=level_var(g->levelatom[j]))
                        fail_at("InvalidSignature",__func__,line,checking,"boundary constructor levels");
            }
            if(c2->ndim) {
                for(unsigned j=0;j<nparam;j++)
                    if(!is_exact_param_var(args[j],j,nparam,nterm,ndim,env_under))
                        fail("boundary constructor parameter mismatch");
            }
            unsigned c2term=c2->fields-c2->ndim;
            for(unsigned f2=0;f2<c2term;f2++) {
                Id tgt=0;
                if(rec_field_group(c2->domain[f2],g,&tgt,NULL))
                    check_boundary_term(args[off+f2],c2->domain[f2],c,g,nparam,nterm,ndim,bad_rec,nbad_rec,env_under,term_mask,d+1);
                else
                    check_b_ext(args[off+f2],g,bad_rec,nbad_rec,env_under,ndim,term_mask);
            }
            for(unsigned f2=c2term;f2<c2->fields;f2++)
                check_b_dim(args[off+f2],ndim,env_under,term_mask,false);
            return;
        }
    }
    fail("boundary term outside grammar");
}
/* Distinguish typed surface parameters from prenex universe levels. */
static bool typed_data_group(void) {
    if(!surface || !is("{")) return false;
    char *saved=pos;
    next();
    while(identifier()) next();
    bool typed=is(":");
    pos=saved;
    strcpy(tok,"{");
    return typed;
}
/* Declarations build their telescope in ctx, outside the clause
   parser. Expose just its checked prefix while reading the next type
   or boundary. Never carry a field's domain into a later declaration. */
static Id declaration_expr(unsigned env) {
    if(!surface) return expr(env,0);
    if(env>=DEPTH) fail("binder limit");
    memcpy(surface_domain,ctx,env*sizeof(Id));
    Id result=expr(env,0);
    memset(surface_domain,0,env*sizeof(Id));
    return result;
}
static void module_header(void) {
    if(module_depth>=FIELDS) fail("module nesting limit");
    need("_");
    unsigned outer=module_arity,outer_levels=lvlcount;
    if(is("{") && !typed_data_group()) {
        Data scope;
        level_binders(&scope,&outer_levels);
    }
    for(unsigned i=0;i<outer;i++) {
        strcpy(local[i],module_names[i]);
        ctx[i]=dom_sort(module_types[i])==DOM_DIM ? 0 : module_types[i];
        (void)cof_push_env(i);
    }
    while(is("(") || typed_data_group()) {
        bool hidden=is("{");
        next();
        unsigned base=module_arity;
        do {
            if(module_arity>=FIELDS) fail("module parameter limit");
            Name key;
            name(key);
            for(unsigned i=0;i<module_arity;i++)
                if(!strcmp(module_names[i],key)) fail("duplicate module parameter");
            module_hidden[module_arity]=hidden;
            strcpy(module_names[module_arity++],key);
        } while(!is(":"));
        need(":");
        Id ty=declaration_expr(base);
        need(hidden ? "}" : ")");
        enum DomSort sort=dom_sort(ty);
        if(sort==DOM_PROOF || (sort==DOM_TERM && formation(ty,base,0)==LARGE))
            fail("unsupported module parameter sort");
        for(unsigned i=base;i<module_arity;i++) {
            strcpy(local[i],module_names[i]);
            module_types[i]=walk(ty,0,false,i-base,0);
            ctx[i]=sort==DOM_DIM ? 0 : module_types[i];
            (void)cof_push_env(i);
        }
    }
    need("where");
    if(tok[0]) parse_error("unexpected module header input");
    size_t indent=strspn(pending," ");
    if(!indent) parse_error("empty module");
    modules[module_depth].indent=indent+(module_depth ? modules[module_depth-1].indent : 0);
    modules[module_depth].first=count;
    modules[module_depth].arity=module_arity;
    modules[module_depth].levels=lvlcount;
    modules[module_depth].fixities=surface_fixity_count;
    modules[module_depth].opens=open_alias_count;
    pending_depth=++module_depth;
    memmove(pending,pending+indent,strlen(pending+indent)+1);
}
static void module_parameters(Id *types,unsigned *arity) {
    for(unsigned i=0;i<module_arity;i++) {
        strcpy(local[i],module_names[i]);
        if(dom_sort(module_types[i])!=DOM_TERM) fail("unsupported data parameter sort");
        ctx[i]=types[i]=module_types[i];
        (void)cof_push_env(i);
    }
    *arity=module_arity;
}
static void parse_data_params(Id *paramtype,unsigned *nparam,MutualGroup *g) {
    while(is("(") || typed_data_group()) {
        bool implicit=is("{");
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
        Id type=declaration_expr(before);
        need(implicit ? "}" : ")");
        for(unsigned j=0;j<before;j++)
            for(unsigned k=0;k<m;k++)
                if(!strcmp(local[j],group[k])) fail("duplicate parameter name");
        for(unsigned j=0;j<m;j++)
            for(unsigned k=j;k;k--)
                if(!strcmp(group[k-1],group[j])) fail("duplicate parameter name");
        if(before+m>FIELDS) fail("parameter limit");
        if(formation(type,before,0)==LARGE) fail("dimension parameter type");
        for(unsigned j=0;j<m;j++) {
            g->implicit_param[*nparam]=implicit;
            strcpy(local[*nparam],group[j]);
            paramtype[*nparam]=walk(type,0,false,j,0);
            ctx[*nparam]=paramtype[*nparam];
            cof_push_env(*nparam);
            ++(*nparam);
        }
    }
}
/* A constructor signature belongs to its result sort. If the result
   is malformed, retain the constructor name for diagnosis. */
static const char *signature_owner(Id type,const MutualGroup *group) {
    while(t[type].k==PI) type=t[type].b;
    while(t[type].k==APP) type=t[type].a;
    bool written_levels=t[type].k==LAPPLY;
    if(written_levels) type=t[type].a;
    for(unsigned i=0;i<group->nsorts;i++) {
        if(type!=globals[group->sorts[i]]) continue;
        const char *owner=names[group->sorts[i]];
        if(surface && written_levels)
            fail_at("NotASignature",__func__,line,owner,"constructor target inherits declaration levels");
        return owner;
    }
    return names[count];
}
/* A constructor's result indices may not depend on any of its final
   dimension binders. Check scope before field formation and boundary
   checking, which can otherwise obscure this signature error. */
static void check_result_scope(Id type,const MutualGroup *g,unsigned nparam) {
    unsigned ndim=0;
    while(t[type].k==PI) {
        ndim=t[t[type].a].k==INTERVAL ? ndim+1 : 0;
        type=t[type].b;
    }
    if(!ndim || ndim>FIELDS) return;
    Id args[2*FIELDS],hd,dimensions[FIELDS];
    unsigned n=appl_args(type,args,2*FIELDS,&hd,NULL);
    unsigned i=0;
    while(i<g->nsorts && globals[g->sorts[i]]!=hd) ++i;
    if(i==g->nsorts || n!=nparam+data[g->sorts[i]].nindex) return;
    for(unsigned j=0;j<ndim;j++) dimensions[j]=j;
    for(unsigned j=nparam;j<n;j++)
        if(scan_vars_set(args[j],0,dimensions,ndim,0))
            fail_at("NotStrictlyPositive",__func__,line,checking,"result index mentions dimension");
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
    g->nsorts=0; g->nctors=0; g->nlevel=lvlcount;
    for(unsigned i=0;i<lvlcount;i++) g->levelatom[i]=lvlatom[i];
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
        checking=nm;
        for(unsigned i=prelude_count;i<count;i++)
            if(!strcmp(names[i],nm)) fail("duplicate definition");
        for(unsigned i=0;i<g->nsorts;i++)
            if(!strcmp(snames[i],nm)) fail("duplicate definition");
        strcpy(snames[g->nsorts],nm);
        checking=snames[g->nsorts];
        if(g->nsorts==0 && is("{") && !typed_data_group()) {
            Data tmp;
            tmp.nlevel=0;
            level_binders(&tmp,&savedLvl);
            g->nlevel=tmp.nlevel;
            for(unsigned i=0;i<g->nlevel;i++) g->levelatom[i]=tmp.levelatom[i];
        }
        if(is("(") || typed_data_group() || (module_arity && !g->nsorts)) {
            if(module_arity && !g->nsorts) {
                module_parameters(paramtype,&nparam);
                for(unsigned i=0;i<nparam;i++) g->implicit_param[i]=module_hidden[i];
            }
            if(has_params) fail("duplicate parameter list in mutual declaration");
            parse_data_params(paramtype,&nparam,g);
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
            if(is("Type")) {
                char *tsaved=pos;
                Name ttok;
                strcpy(ttok,tok);
                next();
                (void)level_expr();
                bool is_idx=is("→");
                pos=tsaved;
                strcpy(tok,ttok);
                if(!is_idx) break;
            }
            unsigned env=nparam+ni;
            if(ni>=MEMBER_LIMIT || env>=DEPTH) fail("index limit");
            char *saved=pos;
            Name savedTok;
            strcpy(savedTok,tok);
            bool named=false;
            Name group[DEPTH];
            unsigned m=0;
            if(is("(") && !(surface && named_component(false))) {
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
                if(m>MEMBER_LIMIT-ni || m>DEPTH-env) fail("index limit");
                need(":");
                Id type=declaration_expr(env);
                need(")");
                if(formation(type,env,0)==LARGE) fail("dimension index type");
                for(unsigned j=0;j<m;j++) {
                    strcpy(local[env+j],group[j]);
                    sindextype[g->nsorts][ni]=walk(type,0,false,j,0);
                    ctx[env+j]=sindextype[g->nsorts][ni];
                    ++ni;
                }
            } else {
                pos=saved;
                strcpy(tok,savedTok);
                const char *after=pos;
                while(*after==' ') ++after;
                if(!strncmp(after,"where",5) && !after[5+strspn(after+5," ")]) parse_error("sort requires a universe");
                Id type;
                if(surface && named_component(false)) {
                    Id saved_dom[DEPTH];
                    for(unsigned j=0;j<env;j++) { saved_dom[j]=surface_domain[j]; surface_domain[j]=ctx[j]; }
                    Name binder;
                    type=component(env,0,binder);
                    type=product(env,0,type,binder);
                    for(unsigned j=0;j<env;j++) surface_domain[j]=saved_dom[j];
                } else {
                    type=spine(env,0);
                    if(surface && is("×")) {
                        Id saved_dom[DEPTH];
                        for(unsigned j=0;j<env;j++) { saved_dom[j]=surface_domain[j]; surface_domain[j]=ctx[j]; }
                        type=product(env,0,type,"");
                        for(unsigned j=0;j<env;j++) surface_domain[j]=saved_dom[j];
                    }
                }
                local[env][0]=0;
                sindextype[g->nsorts][ni]=type;
                ctx[env]=type;
                ++ni;
            }
            if(named && is("(")) continue;
            if(!take("→") && !is("Type")) fail("unexpected index input");
        }
        need("Type");
        unsigned lv_cur=level_expr();
        /* Surface data declarations require room for the derived
           no-confusion family one universe above the written level. */
        if(surface && levels[lv_cur].c>=16777216u)
            fail_at("LevelTooLarge",__func__,line,checking,"derived family exceeds universe limit");
        if(!has_level) { shared_level=lv_cur; has_level=true; }
        else if(lv_cur!=shared_level) fail_at("Parse",__func__,line,snames[0],"mutual sort level mismatch");
        for(unsigned k=0;k<ni;k++) {
            unsigned lv=formation(sindextype[g->nsorts][k],nparam+k,0);
            if(lv==LARGE) fail("pretype used as index type");
            if(!level_leq(lv,lv_cur)) fail_at("InvalidSignature",__func__,line,snames[0],"index universe too large");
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
            if(used_shared) parse_error("mixed mutual declaration forms");
            continue;
        }
        need("where");
        break;
    }
    if(tok[0]) fail("unexpected data header");
    if(pending_start!=g->nsorts) fail("missing mutual sort type");
    checking="";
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
        for(unsigned j=nparam;j;j--) {
            kind=pi(paramtype[j-1],kind);
            if(surface && param_local[j-1][0])
                t[kind].hint=(uint16_t)(intern_label(param_local[j-1])+1);
        }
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
        if(buf[0]!=' ') { g->complete=true; lvlcount=savedLvl; cur_cof=saved_decl_cof; return true; }
        size_t spaces=strspn(buf," ");
        if(indent && spaces!=indent) parse_error("inconsistent constructor indentation");
        indent=spaces;
        if(surface) (void)take("pub");
        if(g->nctors>=CASES) fail("constructor limit");
        if(count==DEFINITIONS) fail("definition limit");
        /* Resolve the shared signature before publishing any sibling.
           Constructors share a telescope but have distinct global IDs. */
        unsigned width=0;
        do {
            if(width>=CASES-g->nctors) fail("constructor limit");
            if(width>=DEFINITIONS-count) fail("definition limit");
            name(names[count+width]);
            checking=g->nsorts==1 ? names[g->sorts[0]] : names[count+width];
            for(unsigned j=0;j<g->nctors;j++)
                if(!strcmp(names[g->ctors[j]],names[count+width]))
                    fail_at("DuplicateDefinition",__func__,line,snames[0],"duplicate definition");
            for(unsigned j=0;j<width;j++)
                if(!strcmp(names[count+j],names[count+width]))
                    fail_at("DuplicateDefinition",__func__,line,snames[0],"duplicate definition");
            ++width;
        } while(surface && identifier());
        need(":");
        Data *c=&data[count];
        c->first=0; c->owner=0; c->fields=0; c->cases=0;
        c->nparam=0; c->nindex=0; c->result=0;
        c->nlevel=0; c->sortlevel=0; c->group_id=gid; c->sort_pos=0;
        c->ndim=0; c->boundary=0;
        CofCtx ctor_saved_cof=cur_cof;
        implicit_count=0;
        reading_signature=surface;
        Id type=declaration_expr(nparam);
        reading_signature=false;
        const char *owner=signature_owner(type,g);
        checking=owner;
        check_result_scope(type,g,nparam);
        Id boundary=0;
        Id result=type;
        bool seen_dim=false;
        while(t[result].k==PI) {
            Id field=t[result].a;
            unsigned f=c->fields;
            if(f==MEMBER_LIMIT) fail("field limit");
            c->hidden[f]=surface && implicit_pi(result);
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
                    if(lv==LARGE || !level_leq(lv,level)) {
                        fail(lv==LARGE ? "pretype used as field type" : "field universe too large");
                    }
                    ctx[nparam+f+i]=doms[i];
                }
                Id fargs[2*FIELDS];
                Id fhead;
                unsigned fn=appl_args(target,fargs,2*FIELDS,&fhead,NULL);
                if(fn!=nparam+ts->nindex) fail("wrong sort application");
                unsigned lvx[FIELDS];
                unsigned nlvx=0;
                if(level_chain(target,lvx,&nlvx,FIELDS)) {
                    if(surface)
                        fail_at("NotASignature",__func__,line,checking,"recursive target inherits declaration levels");
                    if(nlvx!=g->nlevel) fail("level argument arity");
                    for(unsigned i=0;i<nlvx;i++)
                        if(lvx[i]!=level_var(g->levelatom[i]))
                            fail_at("InvalidSignature",__func__,line,checking,"level argument is not the declared parameter");
                }
                for(unsigned j=0;j<nparam;j++)
                    if(t[fargs[j]].k!=VAR || t[fargs[j]].a!=k+f+nparam-1-j)
                        parse_error("non-uniform parameter argument");
                for(unsigned m=0;m<ts->nindex;m++) {
                    if(scan_vars_set(fargs[nparam+m],k,bad,nbad,0))
                        fail_at("NotStrictlyPositive",__func__,line,checking,"index mentions recursive field");
                    if(mentions_group(fargs[nparam+m],g,0))
                        fail_at("NotStrictlyPositive",__func__,line,checking,"index mentions its own sort");
                }
                if(formation(target,nparam+f+k,0)==LARGE) fail("recursive field is a pretype");
                field=wrap_field_levels_group(field,g,0);
            } else {
                if(mentions_group(field,g,0)) fail("field mentions its own sort");
                if(scan_vars_set(field,0,bad,nbad,0))
                    fail("external field mentions recursive field");
                unsigned lv=formation(field,nparam+f,0);
                if(lv==LARGE || !level_leq(lv,level)) {
                    fail(lv==LARGE ? "pretype used as field type" : "field universe too large");
                }
            }
            ctx[nparam+f]=field;
            (void)cof_push_env(nparam+f);
            c->domain[c->fields++]=field;
            result=t[result].b;
        }
        if(take("[")) {
            if(!c->ndim) fail("boundary on point constructor");
            result=wrap_sort_levels_group(result,g,0);
            unsigned env=nparam+c->fields;
            Id *btail=&boundary;
            Id prev_phi[MAX_DNF], prev_m[MAX_DNF];
            unsigned nprev=0;
            if(!take("]")) {
                do {
                    Id phi=cof_expr(env,0);
                    need("↦");
                    Id mk=declaration_expr(env);
                    check_face_eq(phi,c->ndim,prev_phi,nprev);
                    check_cof(phi,env,0);
                    {
                        unsigned nterm=c->fields-c->ndim;
                        Id bad_rec[FIELDS];
                        unsigned nbad_rec=0;
                        for(unsigned e=0;e<nterm;e++)
                            if(recursive_field_group(c,g,e)) bad_rec[nbad_rec++]=nterm-1-e;
                        check_boundary_term(mk,result,c,g,nparam,nterm,c->ndim,bad_rec,nbad_rec,0,(BoundaryScope){{0}},0);
                    }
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
                                if(!equal_at(prev_m[pj],mk,result,env,0)) fail_at("BoundaryMismatch",__func__,line,checking,"path boundary mismatch");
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
            if(owner_pos>=g->nsorts) fail_at("Parse",__func__,line,snames[0],"wrong constructor result");
            if(declared_owner!=MAX_GROUP_SORTS && declared_owner!=owner_pos)
                parse_error("constructor belongs to another mutual sort");
            Data *os=&data[g->sorts[owner_pos]];
            unsigned f=c->fields;
            if(rn!=nparam+os->nindex) parse_error("wrong constructor result");
            {
                unsigned lvx[FIELDS];
                unsigned nlvx=0;
                if(level_chain(result,lvx,&nlvx,FIELDS)) {
                    if(nlvx!=g->nlevel) fail("level argument arity");
                    for(unsigned i=0;i<nlvx;i++)
                        if(lvx[i]!=level_var(g->levelatom[i]))
                            fail_at("InvalidSignature",__func__,line,checking,"level argument is not the declared parameter");
                }
            }
            for(unsigned j=0;j<nparam;j++)
                if(t[rargs[j]].k!=VAR || t[rargs[j]].a!=f+nparam-1-j)
                    parse_error("non-uniform parameter argument");
            Id bad[FIELDS];
            unsigned nbad=0;
            for(unsigned e=0;e<f;e++)
                if(recursive_field_group(c,g,e)) bad[nbad++]=f-1-e;
            for(unsigned m=0;m<os->nindex;m++) {
                if(scan_vars_set(rargs[nparam+m],0,bad,nbad,0))
                    fail_at("NotStrictlyPositive",__func__,line,checking,"result index mentions recursive field");
                if(c->ndim) {
                    Id dbad[FIELDS];
                    for(unsigned k=0;k<c->ndim;k++) dbad[k]=k;
                    if(scan_vars_set(rargs[nparam+m],0,dbad,c->ndim,0))
                        fail_at("NotStrictlyPositive",__func__,line,checking,"result index mentions dimension");
                }
                if(mentions_group(rargs[nparam+m],g,0))
                    fail_at("NotStrictlyPositive",__func__,line,checking,"result index mentions its own sort");
            }
            if(formation(result,nparam+f,0)==LARGE) fail("wrong constructor result");
            c->owner=globals[g->sorts[owner_pos]];
            c->result=wrap_sort_levels_group(result,g,0);
            if(!os->cases) os->first=count;
            for(unsigned j=0;j<width;j++) {
                unsigned ci=g->nctors++;
                g->ctors[ci]=count+j;
                g->ctor_owner[ci]=owner_pos;
            }
            os->cases+=width;
        }
        Id ctor_ty=type;
        if(c->ndim) {
            Data *os=&data[t[c->owner].b];
            for(unsigned j=os->nparam;j;j--) ctor_ty=pi(os->paramtype[j-1],ctor_ty);
        }
        for(unsigned j=0;j<width;j++) {
            if(j) data[count+j]=*c;
            globals[count+j]=node(CTOR,ctor_ty,count+j);
        }
        count+=width;
    }
    g->complete=true;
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
    if(module_arity) module_parameters(s->paramtype,&s->nparam);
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
        Id type=declaration_expr(before);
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
            s->paramtype[s->nparam]=walk(type,0,false,j,0);
            ctx[s->nparam]=s->paramtype[s->nparam];
            cof_push_env(s->nparam);
            ++s->nparam;
        }
    }
    need(":");
    if(!take("Type")) parse_error("record requires a universe");
    unsigned level=level_expr();
    s->sortlevel=level;
    need("where");
    if(tok[0]) fail("unexpected record header");
    for(unsigned k=0;k<s->nparam;k++) surface_domain[k]=s->paramtype[k];
    unsigned fixity_mark=surface_fixity_count;
    size_t indent=0;
    bool more=false;
    while(read_line()) {
        if(buf[0]!=' ') { more=true; break; }
        size_t spaces=strspn(buf," ");
        if(indent && spaces!=indent) fail("inconsistent field indentation");
        indent=spaces;
        if(surface && (is("infixl") || is("infixr") || is("infix"))) {
            unsigned before_fix=surface_fixity_count;
            surface_fixity_declaration();
            for(unsigned k=before_fix;k<surface_fixity_count;k++) {
                if(record_fixity_count>=sizeof record_fixities/sizeof record_fixities[0])
                    fail("record fixity limit");
                record_fixities[record_fixity_count++]=(RecordFixity){.rec_def=count,.fix=surface_fixities[k]};
            }
            continue;
        }
        if(surface) (void)take("pub");
        if(s->fields==MEMBER_LIMIT) fail("field limit");
        Name field;
        if(surface && isdigit((unsigned char)*tok)) field_name(field);
        else name(field);
        unsigned env=s->nparam+s->fields;
        for(unsigned j=0;j<env;j++)
            if(!strcmp(local[j],field)) fail("duplicate record name");
        need(":");
        Id type=declaration_expr(env);
        if(tok[0]) fail("unexpected field input");
        unsigned field_level=formation(type,env,0);
        if(field_level==LARGE) fail("pretype used as field type");
        if(!level_leq(field_level,level)) fail("field universe too large");
        strcpy(local[env],field);
        ctx[env]=type;
        surface_domain[env]=type;
        s->reclabel[s->fields]=intern_label(field);
        s->domain[s->fields++]=type;
    }
    for(unsigned k=0;k<s->nparam+s->fields;k++) surface_domain[k]=0;
    surface_fixity_count=fixity_mark;
    Id kind=node(U,level,0);
    for(unsigned k=s->nparam;k;k--) kind=pi(s->paramtype[k-1],kind);
    globals[count]=node(RSORT,kind,count);
    ++count;
    lvlcount=savedLvl;
    cur_cof=saved_rec_cof;
    return more;
}
