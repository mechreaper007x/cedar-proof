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
static Id wrap_sort_levels(Id x,Id sort,Data *s,unsigned d) {
    step(d);
    if(t[x].k==APP) {
        Id a=wrap_sort_levels(t[x].a,sort,s,d+1);
        return a==t[x].a ? x : node(APP,a,t[x].b);
    }
    if(x==sort && s->nlevel) {
        Id chain=0;
        for(unsigned i=s->nlevel;i--;)
            chain=node(ENDS,node(LEVEL,level_var(s->levelatom[i]),0),chain);
        return node(LAPPLY,sort,chain);
    }
    return x;
}
static Id wrap_field_levels(Id x,Id sort,Data *s,unsigned d) {
    step(d);
    if(t[x].k==PI) {
        Id b=wrap_field_levels(t[x].b,sort,s,d+1);
        return b==t[x].b ? x : node(PI,t[x].a,b);
    }
    return wrap_sort_levels(x,sort,s,d+1);
}
/* One sort with a telescope of uniform parameters and an index
   telescope at one declared level. External fields are ambient
   types over the parameters and earlier external fields (universes
   absorbed by the declared level, this sort not mentioned, earlier
   recursive fields not referenced); recursive fields name this
   sort at the uniform parameters and external index terms.
   Constructor results are checked the same way. Mutual sorts,
   level parameters, dimension parameters, boundary faces and
   infinitary fields are refused: a dimension or
   function-into-this-sort field is caught by the formation and
   sort-mention checks, not silently reinterpreted. */
static bool datatype(void) {
    fresh_name();
    Data *s=&data[count];
    unsigned sortIndex=count;
    s->first=0; s->cases=0; s->fields=0; s->owner=0; s->result=0;
    s->nparam=0; s->nindex=0; s->sortlevel=0;
    unsigned savedLvl;
    level_binders(s,&savedLvl);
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
            ++s->nparam;
        }
    }
    need(":");
    for(;;) {
        if(is("Type")) break;
        unsigned env=s->nparam+s->nindex;
        if(s->nindex>=FIELDS || env>=DEPTH) fail("index limit");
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
            (void)probe;
        }
        if(named) {
            need(":");
            Id type=expr(env,0);
            need(")");
            if(formation(type,env,0)==LARGE) fail("dimension index type");
            for(unsigned j=0;j<m;j++) {
                strcpy(local[env+j],group[j]);
                s->indextype[s->nindex]=type;
                ctx[env+j]=type;
                ++s->nindex;
            }
        } else {
            pos=saved;
            strcpy(tok,savedTok);
            Id type=spine(env,0);
            local[env][0]=0;
            s->indextype[s->nindex]=type;
            ctx[env]=type;
            ++s->nindex;
        }
        if(!take("→") && !is("Type")) fail("unexpected index input");
    }
    need("Type");
    unsigned level=level_expr();
    s->sortlevel=level;
    if(is("|")) fail("mutual declarations unsupported");
    need("where");
    if(tok[0]) fail("unexpected data header");
    for(unsigned k=0;k<s->nindex;k++) {
        unsigned lv=formation(s->indextype[k],s->nparam+k,0);
        if(lv==LARGE || !level_leq(lv,level)) fail("index universe too large");
    }
    Id kind=node(U,level,0);
    for(unsigned k=s->nindex;k;k--) kind=pi(s->indextype[k-1],kind);
    for(unsigned j=s->nparam;j;j--) kind=pi(s->paramtype[j-1],kind);
    Id sort=node(SORT,kind,count);
    globals[count++]=sort;
    s->first=count;
    size_t indent=0;
    while(read_line()) {
        if(buf[0]!=' ') { lvlcount=savedLvl; return true; }
        size_t spaces=strspn(buf," ");
        if(indent && spaces!=indent) fail("inconsistent constructor indentation");
        indent=spaces;
        if(s->cases>=CASES) fail("constructor limit");
        fresh_name();
        need(":");
        Data *c=&data[count];
        c->owner=sort; c->fields=0; c->cases=0;
        c->nparam=0; c->nindex=0; c->result=0;
        Id type=expr(s->nparam,0);
        if(tok[0]) fail("unexpected constructor input");
        Id result=type;
        while(t[result].k==PI) {
            Id field=t[result].a;
            unsigned f=c->fields;
            if(f==FIELDS) fail("field limit");
            /* Stored indices of earlier recursive fields, which
               external types and index terms may not mention. */
            Id bad[FIELDS];
            unsigned nbad=0;
            for(unsigned e=0;e<f;e++)
                if(recursive_field(c,sort,e)) bad[nbad++]=f-1-e;
            Id target=0;
            unsigned ra=rec_field_target(field,sort,&target);
            if(ra) {
                unsigned k=ra-1;
                if(k>=DEPTH-(s->nparam+f)) fail("field binder limit");
                Id doms[DEPTH];
                Id cur=field;
                for(unsigned i=0;i<k;i++) {
                    doms[i]=t[cur].a;
                    cur=t[cur].b;
                }
                for(unsigned i=0;i<k;i++) {
                    if(mentions_sort(doms[i],sortIndex,0))
                        fail("field mentions its own sort");
                    if(scan_vars_set(doms[i],i,bad,nbad,0))
                        fail("external field mentions recursive field");
                    unsigned lv=formation(doms[i],s->nparam+f+i,0);
                    if(lv==LARGE || !level_leq(lv,level)) fail("field universe too large");
                    ctx[s->nparam+f+i]=doms[i];
                }
                Id fargs[2*FIELDS];
                Id fhead;
                unsigned fn=appl_args(target,fargs,2*FIELDS,&fhead,NULL);
                if(fn!=s->nparam+s->nindex) fail("wrong sort application");
                unsigned lvx[FIELDS];
                unsigned nlvx=0;
                if(level_chain(target,lvx,&nlvx)) {
                    if(nlvx!=s->nlevel) fail("level argument arity");
                    for(unsigned i=0;i<nlvx;i++)
                        if(lvx[i]!=level_var(s->levelatom[i]))
                            fail("level argument is not the declared parameter");
                }
                for(unsigned j=0;j<s->nparam;j++)
                    if(t[fargs[j]].k!=VAR || t[fargs[j]].a!=k+f+s->nparam-1-j)
                        fail("non-uniform parameter argument");
                for(unsigned m=0;m<s->nindex;m++) {
                    if(scan_vars_set(fargs[s->nparam+m],k,bad,nbad,0))
                        fail("index mentions recursive field");
                    if(mentions_sort(fargs[s->nparam+m],sortIndex,0))
                        fail("index mentions its own sort");
                }
                if(formation(target,s->nparam+f+k,0)==LARGE) fail("recursive field is a pretype");
                field=wrap_field_levels(field,sort,s,0);
            } else {
                if(mentions_sort(field,sortIndex,0)) fail("field mentions its own sort");
                if(scan_vars_set(field,0,bad,nbad,0))
                    fail("external field mentions recursive field");
                unsigned lv=formation(field,s->nparam+f,0);
                if(lv==LARGE || !level_leq(lv,level)) fail("field universe too large");
            }
            ctx[s->nparam+f]=field;
            c->domain[c->fields++]=field;
            result=t[result].b;
        }
        {
            Id rargs[2*FIELDS];
            Id rhead;
            unsigned rn=appl_args(result,rargs,2*FIELDS,&rhead,NULL);
            unsigned f=c->fields;
            if(rhead!=sort || rn!=s->nparam+s->nindex) fail("wrong constructor result");
            {
                unsigned lvx[FIELDS];
                unsigned nlvx=0;
                if(level_chain(result,lvx,&nlvx)) {
                    if(nlvx!=s->nlevel) fail("level argument arity");
                    for(unsigned i=0;i<nlvx;i++)
                        if(lvx[i]!=level_var(s->levelatom[i]))
                            fail("level argument is not the declared parameter");
                }
            }
            for(unsigned j=0;j<s->nparam;j++)
                if(t[rargs[j]].k!=VAR || t[rargs[j]].a!=f+s->nparam-1-j)
                    fail("non-uniform parameter argument");
            Id bad[FIELDS];
            unsigned nbad=0;
            for(unsigned e=0;e<f;e++)
                if(recursive_field(c,sort,e)) bad[nbad++]=f-1-e;
            for(unsigned k=0;k<s->nindex;k++) {
                if(scan_vars_set(rargs[s->nparam+k],0,bad,nbad,0))
                    fail("result index mentions recursive field");
                if(mentions_sort(rargs[s->nparam+k],sortIndex,0))
                    fail("result index mentions its own sort");
            }
            if(formation(result,s->nparam+f,0)==LARGE) fail("wrong constructor result");
            c->result=wrap_sort_levels(result,sort,s,0);
        }
        globals[count]=node(CTOR,type,count);
        ++count;
        ++s->cases;
    }
    lvlcount=savedLvl;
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
    return more;
}
