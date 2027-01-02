/* Local surface eliminations are checked against a known goal. The
   kernel still checks all motives and methods of the resulting ELIM. */
static unsigned goal_universe(Id goal,unsigned env) {
    if(env>=DEPTH) fail("match context limit");
    Id saved[DEPTH];
    CofCtx outer=cur_cof;
    for(unsigned i=0;i<env;i++) {
        Id domain=surface_domain[i];
        if(!domain) fail("missing match domain");
        saved[i]=ctx[i];
        ctx[i]=dom_sort(domain)==DOM_DIM ? 0 : domain;
        (void)cof_push_env(i);
    }
    unsigned level=formation(goal,env,0);
    cur_cof=outer;
    for(unsigned i=0;i<env;i++) ctx[i]=saved[i];
    if(level==LARGE) fail("unsupported elimination motive");
    return level;
}

static Id constant_motive(Id type,unsigned indices) {
    Id term=walk(type,0,false,indices+1,0);
    for(unsigned i=0;i<=indices;i++) term=node(LAM,0,term);
    return term;
}

static Id prim_unit(unsigned level) {
    for(unsigned i=0;i<prelude_count;i++)
        if(!strcmp(names[i],"Unit"))
            return node(LAPPLY,globals[i],node(ENDS,node(LEVEL,level,0),0));
    fail("missing prelude unit");
}

static void case_name(unsigned base,unsigned slot) {
    if(take("_")) { local[slot][0]=0; return; }
    name(local[slot]);
    for(unsigned i=base;i<slot;i++)
        if(!strcmp(local[i],local[slot])) fail("duplicate case binder");
    for(unsigned i=prelude_count;i<count;i++)
        if(t[globals[i]].k==CTOR && !strcmp(local[slot],names[i]))
            fail("nested case pattern");
}

/* Keep the input positions instead of copying expressions. Dependency
   order is the declaration order even when cases are written differently.
   Only a bracket at the outermost level ends the current elimination. */
static char *case_table(MutualGroup *g,unsigned owner,bool all,char **cases,Name *case_head,bool *reenters) {
    need("[");
    if(is("]")) return pos;
    (void)take("|");
    do {
        char *lhs_pos=pos;
        Name lhs_tok;
        strcpy(lhs_tok,tok);
        bool saw_infix=false,lhs_reenter=false;
        unsigned k=g->nctors;
        if(surface) {
            if(is("(")) {
                unsigned depth=1;
                next();
                while(depth && tok[0]) {
                    if(is("(")) ++depth;
                    else if(is(")")) --depth;
                    else if(take("→")) { if(!is("_")) lhs_reenter=true; continue; }
                    next();
                }
            } else if(identifier() || is("_")) {
                next();
            }
            int op=surface_fixity(tok);
            if(op>=0) {
                unsigned idx=0;
                while(idx<g->nctors && strcmp(surface_fixities[op].name,names[g->ctors[idx]])) idx++;
                if(idx<g->nctors && (all || g->ctor_owner[idx]==owner)) {
                    Data *c=&data[g->ctors[idx]];
                    unsigned visible=0;
                    for(unsigned i=0;i<c->fields;i++) if(!c->hidden[i]) ++visible;
                    if(!c->ndim && visible==2) {
                        k=idx;
                        saw_infix=true;
                        if(lhs_reenter) *reenters=true;
                    }
                }
            }
        }
        char *args=lhs_pos;
        if(saw_infix) {
            if(cases[k]) fail("duplicate case");
            cases[k]=lhs_pos;
            strcpy(case_head[k],lhs_tok);
        } else {
            pos=lhs_pos;
            strcpy(tok,lhs_tok);
            Name key;
            args=pos;
            name(key);
            k=0;
            while(k<g->nctors && strcmp(key,names[g->ctors[k]])) k++;
            if(k==g->nctors || (!all && g->ctor_owner[k]!=owner)) fail("wrong constructor in case");
            if(cases[k]) fail("duplicate case");
            cases[k]=args;
            case_head[k][0]=0;
        }
        unsigned brackets=0;
        bool lhs=true;
        while(tok[0]) {
            if(lhs && is("↦")) lhs=false;
            if(lhs && take("→")) {
                if(!is("_")) *reenters=true;
                continue;
            }
            if(!brackets && (is("|") || is("]"))) break;
            if(is("[")) ++brackets;
            else if(is("]")) --brackets;
            next();
        }
    } while(take("|"));
    if(!is("]")) parse_error("unterminated cases");
    return pos;
}

/* With a rigid local index the goal may stay constant when every
   constructor lands at fresh fields. An induction hypothesis in this
   form is available only at the very same indices. */
static bool field_indices(MutualGroup *g,unsigned owner) {
    Data *s=&data[g->sorts[owner]];
    for(unsigned ci=0;ci<g->nctors;ci++) {
        if(g->ctor_owner[ci]!=owner) continue;
        Data *c=&data[g->ctors[ci]];
        Id target[2*FIELDS],root;
        unsigned n=appl_args(c->result,target,2*FIELDS,&root,NULL);
        if(n!=s->nparam+s->nindex || c->ndim) return false;
        for(unsigned i=s->nparam;i<n;i++) {
            if(t[target[i]].k!=VAR || t[target[i]].a>=c->fields) return false;
            for(unsigned j=s->nparam;j<i;j++)
                if(t[target[j]].a==t[target[i]].a) return false;
        }
    }
    return true;
}
static bool same_child_indices(Data *c,unsigned field) {
    Id child[2*FIELDS],target[2*FIELDS],root;
    unsigned n=appl_args(c->result,target,2*FIELDS,&root,NULL);
    if(appl_args(c->domain[field],child,2*FIELDS,&root,NULL)!=n || root!=c->owner) return false;
    for(unsigned i=data[t[root].b].nparam;i<n;i++) {
        Id lhs=walk(child[i],0,false,c->fields-field,0);
        if(!same_pattern_term(lhs,target[i],0)) return false;
    }
    return true;
}
static Id flat_method(Id method_type,MutualGroup *g,unsigned ci,char *args,const char *head_tok,
                      unsigned env,unsigned owner,bool all,bool fixed,unsigned d) {
    Data *c=&data[g->ctors[ci]];
    bool infix=head_tok && head_tok[0];
    int op=infix ? surface_fixity_for_name(names[g->ctors[ci]]) : -1;
    if(infix && op<0) fail("missing infix constructor");
    if(args) {
        pos=args;
        if(infix) strcpy(tok,head_tok);
        else next();
    }
    unsigned n=env,explicit_seen=0;
    for(unsigned i=0;i<c->fields;i++) {
        if(n+2>=DEPTH) fail("case depth limit");
        unsigned target=0;
        bool rec=rec_field_group(c->domain[i],g,NULL,&target)!=0;
        bool bound=args && (!c->hidden[i] || enter_hidden_field(globals[g->ctors[ci]],i));
        if(infix && bound && !c->hidden[i]) {
            if(explicit_seen==1) need(surface_fixities[op].token);
            ++explicit_seen;
        }
        bool hyp=bound && take("(");
        if(hyp && (!rec || (!all && target!=owner))) fail("invalid induction hypothesis");
        if(bound) case_name(env,n);
        else local[n][0]=0;
        if(i>=c->fields-c->ndim) {
            surface_domain[n++]=node(INTERVAL,0,0);
            continue;
        }
        if(t[method_type].k!=PI) fail("invalid method telescope");
        surface_domain[n++]=t[method_type].a;
        method_type=t[method_type].b;
        if(rec) {
            if(hyp) {
                need("→");
                if(fixed && !is("_") && !same_child_indices(c,i))
                    reject_as("NotStructural","hypothesis changes a fixed index");
                case_name(env,n);
                need(")");
            }
            else local[n][0]=0;
            if(t[method_type].k!=PI) fail("invalid induction hypothesis");
            surface_domain[n++]=t[method_type].a;
            method_type=t[method_type].b;
        }
        if(bound && c->hidden[i]) need("}");
    }
    Id body;
    if(args) {
        need("↦");
        if(c->ndim) {
            if(t[method_type].k==PATH) method_type=t[method_type].a;
            else if(t[method_type].k==CUBE) method_type=t[t[method_type].b].a;
            else fail("invalid path method");
        }
        Id result=head(method_type,0);
        body=surface_rhs(n,result,d+1);
        if(!is("|") && !is("]")) parse_error("extra case input");
        body=extension_lambda(specialize_result(body,result,n),result,0);
    } else body=node(REC,0,0);
    for(unsigned i=env;i<n;i++) surface_domain[i]=0;
    if(c->ndim) { n-=c->ndim; body=node(PLAM,c->ndim-1,body); }
    while(n>env) { --n; body=node(LAM,0,body); }
    return body;
}

/* A bare named hypothesis can recover an implicit from a rigid
   data/record spine. A product field or a stuck function is not
   such a position, even when the implicit occurs in its syntax. */
static bool rigid_argument(Id x,unsigned index,unsigned d) {
    step(d);
    x=head(x,d+1);
    if(t[x].k==VAR) return t[x].a==index;
    Id root=x;
    while(t[root].k==APP) root=t[root].a;
    if(t[root].k==LAPPLY) root=t[root].a;
    if(t[root].k!=SORT && t[root].k!=RSORT && t[root].k!=CTOR) return false;
    while(t[x].k==APP) {
        if(rigid_argument(t[x].b,index,d+1)) return true;
        x=t[x].a;
    }
    return false;
}

static Id surface_rhs(unsigned env,Id goal,unsigned d) {
    if(!take("elim")) return expr(env,d);
    if(d>=32 || env+1>=DEPTH) fail("nested elimination limit");
    unsigned outer=env;
    bool lambda=is("[");
    Id subject,sort;
    if(lambda) {
        while(implicit_pi(goal)) {
            if(env+1>=DEPTH) fail("match implicit limit");
            local[env][0]=0;
            surface_domain[env++]=t[goal].a;
            goal=t[goal].b;
        }
        if(t[goal].k!=PI) fail("expected elimination argument");
        local[env][0]=0;
        surface_domain[env++]=t[goal].a;
        goal=t[goal].b;
        subject=var(0);
        sort=walk(surface_domain[env-1],0,false,1,0);
    } else {
        subject=atom(env,0);
        sort=operand_type(subject,env);
        if(!sort) fail_at("CannotInfer",__func__,line,checking,"cannot infer scrutinee");
    }
    sort=head(sort,0);
    Id root,chain,params[2*FIELDS]={0};
    unsigned arity=appl_args(sort,params,2*FIELDS,&root,&chain);
    MutualGroup *g=pattern_group(sort);
    if(!g) fail("expected data scrutinee");
    Data *s=&data[t[root].b];
    unsigned uniform=s->nparam;
    if(uniform>arity || arity-uniform!=s->nindex) fail("scrutinee arity");
    unsigned level=goal_universe(goal,env);
    unsigned levels[FIELDS],nl=chain ? collect_levels(chain,levels,FIELDS) : 0;
    if(nl!=s->nlevel) fail("scrutinee level arity");
    Id motives[MAX_GROUP_SORTS]={0};
    IndexView view={0};
    bool written=take("as"),fixed=false;
    unsigned nm=0;
    if(written) {
        do {
            if(nm>=g->nsorts) fail("too many motives");
            motives[nm++]=atom(env,0);
        } while(!is("["));
        if(nm!=1 && nm!=g->nsorts) fail("wrong number of motives");
    } else {
        /* A family whose constructors all return fresh field indices
           has no conflict to eliminate, even at an index such as s n.
           Keep the constant motive and check the named hypotheses. */
        if(s->nindex==1 && plain_index(params[uniform]) && !field_indices(g,s->sort_pos)) {
            fixed=true;
            if(lambda) {
                Id db=0;
                if(scan_vars_set(goal,0,&db,1,0)) fail("dependent constructor inversion");
            }
            motives[0]=constructor_motive(&view,s,params,goal,level,env,0,false);
        } else if(s->nindex && !(lambda && env>outer+1)) {
            if(!field_indices(g,s->sort_pos)) fail("index requires an equation");
            fixed=true;
            motives[0]=constant_motive(goal,s->nindex);
        } else {
            /* Only the lambda form introduces a variable in the goal.
               For elim e [ ... ], an outer occurrence of e stays fixed
               even when e is written as a bare local name (matches 12.3). */
            motives[0]=lambda ? abstract_slot(goal,0) : constant_motive(goal,0);
            for(unsigned j=arity;j>uniform;j--) {
                Id v=params[j-1],db=t[v].a;
                if(t[v].k!=VAR || !db || db>=env-outer)
                    fail("index requires an equation");
                for(unsigned k=0;k<j-1;k++)
                    if(scan_vars_set(params[k],0,&db,1,0))
                        reject_as("IndexEquationNotSolved","non-independent index");
                motives[0]=abstract_slot(motives[0],db);
            }
        }
        nm=1;
    }
    bool all=nm==g->nsorts;
    if(!all) {
        motives[s->sort_pos]=motives[0];
        for(unsigned j=0;j<g->nsorts;j++)
            if(j!=s->sort_pos)
                motives[j]=constant_motive(prim_unit(level),data[g->sorts[j]].nindex);
    }
    Id result=eliminator(root,level);
    if(nl) result=node(ELIM,subst_levels(t[result].a,s->levelatom,levels,nl,0),t[result].b);
    Id ty=t[result].a;
    for(unsigned j=0;j<uniform;j++) {
        result=app(result,params[j]);
        ty=instantiate(t[ty].b,params[j]);
    }
    for(unsigned j=0;j<g->nsorts;j++) {
        result=app(result,motives[j]);
        ty=instantiate(t[ty].b,motives[j]);
    }
    char *cases[CASES]={0};
    Name case_head[CASES];
    memset(case_head,0,sizeof case_head);
    bool reenters=false;
    char *end=case_table(g,s->sort_pos,all,cases,case_head,&reenters);
    if(lambda && reenters) {
        for(unsigned i=1;i<env-outer;i++)
            if(!rigid_argument(sort,i,0))
                fail_at("CannotInfer",__func__,line,checking,"undecided implicit of a hypothesis");
    }
    bool hide=!written && t[subject].k==VAR;
    unsigned slot=hide ? env-1-t[subject].a : 0;
    if(hide) {
        ++case_blocked[slot];
        if(reenters) ++case_reentered[slot];
    }
    for(unsigned ci=0;ci<g->nctors;ci++) {
        if(view.excluded[ci] && cases[ci]) fail("impossible constructor case");
        if(!cases[ci] && !view.excluded[ci] && (all || g->ctor_owner[ci]==s->sort_pos))
            reject_as("MissingCases","missing constructor case");
        if(t[ty].k!=PI) fail("missing method type");
        Id method=flat_method(t[ty].a,g,ci,cases[ci],case_head[ci],env,s->sort_pos,all,fixed,d);
        result=app(result,method);
        ty=instantiate(t[ty].b,method);
    }
    if(hide) {
        --case_blocked[slot];
        if(reenters) --case_reentered[slot];
    }
    pos=end;
    next();
    for(unsigned j=uniform;j<arity;j++) result=app(result,params[j]);
    result=app(result,subject);
    while(env>outer) {
        surface_domain[--env]=0;
        result=node(LAM,0,result);
    }
    return result;
}
