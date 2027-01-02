/* Only previously checked definitions may be opened. Use the kernel's
   seal propositions so dependencies travel through abstract definitions.
   Signature formation precedes this call, and the next declaration
   always begins with a fresh cofibration context. */
static void open_guard(Id guard,unsigned depth) {
    step(depth);
    if(t[guard].k==SYM) { cof_assume_sym(&cur_cof,t[guard].b); return; }
    if(t[guard].k!=COF_AND) fail("invalid unfolding guard");
    open_guard(t[guard].a,depth+1);
    open_guard(t[guard].b,depth+1);
}
static void unfolding_targets(void) {
    unsigned n=0;
    do {
        if(++n>MAX_SYMS) fail("unfolding limit");
        Name key;
        name(key);
        unsigned i=0;
        while(i<count && strcmp(names[i],key)) ++i;
        if(i==count) fail("unknown unfolding target");
        if(t[globals[i]].k==GLOBAL || t[globals[i]].k==PARAM) continue;
        if(t[globals[i]].k!=SEALED) fail("expected definition to unfold");
        Id dep=sealed_phi[i];
        open_guard(dep,0);
    } while(tok[0]);
}
static uint64_t module_open[FIELDS][MAX_SYMS/64];
static void module_unfolding(void) {
    unsigned slot=module_depth-1;
    if(take("unfolding")) {
        unfolding_targets();
        if(!read_line() || module_depth!=slot+1 || buf[0]==' ')
            parse_error("missing module member");
    }
    for(unsigned j=0;j<MAX_SYMS/64;j++)
        module_open[slot][j]=cur_cof.sym_assumed[j] | (slot ? module_open[slot-1][j] : 0);
}
static Id surface_guard(bool transparent) {
    Id guard=0;
    /* Apply inherited openings only to ordinary bodies. Signatures
       and abbreviations do not gain these assumptions. */
    if(!transparent && module_depth) {
        for(unsigned i=0;i<sym_count;i++)
            if(module_open[module_depth-1][i/64] & (UINT64_C(1)<<(i%64)))
                cof_assume_sym(&cur_cof,i);
    }
    if(take("unfolding")) {
        unfolding_targets();
        if(!read_line() || buf[0]==' ') parse_error("missing definition");
    }
    if(transparent) {
        /* Flatten and deduplicate nested abbreviation dependencies. */
        for(unsigned i=0;i<sym_count;i++) {
            if(!cof_is_sym_assumed(&cur_cof,i)) continue;
            Id dep=node(SYM,0,i);
            guard=guard ? node(COF_AND,guard,dep) : dep;
        }
        return guard;
    }
    if(sym_count>=MAX_SYMS) fail("symbol limit");
    unsigned id=sym_count++;
    sym_closure[id][id/64]|=UINT64_C(1)<<(id%64);
    for(unsigned j=0;j<MAX_SYMS/64;j++) sym_closure[id][j]|=cur_cof.sym_assumed[j];
    return node(SYM,0,id);
}

static void pattern_variable(unsigned n) {
    if(take("_")) { local[n][0]=0; return; }
    name(local[n]);
    for(unsigned i=0;i<count;i++)
        if(t[globals[i]].k==CTOR && !strcmp(names[i],local[n]))
            fail("nested constructor pattern");
    for(unsigned i=0;i<n;i++)
        if(!strcmp(local[i],local[n])) fail("duplicate pattern variable");
}
static bool omitted_pattern(Id expected) {
    if(!implicit_pi(expected)) return false;
    if(!is("{")) return true;
    char *saved=pos;
    next();
    bool skip=false;
    if(identifier()) {
        Name key;
        name(key);
        unsigned h=t[expected].hint;
        skip=is("=") && (!h || h>label_count || strcmp(labels[h-1],key));
    }
    pos=saved;
    strcpy(tok,"{");
    return skip;
}
static void surface_pattern(Id expected,unsigned n,bool implicit) {
    if(implicit && identifier()) {
        char *saved=pos;
        Name first;
        strcpy(first,tok);
        next();
        bool assignment=take("=");
        pos=saved;
        strcpy(tok,first);
        if(assignment) {
            Name label_name;
            name(label_name);
            unsigned label_id=(unsigned)t[expected].hint;
            if(!label_id || label_id-1>=label_count ||
               strcmp(labels[label_id-1],label_name))
                fail("implicit argument name mismatch");
            need("=");
        }
    }
    pattern_variable(n);
}

static MutualGroup *pattern_group(Id type) {
    while(t[type].k==APP || t[type].k==LAPPLY) type=t[type].a;
    if(t[type].k!=SORT) return NULL;
    unsigned group=data[t[type].b].group_id;
    return group ? &groups[group-1] : NULL;
}

static Id specialize_result(Id body,Id expected,unsigned env);
static Id surface_rhs(unsigned env,Id goal,unsigned d);
static Id prim_unit(unsigned level);
static Id constant_motive(Id type,unsigned indices);
static unsigned goal_universe_opt(Id goal,unsigned env);
static unsigned goal_universe(Id goal,unsigned env);
static Id lift_line_type(Id goal,unsigned env,bool *changed);
static Id pack_line_term(Id orig,Id term,unsigned d);

/* Sibling sorts in a mutual declaration have a constant Unit motive.
   Their methods must still accept every field and every recursive
   hypothesis in the kernel's telescope, including path dimensions. */
static Id unit_method(Data *c,MutualGroup *g) {
    unsigned ordinary=c->fields-c->ndim;
    unsigned n=ordinary+rec_before_group(c,g,ordinary);
    Id body=node(REC,0,0);
    if(c->ndim) body=node(PLAM,c->ndim-1,body);
    while(n) { --n; body=node(LAM,0,body); }
    return body;
}

/* Abstract a free variable while keeping the outer context present.
   Lift the variables above it, then rotate this variable to slot 0. */
static Id abstract_slot(Id body,unsigned index) {
    return node(LAM,0,move_to_0(walk(body,index+1,false,1,0),index,0));
}

#include "inversion.h"

/* Generalize distinct variable indices, preserving uniform arguments.
   Refuse an equation that would identify an index with a parameter
   (in particular Id A a a), and leave dependent prefixes for the
   general equation compiler. All these checks precede case parsing. */
static Id indexed_motive(Id motive,Data *s,Id *params,Id *domains,
                         unsigned base,unsigned prefix) {
    for(unsigned j=0;j<prefix;j++) moving_index[j]=0;
    for(unsigned i=0;i<s->nindex;i++) {
        unsigned k=s->nparam+i;
        Id index=params[k];
        if(t[index].k!=VAR || t[index].a>=prefix-base)
            fail("index requires an equation");
        Id db=t[index].a;
        unsigned slot=prefix-1-db;
        if(moving_index[slot])
            reject_as("IndexEquationNotSolved","repeated index variable");
        for(unsigned j=0;j<s->nparam;j++)
            if(scan_vars_set(params[j],0,&db,1,0))
                reject_as("IndexEquationNotSolved","index occurs in a parameter");
        moving_index[slot]=k+1;
    }
    for(unsigned j=base;j<prefix;j++) {
        if(moving_index[j]) continue;
        for(unsigned k=base;k<j;k++) if(moving_index[k]) {
            Id db=j-1-k;
            if(scan_vars_set(domains[j],0,&db,1,0))
                fail("dependent split prefix");
        }
    }
    for(unsigned i=s->nindex;i;i--)
        motive=abstract_slot(motive,t[params[s->nparam+i-1]].a);
    return motive;
}

/* Instantiate a motive at the indices of a constructor or recursive
   child. These are derived from its declaration, never from the RHS. */
static Id branch_result(IndexView *view,Id motive,Data *s,Id sort,Id value,
                        unsigned extra,bool refine) {
    if(!s->nindex) return instantiate(walk(t[motive].b,1,false,extra,0),value);
    Id args[2*FIELDS],root;
    unsigned n=appl_args(sort,args,2*FIELDS,&root,NULL);
    if(n!=s->nparam+s->nindex || t[root].k!=SORT || &data[t[root].b]!=s)
        fail("branch result arity");
    if(refine) {
        if(view->ctor) {
            Id parts[MEMBER_LIMIT],ctor;
            unsigned nf=appl_args(args[s->nparam],parts,MEMBER_LIMIT,&ctor,NULL);
            if(ctor!=view->ctor) fail("constructor index mismatch");
            for(unsigned j=recursive_base;j<recursive_prefix;j++) if(moving_index[j]) {
                if(moving_index[j]>nf) fail("index field arity");
                refined_value[j]=parts[moving_index[j]-1];
            }
        } else for(unsigned j=recursive_base;j<recursive_prefix;j++)
            if(moving_index[j]) refined_value[j]=args[moving_index[j]-1];
    }
    Id result=walk(motive,0,false,extra,0);
    for(unsigned i=s->nparam;i<n;i++) result=instantiate(t[result].b,args[i]);
    result=instantiate(t[result].b,value);
    return view->ctor && refine ? head(result,0) : result;
}

/* A named hidden field may skip other hidden fields. Only consume
   braces once their name agrees with this position. */
static bool enter_hidden_field(Id ctor,unsigned field) {
    if(!is("{")) return false;
    char *saved=pos;
    next();
    Name key;
    if(!argument_name(key) || binder_named(t[ctor].a,field,key)) return true;
    pos=saved;
    strcpy(tok,"{");
    return false;
}

/* Split on an inductive argument with uniform parameters. Each branch is a closed
   method, with an extra induction hypothesis after each recursive field.
   No reference to the definition being checked enters the kernel. */
static Id surface_cases(Id type,Id sort,MutualGroup *g,unsigned prefix,Id *domains,
                        unsigned base,const char *function,size_t indent) {
    /* Slots below base belong to the enclosing clause. They are
       captured by local methods, never supplied by recursive calls. */
    if(indent && surface_infix_lhs) fail("unsupported local infix split");
    if(prefix>=DEPTH-1) fail("unsupported split prefix");
    recursive_left=0;
    for(unsigned j=0;j<prefix;j++) {
        if(j>=base && dom_sort(domains[j])!=DOM_TERM) fail("unsupported split domain");
        if(j>=base && !implicit_pi(clause_pi[j])) {
            if(recursive_left && surface_infix_lhs) fail("unsupported split prefix");
            recursive_left=j+1;
        }
        recursive_slot[j]=false;
        surface_domain[j]=domains[j];
    }
    Id params[2*FIELDS],root,chain;
    unsigned arity=appl_args(sort,params,2*FIELDS,&root,&chain);
    Data *s=&data[t[root].b];
    if(arity!=s->nparam+s->nindex || !s->cases)
        fail("unsupported pattern family");
    surface_domain[prefix]=sort;
    Id goal_body=t[type].b,orig_goal=0;
    unsigned level=goal_universe_opt(goal_body,prefix+1);
    if(level==LARGE && surface) {
        bool lifted=false;
        Id fib=lift_line_type(goal_body,prefix+1,&lifted);
        if(lifted) {
            unsigned fl=goal_universe_opt(fib,prefix+1);
            if(fl!=LARGE) { orig_goal=goal_body; goal_body=fib; level=fl; }
        }
    }
    if(level==LARGE) fail("unsupported elimination motive");
    surface_domain[prefix]=0;
    IndexView view={0};
    Id motive;
    if(s->nindex==1 && plain_index(params[s->nparam])) {
        Id subject=0;
        if(scan_vars_set(goal_body,0,&subject,1,0)) fail("dependent constructor inversion");
        Id goal=instantiate(goal_body,0);
        motive=constructor_motive(&view,s,params,goal,level,prefix,base,true);
    } else motive=indexed_motive(node(LAM,0,goal_body),s,params,domains,base,prefix);
    unsigned levels[FIELDS];
    unsigned nl=chain ? collect_levels(chain,levels,FIELDS) : 0;
    if(nl!=s->nlevel) fail("pattern level arity");
    Id methods[CASES]={0};
    unsigned needed=0;
    for(unsigned j=0;j<g->nctors;j++) {
        if(g->ctor_owner[j]!=s->sort_pos || view.excluded[j])
            methods[j]=unit_method(&data[g->ctors[j]],g);
        else ++needed;
    }
    if(!needed) fail("all cases impossible");
    for(unsigned row=0;row<needed;row++) {
        if(row) {
            unsigned scope=module_depth;
            if(!read_line() || scope!=module_depth || strspn(buf," ")!=indent)
                reject_as("MissingCases","missing constructor clause");
            if(!surface_infix_lhs) {
                Name fn;
                name(fn);
                if(strcmp(fn,function)) reject_as("MissingCases","missing constructor clause");
            }
        }
        if(row) {
            for(unsigned j=base;j<prefix;j++) {
                Id binder=clause_pi[j];
                if(omitted_pattern(binder)) { local[j][0]=0; continue; }
                bool hidden=implicit_pi(binder);
                if(hidden) need("{");
                surface_pattern(binder,j,hidden);
                if(hidden) need("}");
            }
            if(recursive_left && surface_infix_lhs) {
                int op=surface_fixity_for_name(names[count]);
                if(op<0) fail("missing operator declaration");
                need(surface_fixities[op].token);
            }
        }
        bool paren=take("(");
        char *first_pos=pos;
        Name key,first;
        strcpy(first,tok);
        name(key);
        int infix_ctor=paren ? surface_fixity(tok) : -1;
        if(infix_ctor>=0) {
            strcpy(key,surface_fixities[infix_ctor].name);
            pos=first_pos;
            strcpy(tok,first);
        }
        unsigned ci=0;
        while(ci<g->nctors && strcmp(names[g->ctors[ci]],key)) ++ci;
        if(ci==g->nctors || g->ctor_owner[ci]!=s->sort_pos) fail("wrong constructor in clause");
        if(view.excluded[ci]) fail("impossible constructor clause");
        if(methods[ci]) fail("duplicate constructor clause");
        Data *c=&data[g->ctors[ci]];
        unsigned n=prefix,slots[FIELDS],explicit_fields=0;
        Id values[FIELDS],actual[FIELDS];
        for(unsigned f=0;f<c->fields;f++) {
            if(n+2>DEPTH) fail("pattern depth limit");
            if(c->hidden[f]) {
                if(enter_hidden_field(globals[g->ctors[ci]],f)) {
                    pattern_variable(n);
                    need("}");
                } else local[n][0]=0;
            } else {
                if(infix_ctor>=0 && explicit_fields==1) need(surface_fixities[infix_ctor].token);
                ++explicit_fields;
                pattern_variable(n);
            }
            slots[f]=n;
            for(unsigned j=0;j<f;j++) values[j]=var(n-1-slots[j]);
            for(unsigned j=0;j<s->nparam;j++) actual[j]=walk(params[j],0,false,n-prefix,0);
            Id dom=c->domain[f];
            if(nl) dom=subst_levels(dom,s->levelatom,levels,nl,0);
            surface_domain[n]=subst_params_fields(dom,f,actual,s->nparam,values);
            recursive_slot[n]=false;
            if(recursive_field_group(c,g,f)) {
                /* For g : (x : B) -> X i the hypothesis is a function
                   (x : B) -> P i (g x), including dependent indices. */
                unsigned owner=0;
                unsigned rec=rec_field_group(c->domain[f],g,NULL,&owner);
                if(!rec || rec>FIELDS || n+rec>=DEPTH) fail("recursive field arity");
                recursive_slot[n]=owner==s->sort_pos && !view.ctor;
                local[++n][0]=0;
                Id child=walk(surface_domain[n-1],0,false,1,0);
                Id inputs[FIELDS],value=var(rec-1);
                for(unsigned i=0;i+1<rec;i++) {
                    if(t[child].k!=PI) fail("missing recursive field domain");
                    inputs[i]=t[child].a;
                    child=t[child].b;
                    value=app(value,var(rec-2-i));
                }
                Id ih=owner==s->sort_pos ?
                    branch_result(&view,motive,s,child,value,n-prefix+rec-1,false) : prim_unit(level);
                while(rec>1) { --rec; ih=pi(inputs[rec-1],ih); }
                surface_domain[n]=ih;
                recursive_slot[n]=false;
            }
            ++n;
        }
        if(paren) need(")");
        if(surface_infix_lhs && !recursive_left) {
            int op=surface_fixity_for_name(names[count]);
            if(op<0 || !is(surface_fixities[op].token))
                fail("missing infix operator in clause");
            next();
        }
        /* The motive includes the remaining telescope. The induction
           hypothesis therefore accepts the same trailing arguments as
           the function. Only ordinary term binders are supported here. */
        recursive_name=function;
        recursive_base=base;
        recursive_prefix=prefix;
        recursive_slots=n;
        unsigned fields_end=n;
        Id value=globals[g->ctors[ci]];
        if(c->ndim) {
            if(chain) value=node(LAPPLY,value,chain);
            for(unsigned j=0;j<s->nparam;j++) value=app(value,walk(params[j],0,false,n-prefix,0));
        }
        for(unsigned j=0;j<c->fields;j++) {
            values[j]=var(n-1-slots[j]);
            value=app(value,values[j]);
        }
        Id target=0;
        if(s->nindex) {
            for(unsigned j=0;j<s->nparam;j++) actual[j]=walk(params[j],0,false,n-prefix,0);
            target=nl ? subst_levels(c->result,s->levelatom,levels,nl,0) : c->result;
            target=subst_params_fields(target,c->fields,actual,s->nparam,values);
        }
        Id rest=branch_result(&view,motive,s,target,value,n-prefix,true);
        Id orig_rest=0;
        if(orig_goal) {
            orig_rest=s->nindex ?
                branch_result(&view,indexed_motive(node(LAM,0,orig_goal),s,params,domains,base,prefix),s,target,value,n-prefix,true) :
                instantiate(walk(orig_goal,1,false,n-prefix,0),value);
        }
        Id goal=orig_rest ? orig_rest : rest;
        Id orig_after_fields=goal;
        while(!is("=")) {
            if(n>=DEPTH) fail("clause depth limit");
            enum DomSort ds=dom_sort(t[goal].a);
            if(t[goal].k!=PI || (ds!=DOM_TERM && ds!=DOM_DIM))
                fail("expected ordinary clause argument");
            if(ds==DOM_TERM && omitted_pattern(goal)) local[n][0]=0;
            else {
                bool implicit=ds==DOM_TERM && take("{");
                if(ds==DOM_TERM && implicit!=implicit_pi(goal)) fail("clause binder visibility mismatch");
                surface_pattern(goal,n,implicit);
                if(implicit) need("}");
            }
            surface_domain[n++]=t[goal].a;
            goal=t[goal].b;
        }
        need("=");
        Id saved_line_orig=recursive_line_orig;
        recursive_line_orig=orig_goal;
        Id method=extension_lambda(specialize_result(surface_rhs(n,goal,0),goal,n),goal,0);
        recursive_line_orig=saved_line_orig;
        recursive_name=NULL;
        recursive_base=recursive_prefix=recursive_slots=0;
        if(tok[0]) fail("extra clause input");
        /* A path constructor's method is a cube over its dimensions.
           The kernel compares the cube on each prescribed face with
           the previously supplied methods, including recursive ones. */
        while(n>fields_end) {
            --n;
            method=node(LAM,dom_sort(surface_domain[n]),method);
            surface_domain[n]=0;
        }
        if(orig_goal) method=pack_line_term(orig_after_fields,method,0);
        for(unsigned j=prefix;j<n;j++) surface_domain[j]=0;
        if(c->ndim) {
            n-=c->ndim;
            method=node(PLAM,c->ndim-1,method);
            if(c->ndim==1 && local[n][0]) t[method].hint=(uint16_t)(intern_label(local[n])+1);
        }
        while(n>prefix) { --n; method=node(LAM,0,method); }
        methods[ci]=method;
    }
    Id result=eliminator(root,level);
    if(nl) {
        Id ty=subst_levels(t[result].a,s->levelatom,levels,nl,0);
        result=node(ELIM,ty,t[result].b);
    }
    for(unsigned j=0;j<s->nparam;j++) result=app(result,params[j]);
    for(unsigned j=0;j<g->nsorts;j++) {
        Id other=j==s->sort_pos ? motive : constant_motive(prim_unit(level),data[g->sorts[j]].nindex);
        result=app(result,other);
    }
    for(unsigned i=0;i<g->nctors;i++) result=app(result,methods[i]);
    for(unsigned j=s->nparam;j<arity;j++) result=app(result,params[j]);
    /* The eliminator and methods were built outside the scrutinee. */
    if(prefix) result=walk(result,0,false,1,0);
    Id applied=app(result,var(0));
    if(orig_goal) applied=unpack_line_term(orig_goal,applied,0);
    result=node(LAM,0,applied);
    while(prefix>base) {
        surface_domain[--prefix]=0;
        result=node(LAM,0,result);
    }
    return result;
}
/* A bare definition can specialize to a known application when
   each implicit parameter occurs directly in its result spine.
   Repeated positions are checked by conversion in the final judgment. */
static Id specialize_result(Id body,Id expected,unsigned env) {
    if(t[body].k==LAM && (t[body].a&3u)!=DOM_PROOF && env<DEPTH) {
        Id ehead=head(expected,0);
        if(t[ehead].k==PI) {
            Id saved=surface_domain[env];
            surface_domain[env]=t[ehead].a;
            Id inner=specialize_result(t[body].b,t[ehead].b,env+1);
            surface_domain[env]=saved;
            return inner==t[body].b ? body : node(LAM,t[body].a,inner);
        }
    }
    if(t[body].k==REC && surface) {
        Id row=head(expected,0);
        if(t[row].k==APP || t[row].k==RSORT || t[row].k==LAPPLY) row=instantiate_record(row);
        if(row && t[row].k==ROW) {
            Id cur_b=body,cur_r=row,out=node(REC,0,0),tail=out;
            bool changed=false;
            for(;t[cur_b].a && cur_r && t[cur_r].k==ROW && t[cur_r].a;cur_b=t[cur_b].b) {
                Term item=t[t[cur_b].a],field=t[t[cur_r].a];
                if(item.b!=field.b) { changed=false; break; }
                Id val=extension_lambda(specialize_result(item.a,field.a,env),field.a,0);
                if(val!=item.a) changed=true;
                t[tail].a=node(FIELD,val,item.b);
                t[tail].b=node(REC,0,0);
                tail=t[tail].b;
                cur_r=instantiate(t[cur_r].b,val);
            }
            if(changed && !t[cur_b].a && cur_r && t[cur_r].k==ROW && !t[cur_r].a) return out;
        }
    }
    body=specialize_point(body,expected,env);
    Term f=t[body];
    /* Path constructors carry uniform parameters in the kernel spine.
       Recover only a completely omitted prefix from the declared sort. */
    if(f.k==APP && t[expected].k==APP) {
        Id head=body,fields[FIELDS];
        unsigned count=0;
        while(t[head].k==APP && count<FIELDS) {
            fields[count++]=t[head].b;
            head=t[head].a;
        }
        Id ctor=t[head].k==LAPPLY ? t[head].a : head;
        if(t[ctor].k==CTOR) {
            Data *c=&data[t[ctor].b], *sort=&data[t[c->owner].b];
            if(c->ndim && count==c->fields && sort->nparam) {
                Id params[FIELDS],target=expected;
                unsigned np=sort->nparam;
                if(np>FIELDS) return body;
                for(unsigned i=sort->nindex;i;i--) {
                    if(t[target].k!=APP) return body;
                    target=t[target].a;
                }
                for(unsigned i=np;i;i--) {
                    if(t[target].k!=APP) return body;
                    params[i-1]=t[target].b;
                    target=t[target].a;
                }
                if(t[target].k==LAPPLY) {
                    if(head==ctor) head=node(LAPPLY,ctor,t[target].b);
                    target=t[target].a;
                }
                if(target!=c->owner) return body;
                for(unsigned i=0;i<np;i++) head=app(head,params[i]);
                while(count) head=app(head,fields[--count]);
                return head;
            }
        }
    }
    /* A partial call with an untyped lambda can take its missing
       domain from the expected function type. In the result of
       {A} -> callback -> A -> R, A is one binder behind callback. */
    if(f.k==APP && t[f.b].k==LAM && t[expected].k==PI) {
        Term fn=t[f.a];
        if((fn.k==GLOBAL || fn.k==PARAM || fn.k==SEALED) &&
           implicit_prefix[fn.b]==1 && t[t[fn.a].a].k==U) {
            Term arg=t[t[fn.a].b];
            if(arg.k==PI && t[arg.a].k==PI && t[arg.b].k==PI) {
                Term input=t[t[arg.b].a];
                if(input.k==VAR && input.a==1) {
                    Id domain=t[expected].a;
                    return app(app(infer_call_level(f.a,domain,env),domain),f.b);
                }
            }
        }
    }
    if(f.k!=GLOBAL && f.k!=SEALED && f.k!=PARAM) return body;
    unsigned n=implicit_prefix[f.b];
    if(!n || n>FIELDS) return body;
    for(unsigned steps=0;steps<16 && t[expected].k==APP && t[t[expected].a].k==LAM &&
        (t[t[expected].a].a&3u)!=DOM_PROOF;steps++)
        expected=instantiate(t[t[expected].a].b,t[expected].b);
    Id result=f.a;
    for(unsigned j=0;j<n;j++) result=t[result].b;
    Id formal[FIELDS],actual[FIELDS],solutions[FIELDS]={0},fh,ah,fl,al;
    unsigned arity=t[expected].k==APP ? appl_args(result,formal,FIELDS,&fh,&fl) : 0;
    if(arity && arity==appl_args(expected,actual,FIELDS,&ah,&al) && fh==ah) {
        for(unsigned j=0;j<arity;j++) {
            Term v=t[formal[j]];
            if(v.k!=VAR || v.a>=n) continue;
            unsigned slot=n-1-v.a;
            if(!solutions[slot]) solutions[slot]=actual[j];
        }
        bool complete=true;
        for(unsigned j=0;j<n;j++) if(!solutions[j]) { complete=false; break; }
        if(complete) {
            Data *decl=&data[f.b];
            if(decl->nlevel) {
                if(decl->nlevel!=1 || !fl || !al || t[fl].b || t[al].b ||
                   t[t[fl].a].a!=level_var(decl->levelatom[0])) return body;
                body=node(LAPPLY,body,al);
            }
            for(unsigned j=0;j<n;j++) body=app(body,solutions[j]);
            return body;
        }
    }
    Id rh=head(result,0),eh=head(expected,0);
    if(t[rh].k==PATH && t[eh].k==PATH) {
        memset(solutions,0,sizeof solutions);
        rigid_match(rh,eh,0,n,solutions,0);
        for(unsigned j=0;j<n;j++) if(!solutions[j]) return body;
        Data *decl=&data[f.b];
        if(decl->nlevel) {
            if(decl->nlevel!=1) return body;
            Id dom=f.a;
            Id kind=0;
            for(unsigned j=0;j<n && !kind;j++) {
                if(t[dom].k!=PI) break;
                if(t[t[dom].a].k==U && t[t[dom].a].a==level_var(decl->levelatom[0]))
                    kind=operand_type(solutions[j],env);
                dom=t[dom].b;
            }
            if(!kind || t[kind].k!=U) return body;
            body=node(LAPPLY,body,node(ENDS,node(LEVEL,t[kind].a,0),0));
        }
        for(unsigned j=0;j<n;j++) body=app(body,solutions[j]);
    }
    return body;
}
#include "matches.h"
#include "matrix.h"
/* Elaborate one variable-only clause against its declared telescope.
   De Bruijn indices include unnameable proof slots. A face in a proof
   domain is already scoped over exactly the preceding binders. */
/* Read typed local helpers in dependency order.
   The right-hand side of the enclosing clause is parsed last, with
   the helpers in scope. No local declaration is published globally. */
static Id where_body(unsigned base,Id expected) {
    static char outer[LINE];
    Id bindings[DEPTH];
    unsigned n=base,outer_line=line;
    size_t nbytes=strlen(buf);
    bool inline_marker=ends_where(nbytes);
    size_t marker=inline_marker ? 0 : where_indent();
    size_t offset=(size_t)(pos-buf);
    Name token;
    strcpy(token,tok);
    strcpy(outer,buf);
    /* Inline layout already has the first helper in lookahead.
       Remove only the trailing keyword from the saved expression. */
    if(inline_marker) {
        while(nbytes && outer[nbytes-1]==' ') --nbytes;
        if(offset>nbytes-6) parse_error("missing expression before where");
        outer[nbytes-6]=0;
    } else if(!read_source()) parse_error("empty where block");
    if(strspn(pending," ")<=marker) parse_error("empty where block");
    size_t indent=strspn(pending," ");
    while(pending[0]==' ') {
        if(n+1>=DEPTH) fail("where binder limit");
        if(strspn(pending," ")!=indent || !read_line()) parse_error("where indentation");
        Name key,def;
        name(key);
        for(unsigned j=0;j<n;j++)
            if(!strcmp(local[j],key)) fail("duplicate local name");
        need(":");
        Id type=expr(n,0);
        if(tok[0]) parse_error("extra local signature input");
        if(strspn(pending," ")!=indent || !read_line()) parse_error("missing local equation");
        name(def);
        if(strcmp(key,def)) parse_error("wrong local equation");
        Id rest=type,value=matrix_clause(type,n,key,indent);
        unsigned end=n;
        while(!value && !is("=")) {
            if(end+1>=DEPTH) fail("where parameter limit");
            if(t[rest].k!=PI || dom_sort(t[rest].a)!=DOM_TERM)
                fail("expected ordinary local parameter");
            Id sort=t[rest].a;
            MutualGroup *g=pattern_group(sort);
            if(g) {
                for(unsigned j=0;j<g->nctors;j++) {
                    if(!is("(") && !is(names[g->ctors[j]])) continue;
                    value=surface_cases(rest,sort,g,end,surface_domain,n,key,indent);
                    break;
                }
                if(value) break;
            }
            pattern_variable(end);
            clause_pi[end]=rest;
            surface_domain[end++]=t[rest].a;
            rest=t[rest].b;
        }
        if(!value) {
            need("=");
            value=surface_rhs(end,rest,0);
            if(tok[0]) parse_error("extra local equation input");
            value=extension_lambda(specialize_result(value,rest,end),rest,0);
            while(end>n) {
                surface_domain[--end]=0;
                value=node(LAM,0,value);
            }
        }
        bindings[n]=node(ASC,type,value);
        strcpy(local[n],key);
        surface_domain[n++]=type;
    }
    strcpy(buf,outer);
    pos=buf+offset;
    strcpy(tok,token);
    line=start=outer_line;
    Id result_type=walk(expected,0,false,n-base,0);
    Id body=surface_rhs(n,result_type,0);
    body=extension_lambda(specialize_result(body,result_type,n),result_type,0);
    while(n>base) {
        surface_domain[--n]=0;
        body=node(LET,bindings[n],body);
    }
    return body;
}
static Id surface_clause(Id expected) {
    Id matrix=matrix_clause(expected,0,names[count],0);
    if(matrix) return matrix;
    Id domains[DEPTH];
    bool path_binder[DEPTH]={false};
    bool plain_prefix=true;
    unsigned n=0, visible=0;
    while(n<module_arity) {
        strcpy(local[n],module_names[n]);
        domains[n++]=t[expected].a;
        expected=t[expected].b;
    }
    for(;;) {
        if(is("=") && t[expected].k!=PI) break;
        Term p=t[expected];
        /* A path family is already under its dimension binder. Keep
           the original PATH signature for both kernel boundary checks. */
        if(p.k==PATH) {
            if(n>=DEPTH) fail("parameter limit");
            plain_prefix=false;
            path_binder[n]=true;
            domains[n]=node(INTERVAL,0,0);
            pattern_variable(n);
            ++n;
            expected=p.a;
            continue;
        }
        if(p.k!=PI) fail("too many clause parameters");
        enum DomSort sort=dom_sort(p.a);
        bool implicit=implicit_pi(expected);
        if(sort!=DOM_PROOF && is("=")) {
            bool introduce=false;
            if(implicit && surface) {
                const char *after=pos;
                while(*after==' ') ++after;
                if(*after=='(' || !strncmp(after,"λ",2) ||
                   (!strncmp(after,"record",6) && !isalnum((unsigned char)after[6]) && after[6]!='_'))
                    introduce=true;
            }
            if(!introduce) break;
        }
        if(n>=DEPTH) fail("parameter limit");
        domains[n]=p.a;
        clause_pi[n]=expected;
        if(sort!=DOM_TERM) plain_prefix=false;
        MutualGroup *g=plain_prefix && !implicit ? pattern_group(p.a) : NULL;
        if(g) {
            for(unsigned i=0;i<g->nctors;i++)
                if(is("(") || is(names[g->ctors[i]])) {
                    Id split=surface_cases(expected,p.a,g,n,domains,module_arity,names[count],0);
                    /* Module slots are captured across every method.
                       Abstract them once around the entire eliminator. */
                    for(unsigned j=module_arity;j;j--) {
                        surface_domain[j-1]=0;
                        split=node(LAM,dom_sort(domains[j-1]),split);
                    }
                    return split;
                }
        }
        if(sort==DOM_PROOF || omitted_pattern(expected)) local[n][0]=0;
        else {
            if(implicit!=take("{")) fail("clause binder visibility mismatch");
            surface_pattern(expected,n,implicit);
            if(implicit) need("}");
        }
        if(surface_infix_lhs && sort==DOM_TERM && !implicit && visible++==0) {
            int op=surface_fixity_for_name(names[count]);
            if(op<0 || !is(surface_fixities[op].token))
                fail("missing infix operator in clause");
            next();
        }
        ++n;
        expected=p.b;
    }
    need("=");
    for(unsigned j=0;j<n;j++) surface_domain[j]=domains[j];
    Id body=(where_indent() || ends_where(strlen(buf))) ? where_body(n,expected) : surface_rhs(n,expected,0);
    if(tok[0]) fail("extra body input");
    body=specialize_result(body,expected,n);
    for(unsigned j=0;j<n;j++) surface_domain[j]=0;
    body=extension_lambda(body,expected,0);
    while(n) {
        --n;
        if(path_binder[n]) {
            body=node(PLAM,0,body);
            if(local[n][0]) t[body].hint=(uint16_t)(intern_label(local[n])+1);
            continue;
        }
        enum DomSort sort=dom_sort(domains[n]);
        Id hint=local[n][0] ? intern_label(local[n])+1 : 0;
        if(sort==DOM_PROOF) body=node(ENDS,t[domains[n]].a,body);
        body=node(LAM,4*hint+sort,body);
    }
    return body;
}
