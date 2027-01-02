/* A term argument may carry the binder's name. Leave the first token
   alone when it starts an ordinary expression inside the braces. */
static bool argument_name(Name key) {
    if(!identifier()) return false;
    char *saved=pos;
    strcpy(key,tok);
    next();
    if(take("=")) return true;
    pos=saved;
    strcpy(tok,key);
    return false;
}
static Id binder_at(Id type,unsigned slot) {
    while(slot-- && t[type].k==PI) type=t[type].b;
    return t[type].k==PI ? type : 0;
}
static bool binder_named(Id type,unsigned slot,const char *key) {
    unsigned hint=t[binder_at(type,slot)].hint;
    return hint && hint<=label_count && !strcmp(key,labels[hint-1]);
}
static unsigned point_field(Id ctor,unsigned first,bool hidden,const char *key) {
    Data *c=&data[t[ctor].b];
    while(first<c->fields && c->hidden[first]) {
        if(hidden && (!key || binder_named(t[ctor].a,first,key))) return first;
        ++first;
    }
    if(hidden) fail("implicit argument name mismatch");
    if(first==c->fields) parse_error("constructor arity");
    return first;
}

/* Match inside rigid spines only. The resulting candidate remains
   provisional until the kernel checks the field and the entire target.
   Never descend into the arguments of an arbitrary function. */
static Id rigid_candidate(Id pattern,Id actual,unsigned index,unsigned d) {
    step(d);
    if(!actual) return 0;
    if(t[pattern].k==VAR) return t[pattern].a==index ? actual : 0;
    if(t[pattern].k==PI) {
        if(t[actual].k!=PI) actual=head(actual,d+1);
        if(t[actual].k!=PI || dom_sort(t[pattern].a)!=dom_sort(t[actual].a)) return 0;
        Id found=rigid_candidate(t[pattern].a,t[actual].a,index,d+1);
        if(found) return found;
        found=rigid_candidate(t[pattern].b,t[actual].b,index+1,d+1);
        Id zero=0;
        if(!found || scan_vars_set(found,0,&zero,1,0)) return 0;
        return walk(found,0,true,node(STAR,0,0),0);
    }
    if(t[pattern].k!=APP) return 0;
    Id root=pattern;
    while(t[root].k==APP || t[root].k==LAPPLY) root=t[root].a;
    if(t[root].k!=CTOR && t[root].k!=SORT && t[root].k!=RSORT) return 0;
    actual=head(actual,d+1);
    Id a=actual,b=pattern;
    while(t[a].k==APP && t[b].k==APP) { a=t[a].a; b=t[b].a; }
    if(t[a].k==LAPPLY) a=t[a].a;
    if(t[b].k==LAPPLY) b=t[b].a;
    if(a!=root || b!=root) return 0;
    while(t[pattern].k==APP) {
        Id found=rigid_candidate(t[pattern].b,t[actual].b,index,d+1);
        if(found) return found;
        pattern=t[pattern].a;
        actual=t[actual].a;
    }
    return 0;
}

/* Infer uniform parameters of a point from its supplied fields.
   This is a candidate type for further elaboration only. The kernel
   checks all fields, including repetitions and universe constraints. */
static Id point_sort(Id ctor,Id *args,unsigned n,Id chain,unsigned env) {
    Data *c=&data[t[ctor].b];
    Data *s=&data[t[c->owner].b];
    if(c->ndim || n!=c->fields || !groups[s->group_id-1].complete) return 0;
    Id params[FIELDS]={0};
    unsigned missing=s->nparam;
    for(unsigned i=0;i<n && missing;i++) {
        Id type=operand_type(args[i],env);
        if(!type) continue;
        for(unsigned j=0;j<s->nparam;j++) {
            if(params[j]) continue;
            Id v=rigid_candidate(c->domain[i],type,i+s->nparam-1-j,0);
            if(v) { params[j]=v; --missing; }
        }
    }
    if(missing) return 0;
    Id result=subst_params_fields(c->result,n,params,s->nparam,args);
    if(!s->nlevel) return chain ? 0 : result;
    unsigned levels[FIELDS];
    if(chain) {
        if(collect_levels(chain,levels,FIELDS)!=s->nlevel) return 0;
    } else for(unsigned i=0;i<s->nlevel;i++) {
        unsigned atom=level_var(s->levelatom[i]);
        unsigned j=0;
        while(j<s->nparam && (t[s->paramtype[j]].k!=U || t[s->paramtype[j]].a!=atom)) ++j;
        if(j==s->nparam) return 0;
        Id kind=operand_type(params[j],env);
        if(!kind || t[kind].k!=U) return 0;
        levels[i]=t[kind].a;
    }
    return subst_levels(result,s->levelatom,levels,s->nlevel,0);
}

/* Lower free variables out of `base` enclosing binders when none of
   those bound variables occurs in `x`. */
static Id lower_vars(Id x,unsigned base,unsigned d) {
    if(!base || !x) return x;
    for(unsigned i=0;i<base;i++) {
        Id z=i;
        if(scan_vars_set(x,0,&z,1,0)) return 0;
    }
    for(unsigned i=0;i<base;i++) x=walk(x,0,true,node(STAR,0,0),d);
    return x;
}

static bool is_pretype_term(Id x,unsigned d) {
    step(d);
    if(!x) return false;
    Id h=head(x,d+1);
    Term e=t[h];
    if(e.k==INTERVAL || e.k==COF_TYPE || e.k==PROOF_SORT || e.k==PRETYPE) return true;
    if(e.k==PI) return dom_sort(e.a)!=DOM_TERM || is_pretype_term(e.b,d+1);
    return false;
}
static bool sol_is_pretype(Id dom,Id value,unsigned env) {
    if(t[value].k!=LAM) {
        if(t[dom].k==U) return is_pretype_term(value,0);
        Id kind=operand_type(value,env);
        while(t[dom].k==PI && kind && t[kind].k==PI) {
            dom=t[dom].b;
            kind=t[kind].b;
        }
        return false;
    }
    if(env>=DEPTH || t[dom].k!=PI || (t[value].a&3u)==DOM_PROOF) return false;
    Id old=surface_domain[env];
    surface_domain[env]=t[dom].a;
    bool bad=sol_is_pretype(t[dom].b,t[value].b,env+1);
    surface_domain[env]=old;
    return bad;
}
/* Match `formal` against `actual` (with `nvars` unknowns at de Bruijn
   indices `base + (nvars - 1 - slot)`) to collect candidate values.
   Unfolds outer type aliases only; never guesses through arbitrary
   functions. Every candidate is checked by the kernel. */
static void rigid_match(Id formal,Id actual,unsigned base,unsigned nvars,
                        Id *sol,unsigned d) {
    step(d);
    if(!formal || !actual) return;
    if(t[formal].k==VAR && t[formal].a>=base && t[formal].a<base+nvars) {
        unsigned slot=nvars-1-(t[formal].a-base);
        if(!sol[slot]) {
            Id lowered=lower_vars(actual,base,d+1);
            if(lowered) sol[slot]=lowered;
        }
        return;
    }
    if(base==1 && t[formal].k==APP && t[t[formal].b].k==VAR && !t[t[formal].b].a &&
       t[t[formal].a].k==VAR && t[t[formal].a].a>=base && t[t[formal].a].a<base+nvars) {
        unsigned slot=nvars-1-(t[t[formal].a].a-base);
        if(!sol[slot]) {
            Id zero=0;
            if(!scan_vars_set(actual,0,&zero,1,0)) {
                Id shifted=lower_vars(actual,1,d+1);
                if(shifted) sol[slot]=node(LAM,0,walk(shifted,0,false,1,0));
            } else if(t[actual].k==APP && t[t[actual].b].k==VAR && !t[t[actual].b].a &&
                      !scan_vars_set(t[actual].a,0,&zero,1,0)) {
                sol[slot]=lower_vars(t[actual].a,1,d+1);
            } else {
                sol[slot]=node(LAM,0,actual);
            }
        }
        return;
    }
    for(unsigned steps=0;steps<16 && t[formal].k==APP && t[t[formal].a].k==LAM &&
        (t[t[formal].a].a&3u)!=DOM_PROOF;steps++)
        formal=instantiate(t[t[formal].a].b,t[formal].b);
    for(unsigned steps=0;steps<16 && t[actual].k==APP && t[t[actual].a].k==LAM &&
        (t[t[actual].a].a&3u)!=DOM_PROOF;steps++)
        actual=instantiate(t[t[actual].a].b,t[actual].b);
    if(t[formal].k==VAR && t[formal].a>=base && t[formal].a<base+nvars) {
        unsigned slot=nvars-1-(t[formal].a-base);
        if(!sol[slot]) {
            Id lowered=lower_vars(actual,base,d+1);
            if(lowered) sol[slot]=lowered;
        }
        return;
    }
    Id fh=head(formal,d+1), ah=head(actual,d+1);
    if(t[fh].k==PATH && t[ah].k==PATH) {
        Id z=0;
        if(!scan_vars_set(t[fh].a,0,&z,1,0) && !scan_vars_set(t[ah].a,0,&z,1,0))
            rigid_match(walk(t[fh].a,0,true,node(STAR,0,0),d+1),
                        walk(t[ah].a,0,true,node(STAR,0,0),d+1),base,nvars,sol,d+1);
        else rigid_match(t[fh].a,t[ah].a,base+1,nvars,sol,d+1);
        rigid_match(t[t[fh].b].a,t[t[ah].b].a,base,nvars,sol,d+1);
        rigid_match(t[t[fh].b].b,t[t[ah].b].b,base,nvars,sol,d+1);
        return;
    }
    if(t[fh].k==PATH && t[ah].k==CUBE && !t[ah].a) {
        Id fam=t[t[ah].b].a,sys=t[t[ah].b].b,e0=0,e1=0;
        for(Id s=sys;s;s=t[s].b) {
            Term pair=t[t[s].a],phi=t[pair.a];
            if(phi.k!=COF_EQ) continue;
            Id side=0;
            if(t[phi.a].k==VAR && !t[phi.a].a && t[phi.b].k==POINT) side=phi.b;
            else if(t[phi.b].k==VAR && !t[phi.b].a && t[phi.a].k==POINT) side=phi.a;
            if(!side) continue;
            Id v=instantiate(pair.b,side);
            if(t[side].a==0) e0=v;
            else if(t[side].a==1) e1=v;
        }
        rigid_match(t[fh].a,fam,base+1,nvars,sol,d+1);
        if(e0) rigid_match(t[t[fh].b].a,e0,base,nvars,sol,d+1);
        if(e1) rigid_match(t[t[fh].b].b,e1,base,nvars,sol,d+1);
        return;
    }
    if(t[fh].k==PI && t[ah].k==PI && dom_sort(t[fh].a)==dom_sort(t[ah].a)) {
        rigid_match(t[fh].a,t[ah].a,base,nvars,sol,d+1);
        rigid_match(t[fh].b,t[ah].b,base+1,nvars,sol,d+1);
        return;
    }
    Id fs[FIELDS],as[FIELDS],froot,aroot,fl,al;
    unsigned fn=appl_args(fh,fs,FIELDS,&froot,&fl);
    unsigned an=appl_args(ah,as,FIELDS,&aroot,&al);
    if(fn && fn==an && froot==aroot && (t[froot].k==SORT || t[froot].k==RSORT || t[froot].k==CTOR)) {
        for(unsigned i=0;i<fn;i++)
            rigid_match(fs[i],as[i],base,nvars,sol,d+1);
    }
}

/* A 1-dimensional path constructor stores its boundary outside its
   function type. Expose it as a 1D cube for implicit matching, and
   eta-expand it only where a Path type is expected. */
static Id path_ctor_cube(Id term) {
    if(t[term].k!=CTOR) return 0;
    Data *c=&data[t[term].b];
    Data *owner=&data[t[c->owner].b];
    if(owner->nlevel || owner->nparam || c->ndim!=1 || c->fields!=1 || !c->boundary) return 0;
    return node(CUBE,0,node(ENDS,c->result,c->boundary));
}
static Id eta_path_ctor(Id term,Id expected) {
    if(!expected || !path_ctor_cube(term)) return term;
    return t[head(expected,0)].k==PATH ? node(PLAM,0,app(term,var(0))) : term;
}
/* Solve a block of `n` consecutive implicit binders from up to two
   explicit operand types (plus any declared universe parameters when
   `fn == root`). Returns 0 if any hidden argument remains unsolved. */
static Id solve_hidden_block(Id fn,Id root,Id sig,unsigned n,Id left_ty,Id right_ty,unsigned env) {
    if(!n || n>FIELDS) return 0;
    Id doms[FIELDS],sol[FIELDS]={0},rest=sig;
    for(unsigned i=0;i<n;i++) {
        if(t[rest].k!=PI) return 0;
        doms[i]=t[rest].a;
        rest=t[rest].b;
    }
    if(t[rest].k!=PI) return 0;
    if(left_ty) rigid_match(t[rest].a,left_ty,0,n,sol,0);
    if(right_ty && t[t[rest].b].k==PI)
        rigid_match(t[t[rest].b].a,right_ty,1,n,sol,0);
    for(unsigned i=0;i<n;i++) {
        if(!sol[i]) continue;
        Id dom=doms[i];
        bool ready=true;
        for(unsigned k=0;k<i;k++) {
            if(!sol[k]) { ready=false; break; }
            dom=walk(dom,i-1-k,true,sol[k],0);
        }
        if(!ready) continue;
        Id tail=dom;
        while(t[tail].k==PI) tail=t[tail].b;
        if(t[tail].k==U && sol_is_pretype(dom,sol[i],env))
            reject_as("TypeMismatch","pretype cannot solve implicit type");
    }
    for(unsigned i=0;i<n;i++) if(!sol[i]) return 0;
    if(fn==root && (t[root].k==GLOBAL || t[root].k==PARAM || t[root].k==SEALED)) {
        Data *decl=&data[t[root].b];
        if(decl->nlevel) {
            if(decl->nlevel>FIELDS) return 0;
            bool known[FIELDS]={false};
            unsigned vals[FIELDS]={0},missing=decl->nlevel;
            for(unsigned i=0;i<n && missing;i++) {
                Id dom=doms[i];
                for(unsigned k=0;k<i;k++) dom=walk(dom,i-1-k,true,sol[k],0);
                Id tail=dom;
                while(t[tail].k==PI) tail=t[tail].b;
                if(t[tail].k!=U) continue;
                for(unsigned j=0;j<decl->nlevel;j++) {
                    if(known[j] || t[tail].a!=level_var(decl->levelatom[j])) continue;
                    Id kind=t[dom].k==U ? operand_type(sol[i],env) : family_kind(dom,sol[i],env);
                    if(kind && t[kind].k==U) {
                        vals[j]=t[kind].a;
                        known[j]=true;
                        --missing;
                    }
                }
            }
            if(missing) return 0;
            Id chain=0;
            for(unsigned j=0;j<decl->nlevel;j++)
                chain=node(ENDS,node(LEVEL,vals[j],0),chain);
            fn=node(LAPPLY,fn,chain);
        }
    }
    for(unsigned i=0;i<n;i++) fn=app(fn,sol[i]);
    return fn;
}

/* The first explicit argument of e.g. {A} {n} -> V A n -> ...
   can solve several hidden arguments at once. Respect a written
   level application and leave non-rigid positions to other rules. */
static Id hidden_from_operand(Id fn,Id root,Id value,unsigned env) {
    unsigned n=implicit_prefix[t[root].b];
    if(!n || n>FIELDS) return 0;
    Id next=binder_at(t[root].a,n);
    if(!next) return 0;
    Id actual=operand_type(value,env);
    if(!actual) return 0;
    if(t[t[next].a].k==APP) {
        Id first=t[t[root].a].a;
        Id out=fn;
        bool ok=true;
        for(unsigned i=0;i<n;i++) {
            Id v=rigid_candidate(t[next].a,actual,n-i-1,0);
            if(!v) { ok=false; break; }
            if(!i && out==root && t[first].k==U) out=infer_call_level(out,v,env);
            out=app(out,v);
        }
        if(ok) return out;
    }
    return solve_hidden_block(fn,root,t[root].a,n,actual,0,env);
}

/* Arguments are supplied in declaration order. For a fully explicit
   spine no reconstruction is needed. A compact spine with no written
   hidden fields can be revisited once its expected type is known. */
static Id finish_point(Id x,const uint8_t *slots,unsigned supplied,unsigned env,Id expected) {
    Id args[MEMBER_LIMIT],ctor,chain;
    unsigned n=appl_args(x,args,MEMBER_LIMIT,&ctor,&chain);
    if(t[ctor].k!=CTOR || n!=supplied) fail("malformed constructor spine");
    Data *c=&data[t[ctor].b];
    Data *owner=&data[t[c->owner].b];
    if(c->ndim || n==c->fields) return x;
    Id fields[MEMBER_LIMIT]={0};
    unsigned end=0;
    bool written=false;
    for(unsigned j=0;j<n;j++) {
        if(!slots) while(end<c->fields && c->hidden[end]) ++end;
        unsigned k=slots ? slots[j] : end;
        if(k<end || k>=c->fields) parse_error("constructor arity");
        fields[k]=args[j];
        written|=c->hidden[k];
        end=k+1;
    }
    /* From the first missing explicit argument on, abstract all
       remaining fields. Ordinary closed constructors already synthesize
       a Pi in this kernel, so leave that representation alone. */
    unsigned first=end;
    while(first<c->fields && c->hidden[first]) ++first;
    if(first<c->fields && !owner->nparam && !owner->nlevel && !owner->nindex && end==n && first==end)
        return x;
    for(unsigned i=0;i<first;i++) {
        if(fields[i]) continue;
        for(unsigned j=i+1;j<end && !fields[i];j++) {
            if(!fields[j]) continue;
            Id ty=operand_type(fields[j],env);
            fields[i]=rigid_candidate(c->domain[j],ty,j-1-i,0);
        }
        if(!fields[i] && expected)
            fields[i]=rigid_candidate(c->result,expected,c->fields-1-i,0);
        if(!fields[i]) {
            if(!written && !expected) return x;
            reject_as("Unsolved","implicit constructor argument");
        }
    }
    Id term=chain ? node(LAPPLY,ctor,chain) : ctor;
    for(unsigned j=0;j<first;j++) term=app(term,fields[j]);
    unsigned width=c->fields-first;
    if(!width) return term;
    Id value=walk(term,0,false,width,0);
    for(unsigned j=width;j;j--) value=app(value,var(j-1));
    for(unsigned j=0;j<width;j++) value=node(LAM,0,value);
    if(!owner->nparam && !owner->nlevel) {
        Id ty=t[ctor].a;
        for(unsigned j=0;j<first;j++) ty=instantiate(t[ty].b,fields[j]);
        value=node(ASC,ty,value);
    }
    return value;
}
static Id specialize_point(Id term,Id expected,unsigned env) {
    Id base=term;
    unsigned n=0;
    while(t[base].k==APP) { ++n; base=t[base].a; }
    if(t[base].k==LAPPLY) base=t[base].a;
    if(t[base].k!=CTOR) return term;
    Data *c=&data[t[base].b];
    if(c->ndim || n>=c->fields) return term;
    return finish_point(term,NULL,n,env,expected);
}
