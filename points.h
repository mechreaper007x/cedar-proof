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

/* The first explicit argument of e.g. {A} {n} -> V A n -> ...
   can solve several hidden arguments at once. Respect a written
   level application and leave non-rigid positions to other rules. */
static Id hidden_from_operand(Id fn,Id root,Id value,unsigned env) {
    unsigned n=implicit_prefix[t[root].b];
    if(!n || n>FIELDS) return 0;
    Id next=binder_at(t[root].a,n);
    if(!next || t[t[next].a].k!=APP) return 0;
    Id actual=operand_type(value,env);
    if(!actual) return 0;
    Id first=t[t[root].a].a;
    for(unsigned i=0;i<n;i++) {
        Id v=rigid_candidate(t[next].a,actual,n-i-1,0);
        if(!v) return 0;
        if(!i && fn==root && t[first].k==U) fn=infer_call_level(fn,v,env);
        fn=app(fn,v);
    }
    return fn;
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
