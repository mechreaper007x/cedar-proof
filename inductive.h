/* Closed fields, one optional uniform type parameter, direct recursion.
   A zero domain denotes the uniform parameter. The sort id denotes self. */
enum { CASES=64, FIELDS=32 };
typedef struct {
    unsigned first, cases, fields;
    Id parameter, owner;
    Id domain[FIELDS];
    /* Declared records: domain holds field types over the parameters
       and earlier fields; reclabel holds their labels. */
    unsigned nparam;
    Id paramtype[FIELDS];
    Id reclabel[FIELDS];
} Data;
static Data data[DEFINITIONS];

static Id var(unsigned index) { return node(VAR,index,0); }
static Id app(Id fn, Id arg) { return node(APP,fn,arg); }
static Id pi(Id dom, Id cod) { return node(PI,dom,cod); }

/* P : D -> Type l. Each branch receives a field and, for recursive
   fields, the induction hypothesis immediately after that field. */
static Id branch(Id sort, Id ctor, unsigned previous) {
    Data *c=&data[t[ctor].b];
    Id domains[2*FIELDS];
    unsigned n=0, offsets[FIELDS];
    for(unsigned j=0;j<c->fields;j++) {
        offsets[j]=n;
        Id field=c->domain[j];
        if(data[t[sort].b].parameter) {
            Id param=var(previous+n+1);
            if(!field) field=param;
            else if(field==sort) field=app(sort,param);
        }
        domains[n++]=field;
        if(c->domain[j]==sort) {
            domains[n]=app(var(previous+n),var(0));
            ++n;
        }
    }
    Id value=ctor;
    for(unsigned j=0;j<c->fields;j++) value=app(value,var(n-1-offsets[j]));
    Id result=app(var(previous+n),value);
    while(n) result=pi(domains[--n],result);
    return result;
}
static Id eliminator(Id sort,unsigned level) {
    Data *s=&data[t[sort].b];
    Id input=s->parameter ? app(sort,var(s->cases+1)) : sort;
    Id type=pi(input,app(var(s->cases+1),var(0)));
    for(unsigned k=s->cases;k;k--) {
        Id ctor=globals[s->first+k-1];
        type=pi(branch(sort,ctor,k-1),type);
    }
    type=pi(pi(s->parameter ? app(sort,var(0)) : sort,node(U,level,0)),type);
    if(s->parameter) type=pi(s->parameter,type);
    return node(ELIM,type,t[sort].b);
}

/* Instantiate a declared record type at its spine arguments. Field
   type i is stored over [params, earlier fields]; substituting the
   last parameter first (it sits at index i), then the next, and so
   on, leaves exactly the earlier-field variables an anonymous row
   would carry. Returns 0 when the head is not a declared record. */
static Id instantiate_record(Id type) {
    Id args[DEPTH];
    unsigned n=0;
    Id head=type;
    while(t[head].k==APP) {
        if(n>=DEPTH) fail("record parameter limit");
        args[n++]=t[head].b;
        head=t[head].a;
    }
    if(t[head].k!=RSORT) return 0;
    Data *s=&data[t[head].b];
    if(n!=s->nparam) fail("record parameter arity");
    Id root=node(ROW,0,0), end=root;
    for(unsigned i=0;i<s->fields;i++) {
        Id field=s->domain[i];
        for(unsigned k=0;k<n;k++) field=walk(field,i,true,args[k],0);
        t[end].a=node(FIELD,field,s->reclabel[i]);
        t[end].b=node(ROW,0,0);
        end=t[end].b;
    }
    return root;
}

static Id head(Id x,unsigned d);
/* Reduce a fully applied eliminator only if the scrutinee exposes a
   constructor of this very sort. Neutral applications stay stuck. */
static Id reduce_case(Id x,unsigned d) {
    Id fn=t[x].a, base=fn;
    unsigned n=0;
    while(t[base].k==APP) {
        if(++n>CASES+2) return x;
        base=t[base].a;
    }
    if(t[base].k!=ELIM) return x;
    Data *s=&data[t[base].b];
    if(n!=s->cases+1+(s->parameter!=0)) return x;
    Id v=head(t[x].b,d+1), args[FIELDS];
    unsigned arity=0;
    while(t[v].k==APP) {
        if(arity==FIELDS) return x;
        args[arity++]=t[v].b;
        v=t[v].a;
    }
    if(t[v].k!=CTOR || t[v].b<s->first || t[v].b>=s->first+s->cases) return x;
    Data *c=&data[t[v].b];
    if(c->fields!=arity) return x;
    Id chosen=fn;
    for(unsigned i=t[v].b-s->first+1;i<s->cases;i++) chosen=t[chosen].a;
    Id result=t[chosen].b;
    for(unsigned i=0;i<arity;i++) {
        Id arg=args[arity-i-1];
        result=app(result,arg);
        if(c->domain[i]==globals[t[base].b]) result=app(result,app(fn,arg));
    }
    return result;
}
