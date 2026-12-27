/* One sort per declaration. Uniform parameters and an index
   telescope precede the declared level; constructors carry external
   fields before recursive fields, each recursive field naming this
   sort at external index terms. Domain holds each field type over
   [uniform parameters, earlier fields]; result holds the whole
   target application. Declared records reuse domain/paramtype with
   reclabel holding their field labels. */
enum { CASES=64, FIELDS=32 };
typedef struct {
    unsigned first, cases, fields;
    Id owner, result;
    Id domain[FIELDS];
    unsigned nparam;
    Id paramtype[FIELDS];
    unsigned nindex;
    Id indextype[FIELDS];
    unsigned nlevel;
    unsigned levelatom[FIELDS];
    unsigned sortlevel;
    Id reclabel[FIELDS];
} Data;
static Data data[DEFINITIONS];

static Id var(unsigned index) { return node(VAR,index,0); }
static Id app(Id fn, Id arg) { return node(APP,fn,arg); }
static Id pi(Id dom, Id cod) { return node(PI,dom,cod); }

/* Application spine arguments in application order, plus the head.
   Level applications in the spine are peeled; the outermost level
   argument chain, if any, is returned through lvlchain. */
static unsigned appl_args(Id x,Id *args,unsigned max,Id *head,Id *lvlchain) {
    unsigned n=0;
    Id h=x;
    if(lvlchain) *lvlchain=0;
    while(t[h].k==APP || t[h].k==LAPPLY) {
        if(t[h].k==LAPPLY) {
            if(lvlchain && !*lvlchain) *lvlchain=t[h].b;
            h=t[h].a;
            continue;
        }
        if(n>=max) fail("application limit");
        args[n++]=t[h].b;
        h=t[h].a;
    }
    *head=h;
    for(unsigned i=0;i<n/2;i++) {
        Id tmp=args[i];
        args[i]=args[n-1-i];
        args[n-1-i]=tmp;
    }
    return n;
}
static unsigned rec_field_target(Id dom,Id sort,Id *target) {
    unsigned k=0;
    while(t[dom].k==PI) { dom=t[dom].b; ++k; }
    Id h=dom;
    while(t[h].k==APP || t[h].k==LAPPLY) h=t[h].a;
    if(h!=sort) return 0;
    if(target) *target=dom;
    return k+1;
}
static bool recursive_field(Data *c,Id sort,unsigned f) {
    return rec_field_target(c->domain[f],sort,NULL)!=0;
}
static unsigned rec_before(Data *c,Id sort,unsigned f) {
    unsigned n=0;
    for(unsigned j=0;j<f;j++) if(recursive_field(c,sort,j)) ++n;
    return n;
}
/* Lift a term stored over [uniform parameters, envFields earlier
   fields] into an eliminator branch. Mode 0: the domain of field
   envFields. Mode 1: the induction hypothesis of that field.
   Mode 2: the branch result. Earlier fields gain one slot per
   induction hypothesis inserted after them; parameters also move
   past the motive and the outer branches. */
static Id lift_ctor_under(Id x,Data *c,Id sort,unsigned envFields,unsigned previous,unsigned mode,unsigned under) {
    unsigned bound[FIELDS+1], inc[FIELDS+1];
    unsigned nseg=0, prevShift=0;
    unsigned recBenv=rec_before(c,sort,envFields);
    unsigned recTotal=rec_before(c,sort,c->fields);
    for(unsigned i=0;i<envFields;i++) {
        unsigned e=envFields-1-i;
        unsigned shift;
        if(mode==0) shift=recBenv-rec_before(c,sort,e);
        else if(mode==1) shift=1+recBenv-rec_before(c,sort,e);
        else shift=recTotal-rec_before(c,sort,e)-(recursive_field(c,sort,e)?1u:0u);
        if(i==0) {
            if(shift) { bound[nseg]=under; inc[nseg]=shift; ++nseg; }
        } else if(shift>prevShift) {
            bound[nseg]=under+i; inc[nseg]=shift-prevShift; ++nseg;
        } else if(shift<prevShift) fail("lift order");
        prevShift=shift;
    }
    unsigned pshift=mode==1 ? recBenv+previous+2
        : mode==0 ? recBenv+previous+1
        : recTotal+previous+1;
    if(!envFields) {
        if(pshift) { bound[nseg]=under; inc[nseg]=pshift; ++nseg; }
    } else {
        bound[nseg]=under+envFields;
        inc[nseg]=pshift-prevShift;
        ++nseg;
    }
    return lift_telescope(x,bound,inc,nseg);
}
static Id lift_ctor(Id x,Data *c,Id sort,unsigned envFields,unsigned previous,unsigned mode) {
    return lift_ctor_under(x,c,sort,envFields,previous,mode,0);
}
/* Substitute uniform parameters (outermost first, so nearer indices
   are undisturbed) and then earlier fields outermost-first under
   `under` inner binders. fieldArgs and params are unlifted. */
static Id subst_params_fields_under(Id x,unsigned envFields,Id *params,unsigned nparam,Id *fieldArgs,unsigned under) {
    for(unsigned j=0;j<nparam;j++)
        x=walk(x,under+envFields+nparam-1-j,true,params[j],0);
    for(unsigned e=0;e<envFields;e++)
        x=walk(x,under+envFields-1-e,true,fieldArgs[e],0);
    return x;
}
static Id subst_params_fields(Id x,unsigned envFields,Id *params,unsigned nparam,Id *fieldArgs) {
    return subst_params_fields_under(x,envFields,params,nparam,fieldArgs,0);
}
/* Branch for one constructor: external fields, then each recursive
   field followed by its induction hypothesis at that field's own
   indices. The result is the motive at the constructor's result
   indices applied to the constructor applied to its fields. */
static Id branch(Id sort,Id ctor,unsigned previous) {
    Data *c=&data[t[ctor].b];
    Data *s=&data[t[sort].b];
    unsigned nparam=s->nparam, nindex=s->nindex;
    unsigned total=c->fields;
    unsigned slots=total+rec_before(c,sort,total);
    Id result=var(previous+slots);
    Id rargs[2*FIELDS];
    Id rhead;
    appl_args(c->result,rargs,2*FIELDS,&rhead,NULL);
    for(unsigned k=0;k<nindex;k++)
        result=app(result,lift_ctor(rargs[nparam+k],c,sort,total,previous,2));
    Id value=ctor;
    for(unsigned f=0;f<total;f++)
        value=app(value,var(slots-1-(f+rec_before(c,sort,f))));
    result=app(result,value);
    for(unsigned ff=total;ff--;) {
        unsigned f=ff;
        Id target=0;
        unsigned ra=rec_field_target(c->domain[f],sort,&target);
        if(ra) {
            unsigned k=ra-1;
            unsigned before=f+1+rec_before(c,sort,f);
            Id ih=var(previous+before+k);
            Id dargs[2*FIELDS];
            Id dhead;
            appl_args(target,dargs,2*FIELDS,&dhead,NULL);
            for(unsigned m=0;m<nindex;m++)
                ih=app(ih,lift_ctor_under(dargs[nparam+m],c,sort,f,previous,1,k));
            Id recapp=var(k);
            for(unsigned i=0;i<k;i++) recapp=app(recapp,var(k-1-i));
            ih=app(ih,recapp);
            Id doms[DEPTH];
            Id cur=c->domain[f];
            for(unsigned i=0;i<k;i++) { doms[i]=t[cur].a; cur=t[cur].b; }
            for(unsigned i=k;i--;)
                ih=pi(lift_ctor_under(doms[i],c,sort,f,previous,1,i),ih);
            result=pi(ih,result);
        }
        result=pi(lift_ctor(c->domain[f],c,sort,f,previous,0),result);
    }
    return result;
}
/* (params) -> (motive) -> (branches) -> (indices) -> (scrutinee) ->
   motive indices scrutinee. Index types in the motive and in the
   index binders are stored over [params, earlier indices]; in the
   index binders they also move past motive and branches. */
static Id eliminator(Id sort,unsigned level) {
    Data *s=&data[t[sort].b];
    unsigned nparam=s->nparam, nindex=s->nindex, cases=s->cases;
    Id result=var(cases+nindex+1);
    for(unsigned k=0;k<nindex;k++) result=app(result,var(nindex-k));
    result=app(result,var(0));
    Id scrutBase=sort;
    if(s->nlevel) {
        Id chain=0;
        for(unsigned i=s->nlevel;i--;)
            chain=node(ENDS,node(LEVEL,level_var(s->levelatom[i]),0),chain);
        scrutBase=node(LAPPLY,sort,chain);
    }
    {
        unsigned above=nparam+1+cases+nindex;
        Id scrutDom=scrutBase;
        for(unsigned j=0;j<nparam;j++) scrutDom=app(scrutDom,var(above-1-j));
        for(unsigned k=0;k<nindex;k++) scrutDom=app(scrutDom,var(nindex-1-k));
        result=pi(scrutDom,result);
    }
    for(unsigned k=nindex;k;k--)
        result=pi(walk(s->indextype[k-1],k-1,false,1+cases,0),result);
    for(unsigned i=cases;i;i--) {
        Id ctor=globals[s->first+i-1];
        result=pi(branch(sort,ctor,i-1),result);
    }
    {
        Id mt=node(U,level,0);
        unsigned above=nparam+nindex;
        Id scrutDom=scrutBase;
        for(unsigned j=0;j<nparam;j++) scrutDom=app(scrutDom,var(above-1-j));
        for(unsigned k=0;k<nindex;k++) scrutDom=app(scrutDom,var(nindex-1-k));
        mt=pi(scrutDom,mt);
        for(unsigned k=nindex;k;k--) mt=pi(s->indextype[k-1],mt);
        result=pi(mt,result);
    }
    for(unsigned j=nparam;j;j--) result=pi(s->paramtype[j-1],result);
    return node(ELIM,result,t[sort].b);
}

/* Instantiate a declared record type at its spine arguments. Field
   type i is stored over [params, earlier fields]; substituting the
   last parameter first (it sits at index i), then the next, and so
   on, leaves exactly the earlier-field variables an anonymous row
   would carry. Returns 0 when the head is not a declared record. */
static Id instantiate_record(Id type) {
    Id args[DEPTH];
    Id lvlchain=0, head;
    unsigned n=appl_args(type,args,DEPTH,&head,&lvlchain);
    if(t[head].k!=RSORT) return 0;
    Data *s=&data[t[head].b];
    if(n!=s->nparam) fail("record parameter arity");
    unsigned lvls[FIELDS];
    unsigned nl=0;
    if(lvlchain) {
        nl=collect_levels(lvlchain,lvls);
        if(nl!=s->nlevel) fail("level argument arity");
    }
    Id root=node(ROW,0,0), end=root;
    for(unsigned i=0;i<s->fields;i++) {
        Id field=s->domain[i];
        for(unsigned k=0;k<n;k++) field=walk(field,i+n-1-k,true,args[k],0);
        if(nl) field=subst_levels(field,s->levelatom,lvls,nl,0);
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
    Id base=x;
    unsigned n=0;
    while(t[base].k==APP) {
        if(++n>CASES+2*FIELDS+2) return x;
        base=t[base].a;
    }
    if(t[base].k!=ELIM) return x;
    Data *s=&data[t[base].b];
    unsigned total=s->nparam+1+s->cases+s->nindex+1;
    if(n!=total) return x;
    Id eargs[CASES+2*FIELDS+2];
    Id ehead;
    appl_args(x,eargs,CASES+2*FIELDS+2,&ehead,NULL);
    /* elim applied through the branches, before indices and scrutinee. */
    Id fn=x;
    for(unsigned i=0;i<s->nindex+1;i++) fn=t[fn].a;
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
    /* Constructor arguments in field order. */
    Id fargs[FIELDS];
    for(unsigned i=0;i<arity;i++) fargs[i]=args[arity-1-i];
    Id chosen=fn;
    for(unsigned i=t[v].b-s->first+1;i<s->cases;i++) chosen=t[chosen].a;
    Id result=t[chosen].b;
    Id sort=globals[t[base].b];
    for(unsigned i=0;i<arity;i++) {
        Id arg=fargs[i];
        result=app(result,arg);
        Id target=0;
        unsigned ra=rec_field_target(c->domain[i],sort,&target);
        if(ra) {
            unsigned k=ra-1;
            Id ih=k ? walk(fn,0,false,k,0) : fn;
            Id dargs[2*FIELDS];
            Id dhead;
            appl_args(target,dargs,2*FIELDS,&dhead,NULL);
            for(unsigned m=0;m<s->nindex;m++) {
                Id idx=subst_params_fields_under(dargs[s->nparam+m],i,eargs,s->nparam,fargs,k);
                ih=app(ih,idx);
            }
            Id recapp=k ? walk(arg,0,false,k,0) : arg;
            for(unsigned y=0;y<k;y++) recapp=app(recapp,var(k-1-y));
            ih=app(ih,recapp);
            for(unsigned y=0;y<k;y++) ih=node(LAM,0,ih);
            result=app(result,ih);
        }
    }
    return result;
}
