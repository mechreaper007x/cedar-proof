/* One sort per declaration. Uniform parameters and an index
   telescope precede the declared level; constructors carry external
   fields before recursive fields, each recursive field naming this
   sort at external index terms. Domain holds each field type over
   [uniform parameters, earlier fields]; result holds the whole
   target application. Declared records reuse domain/paramtype with
   reclabel holding their field labels. */
enum { CASES=64, FIELDS=32, MAX_GROUP_SORTS=16, MAX_GROUPS=2048, MAX_ELIM_ARGS=CASES+2*FIELDS+MAX_GROUP_SORTS+1 };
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
    unsigned group_id;
    unsigned sort_pos;
} Data;
static Data data[DEFINITIONS];
typedef struct {
    unsigned nsorts;
    unsigned sorts[MAX_GROUP_SORTS];
    unsigned nctors;
    unsigned ctors[CASES];
    unsigned ctor_owner[CASES];
    unsigned nlevel;
    unsigned levelatom[FIELDS];
} MutualGroup;
static MutualGroup groups[MAX_GROUPS];
static unsigned group_count;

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
static bool mentions_group(Id x,MutualGroup *g,unsigned d) {
    step(d);
    if(!x) return false;
    Term e=t[x];
    if(e.k==SORT) {
        for(unsigned i=0;i<g->nsorts;i++) if(e.b==g->sorts[i]) return true;
        return false;
    }
    if((e.k==ROW || e.k==REC) && !e.a) return false;
    if(e.k==CUBE || e.k==PLAM) return mentions_group(e.b,g,d+1);
    if(e.k==FIELD || e.k==PROJ) return mentions_group(e.a,g,d+1);
    if(e.k==LAPPLY) return mentions_group(e.a,g,d+1) || mentions_group(e.b,g,d+1);
    if(e.k==COF_TOP || e.k==COF_BOT) return false;
    if(e.k==COF_EQ || e.k==COF_AND || e.k==COF_OR) return mentions_group(e.a,g,d+1) || mentions_group(e.b,g,d+1);
    if(e.k==COE || e.k==FCOE || e.k==TCOE || e.k==HCOM || e.k==HCOM_SYS || e.k==BOX || e.k==BOX_SYS || e.k==CAP) return mentions_group(e.a,g,d+1) || mentions_group(e.b,g,d+1);
    if(e.k==ELIM) return mentions_group(e.a,g,d+1);
    if(e.k==U || e.k>=POINT) return false;
    if(e.k==LAM && (e.a&3u)==DOM_PROOF) {
        Term pb=t[e.b];
        return mentions_group(pb.a,g,d+1) || mentions_group(pb.b,g,d+1);
    }
    if(e.k!=LAM && mentions_group(e.a,g,d+1)) return true;
    return mentions_group(e.b,g,d+1);
}
static unsigned rec_field_group(Id dom,MutualGroup *g,Id *target,unsigned *target_pos) {
    unsigned k=0;
    while(t[dom].k==PI) { dom=t[dom].b; ++k; }
    Id h=dom;
    while(t[h].k==APP || t[h].k==LAPPLY) h=t[h].a;
    for(unsigned i=0;i<g->nsorts;i++) {
        if(h==globals[g->sorts[i]]) {
            if(target) *target=dom;
            if(target_pos) *target_pos=i;
            return k+1;
        }
    }
    return 0;
}
static bool recursive_field_group(Data *c,MutualGroup *g,unsigned f) {
    return rec_field_group(c->domain[f],g,NULL,NULL)!=0;
}
static unsigned rec_before_group(Data *c,MutualGroup *g,unsigned f) {
    unsigned n=0;
    for(unsigned j=0;j<f;j++) if(recursive_field_group(c,g,j)) ++n;
    return n;
}
/* Lift a term stored over [uniform parameters, envFields earlier
   fields] into an eliminator branch of a mutual group with M motives. */
static Id lift_ctor_under(Id x,Data *c,MutualGroup *g,unsigned envFields,unsigned previous,unsigned mode,unsigned under) {
    unsigned bound[FIELDS+1], inc[FIELDS+1];
    unsigned nseg=0, prevShift=0;
    unsigned recBenv=rec_before_group(c,g,envFields);
    unsigned recTotal=rec_before_group(c,g,c->fields);
    unsigned M=g->nsorts;
    for(unsigned i=0;i<envFields;i++) {
        unsigned e=envFields-1-i;
        unsigned shift;
        if(mode==0) shift=recBenv-rec_before_group(c,g,e);
        else if(mode==1) shift=1+recBenv-rec_before_group(c,g,e);
        else shift=recTotal-rec_before_group(c,g,e)-(recursive_field_group(c,g,e)?1u:0u);
        if(i==0) {
            if(shift) { bound[nseg]=under; inc[nseg]=shift; ++nseg; }
        } else if(shift>prevShift) {
            bound[nseg]=under+i; inc[nseg]=shift-prevShift; ++nseg;
        } else if(shift<prevShift) fail("lift order");
        prevShift=shift;
    }
    unsigned pshift=mode==1 ? recBenv+previous+M+1
        : mode==0 ? recBenv+previous+M
        : recTotal+previous+M;
    if(!envFields) {
        if(pshift) { bound[nseg]=under; inc[nseg]=pshift; ++nseg; }
    } else {
        bound[nseg]=under+envFields;
        inc[nseg]=pshift-prevShift;
        ++nseg;
    }
    return lift_telescope(x,bound,inc,nseg);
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
/* Branch for one constructor in a mutual group: external fields, then
   each recursive field (possibly targeting another sort in the group)
   followed by its induction hypothesis at the target sort's motive and
   indices. */
static Id branch_group(MutualGroup *g,unsigned ci) {
    Id ctor=globals[g->ctors[ci]];
    Data *c=&data[g->ctors[ci]];
    unsigned owner_pos=g->ctor_owner[ci];
    Data *owner_s=&data[g->sorts[owner_pos]];
    unsigned M=g->nsorts;
    unsigned nparam=owner_s->nparam, nindex=owner_s->nindex;
    unsigned total=c->fields;
    unsigned slots=total+rec_before_group(c,g,total);
    unsigned previous=ci;
    Id result=var((M-1-owner_pos)+previous+slots);
    Id rargs[2*FIELDS];
    Id rhead;
    appl_args(c->result,rargs,2*FIELDS,&rhead,NULL);
    for(unsigned m=0;m<nindex;m++)
        result=app(result,lift_ctor_under(rargs[nparam+m],c,g,total,previous,2,0));
    Id value=ctor;
    for(unsigned f=0;f<total;f++)
        value=app(value,var(slots-1-(f+rec_before_group(c,g,f))));
    result=app(result,value);
    for(unsigned ff=total;ff--;) {
        unsigned f=ff;
        Id target=0;
        unsigned tpos=0;
        unsigned ra=rec_field_group(c->domain[f],g,&target,&tpos);
        if(ra) {
            unsigned k=ra-1;
            unsigned before=f+1+rec_before_group(c,g,f);
            Data *ts=&data[g->sorts[tpos]];
            Id ih=var((M-1-tpos)+previous+before+k);
            Id dargs[2*FIELDS];
            Id dhead;
            appl_args(target,dargs,2*FIELDS,&dhead,NULL);
            for(unsigned m=0;m<ts->nindex;m++)
                ih=app(ih,lift_ctor_under(dargs[nparam+m],c,g,f,previous,1,k));
            Id recapp=var(k);
            for(unsigned i=0;i<k;i++) recapp=app(recapp,var(k-1-i));
            ih=app(ih,recapp);
            Id doms[DEPTH];
            Id cur=c->domain[f];
            for(unsigned i=0;i<k;i++) { doms[i]=t[cur].a; cur=t[cur].b; }
            for(unsigned i=k;i--;)
                ih=pi(lift_ctor_under(doms[i],c,g,f,previous,1,i),ih);
            result=pi(ih,result);
        }
        result=pi(lift_ctor_under(c->domain[f],c,g,f,previous,0,0),result);
    }
    return result;
}
/* (params) -> (motive_0) -> ... -> (motive_{M-1}) -> (branches) ->
   (target indices) -> (scrutinee) -> motive_T indices scrutinee. */
static Id eliminator(Id sort,unsigned level) {
    Data *s=&data[t[sort].b];
    MutualGroup *g=&groups[s->group_id-1];
    unsigned M=g->nsorts, B=g->nctors, tpos=s->sort_pos;
    unsigned nparam=s->nparam, nindex=s->nindex;
    Id result=var((M-1-tpos)+B+nindex+1);
    for(unsigned m=0;m<nindex;m++) result=app(result,var(nindex-m));
    result=app(result,var(0));
    Id scrutBase=sort;
    if(g->nlevel) {
        Id chain=0;
        for(unsigned i=g->nlevel;i--;)
            chain=node(ENDS,node(LEVEL,level_var(g->levelatom[i]),0),chain);
        scrutBase=node(LAPPLY,sort,chain);
    }
    {
        unsigned above=nparam+M+B+nindex;
        Id scrutDom=scrutBase;
        for(unsigned j=0;j<nparam;j++) scrutDom=app(scrutDom,var(above-1-j));
        for(unsigned m=0;m<nindex;m++) scrutDom=app(scrutDom,var(nindex-1-m));
        result=pi(scrutDom,result);
    }
    for(unsigned m=nindex;m;m--)
        result=pi(walk(s->indextype[m-1],m-1,false,M+B,0),result);
    for(unsigned i=B;i;i--)
        result=pi(branch_group(g,i-1),result);
    for(unsigned j=M;j;j--) {
        unsigned sp=j-1;
        Id ssort=globals[g->sorts[sp]];
        Data *sj=&data[g->sorts[sp]];
        Id sBase=ssort;
        if(g->nlevel) {
            Id chain=0;
            for(unsigned i=g->nlevel;i--;)
                chain=node(ENDS,node(LEVEL,level_var(g->levelatom[i]),0),chain);
            sBase=node(LAPPLY,ssort,chain);
        }
        Id mt=node(U,level,0);
        unsigned above=nparam+sp+sj->nindex;
        Id sDom=sBase;
        for(unsigned p=0;p<nparam;p++) sDom=app(sDom,var(above-1-p));
        for(unsigned m=0;m<sj->nindex;m++) sDom=app(sDom,var(sj->nindex-1-m));
        mt=pi(sDom,mt);
        for(unsigned m=sj->nindex;m;m--)
            mt=pi(sp ? walk(sj->indextype[m-1],m-1,false,sp,0) : sj->indextype[m-1],mt);
        result=pi(mt,result);
    }
    for(unsigned j=nparam;j;j--) result=pi(s->paramtype[j-1],result);
    return node(ELIM,result,t[sort].b);
}
/* Extract motive level and sort level args directly from a substituted
   ELIM type so subst_levels() always stays consistent with no side table. */
static void extract_elim_levels(Id elim_ty,Data *s,MutualGroup *g,unsigned *lvls_out,unsigned *motive_lvl_out) {
    Id cur=elim_ty;
    for(unsigned j=0;j<s->nparam;j++) cur=t[cur].b;
    Data *s0=&data[g->sorts[0]];
    Id m0=t[cur].a;
    for(unsigned m=0;m<s0->nindex;m++) m0=t[m0].b;
    if(g->nlevel) {
        unsigned nl=0;
        if(!level_chain(t[m0].a,lvls_out,&nl,FIELDS) || nl!=g->nlevel) fail("bad eliminator levels");
    }
    *motive_lvl_out=t[t[m0].b].a;
}

/* Instantiate a declared record type at its spine arguments. Field
   type i is stored over [params, earlier fields]; substituting the
   first parameter at i+n-1, then the next, leaves exactly the
   earlier-field variables an anonymous row would carry. */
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
        nl=collect_levels(lvlchain,lvls,FIELDS);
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
   constructor of this very sort. Cross-sort recursive fields build the
   corresponding sibling eliminator at the same params, motives, branches
   and levels. Neutral applications stay stuck. */
static Id reduce_case(Id x,unsigned d) {
    Id base=x;
    unsigned n=0;
    while(t[base].k==APP) {
        if(++n>MAX_ELIM_ARGS) return x;
        base=t[base].a;
    }
    if(t[base].k!=ELIM) return x;
    Data *s=&data[t[base].b];
    MutualGroup *g=&groups[s->group_id-1];
    unsigned M=g->nsorts, B=g->nctors, tpos=s->sort_pos;
    unsigned total=s->nparam+M+B+s->nindex+1;
    if(n!=total) return x;
    Id eargs[MAX_ELIM_ARGS];
    Id ehead;
    appl_args(x,eargs,MAX_ELIM_ARGS,&ehead,NULL);
    /* elim applied through the branches, before indices and scrutinee. */
    Id fn=x;
    for(unsigned i=0;i<s->nindex+1;i++) fn=t[fn].a;
    Id v=head(t[x].b,d+1), args[FIELDS];
    if(t[v].k==FCOE) {
        /* CH Fig. 9: elim (fcoe r s (z. X ps e(z)) w) ->
           coe r s (z. motive (e z) (fcoe r z (z'. X ps e(z')) w)) (elim (e r) w) */
        Term rs=t[t[v].a], ba=t[t[v].b];
        Id r=rs.a, s_dim=rs.b, line=ba.a, inner=ba.b;
        Id r1=walk(r,0,false,1,d+1);
        Id largs[2*FIELDS];
        Id lhead;
        unsigned ln=appl_args(line,largs,2*FIELDS,&lhead,NULL);
        if(ln!=s->nparam+s->nindex || lhead!=globals[g->sorts[tpos]]) return x;
        Id mot=eargs[s->nparam+tpos];
        Id mot_line=walk(mot,0,false,1,d+1);
        for(unsigned m=0;m<s->nindex;m++) mot_line=app(mot_line,largs[s->nparam+m]);
        Id line_z=walk(line,1,false,1,d+1);
        Id inner_z=walk(inner,0,false,1,d+1);
        Id fcoe_z=node(FCOE,node(ENDS,r1,var(0)),node(ENDS,line_z,inner_z));
        mot_line=app(mot_line,fcoe_z);
        Id base_call=fn;
        for(unsigned m=0;m<s->nindex;m++) base_call=app(base_call,instantiate(largs[s->nparam+m],r));
        base_call=app(base_call,inner);
        Id c=node(COE,node(ENDS,r,s_dim),node(ENDS,mot_line,base_call));
        node_hint[c]=0xFFFEu;
        return c;
    }
    unsigned arity=0;
    while(t[v].k==APP) {
        if(arity==FIELDS) return x;
        args[arity++]=t[v].b;
        v=t[v].a;
    }
    if(t[v].k!=CTOR) return x;
    unsigned ci=B;
    for(unsigned j=0;j<B;j++) if(g->ctors[j]==t[v].b) { ci=j; break; }
    if(ci>=B || g->ctor_owner[ci]!=tpos) return x;
    Data *c=&data[t[v].b];
    if(c->fields!=arity) return x;
    /* Constructor arguments in field order. */
    Id fargs[FIELDS];
    for(unsigned i=0;i<arity;i++) fargs[i]=args[arity-1-i];
    Id chosen=fn;
    for(unsigned i=ci+1;i<B;i++) chosen=t[chosen].a;
    Id result=t[chosen].b;
    unsigned lvls[FIELDS];
    unsigned motive_lvl=0;
    bool got_levels=false;
    for(unsigned i=0;i<arity;i++) {
        Id arg=fargs[i];
        result=app(result,arg);
        Id target=0;
        unsigned rtpos=0;
        unsigned ra=rec_field_group(c->domain[i],g,&target,&rtpos);
        if(ra) {
            unsigned k=ra-1;
            Id ih_head;
            if(rtpos==tpos) ih_head=fn;
            else {
                if(!got_levels) { extract_elim_levels(t[base].a,s,g,lvls,&motive_lvl); got_levels=true; }
                Id oe=eliminator(globals[g->sorts[rtpos]],motive_lvl);
                if(g->nlevel) {
                    Id ty=subst_levels(t[oe].a,g->levelatom,lvls,g->nlevel,0);
                    oe=node(ELIM,ty,t[oe].b);
                }
                ih_head=oe;
                for(unsigned j=0;j<s->nparam+M+B;j++) ih_head=app(ih_head,eargs[j]);
            }
            Id ih=k ? walk(ih_head,0,false,k,0) : ih_head;
            Data *ts=&data[g->sorts[rtpos]];
            Id dargs[2*FIELDS];
            Id dhead;
            appl_args(target,dargs,2*FIELDS,&dhead,NULL);
            for(unsigned m=0;m<ts->nindex;m++) {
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
