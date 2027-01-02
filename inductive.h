/* One sort per declaration. Uniform parameters and an index
   telescope precede the declared level; constructors carry external
   fields before recursive fields, each recursive field naming this
   sort at external index terms. Domain holds each field type over
   [uniform parameters, earlier fields]; result holds the whole
   target application. Declared records reuse domain/paramtype with
   reclabel holding their field labels. */
/* Scratch spines also hold uniform parameters. Constructor fields
   and index telescopes retain their separate declaration bound. */
enum { CASES=128, MEMBER_LIMIT=128, FIELDS=160, MAX_GROUP_SORTS=16, MAX_GROUPS=2048, MAX_ELIM_ARGS=CASES+2*FIELDS+MAX_GROUP_SORTS+1 };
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
    unsigned ndim;
    Id boundary;
    /* Visibility affects surface parsing and readback only. */
    bool hidden[MEMBER_LIMIT];
} Data;
static Data data[DEFINITIONS];
typedef struct {
    bool complete;
    bool implicit_param[FIELDS];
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
static bool mentions_ctor_from(Id x,MutualGroup *g,unsigned min_ci,unsigned d) {
    step(d);
    if(!x) return false;
    Term e=t[x];
    if(e.k==CTOR) {
        for(unsigned ci=min_ci;ci<g->nctors;ci++) if(g->ctors[ci]==e.b) return true;
        return false;
    }
    if((e.k==ROW || e.k==REC) && !e.a) return false;
    if(e.k==CUBE || e.k==PLAM) return mentions_ctor_from(e.b,g,min_ci,d+1);
    if(e.k==FIELD || e.k==PROJ) return mentions_ctor_from(e.a,g,min_ci,d+1);
    if(e.k==LAPPLY) return mentions_ctor_from(e.a,g,min_ci,d+1) || mentions_ctor_from(e.b,g,min_ci,d+1);
    if(e.k==COF_TOP || e.k==COF_BOT) return false;
    if(e.k==COF_EQ || e.k==COF_AND || e.k==COF_OR) return mentions_ctor_from(e.a,g,min_ci,d+1) || mentions_ctor_from(e.b,g,min_ci,d+1);
    if(e.k==COE || e.k==FCOE || e.k==TCOE || e.k==HCOM || e.k==HCOM_SYS || e.k==BOX || e.k==BOX_SYS || e.k==CAP || e.k==VTYPE || e.k==VIN || e.k==VPROJ)
        return mentions_ctor_from(e.a,g,min_ci,d+1) || mentions_ctor_from(e.b,g,min_ci,d+1);
    if(e.k==ELIM) return mentions_ctor_from(e.a,g,min_ci,d+1);
    if(e.k==U || e.k>=POINT) return false;
    if(e.k==LAM && (e.a&3u)==DOM_PROOF) {
        Term pb=t[e.b];
        return mentions_ctor_from(pb.a,g,min_ci,d+1) || mentions_ctor_from(pb.b,g,min_ci,d+1);
    }
    if(e.k!=LAM && mentions_ctor_from(e.a,g,min_ci,d+1)) return true;
    return mentions_ctor_from(e.b,g,min_ci,d+1);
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
        else shift=recTotal-rec_before_group(c,g,e);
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
/* Dependent boundary interpretation (CH Def. 6.24) for branch_group:
   plain terms lift via lift_ctor_under(..., mode=2), recursive field
   variables map to their induction hypotheses, and earlier constructors
   map to their method variables applied to term args + dependent args. */
static Id bdry_dep(Id m,Data *c,MutualGroup *g,unsigned nparam,unsigned nterm,unsigned previous,unsigned env_under,unsigned d) {
    step(d);
    if(!m) return 0;
    unsigned slots=nterm+rec_before_group(c,g,nterm);
    unsigned M=g->nsorts;
    Term e=t[m];
    if(e.k==VAR) {
        if(e.a<env_under) return m;
        unsigned rel=e.a-env_under;
        if(rel<nterm) {
            unsigned f=nterm-1-rel;
            unsigned pos=f+rec_before_group(c,g,f);
            if(recursive_field_group(c,g,f)) return var(env_under+slots-1-(pos+1));
            return var(env_under+slots-1-pos);
        }
        return var(env_under+slots+previous+M+(rel-nterm));
    }
    /* B5/B6: interpret the cap in the motive, transporting its proof
       along the original operation with a fresh target coordinate w.
       The sort (possibly a sibling) selects the motive. */
    if(e.k==HCOM || e.k==FCOE) {
        Id lifted=lift_ctor_under(m,c,g,nterm,previous,2,env_under);
        Term rs=t[t[lifted].a], body=t[t[lifted].b];
        Id args[2*FIELDS],sort;
        unsigned n=appl_args(body.a,args,2*FIELDS,&sort,NULL);
        if(t[sort].k!=SORT || n<nparam) fail("invalid boundary family");
        Data *sd=&data[t[sort].b];
        if(!sd->group_id || &groups[sd->group_id-1]!=g || n!=nparam+sd->nindex)
            fail("wrong boundary family");
        Id mot=var(env_under+slots+previous+M-1-sd->sort_pos);
        Id line=walk(mot,0,false,1,d+1);
        for(unsigned i=nparam;i<n;i++)
            line=app(line,e.k==FCOE ? args[i] : walk(args[i],0,false,1,d+1));
        Id endpoints=node(ENDS,walk(rs.a,0,false,1,d+1),var(0));
        Id raised=walk(lifted,0,false,1,d+1);
        line=app(line,node(e.k,endpoints,t[raised].b));
        Term original=t[e.b];
        Id cap=e.k==FCOE ? original.b : t[original.b].b;
        Id proof=bdry_dep(cap,c,g,nparam,nterm,previous,env_under,d+1);
        Id moved=node(COE,t[lifted].a,node(ENDS,line,proof));
        if(e.k==FCOE) return moved;
        Id sys=0,*tail=&sys;
        for(Id q=t[original.b].a;q;q=t[q].b) {
            Term pb=t[t[q].a];
            Id phi=lift_ctor_under(pb.a,c,g,nterm,previous,2,env_under);
            Id u=bdry_dep(pb.b,c,g,nparam,nterm,previous,env_under+1,d+1);
            Id to=node(ENDS,var(0),walk(rs.b,0,false,1,d+1));
            Id tube=node(COE,to,node(ENDS,walk(line,1,false,1,d+1),u));
            *tail=copy_hint(node(HCOM_SYS,node(ENDS,phi,tube),0),q);
            tail=&t[*tail].b;
        }
        return node(HCOM,t[lifted].a,node(ENDS,instantiate(line,rs.b),node(ENDS,sys,moved)));
    }
    if(e.k==APP || e.k==CTOR || e.k==LAPPLY) {
        Id args[2*FIELDS], hd=0;
        unsigned n=appl_args(m,args,2*FIELDS,&hd,NULL);
        if(t[hd].k==CTOR) {
            unsigned cj=previous;
            for(unsigned j=0;j<previous;j++) if(g->ctors[j]==t[hd].b) { cj=j; break; }
            if(cj<previous) {
                Data *c2=&data[g->ctors[cj]];
                unsigned off=c2->ndim ? nparam : 0;
                if(off<=n && n-off==c2->fields) {
                    /* The initialized prefix consists of parameters,
                       ordinary fields, then dimension arguments. */
                    if(c2->ndim>n-off) fail("boundary constructor arity");
                    unsigned first_dim=n-c2->ndim;
                    Id res=var(env_under+slots+(previous-1-cj));
                    for(unsigned j=off;j<first_dim;j++) {
                        res=app(res,lift_ctor_under(args[j],c,g,nterm,previous,2,env_under));
                        if(recursive_field_group(c2,g,j-off))
                            res=app(res,bdry_dep(args[j],c,g,nparam,nterm,previous,env_under,d+1));
                    }
                    if(first_dim<n && n-first_dim==1) {
                        res=node(AT,res,lift_ctor_under(args[first_dim],c,g,nterm,previous,2,env_under));
                    } else if(first_dim<n) {
                        Id coords=0;
                        for(unsigned j=first_dim;j<n;j++)
                            coords=node(ENDS,lift_ctor_under(args[j],c,g,nterm,previous,2,env_under),coords);
                        res=node(AT,res,coords);
                    }
                    return res;
                }
            }
        }
        if(e.k==APP) return app(bdry_dep(e.a,c,g,nparam,nterm,previous,env_under,d+1),lift_ctor_under(e.b,c,g,nterm,previous,2,env_under));
    }
    if(e.k==LAM) return node(LAM,e.a,bdry_dep(e.b,c,g,nparam,nterm,previous,env_under+1,d+1));
    return lift_ctor_under(m,c,g,nterm,previous,2,env_under);
}
/* Level lists are stored last argument first, as in level_args. */
static Id at_group_levels(Id head,MutualGroup *g) {
    if(!g->nlevel) return head;
    Id chain=0;
    for(unsigned i=0;i<g->nlevel;i++)
        chain=node(ENDS,node(LEVEL,level_var(g->levelatom[i]),0),chain);
    return node(LAPPLY,head,chain);
}
static Id branch_group(MutualGroup *g,unsigned ci) {
    Id ctor=globals[g->ctors[ci]];
    Data *c=&data[g->ctors[ci]];
    unsigned owner_pos=g->ctor_owner[ci];
    Data *owner_s=&data[g->sorts[owner_pos]];
    unsigned M=g->nsorts;
    unsigned nparam=owner_s->nparam, nindex=owner_s->nindex;
    unsigned ndim=c->ndim;
    unsigned total=c->fields-ndim;
    unsigned slots=total+rec_before_group(c,g,total);
    unsigned previous=ci;
    Id result;
    Id rargs[2*FIELDS];
    Id rhead;
    appl_args(c->result,rargs,2*FIELDS,&rhead,NULL);
    if(ndim>0) {
        bool is_1d_path=(ndim==1);
        Id m0=0, m1=0;
        if(is_1d_path) {
            for(Id cur=c->boundary;cur;cur=t[cur].b) {
                Term pb=t[t[cur].a];
                Id phi=pb.a;
                if(t[phi].k!=COF_EQ) { is_1d_path=false; break; }
                Id a=t[phi].a, b=t[phi].b;
                int side=-1;
                if(t[a].k==VAR && t[a].a==0 && t[b].k==POINT && t[b].a<=1) side=(int)t[b].a;
                else if(t[b].k==VAR && t[b].a==0 && t[a].k==POINT && t[a].a<=1) side=(int)t[a].a;
                if(side==0) m0=bdry_dep(instantiate(pb.b,node(POINT,0,0)),c,g,nparam,total,previous,0,0);
                else if(side==1) m1=bdry_dep(instantiate(pb.b,node(POINT,1,0)),c,g,nparam,total,previous,0,0);
                else { is_1d_path=false; break; }
            }
        }
        Id mot_line=var((M-1-owner_pos)+previous+slots+ndim);
        for(unsigned m=0;m<nindex;m++)
            mot_line=app(mot_line,lift_ctor_under(rargs[nparam+m],c,g,total,previous,2,ndim));
        Id cval=at_group_levels(ctor,g);
        for(unsigned p=0;p<nparam;p++) cval=app(cval,var(slots+previous+M+nparam-1-p+ndim));
        for(unsigned f=0;f<total;f++)
            cval=app(cval,var(ndim+slots-1-(f+rec_before_group(c,g,f))));
        for(unsigned k=ndim;k;k--) cval=app(cval,var(k-1));
        mot_line=app(mot_line,cval);
        if(is_1d_path) {
            result=node(PATH,mot_line,node(ENDS,m0,m1));
        } else {
            Id bsys=0, *btail=&bsys;
            for(Id cur=c->boundary;cur;cur=t[cur].b) {
                Term pb=t[t[cur].a];
                Id bd=bdry_dep(pb.b,c,g,nparam,total,previous,ndim,0);
                *btail=node(SYS,node(ENDS,pb.a,bd),0);
                btail=&t[*btail].b;
            }
            result=node(CUBE,ndim-1,node(ENDS,mot_line,bsys));
        }
    } else {
        result=var((M-1-owner_pos)+previous+slots);
        for(unsigned m=0;m<nindex;m++)
            result=app(result,lift_ctor_under(rargs[nparam+m],c,g,total,previous,2,0));
        Id value=ctor;
        for(unsigned f=0;f<total;f++)
            value=app(value,var(slots-1-(f+rec_before_group(c,g,f))));
        result=app(result,value);
    }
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
    Id scrutBase=at_group_levels(sort,g);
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
        Id sBase=at_group_levels(ssort,g);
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
static bool is_plain_group(MutualGroup *g) {
    for(unsigned i=0;i<g->nsorts;i++) if(data[g->sorts[i]].nindex) return false;
    for(unsigned i=0;i<g->nctors;i++) if(data[g->ctors[i]].ndim) return false;
    return true;
}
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
        t[c].hint=0xFFFEu;
        return c;
    }
    if(t[v].k==HCOM && !is_plain_group(g)) {
        /* CH Fig. 9: elim ps P m ē (hcom r s (X ps ē) [ψ -> y. u] cap) ->
           hcom r s (P ē (hcom r s ...))
             [ψ -> y. coe y s (z. P ē (hcom r z ...)) (elim ps P m ē u)]
             (coe r s (z. P ē (hcom r z ...)) (elim ps P m ē cap)) */
        Term rs=t[t[v].a], a_sc=t[t[v].b], sc=t[a_sc.b];
        Id r=rs.a, s_dim=rs.b, hty=a_sc.a, hsys=sc.a, hcap=sc.b;
        Id mot=eargs[s->nparam+tpos];
        Id out_ty=mot;
        for(unsigned m=0;m<s->nindex;m++) out_ty=app(out_ty,eargs[s->nparam+M+B+m]);
        out_ty=app(out_ty,v);
        /* Build motive line z. P ē (hcom r z hty hsys hcap) under k extra binders. */
        Id mot_1=walk(mot,0,false,1,d+1);
        for(unsigned m=0;m<s->nindex;m++) mot_1=app(mot_1,walk(eargs[s->nparam+M+B+m],0,false,1,d+1));
        Id h_z=node(HCOM,node(ENDS,walk(r,0,false,1,d+1),var(0)),
            node(ENDS,walk(hty,0,false,1,d+1),node(ENDS,walk(hsys,0,false,1,d+1),walk(hcap,0,false,1,d+1))));
        mot_1=app(mot_1,h_z);
        Id ecap=fn;
        for(unsigned m=0;m<s->nindex;m++) ecap=app(ecap,eargs[s->nparam+M+B+m]);
        ecap=app(ecap,hcap);
        Id cap_out=node(COE,node(ENDS,r,s_dim),node(ENDS,mot_1,ecap));
        t[cap_out].hint=0xFFFCu;
        Id osys=0, *otail=&osys;
        for(Id cur=hsys;cur;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            Id mot_2=walk(mot,0,false,2,d+1);
            for(unsigned m=0;m<s->nindex;m++) mot_2=app(mot_2,walk(eargs[s->nparam+M+B+m],0,false,2,d+1));
            Id h_z2=node(HCOM,node(ENDS,walk(r,0,false,2,d+1),var(0)),
                node(ENDS,walk(hty,0,false,2,d+1),node(ENDS,walk(hsys,0,false,2,d+1),walk(hcap,0,false,2,d+1))));
            mot_2=app(mot_2,h_z2);
            Id eu=walk(fn,0,false,1,d+1);
            for(unsigned m=0;m<s->nindex;m++) eu=app(eu,walk(eargs[s->nparam+M+B+m],0,false,1,d+1));
            eu=app(eu,pb.b);
            Id tb=node(COE,node(ENDS,var(0),walk(s_dim,0,false,1,d+1)),node(ENDS,mot_2,eu));
            t[tb].hint=0xFFFCu;
            *otail=copy_hint(node(HCOM_SYS,node(ENDS,pb.a,tb),0),cur);
            otail=&t[*otail].b;
        }
        return node(HCOM,node(ENDS,r,s_dim),node(ENDS,out_ty,node(ENDS,osys,cap_out)));
    }
    unsigned arity=0;
    while(t[v].k==APP) {
        if(arity==FIELDS) return x;
        args[arity++]=t[v].b;
        v=t[v].a;
    }
    if(t[v].k==LAPPLY) v=t[v].a;
    if(t[v].k!=CTOR) return x;
    unsigned ci=B;
    for(unsigned j=0;j<B;j++) if(g->ctors[j]==t[v].b) { ci=j; break; }
    if(ci>=B || g->ctor_owner[ci]!=tpos) return x;
    Data *c=&data[t[v].b];
    unsigned off=c->ndim ? s->nparam : 0;
    if(off+c->fields!=arity) return x;
    /* Constructor arguments in field order (skipping leading params if ndim>0). */
    Id fargs[FIELDS];
    for(unsigned i=0;i<c->fields;i++) fargs[i]=args[arity-1-off-i];
    unsigned nterm=c->fields-c->ndim;
    Id chosen=fn;
    for(unsigned i=ci+1;i<B;i++) chosen=t[chosen].a;
    Id result=t[chosen].b;
    unsigned lvls[FIELDS];
    unsigned motive_lvl=0;
    bool got_levels=false;
    for(unsigned i=0;i<nterm;i++) {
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
                Id index=dargs[s->nparam+m];
                if(g->nlevel) {
                    if(!got_levels) { extract_elim_levels(t[base].a,s,g,lvls,&motive_lvl); got_levels=true; }
                    index=subst_levels(index,g->levelatom,lvls,g->nlevel,d+1);
                }
                Id idx=subst_params_fields_under(index,i,eargs,s->nparam,fargs,k);
                ih=app(ih,idx);
            }
            Id recapp=k ? walk(arg,0,false,k,0) : arg;
            for(unsigned y=0;y<k;y++) recapp=app(recapp,var(k-1-y));
            ih=app(ih,recapp);
            for(unsigned y=0;y<k;y++) ih=node(LAM,0,ih);
            result=app(result,ih);
        }
    }
    if(c->ndim==1) result=node(AT,result,fargs[nterm]);
    else if(c->ndim>1) {
        Id coords=0;
        for(unsigned k=0;k<c->ndim;k++) coords=node(ENDS,fargs[nterm+k],coords);
        result=node(AT,result,coords);
    }
    return result;
}
