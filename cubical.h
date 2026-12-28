/* Cartesian cubical core: equation-only cofibration union-find over
   de Bruijn levels, DNF splitting, coe, and hcom with per-former
   computation rules (Type, Pi, Path/Ext, Cube, Record/RSort, closed
   Data). Uses fixed bounded storage; exceeding a limit fails closed. */
enum { MAX_DNF=64, COF_NODES=DEPTH+2, COF_POOL=4096, MAX_SYMS=256 };
typedef struct {
    bool active;
    unsigned env;                 /* de Bruijn context length equations refer to */
    uint16_t parent[COF_NODES];   /* 0=POINT(0), 1=POINT(1), 2+lvl=dim var at level lvl */
    uint64_t assumed[DEPTH/64];   /* assumed cofibration variables by de Bruijn level */
    uint64_t sym_assumed[MAX_SYMS/64]; /* assumed proposition symbols (closed under <=) */
} CofCtx;

static Id head(Id x,unsigned d);
_Static_assert(DEPTH % 64 == 0, "assumed-variable bitset needs whole words");
static CofCtx cur_cof;
static uint64_t sym_closure[MAX_SYMS][MAX_SYMS/64];
static unsigned sym_count;
static CofCtx cof_pool[COF_POOL];
static unsigned cof_used;
static Id nondim_id;

static CofCtx *cof_alloc(unsigned n) {
    if(n>COF_POOL-cof_used) fail("cofibration limit");
    CofCtx *p=cof_pool+cof_used;
    cof_used+=n;
    if(cof_used>metrics.peak_cof) metrics.peak_cof=cof_used;
    return p;
}
static void cof_init(CofCtx *c,unsigned env) {
    c->active=false;
    c->env=env;
    for(unsigned i=0;i<COF_NODES;i++) c->parent[i]=(uint16_t)i;
    for(unsigned i=0;i<DEPTH/64;i++) c->assumed[i]=0;
    for(unsigned i=0;i<MAX_SYMS/64;i++) c->sym_assumed[i]=0;
}
static void cof_assume_sym(CofCtx *c,unsigned id) {
    if(id>=MAX_SYMS) fail("symbol limit");
    for(unsigned i=0;i<MAX_SYMS/64;i++) c->sym_assumed[i] |= sym_closure[id][i];
    c->active=true;
}
static bool cof_is_sym_assumed(const CofCtx *c,unsigned id) {
    return id<MAX_SYMS && ((c->sym_assumed[id>>6]>>(id&63))&1ULL)!=0;
}
static void cof_assume_var(CofCtx *c,unsigned lvl) {
    if(lvl>=DEPTH) fail("cofibration limit");
    c->assumed[lvl>>6] |= (1ULL<<(lvl&63));
    c->active=true;
}
static bool cof_is_assumed(const CofCtx *c,unsigned lvl) {
    return lvl<DEPTH && ((c->assumed[lvl>>6]>>(lvl&63))&1ULL)!=0;
}
static unsigned cof_find(CofCtx *c,unsigned x) {
    while(c->parent[x]!=x) {
        c->parent[x]=c->parent[c->parent[x]];
        x=c->parent[x];
    }
    return x;
}
static bool cof_add_eq(CofCtx *c,unsigned a,unsigned b) {
    a=cof_find(c,a);
    b=cof_find(c,b);
    if(a==b) return true;
    if((a==0 && b==1) || (a==1 && b==0)) return false;
    if(a<b) c->parent[b]=(uint16_t)a;
    else c->parent[a]=(uint16_t)b;
    c->active=true;
    return true;
}
static bool dim_to_node(Id r,unsigned env,unsigned *out) {
    r=head(r,0);
    Term e=t[r];
    if(e.k==POINT && e.a<=1) { *out=e.a; return true; }
    if(e.k==VAR && e.a<env && !ctx[env-1-e.a]) {
        unsigned lvl=env-1-e.a;
        if(lvl>=DEPTH) return false;
        *out=2+lvl;
        return true;
    }
    return false;
}
static bool cof_dims_equal(CofCtx *c,Id a,Id b,unsigned env) {
    if(a==b) return true;
    a=head(a,0);
    b=head(b,0);
    if(a==b) return true;
    if(t[a].k==t[b].k && (t[a].k==POINT || t[a].k==VAR) && t[a].a==t[b].a) return true;
    if(!c || !c->active || c->env!=env) return false;
    unsigned na=0, nb=0;
    if(!dim_to_node(a,env,&na) || !dim_to_node(b,env,&nb)) return false;
    return cof_find(c,na)==cof_find(c,nb);
}
static bool cof_entails(CofCtx *c,Id phi,unsigned env) {
    phi=head(phi,0);
    Term e=t[phi];
    switch(e.k) {
    case COF_TOP: return true;
    case COF_BOT: return false;
    case COF_EQ: return cof_dims_equal(c,e.a,e.b,env);
    case COF_AND: return cof_entails(c,e.a,env) && cof_entails(c,e.b,env);
    case COF_OR: return cof_entails(c,e.a,env) || cof_entails(c,e.b,env);
    case SYM: return c && c->active && cof_is_sym_assumed(c,e.b);
    case VAR: {
        if(!c || !c->active || c->env!=env || e.a>=env) return false;
        return cof_is_assumed(c,env-1-e.a);
    }
    default: return false;
    }
}
/* Compute surviving consistent DNF clauses of phi under base. */
static unsigned cof_expand(CofCtx *base,Id phi,unsigned env,CofCtx *out,unsigned cap,unsigned d) {
    step(d);
    phi=head(phi,d+1);
    Term e=t[phi];
    if(e.k==COF_BOT) return 0;
    if(e.k==COF_TOP) {
        if(!cap) fail("cofibration limit");
        out[0]=*base;
        out[0].env=env;
        return 1;
    }
    if(e.k==COF_EQ) {
        unsigned na=0, nb=0;
        if(!dim_to_node(e.a,env,&na) || !dim_to_node(e.b,env,&nb)) fail("expected dimension");
        CofCtx tmp=*base;
        tmp.env=env;
        if(!cof_add_eq(&tmp,na,nb)) return 0;
        if(!cap) fail("cofibration limit");
        out[0]=tmp;
        return 1;
    }
    if(e.k==SYM) {
        if(!cap) fail("cofibration limit");
        CofCtx tmp=*base;
        tmp.env=env;
        cof_assume_sym(&tmp,e.b);
        out[0]=tmp;
        return 1;
    }
    if(e.k==VAR) {
        if(e.a>=env) fail("invalid cofibration");
        if(!cap) fail("cofibration limit");
        CofCtx tmp=*base;
        tmp.env=env;
        cof_assume_var(&tmp,env-1-e.a);
        out[0]=tmp;
        return 1;
    }
    if(e.k==COF_OR) {
        unsigned n1=cof_expand(base,e.a,env,out,cap,d+1);
        unsigned n2=cof_expand(base,e.b,env,out+n1,cap-n1,d+1);
        return n1+n2;
    }
    if(e.k==COF_AND) {
        unsigned mark=cof_used;
        CofCtx *left=cof_alloc(MAX_DNF);
        unsigned nl=cof_expand(base,e.a,env,left,MAX_DNF,d+1);
        cof_used=mark+nl;
        unsigned total=0;
        for(unsigned i=0;i<nl;i++) {
            unsigned nr=cof_expand(&left[i],e.b,env,out+total,cap-total,d+1);
            total+=nr;
        }
        cof_used=mark;
        return total;
    }
    fail("invalid cofibration");
}
/* Only shrink a completed pool reservation. Recursive OR branches still
   need the unused tail for their siblings, so they call cof_expand. */
static unsigned cof_dnf(CofCtx *base,Id phi,unsigned env,CofCtx *out,unsigned cap,unsigned d) {
    unsigned n=cof_expand(base,phi,env,out,cap,d);
    if(out+cap==cof_pool+cof_used) cof_used-=cap-n;
    return n;
}
static bool cof_implies(CofCtx *base,Id phi,Id psi,unsigned env,unsigned d) {
    unsigned mark=cof_used;
    CofCtx *clauses=cof_alloc(MAX_DNF);
    unsigned nc=cof_dnf(base,phi,env,clauses,MAX_DNF,d+1);
    bool ok=true;
    for(unsigned i=0;i<nc;i++) {
        if(!cof_entails(&clauses[i],psi,env)) { ok=false; break; }
    }
    cof_used=mark;
    return ok;
}
static bool cof_equiv(CofCtx *base,Id phi,Id psi,unsigned env,unsigned d) {
    return cof_implies(base,phi,psi,env,d) && cof_implies(base,psi,phi,env,d);
}
static CofCtx cof_push_env(unsigned env) {
    CofCtx saved=cur_cof;
    if(env<DEPTH) {
        cur_cof.parent[2+env]=(uint16_t)(2+env);
        cur_cof.assumed[env>>6] &= ~(1ULL<<(env&63));
    }
    cur_cof.env=env+1;
    return saved;
}
static Id make_coe(Id r,Id s,Id body,Id arg) {
    return node(COE,node(ENDS,r,s),node(ENDS,body,arg));
}
static Id make_fcoe(Id r,Id s,Id body,Id arg) {
    return node(FCOE,node(ENDS,r,s),node(ENDS,body,arg));
}
static Id make_tcoe(Id r,Id s,Id sort_line,Id idx,Id arg) {
    return node(TCOE,node(ENDS,r,s),node(ENDS,node(ENDS,sort_line,idx),arg));
}
static Id apply_sort_levels(Id sort,Data *sd,Id lvlchain) {
    (void)sd;
    return lvlchain ? node(LAPPLY,sort,lvlchain) : sort;
}
static Id move_to_0_at(Id x,unsigned idx,unsigned depth,unsigned d) {
    step(d);
    if(!x || !idx) return x;
    Term e=t[x];
    if(e.k==U || e.k>=POINT) return x;
    if((e.k==ROW || e.k==REC) && !e.a) return x;
    if(e.k==VAR) {
        if(e.a==idx+depth) return node(VAR,depth,0);
        if(e.a>=depth && e.a<idx+depth) return node(VAR,e.a+1,0);
        return x;
    }
    if(e.k==CUBE || e.k==PLAM) {
        Id b=move_to_0_at(e.b,idx,depth+e.a+1,d+1);
        return b==e.b ? x : copy_hint(node(e.k,e.a,b),x);
    }
    if(e.k==FIELD || e.k==PROJ) {
        Id v=move_to_0_at(e.a,idx,depth,d+1);
        return v==e.a ? x : node(e.k,v,e.b);
    }
    if(e.k==LAPPLY) {
        Id a=move_to_0_at(e.a,idx,depth,d+1), b=move_to_0_at(e.b,idx,depth,d+1);
        return a==e.a && b==e.b ? x : node(LAPPLY,a,b);
    }
    if(e.k==COE || e.k==FCOE) {
        Term rs=t[e.a], ba=t[e.b];
        Id r=move_to_0_at(rs.a,idx,depth,d+1), s=move_to_0_at(rs.b,idx,depth,d+1);
        Id A=move_to_0_at(ba.a,idx,depth+1,d+1), arg=move_to_0_at(ba.b,idx,depth,d+1);
        return (r==rs.a && s==rs.b && A==ba.a && arg==ba.b) ? x : copy_hint(node(e.k,node(ENDS,r,s),node(ENDS,A,arg)),x);
    }
    if(e.k==TCOE) {
        Term rs=t[e.a], sa=t[e.b], si=t[sa.a];
        Id r=move_to_0_at(rs.a,idx,depth,d+1), s=move_to_0_at(rs.b,idx,depth,d+1);
        Id sl=move_to_0_at(si.a,idx,depth+1,d+1), idxc=move_to_0_at(si.b,idx,depth,d+1), arg=move_to_0_at(sa.b,idx,depth,d+1);
        return (r==rs.a && s==rs.b && sl==si.a && idxc==si.b && arg==sa.b) ? x : copy_hint(node(TCOE,node(ENDS,r,s),node(ENDS,node(ENDS,sl,idxc),arg)),x);
    }
    if(e.k==HCOM || e.k==BOX || e.k==CAP) {
        Term rs=t[e.a], a_sc=t[e.b], sc=t[a_sc.b];
        Id r=move_to_0_at(rs.a,idx,depth,d+1), s=move_to_0_at(rs.b,idx,depth,d+1);
        Id ty=move_to_0_at(a_sc.a,idx,depth,d+1), sys=move_to_0_at(sc.a,idx,depth,d+1), cap=move_to_0_at(sc.b,idx,depth,d+1);
        return (r==rs.a && s==rs.b && ty==a_sc.a && sys==sc.a && cap==sc.b) ? x : node(e.k,node(ENDS,r,s),node(ENDS,ty,node(ENDS,sys,cap)));
    }
    if(e.k==BOX_SYS) {
        Term pbu=t[e.a], bu=t[pbu.b];
        Id phi=move_to_0_at(pbu.a,idx,depth,d+1), bl=move_to_0_at(bu.a,idx,depth+1,d+1), u=move_to_0_at(bu.b,idx,depth,d+1), rest=move_to_0_at(e.b,idx,depth,d+1);
        return (phi==pbu.a && bl==bu.a && u==bu.b && rest==e.b) ? x : copy_hint(node(BOX_SYS,node(ENDS,phi,node(ENDS,bl,u)),rest),x);
    }
    if(e.k==HCOM_SYS) {
        Term pb=t[e.a];
        Id phi=move_to_0_at(pb.a,idx,depth,d+1), body=move_to_0_at(pb.b,idx,depth+1,d+1), rest=move_to_0_at(e.b,idx,depth,d+1);
        return (phi==pb.a && body==pb.b && rest==e.b) ? x : copy_hint(node(HCOM_SYS,node(ENDS,phi,body),rest),x);
    }
    if(e.k==LAM && (e.a&3u)==DOM_PROOF) {
        Term pb=t[e.b];
        Id p=move_to_0_at(pb.a,idx,depth,d+1), b=move_to_0_at(pb.b,idx,depth+1,d+1);
        return (p==pb.a && b==pb.b) ? x : copy_hint(node(LAM,e.a,node(ENDS,p,b)),x);
    }
    Id a=(e.k==LAM) ? e.a : move_to_0_at(e.a,idx,depth+(e.k==PATH),d+1);
    Id b=move_to_0_at(e.b,idx,depth+(e.k==PI || e.k==LAM || e.k==LET || e.k==ROW),d+1);
    return a==e.a && b==e.b ? x : copy_hint(node(e.k,a,b),x);
}
static Id move_to_0(Id x,unsigned idx,unsigned d) {
    return move_to_0_at(x,idx,0,d);
}
/* Build mcoe r s (z. Δ[ps z]) e_in along a sort's index telescope.
   ps[] are over [z(0), env...]; e_in[] are over [env...]. */
static void mcoe_indices(Id r,Id s,Data *sd,Id *ps,Id *e_in,Id *e_out,unsigned *lvls,unsigned nl,unsigned d,uint16_t hint) {
    Id fillers[FIELDS];
    for(unsigned m=0;m<sd->nindex;m++) {
        Id ty=sd->indextype[m];
        if(nl) ty=subst_levels(ty,sd->levelatom,lvls,nl,d+1);
        Id lifted=walk(ty,sd->nparam+m,false,1,d+1);
        Id fline=subst_params_fields_under(lifted,m,ps,sd->nparam,fillers,0);
        e_out[m]=make_coe(r,s,fline,e_in[m]);
        node_hint[e_out[m]]=hint;
        Id r1=walk(r,0,false,1,d+1);
        fillers[m]=make_coe(r1,var(0),walk(fline,1,false,1,d+1),walk(e_in[m],0,false,1,d+1));
        node_hint[fillers[m]]=hint;
    }
}
/* Coerce a constructor c's fields from r to s along sort_line (z. X {lvls} ps(z)).
   Trailing ndim interval arguments are copied unchanged (non-fibrant). */
static Id coerce_ctor_fields(Id r,Id s,Id sort,Data *sd,Id lvlchain,Id *ps_z,Id ctor,Id *fargs,unsigned d,Id *fillers_out,uint16_t hint) {
    Data *c=&data[t[ctor].b];
    unsigned nf=c->fields;
    unsigned nterm=nf-c->ndim;
    unsigned lvls[FIELDS];
    unsigned nl=lvlchain ? collect_levels(lvlchain,lvls,FIELDS) : 0;
    Id cvals[FIELDS];
    for(unsigned f=0;f<nterm;f++) {
        Id fline=walk(c->domain[f],sd->nparam+f,false,1,d+1);
        if(nl) fline=subst_levels(fline,sd->levelatom,lvls,nl,d+1);
        fline=subst_params_fields_under(fline,f,ps_z,sd->nparam,fillers_out,0);
        cvals[f]=make_coe(r,s,fline,fargs[f]);
        node_hint[cvals[f]]=hint;
        Id r1=walk(r,0,false,1,d+1);
        fillers_out[f]=make_coe(r1,var(0),walk(fline,1,false,1,d+1),walk(fargs[f],0,false,1,d+1));
        node_hint[fillers_out[f]]=hint;
    }
    for(unsigned f=nterm;f<nf;f++) {
        cvals[f]=fargs[f];
        fillers_out[f]=walk(fargs[f],0,false,1,d+1);
    }
    Id res=ctor;
    if(c->ndim) {
        /* The application spine was peeled before field transport.
           Restore explicit universe arguments before uniform parameters
           so boundary reduction sees the same level instance. */
        if(lvlchain) res=node(LAPPLY,ctor,lvlchain);
        for(unsigned j=0;j<sd->nparam;j++) res=app(res,instantiate(ps_z[j],s));
    }
    for(unsigned f=0;f<nf;f++) res=app(res,cvals[f]);
    (void)sort;
    return res;
}
/* Build the applied sort head X {lvls} ps[0..nparam-1] idx[0..nindex-1]. */
static Id build_sort_app(Id sort,Data *sd,Id lvlchain,Id *ps,Id *idx) {
    Id h=apply_sort_levels(sort,sd,lvlchain);
    for(unsigned j=0;j<sd->nparam;j++) h=app(h,ps[j]);
    for(unsigned m=0;m<sd->nindex;m++) h=app(h,idx[m]);
    return h;
}
static Id make_hcom(Id r,Id s,Id ty,Id sys,Id cap) {
    return node(HCOM,node(ENDS,r,s),node(ENDS,ty,node(ENDS,sys,cap)));
}
static Id make_box(Id r,Id s,Id A,Id bsys,Id cap) {
    return node(BOX,node(ENDS,r,s),node(ENDS,A,node(ENDS,bsys,cap)));
}
static Id make_cap(Id r,Id s,Id A,Id sys,Id principal) {
    return node(CAP,node(ENDS,r,s),node(ENDS,A,node(ENDS,sys,principal)));
}
/* Swap de Bruijn binders base and base+1 in term x. */
static Id swap01(Id x,unsigned base,unsigned d) {
    step(d);
    if(!x) return 0;
    Term e=t[x];
    if(e.k==VAR) {
        if(e.a==base) return node(VAR,base+1,0);
        if(e.a==base+1) return node(VAR,base,0);
        return x;
    }
    if(e.k==COF_TOP || e.k==COF_BOT || e.k==SYM || e.k==U || e.k==POINT || e.k==INTERVAL || e.k==COF_TYPE || e.k==STAR || e.k==PRETYPE || e.k==SORT || e.k==RSORT || e.k==CTOR || e.k==PARAM || e.k==GLOBAL || e.k==SEALED || e.k==ELIM || e.k==LEVEL) return x;
    if((e.k==ROW || e.k==REC) && !e.a) return x;
    if(e.k==CUBE || e.k==PLAM) {
        Id b=swap01(e.b,base+e.a+1,d+1);
        return b==e.b ? x : node(e.k,e.a,b);
    }
    if(e.k==FIELD || e.k==PROJ) {
        Id a=swap01(e.a,base,d+1);
        return a==e.a ? x : node(e.k,a,e.b);
    }
    if(e.k==LAPPLY) {
        Id a=swap01(e.a,base,d+1);
        return a==e.a ? x : node(LAPPLY,a,e.b);
    }
    if(e.k==COE || e.k==FCOE) {
        Term rs=t[e.a], ba=t[e.b];
        Id r=swap01(rs.a,base,d+1), s=swap01(rs.b,base,d+1);
        Id A=swap01(ba.a,base+1,d+1), arg=swap01(ba.b,base,d+1);
        return (r==rs.a && s==rs.b && A==ba.a && arg==ba.b) ? x : node(e.k,node(ENDS,r,s),node(ENDS,A,arg));
    }
    if(e.k==TCOE) {
        Term rs=t[e.a], sa=t[e.b], si=t[sa.a];
        Id r=swap01(rs.a,base,d+1), s=swap01(rs.b,base,d+1);
        Id sl=swap01(si.a,base+1,d+1), idx=swap01(si.b,base,d+1), arg=swap01(sa.b,base,d+1);
        return (r==rs.a && s==rs.b && sl==si.a && idx==si.b && arg==sa.b) ? x : make_tcoe(r,s,sl,idx,arg);
    }
    if(e.k==HCOM || e.k==BOX || e.k==CAP) {
        Term rs=t[e.a], a_sc=t[e.b], sc=t[a_sc.b];
        Id r=swap01(rs.a,base,d+1), s=swap01(rs.b,base,d+1);
        Id ty=swap01(a_sc.a,base,d+1), sys=swap01(sc.a,base,d+1), cap=swap01(sc.b,base,d+1);
        return (r==rs.a && s==rs.b && ty==a_sc.a && sys==sc.a && cap==sc.b) ? x : node(e.k,node(ENDS,r,s),node(ENDS,ty,node(ENDS,sys,cap)));
    }
    if(e.k==BOX_SYS) {
        Term pbu=t[e.a], bu=t[pbu.b];
        Id phi=swap01(pbu.a,base,d+1), bl=swap01(bu.a,base+1,d+1), u=swap01(bu.b,base,d+1), rest=swap01(e.b,base,d+1);
        return (phi==pbu.a && bl==bu.a && u==bu.b && rest==e.b) ? x : copy_hint(node(BOX_SYS,node(ENDS,phi,node(ENDS,bl,u)),rest),x);
    }
    if(e.k==HCOM_SYS) {
        Term pb=t[e.a];
        Id phi=swap01(pb.a,base,d+1), body=swap01(pb.b,base+1,d+1), rest=swap01(e.b,base,d+1);
        return (phi==pb.a && body==pb.b && rest==e.b) ? x : copy_hint(node(HCOM_SYS,node(ENDS,phi,body),rest),x);
    }
    if(e.k==LAM && (e.a&3u)==DOM_PROOF) {
        Term pb=t[e.b];
        Id p=swap01(pb.a,base,d+1), b=swap01(pb.b,base+1,d+1);
        return (p==pb.a && b==pb.b) ? x : copy_hint(node(LAM,e.a,node(ENDS,p,b)),x);
    }
    Id a=(e.k==LAM) ? e.a : swap01(e.a,base+(e.k==PATH),d+1);
    Id b=swap01(e.b,base+(e.k==PI || e.k==LAM || e.k==LET || e.k==ROW),d+1);
    return (a==e.a && b==e.b) ? x : node(e.k,a,b);
}
/* Fast path for HU2 with distinct constant endpoints on both axes.
   Keep the established stable/dead-face normal forms. The general rule
   below handles variable endpoints and newly appearing target faces. */
static bool live_face(Id phi,unsigned d) {
    unsigned mark=cof_used;
    CofCtx *clauses=cof_alloc(MAX_DNF);
    unsigned n=cof_dnf(&cur_cof,phi,cur_cof.env,clauses,MAX_DNF,d+1);
    cof_used=mark;
    return n!=0;
}
static Id specialize_face(Id phi,Id at,unsigned d) {
    Id f=instantiate(phi,at);
    if(t[f].k==COF_AND) {
        Id a=t[f].a,b=t[f].b;
        if(cof_implies(&cur_cof,b,a,cur_cof.env,d+1)) return b;
        if(cof_implies(&cur_cof,a,b,cur_cof.env,d+1)) return a;
    }
    return f;
}
/* At tube coordinate v, move the value from k to v and back to j. */
static Id return_to_cap(Id j,Id k,Id line,Id value,Id hint,unsigned d) {
    Id line1=walk(line,1,false,1,d+1);
    Id v=copy_hint(make_coe(k,var(0),line1,walk(value,0,false,1,d+1)),hint);
    return copy_hint(make_coe(var(0),j,line1,v),hint);
}
static Id coe_composite_fixed(Id x,Id A,Id r,Id s,Id m,unsigned d) {
    Term jk=t[t[A].a], ty=t[t[A].b], sc=t[ty.b];
    Id j=jk.a,k=jk.b;
    if(t[ty.a].k!=U || t[j].k!=POINT || t[k].k!=POINT ||
       t[r].k!=POINT || t[s].k!=POINT || t[j].a==t[k].a || t[r].a==t[s].a) return x;
    Id ar=instantiate(sc.b,r),as=instantiate(sc.b,s);
    Id src=0,os=0,ps=0,hs=0,bs=0;
    Id *st=&src,*ot=&os,*pt=&ps,*ht=&hs,*bt=&bs;
    for(Id q=sc.a;q;q=t[q].b) {
        Term pb=t[t[q].a];
        Id fr=specialize_face(pb.a,r,d+1),fs=specialize_face(pb.a,s,d+1);
        if(live_face(fr,d+1)) {
            Id br=walk(pb.b,1,true,r,d+1);
            *st=copy_hint(node(HCOM_SYS,node(ENDS,fr,br),0),q);
            st=&t[*st].b;
            Id o=return_to_cap(j,k,br,m,q,d+1);
            *ot=copy_hint(node(HCOM_SYS,node(ENDS,fr,o),0),q);
            ot=&t[*ot].b;
        }
        if(!live_face(fs,d+1)) continue;
        Id axis=0;
        if(scan_vars_set(pb.a,0,&axis,1,d+1)) return x;
        Id bk=instantiate(pb.b,k);
        Id bsline=walk(pb.b,1,true,s,d+1);
        Id side=copy_hint(make_coe(r,s,bk,m),x);
        Id nx=copy_hint(make_coe(r,var(0),walk(bk,1,false,1,d+1),walk(m,0,false,1,d+1)),x);
        Id nj=copy_hint(make_coe(k,j,pb.b,nx),q);
        Id p=copy_hint(make_coe(var(0),s,walk(sc.b,1,false,1,d+1),nj),x);
        *pt=copy_hint(node(HCOM_SYS,node(ENDS,fs,p),0),x);
        pt=&t[*pt].b;
        Id h=return_to_cap(j,k,bsline,side,q,d+1);
        *ht=copy_hint(node(HCOM_SYS,node(ENDS,fs,h),0),q);
        ht=&t[*ht].b;
        *bt=copy_hint(node(BOX_SYS,node(ENDS,fs,node(ENDS,bsline,side)),0),q);
        bt=&t[*bt].b;
    }
    Id o=make_hcom(k,j,ar,os,make_cap(j,k,ar,src,m));
    Id p=make_hcom(r,s,as,ps,copy_hint(make_coe(r,s,sc.b,o),x));
    return make_box(j,k,as,bs,make_hcom(j,k,as,hs,p));
}
/* HU2 (theory-universe.md 16.2–16.3, pinned AnTT): quantify the fresh
   line dimension, keeping precisely the stable disjuncts. In particular
   x=x is top, not a face mentioning x; x=0 OR x=1 is not top. Under
   substitution the result remains equivalent to quantifying afterward.
   Return zero for an unrecognized expression rather than guess a face. */
static Id forall_line_expr(Id f,unsigned d) {
    step(d);
    f=head(f,d+1);
    Term e=t[f];
    if(e.k==COF_TOP || e.k==COF_BOT || e.k==SYM) return f;
    if(e.k==VAR) return e.a ? var(e.a-1) : 0;
    if(e.k==COF_EQ) {
        Id a=head(e.a,d+1), b=head(e.b,d+1);
        Term da=t[a], db=t[b];
        if((da.k!=VAR && da.k!=POINT) || (db.k!=VAR && db.k!=POINT)) return 0;
        bool ax=da.k==VAR && !da.a, bx=db.k==VAR && !db.a;
        if(ax && bx) return node(COF_TOP,0,0);
        if(ax || bx) return node(COF_BOT,0,0);
        return node(COF_EQ,walk(a,0,true,0,d+1),walk(b,0,true,0,d+1));
    }
    if(e.k==COF_AND || e.k==COF_OR) {
        Id a=forall_line_expr(e.a,d+1), b=forall_line_expr(e.b,d+1);
        if(!a || !b) return 0;
        if(e.k==COF_AND) {
            if(t[a].k==COF_BOT || t[b].k==COF_BOT) return node(COF_BOT,0,0);
            if(t[a].k==COF_TOP) return b;
            if(t[b].k==COF_TOP) return a;
        } else {
            if(t[a].k==COF_TOP || t[b].k==COF_TOP) return node(COF_TOP,0,0);
            if(t[a].k==COF_BOT) return b;
            if(t[b].k==COF_BOT) return a;
        }
        return node(e.k,a,b);
    }
    return 0;
}
static Id forall_line_face(Id f,unsigned d) {
    unsigned env=cur_cof.env;
    if(env>=DEPTH) return 0;
    Id old=ctx[env];
    ctx[env]=0;
    CofCtx saved=cof_push_env(env);
    Id out=forall_line_expr(f,d+1);
    cur_cof=saved;
    ctx[env]=old;
    return out;
}
/* Append one tube, retaining the source binder hint. The face is over
   the ambient context; the body adds the tube's dimension. */
static void hu2_tube(Id **tail,Id phi,Id body,Id hint) {
    Id q=copy_hint(node(HCOM_SYS,node(ENDS,phi,body),0),hint);
    **tail=q;
    *tail=&t[q].b;
}
/* O's tube at fresh v: B_r(k_r) -> B_r(v) -> B_r(j_r). */
static Id hu2_cap_tube(Id j,Id k,Id B,Id m,Id hint,unsigned d) {
    Id j1=walk(j,0,false,1,d+1), k1=walk(k,0,false,1,d+1);
    Id B1=walk(B,1,false,1,d+1);
    Id v=copy_hint(make_coe(k1,var(0),B1,walk(m,0,false,1,d+1)),hint);
    return copy_hint(make_coe(var(0),j1,B1,v),hint);
}
/* Q(z) in the target tube B. 'stable' contains N_i(s,v) on the
   universally true parts of every original tube. It is crucial to
   keep all those faces and the r=s compensation even when this target
   tube did not exist at the source. Dependent composition is expressed
   as hcom with every argument transported to B(z). */
static Id hu2_q(Id j,Id k,Id z,Id B,Id P,Id stable,Id diag,Id m,Id hint,unsigned d) {
    step(d);
    Id sys=0,*tail=&sys;
    Id z1=walk(z,0,false,1,d+1), B1=walk(B,1,false,1,d+1);
    for(Id q=stable;q;q=t[q].b) {
        Term pb=t[t[q].a];
        Id body=copy_hint(make_coe(var(0),z1,B1,pb.b),q);
        hu2_tube(&tail,pb.a,body,q);
    }
    if(diag) {
        Id n=copy_hint(make_coe(walk(k,0,false,1,d+1),var(0),B1,
                                 walk(m,0,false,1,d+1)),hint);
        Id body=copy_hint(make_coe(var(0),z1,B1,n),hint);
        hu2_tube(&tail,diag,body,hint);
    }
    return make_hcom(j,z,instantiate(B,z),sys,copy_hint(make_coe(j,z,B,P),hint));
}
/* General face-by-face construction of HU2. j,k,A are over Gamma,x;
   each tube's B is over Gamma,x,z. r,s,m and constructed O(j_r), P,
   Q(k_s), H and box are over Gamma. No new trusted judgments or
   extensional shortcuts: only existing coe/hcom/box/cap constructors. */
static Id coe_composite_general(Id x,Id A,Id r,Id s,Id m,unsigned d) {
    step(d);
    Term jk=t[t[A].a],ty=t[t[A].b],sc=t[ty.b];
    if(t[ty.a].k!=U || cur_cof.env>=DEPTH) return x;
    unsigned ignored=0,env=cur_cof.env;
    if(!dim_to_node(r,env,&ignored) || !dim_to_node(s,env,&ignored)) return x;
    Id j=jk.a,k=jk.b;
    {
        Id old=ctx[env];
        ctx[env]=0;
        CofCtx saved=cof_push_env(env);
        j=head(j,d+1); k=head(k,d+1);
        bool dims=dim_to_node(j,env+1,&ignored) && dim_to_node(k,env+1,&ignored);
        cur_cof=saved;
        ctx[env]=old;
        if(!dims) return x;
    }
    Id jr=instantiate(j,r),kr=instantiate(k,r);
    Id js=instantiate(j,s),ks=instantiate(k,s);
    Id ar=instantiate(sc.b,r),as=instantiate(sc.b,s);
    Id r1=walk(r,0,false,1,d+1),s1=walk(s,0,false,1,d+1);
    Id m1=walk(m,0,false,1,d+1),a1=walk(sc.b,1,false,1,d+1);
    Id endpoints=forall_line_face(node(COF_EQ,j,k),d+1);
    if(!endpoints) return x;
    Id diag=node(COF_EQ,r,s);
    if(!live_face(diag,d+1)) diag=0;
    Id src=0,os=0,ps=0,stable=0,hs=0,bs=0;
    Id *st=&src,*ot=&os,*pt=&ps,*nt=&stable,*ht=&hs,*bt=&bs;
    for(Id q=sc.a;q;q=t[q].b) {
        Term pb=t[t[q].a];
        Id fr=specialize_face(pb.a,r,d+1);
        if(live_face(fr,d+1)) {
            Id br=walk(pb.b,1,true,r,d+1);
            hu2_tube(&st,fr,br,q);
            hu2_tube(&ot,fr,hu2_cap_tube(jr,kr,br,m,q,d+1),q);
        }
        Id all=forall_line_face(pb.a,d+1);
        if(!all) return x;
        if(!live_face(all,d+1)) continue;
        /* B(x)(k(x)), then N(x,j(x)) supplies P's stable tube. */
        Id bk=instantiate(pb.b,k);
        Id nx=copy_hint(make_coe(r1,var(0),walk(bk,1,false,1,d+1),m1),x);
        Id nj=copy_hint(make_coe(k,j,pb.b,nx),q);
        hu2_tube(&pt,all,copy_hint(make_coe(var(0),s1,a1,nj),x),q);
        /* N(s,v) for Q, specialized in x only. */
        Id bsline=walk(pb.b,1,true,s,d+1);
        Id ns=copy_hint(make_coe(r,s,bk,m),x);
        Id nsv=copy_hint(make_coe(walk(ks,0,false,1,d+1),var(0),
                                walk(bsline,1,false,1,d+1),walk(ns,0,false,1,d+1)),q);
        hu2_tube(&nt,all,nsv,q);
    }
    if(live_face(endpoints,d+1)) {
        /* The two composite ends agree throughout the line. */
        Id body=copy_hint(make_coe(r1,var(0),a1,m1),x);
        hu2_tube(&pt,endpoints,copy_hint(make_coe(var(0),s1,a1,body),x),x);
    }
    Id cap=make_cap(jr,kr,ar,src,m);
    Id o=make_hcom(kr,jr,ar,os,cap);
    Id p=make_hcom(r,s,as,ps,copy_hint(make_coe(r,s,sc.b,o),x));
    for(Id q=sc.a;q;q=t[q].b) {
        Term pb=t[t[q].a];
        Id fs=specialize_face(pb.a,s,d+1);
        if(!live_face(fs,d+1)) continue;
        Id B=walk(pb.b,1,true,s,d+1);
        Id Q=hu2_q(js,ks,ks,B,p,stable,diag,m,q,d+1);
        *bt=copy_hint(node(BOX_SYS,node(ENDS,fs,node(ENDS,B,Q)),0),q);
        bt=&t[*bt].b;
        /* H's phi(s) tube uses Q(v), computed in Gamma,v. */
        Id js1=walk(js,0,false,1,d+1),ks1=walk(ks,0,false,1,d+1);
        Id B1=walk(B,1,false,1,d+1);
        Id Qv=hu2_q(js1,ks1,var(0),B1,walk(p,0,false,1,d+1),
                    walk(stable,0,false,1,d+1),diag ? walk(diag,0,false,1,d+1) : 0,m1,q,d+1);
        hu2_tube(&ht,fs,copy_hint(make_coe(var(0),js1,B1,Qv),q),q);
    }
    if(diag) {
        /* r=s restores the source's own O(v); omitting this tube
           would lose the identity extent of dependent coercion. */
        Id ov=make_hcom(walk(kr,0,false,1,d+1),var(0),walk(ar,0,false,1,d+1),
                        walk(os,0,false,1,d+1),walk(cap,0,false,1,d+1));
        hu2_tube(&ht,diag,ov,x);
    }
    return make_box(js,ks,as,bs,make_hcom(js,ks,as,hs,p));
}
static Id coe_composite(Id x,Id A,Id r,Id s,Id m,unsigned d) {
    Id fixed=coe_composite_fixed(x,A,r,s,m,d+1);
    return fixed!=x ? fixed : coe_composite_general(x,A,r,s,m,d+1);
}
/* Reduce coe r s (z. A) arg when r == s or A has a canonical head former. */
static Id reduce_coe(Id x,unsigned d) {
    step(d);
    Term rs=t[t[x].a], ba=t[t[x].b];
    Id r=rs.a, s=rs.b, line=ba.a, arg=ba.b;
    if(cof_dims_equal(&cur_cof,r,s,cur_cof.env)) return arg;
    Id saved_ctx_z=cur_cof.env<DEPTH ? ctx[cur_cof.env] : 0;
    unsigned zenv=cur_cof.env;
    if(zenv<DEPTH) ctx[zenv]=0;
    CofCtx saved=cof_push_env(zenv);
    Id A=head(line,d+1);
    /* Restrict extension lines while the fresh coordinate is in scope. */
    if(t[A].k==AT) A=head_ep(A,zenv+1,d+1);
    cur_cof=saved;
    if(zenv<DEPTH) ctx[zenv]=saved_ctx_z;
    Term e=t[A];
    if(e.k==U) return arg;
    if(e.k==HCOM) return coe_composite(x,A,r,s,arg,d+1);
    if(e.k==SORT || (e.k==APP || e.k==LAPPLY)) {
        Id largs[2*FIELDS], lhead=0, lvlchain=0;
        unsigned ln=appl_args(A,largs,2*FIELDS,&lhead,&lvlchain);
        if(t[lhead].k==SORT) {
            Data *sd=&data[t[lhead].b];
            if(ln!=sd->nparam+sd->nindex) return x;
            /* Closed declaration: no params and no indices on any sibling sort. */
            bool closed=!sd->nparam && !sd->nindex;
            if(closed) {
                MutualGroup *g=&groups[sd->group_id-1];
                for(unsigned i=0;i<g->nsorts;i++)
                    if(data[g->sorts[i]].nparam || data[g->sorts[i]].nindex) { closed=false; break; }
            }
            if(closed) return arg;
            /* Build sort_line (params only) and idx_r = e(r). */
            Id sort_line=apply_sort_levels(lhead,sd,lvlchain);
            for(unsigned j=0;j<sd->nparam;j++) sort_line=app(sort_line,largs[j]);
            if(!sd->nindex) {
                /* Empty index telescope: tcoe is coe. Reduce on fhcom or constructor. */
                Id v=head(arg,d+1), cargs_rev[FIELDS];
                if(t[v].k==HCOM && !is_plain_group(&groups[sd->group_id-1])) {
                    /* CH Fig. 8 / Lemma 6.7: coe pushes through fhcom componentwise. */
                    Term hrs=t[t[v].a], ha_sc=t[t[v].b], hsc=t[ha_sc.b];
                    Id ps_s[FIELDS];
                    for(unsigned j=0;j<sd->nparam;j++) ps_s[j]=instantiate(largs[j],s);
                    Id out_ty=build_sort_app(lhead,sd,lvlchain,ps_s,NULL);
                    Id line_1=walk(line,1,false,1,d+1);
                    Id r1=walk(r,0,false,1,d+1), s1=walk(s,0,false,1,d+1);
                    Id ncap=copy_hint(make_coe(r,s,line,hsc.b),x);
                    Id nsys=0, *ntail=&nsys;
                    for(Id cur=hsc.a;cur;cur=t[cur].b) {
                        Term pb=t[t[cur].a];
                        Id tb=copy_hint(make_coe(r1,s1,line_1,pb.b),x);
                        *ntail=copy_hint(node(HCOM_SYS,node(ENDS,pb.a,tb),0),cur);
                        ntail=&t[*ntail].b;
                    }
                    return make_hcom(hrs.a,hrs.b,out_ty,nsys,ncap);
                }
                unsigned arity=0;
                while(t[v].k==APP) {
                    if(arity>=FIELDS) return x;
                    cargs_rev[arity++]=t[v].b;
                    v=t[v].a;
                }
                Id clvl=0;
                if(t[v].k==LAPPLY) { clvl=t[v].b; v=t[v].a; }
                if(t[v].k!=CTOR) return x;
                MutualGroup *g=&groups[sd->group_id-1];
                bool ours=false;
                for(unsigned j=0;j<g->nctors;j++)
                    if(g->ctors[j]==t[v].b && g->ctor_owner[j]==sd->sort_pos) { ours=true; break; }
                Data *c=&data[t[v].b];
                unsigned off=c->ndim ? sd->nparam : 0;
                if(!ours || off+c->fields!=arity) return x;
                Id fargs[FIELDS], fillers[FIELDS];
                for(unsigned i=0;i<c->fields;i++) fargs[i]=cargs_rev[arity-1-off-i];
                Id use_lvl=clvl ? clvl : lvlchain;
                unsigned clvls[FIELDS];
                unsigned nclv=use_lvl ? collect_levels(use_lvl,clvls,FIELDS) : 0;
                Id rebuilt=coerce_ctor_fields(r,s,lhead,sd,use_lvl,largs,v,fargs,d,fillers,node_hint[x]);
                if(!c->boundary) return rebuilt;
                /* CH Lemma 6.17: backward fhcom s r correction along original faces. */
                Id ps_s[FIELDS];
                for(unsigned j=0;j<sd->nparam;j++) ps_s[j]=instantiate(largs[j],s);
                Id out_ty=build_sort_app(lhead,sd,lvlchain,ps_s,NULL);
                Id line_1=walk(line,1,false,1,d+1);
                Id s1=walk(s,0,false,1,d+1);
                Id csys=0, *ctail=&csys;
                for(Id cur=c->boundary;cur;cur=t[cur].b) {
                    Term pb=t[t[cur].a];
                    Id phi_sub=subst_params_fields(pb.a,c->fields,largs,sd->nparam,fargs);
                    Id m_z=subst_params_fields(pb.b,c->fields,largs,sd->nparam,fillers);
                    if(nclv) m_z=subst_levels(m_z,sd->levelatom,clvls,nclv,d+1);
                    Id tb=copy_hint(make_coe(var(0),s1,line_1,m_z),x);
                    Id hsn=node(HCOM_SYS,node(ENDS,phi_sub,tb),0);
                    node_hint[hsn]=0xFFFDu;
                    *ctail=hsn;
                    ctail=&t[*ctail].b;
                }
                return make_hcom(s,r,out_ty,csys,rebuilt);
            }
            /* Indexed family (CH Fig. 8):
               coe r s (z. X ps(z) e(z)) v ->
               fcoe r s (z. X ps(s) (mcoe z s (z'. Δ[ps z']) (e z))) (tcoe r s (z. X ps(z)) <e r> v) */
            Id ps_s[FIELDS], idx_r[FIELDS], idx_z[FIELDS];
            for(unsigned j=0;j<sd->nparam;j++) ps_s[j]=instantiate(largs[j],s);
            for(unsigned m=0;m<sd->nindex;m++) {
                idx_r[m]=instantiate(largs[sd->nparam+m],r);
                idx_z[m]=largs[sd->nparam+m];
            }
            /* Outer fcoe line binds z at var(0); inner mcoe uses z' at var(0). */
            Id ps_z1[FIELDS], idx_out[FIELDS];
            for(unsigned j=0;j<sd->nparam;j++) ps_z1[j]=walk(largs[j],1,false,1,d+1);
            Id s1=walk(s,0,false,1,d+1);
            unsigned lvls[FIELDS];
            unsigned nl=lvlchain ? collect_levels(lvlchain,lvls,FIELDS) : 0;
            mcoe_indices(var(0),s1,sd,ps_z1,idx_z,idx_out,lvls,nl,d+1,node_hint[x]);
            Id ps_s1[FIELDS];
            for(unsigned j=0;j<sd->nparam;j++) ps_s1[j]=walk(ps_s[j],0,false,1,d+1);
            Id fcoe_line=build_sort_app(lhead,sd,lvlchain,ps_s1,idx_out);
            Id idx_chain=0;
            for(unsigned m=sd->nindex;m;m--) idx_chain=node(ENDS,idx_r[m-1],idx_chain);
            Id tc=make_tcoe(r,s,sort_line,idx_chain,arg);
            node_hint[tc]=node_hint[x];
            Id fc=make_fcoe(r,s,fcoe_line,tc);
            node_hint[fc]=node_hint[x];
            return fc;
        }
    }
    if(e.k==PI && !is_ext_sort(t[e.a].k)) {
        Id dom=e.a, cod=e.b;
        Id r1=walk(r,0,false,1,d+1), s1=walk(s,0,false,1,d+1);
        Id arg1=walk(arg,0,false,1,d+1);
        Id dom_under_x=walk(dom,1,false,1,d+1);
        Id applied_arg=make_coe(s1,r1,dom_under_x,var(0));
        Id call=app(arg1,applied_arg);
        Id dom_under_xz=walk(dom_under_x,1,false,1,d+1);
        Id s2=walk(s1,0,false,1,d+1);
        Id x_to_z=make_coe(s2,var(0),dom_under_xz,var(1));
        Id cod_under_z=walk(cod,2,false,1,d+1);
        Id cod_line=instantiate(cod_under_z,x_to_z);
        uint16_t lh=node_hint[A];
        Id lam=node(LAM,(lh && lh<0xFFFEu) ? 4u*lh : 0,make_coe(r1,s1,cod_line,call));
        if(!lh) node_hint[lam]=0xFFFFu;
        return lam;
    }
    if(e.k==PATH) {
        Id fam=e.a;
        Term ends=t[e.b];
        Id r1=walk(r,0,false,1,d+1), s1=walk(s,0,false,1,d+1);
        Id arg1=walk(arg,0,false,1,d+1);
        Id fam_s=walk(fam,1,true,s,d+1);
        Id sys=0;
        for(unsigned side=2;side--;) {
            Id end=side ? ends.b : ends.a;
            if(!end) continue;
            Id end_body=walk(end,1,false,1,d+1);
            Id fam_end=walk(fam,0,true,node(POINT,side,0),d+1);
            Id fam_end_line=walk(fam_end,1,false,2,d+1);
            Id s2=walk(s1,0,false,1,d+1);
            Id face_body=make_coe(var(0),s2,fam_end_line,end_body);
            node_hint[face_body]=node_hint[x] ? node_hint[x] : 0xFFFEu;
            Id phi=node(COF_EQ,var(0),node(POINT,side,0));
            sys=copy_hint(node(HCOM_SYS,node(ENDS,phi,face_body),sys),x);
        }
        Id cap_line=swap01(fam,0,d+1);
        Id cap_body=make_coe(r1,s1,cap_line,node(AT,arg1,var(0)));
        node_hint[cap_body]=node_hint[x] ? node_hint[x] : 0xFFFEu;
        /* Decide from the original boundary, before any restriction. */
        Id pl=node(PLAM,0,sys ? make_hcom(r1,s1,fam_s,sys,cap_body) : cap_body);
        node_hint[pl]=0xFFFFu;
        return pl;
    }
    if(e.k==CUBE) {
        unsigned arity=e.a+1;
        Id cbody=t[e.b].a, csys=t[e.b].b;
        Id r_a=walk(r,0,false,arity,d+1), s_a=walk(s,0,false,arity,d+1);
        Id arg_a=walk(arg,0,false,arity,d+1);
        Id coords=0;
        if(arity==1) coords=var(0);
        else for(unsigned k=arity;k;k--) coords=node(ENDS,var(k-1),coords);
        Id cap_line=move_to_0(cbody,arity,d+1);
        Id cap_coe=make_coe(r_a,s_a,cap_line,node(AT,arg_a,coords));
        if(!csys) return node(PLAM,e.a,cap_coe);
        Id A_s=walk(cbody,arity,true,s,d+1);
        Id cap_line_1=walk(cap_line,1,false,1,d+1);
        Id s_a1=walk(s_a,0,false,1,d+1);
        Id nsys=0, *tail=&nsys;
        for(Id cur=csys;cur && t[cur].k==SYS && t[cur].a;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            Id phi_s=walk(pb.a,arity,true,s,d+1);
            Id u_body=move_to_0(pb.b,arity,d+1);
            Id tb=make_coe(var(0),s_a1,cap_line_1,u_body);
            node_hint[tb]=0xFFFEu;
            Id hsn=node(HCOM_SYS,node(ENDS,phi_s,tb),0);
            node_hint[hsn]=0xFFFFu;
            *tail=hsn;
            tail=&t[*tail].b;
        }
        node_hint[cap_coe]=node_hint[x] ? node_hint[x] : 0xFFFEu;
        Id pl=node(PLAM,e.a,make_hcom(r_a,s_a,A_s,nsys,cap_coe));
        node_hint[pl]=0xFFFFu;
        return pl;
    }
    if(e.k==VTYPE) {
        Term vra=t[e.a], vbe=t[e.b];
        Id r_v=vra.a, vA=vra.b, vB=vbe.a, ve=vbe.b;
        CofCtx sv=cof_push_env(cur_cof.env);
        Id r_vh=head(r_v,d+1);
        cur_cof=sv;
        Id vA_r=instantiate(vA,r), vB_r=instantiate(vB,r), ve_r=instantiate(ve,r);
        Id vA_s=instantiate(vA,s), vB_s=instantiate(vB,s), ve_s=instantiate(ve,s);
        Id r_v_r=instantiate(r_vh,r), r_v_s=instantiate(r_vh,s);
        if(t[r_vh].k==VAR && r_vh && t[r_vh].a==0) {
            /* Along: coe r s (x. V x A B e) u (universe.md, redtt Val.ml:738-819). */
            Id vp=make_vproj(r,vA_r,vB_r,ve_r,arg);
            Id N=make_coe(r,s,vB,vp);
            Id vA_0=instantiate(vA,node(POINT,0,0));
            Id vB_0=instantiate(vB,node(POINT,0,0));
            Id ve_0=instantiate(ve,node(POINT,0,0));
            Id ef=node(PROJ,ve_0,prim_label_0);
            Id esnd=node(PROJ,ve_0,prim_label_1);
            /* Use level 0 placeholder? No: infer level from B_0? Fiber/Equiv uses level from e's type?
               Actually Fiber is transparent once unfolded: (a : A_0) x Path B_0 (e_0.0 a) N! */
            Id frow=node(ROW,node(FIELD,vA_0,prim_label_0),
                node(ROW,node(FIELD,node(PATH,walk(vB_0,0,false,2,d+1),node(ENDS,app(walk(ef,0,false,1,d+1),var(0)),walk(N,0,false,1,d+1))),prim_label_1),
                node(ROW,0,0)));
            Id C=app(esnd,N);
            Id C0=node(PROJ,C,prim_label_0), C1=node(PROJ,C,prim_label_1);
            Id pair_uN=node(REC,node(FIELD,arg,prim_label_0),node(REC,node(FIELD,node(PLAM,0,walk(N,0,false,1,d+1)),prim_label_1),node(REC,0,0)));
            Id osys=node(HCOM_SYS,node(ENDS,node(COF_EQ,r,node(POINT,0,0)),node(AT,app(walk(C1,0,false,1,d+1),walk(pair_uN,0,false,1,d+1)),var(0))),
                node(HCOM_SYS,node(ENDS,node(COF_EQ,r,node(POINT,1,0)),walk(C0,0,false,1,d+1)),0));
            Id O=make_hcom(node(POINT,1,0),node(POINT,0,0),frow,osys,C0);
            Id O0=node(PROJ,O,prim_label_0), O1=node(PROJ,O,prim_label_1);
            Id N1=walk(N,0,false,1,d+1);
            Id psys=node(HCOM_SYS,node(ENDS,node(COF_EQ,r,node(POINT,0,0)),N1),
                node(HCOM_SYS,node(ENDS,node(COF_EQ,r,s),N1),
                node(HCOM_SYS,node(ENDS,node(COF_EQ,s,node(POINT,0,0)),node(AT,walk(O1,0,false,1,d+1),var(0))),0)));
            Id P=make_hcom(node(POINT,1,0),s,vB_s,psys,N);
            return make_vin(s,vA_s,vB_s,ve_s,O0,P);
        }
        /* Across: r_v does not depend on z. */
        Id zero=0;
        if(!scan_vars_set(r_vh,0,&zero,1,0)) {
            Id r1=walk(r,0,false,1,d+1), s1=walk(s,0,false,1,d+1);
            Id arg1=walk(arg,0,false,1,d+1);
            Id vA_z=walk(vA,1,false,1,d+1), vB_z=walk(vB,1,false,1,d+1);
            Id c_r_z_A=make_coe(r1,var(0),vA_z,arg1);
            Id t0=make_coe(var(0),s1,vB_z,app(node(PROJ,ve,prim_label_0),c_r_z_A));
            Id c_r_z_B=make_coe(r1,var(0),vB_z,arg1);
            Id t1=make_coe(var(0),s1,vB_z,c_r_z_B);
            Id hsys=node(HCOM_SYS,node(ENDS,node(COF_EQ,r_v_s,node(POINT,0,0)),t0),
                node(HCOM_SYS,node(ENDS,node(COF_EQ,r_v_s,node(POINT,1,0)),t1),0));
            Id cap_v=make_coe(r,s,vB,make_vproj(r_v_r,vA_r,vB_r,ve_r,arg));
            Id u_out=make_coe(r,s,vA,arg);
            Id v_out=make_hcom(r,s,vB_s,hsys,cap_v);
            return make_vin(r_v_s,vA_s,vB_s,ve_s,u_out,v_out);
        }
        return x;
    }
    if(e.k==ROW || e.k==RSORT || e.k==APP || e.k==LAPPLY) {
        Id row=e.k==ROW ? A : instantiate_record(A);
        if(!row || t[row].k!=ROW) return x;
        if(!t[row].a) return node(REC,0,0);
        Id root=node(REC,0,0), end=root;
        unsigned nf=0;
        Id fvals[FIELDS];
        for(Id cur=row;t[cur].a;cur=t[cur].b) {
            if(nf>=FIELDS) return x;
            Term fld=t[t[cur].a];
            Id fline=fld.a;
            for(unsigned j=0;j<nf;j++)
                fline=walk(fline,nf-1-j,true,fvals[j],d+1);
            Id proj=node(PROJ,arg,fld.b);
            Id val=make_coe(r,s,fline,proj);
            Id fline_z=walk(fline,1,false,1,d+1);
            Id r_z=walk(r,0,false,1,d+1);
            Id proj_z=walk(proj,0,false,1,d+1);
            fvals[nf++]=make_coe(r_z,var(0),fline_z,proj_z);
            t[end].a=node(FIELD,val,fld.b);
            t[end].b=node(REC,0,0);
            end=t[end].b;
        }
        return root;
    }
    return x;
}
/* Reduce fcoe r s (z. X ps e(z)) arg: steps on r==s or empty index telescope. */
static Id reduce_fcoe(Id x,unsigned d) {
    step(d);
    Term rs=t[t[x].a], ba=t[t[x].b];
    Id r=rs.a, s=rs.b, line=ba.a, arg=ba.b;
    if(cof_dims_equal(&cur_cof,r,s,cur_cof.env)) return arg;
    Id largs[2*FIELDS], lhead=0, lvlchain=0;
    appl_args(line,largs,2*FIELDS,&lhead,&lvlchain);
    if(t[lhead].k==SORT && !data[t[lhead].b].nindex) return arg;
    return x;
}
/* Reduce tcoe r s (z. X ps(z)) <e> arg (CH Fig. 8). */
static Id reduce_tcoe(Id x,unsigned d) {
    step(d);
    Term rs=t[t[x].a], sa=t[t[x].b], si=t[sa.a];
    Id r=rs.a, s=rs.b, sort_line=si.a, idx_chain=si.b, arg=sa.b;
    (void)idx_chain;
    if(cof_dims_equal(&cur_cof,r,s,cur_cof.env)) return arg;
    Id pargs[FIELDS], lhead=0, lvlchain=0;
    unsigned np=appl_args(sort_line,pargs,FIELDS,&lhead,&lvlchain);
    if(t[lhead].k!=SORT) return x;
    Data *sd=&data[t[lhead].b];
    if(np!=sd->nparam) return x;
    Id v=head(arg,d+1);
    if(t[v].k==HCOM) {
        Term urs=t[t[v].a], a_sc=t[t[v].b], sc=t[a_sc.b];
        Id u=urs.a, w=urs.b, sys=sc.a, cap=sc.b;
        Id e_in[FIELDS], e_out[FIELDS], ps_s[FIELDS];
        unsigned ni=0;
        for(Id cur=idx_chain;cur;cur=t[cur].b) {
            if(t[cur].k!=ENDS || ni>=FIELDS) return x;
            e_in[ni++]=t[cur].a;
        }
        if(ni!=sd->nindex) return x;
        for(unsigned j=0;j<sd->nparam;j++) ps_s[j]=instantiate(pargs[j],s);
        unsigned lvls[FIELDS];
        unsigned nl=lvlchain ? collect_levels(lvlchain,lvls,FIELDS) : 0;
        mcoe_indices(r,s,sd,pargs,e_in,e_out,lvls,nl,d+1,node_hint[x]);
        Id out_ty=build_sort_app(lhead,sd,lvlchain,ps_s,e_out);
        Id r1=walk(r,0,false,1,d+1), s1=walk(s,0,false,1,d+1);
        Id sl1=walk(sort_line,1,false,1,d+1), idx1=walk(idx_chain,0,false,1,d+1);
        Id nsys=0, *tail=&nsys;
        for(Id cur=sys;cur;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            Id tc=make_tcoe(r1,s1,sl1,idx1,pb.b);
            node_hint[tc]=node_hint[x];
            *tail=copy_hint(node(HCOM_SYS,node(ENDS,pb.a,tc),0),cur);
            tail=&t[*tail].b;
        }
        Id ncap=make_tcoe(r,s,sort_line,idx_chain,cap);
        node_hint[ncap]=node_hint[x];
        return make_hcom(u,w,out_ty,nsys,ncap);
    }
    if(t[v].k==FCOE) {
        Term urs=t[t[v].a], uba=t[t[v].b];
        Id u=urs.a, w=urs.b, fline=uba.a, inner=uba.b;
        Id fargs[2*FIELDS], fh=0, flev=0;
        unsigned fn=appl_args(fline,fargs,2*FIELDS,&fh,&flev);
        if(fn!=sd->nparam+sd->nindex) return x;
        /* fargs[nparam..] are over [y(0), env...]. Move z to inner binder 0. */
        Id ps_z1[FIELDS], idx_in[FIELDS], idx_out[FIELDS];
        for(unsigned j=0;j<sd->nparam;j++) ps_z1[j]=walk(pargs[j],1,false,1,d+1);
        for(unsigned m=0;m<sd->nindex;m++) idx_in[m]=fargs[sd->nparam+m];
        Id r1=walk(r,0,false,1,d+1), s1=walk(s,0,false,1,d+1);
        unsigned lvls[FIELDS];
        unsigned nl=lvlchain ? collect_levels(lvlchain,lvls,FIELDS) : 0;
        mcoe_indices(r1,s1,sd,ps_z1,idx_in,idx_out,lvls,nl,d+1,node_hint[x]);
        Id ps_s1[FIELDS];
        for(unsigned j=0;j<sd->nparam;j++) ps_s1[j]=walk(instantiate(pargs[j],s),0,false,1,d+1);
        Id nfline=build_sort_app(lhead,sd,lvlchain,ps_s1,idx_out);
        Id nidx=0;
        for(unsigned m=sd->nindex;m;m--) nidx=node(ENDS,instantiate(idx_in[m-1],u),nidx);
        Id tc=make_tcoe(r,s,sort_line,nidx,inner);
        node_hint[tc]=node_hint[x];
        Id fc=make_fcoe(u,w,nfline,tc);
        node_hint[fc]=node_hint[v];
        return fc;
    }
    Id cargs_rev[FIELDS];
    unsigned arity=0;
    while(t[v].k==APP) {
        if(arity>=FIELDS) return x;
        cargs_rev[arity++]=t[v].b;
        v=t[v].a;
    }
    Id clvl=0;
    if(t[v].k==LAPPLY) { clvl=t[v].b; v=t[v].a; }
    if(t[v].k!=CTOR) {
        if(!sd->nindex) return make_coe(r,s,sort_line,arg);
        return x;
    }
    MutualGroup *g=&groups[sd->group_id-1];
    bool ours=false;
    for(unsigned j=0;j<g->nctors;j++)
        if(g->ctors[j]==t[v].b && g->ctor_owner[j]==sd->sort_pos) { ours=true; break; }
    Data *c=&data[t[v].b];
    unsigned off=c->ndim ? sd->nparam : 0;
    if(!ours || off+c->fields!=arity) return x;
    Id fargs[FIELDS], fillers[FIELDS];
    for(unsigned i=0;i<c->fields;i++) fargs[i]=cargs_rev[arity-1-off-i];
    Id use_lvl=clvl ? clvl : lvlchain;
    Id rebuilt=coerce_ctor_fields(r,s,lhead,sd,use_lvl,pargs,v,fargs,d,fillers,node_hint[x]);
    if(!sd->nindex) return rebuilt;
    /* L(z) = mcoe z s (z'. Δ[ps z']) J[x^z] */
    Id rargs[2*FIELDS], rhead=0;
    appl_args(c->result,rargs,2*FIELDS,&rhead,NULL);
    unsigned lvls[FIELDS];
    unsigned nl=use_lvl ? collect_levels(use_lvl,lvls,FIELDS) : 0;
    Id Jz[FIELDS], ps_z1[FIELDS], L_out[FIELDS], ps_s1[FIELDS];
    for(unsigned j=0;j<sd->nparam;j++) {
        ps_z1[j]=walk(pargs[j],1,false,1,d+1);
        ps_s1[j]=walk(instantiate(pargs[j],s),0,false,1,d+1);
    }
    for(unsigned m=0;m<sd->nindex;m++) {
        Id jraw=walk(rargs[sd->nparam+m],sd->nparam+c->fields,false,1,d+1);
        if(nl) jraw=subst_levels(jraw,sd->levelatom,lvls,nl,d+1);
        Jz[m]=subst_params_fields_under(jraw,c->fields,pargs,sd->nparam,fillers,0);
    }
    Id s1=walk(s,0,false,1,d+1);
    mcoe_indices(var(0),s1,sd,ps_z1,Jz,L_out,lvls,nl,d+1,node_hint[x]);
    Id fcoe_line=build_sort_app(lhead,sd,lvlchain,ps_s1,L_out);
    Id fc=make_fcoe(s,r,fcoe_line,rebuilt);
    node_hint[fc]=node_hint[x];
    if(!c->boundary) return fc;
    /* CH Fig. 8 rule 4 (indexed path constructor with boundary). */
    Id ps_s[FIELDS], L_r[FIELDS];
    for(unsigned j=0;j<sd->nparam;j++) ps_s[j]=instantiate(pargs[j],s);
    for(unsigned m=0;m<sd->nindex;m++) L_r[m]=instantiate(L_out[m],r);
    Id out_ty=build_sort_app(lhead,sd,lvlchain,ps_s,L_r);
    Id r1=walk(r,0,false,1,d+1);
    Id fcoe_line_1=walk(fcoe_line,1,false,1,d+1);
    Id sort_line_1=walk(sort_line,1,false,1,d+1);
    Id csys=0, *ctail=&csys;
    for(Id cur=c->boundary;cur;cur=t[cur].b) {
        Term pb=t[t[cur].a];
        Id phi_sub=subst_params_fields(pb.a,c->fields,pargs,sd->nparam,fargs);
        Id m_y=subst_params_fields(pb.b,c->fields,pargs,sd->nparam,fillers);
        if(nl) m_y=subst_levels(m_y,sd->levelatom,lvls,nl,d+1);
        Id jy_chain=0;
        for(unsigned m=sd->nindex;m;m--) jy_chain=node(ENDS,Jz[m-1],jy_chain);
        Id tc=make_tcoe(var(0),s1,sort_line_1,jy_chain,m_y);
        node_hint[tc]=node_hint[x];
        Id fcy=make_fcoe(var(0),r1,fcoe_line_1,tc);
        node_hint[fcy]=node_hint[x];
        Id hsn=node(HCOM_SYS,node(ENDS,phi_sub,fcy),0);
        node_hint[hsn]=0xFFFDu;
        *ctail=hsn;
        ctail=&t[*ctail].b;
    }
    return make_hcom(s,r,out_ty,csys,fc);
}
/* G1 for plain data. Each field has its own tube system. The domain
   of a dependent field is a line over the earlier fillers (M5). */
static Id compose_field(Id r,Id s,Id line,Id sys,Id cap,bool dependent,unsigned d) {
    if(!dependent) return make_hcom(r,s,instantiate(line,s),sys,cap);
    Id moved=0,*tail=&moved;
    for(Id q=sys;q;q=t[q].b) {
        Term pb=t[t[q].a];
        Id v=make_coe(var(0),walk(s,0,false,1,d+1),walk(line,1,false,1,d+1),pb.b);
        *tail=copy_hint(node(HCOM_SYS,node(ENDS,pb.a,v),0),q);
        tail=&t[*tail].b;
    }
    return make_hcom(r,s,instantiate(line,s),moved,make_coe(r,s,line,cap));
}
/* Split an explicit disjunction before exposing the constructor.
   An impossible clause has no field values to inspect. */
static bool project_tube(Id q,Id phi,Id ctor,unsigned nf,Id **tails,unsigned d) {
    step(d);
    Term face=t[phi];
    if(face.k==COF_OR)
        return project_tube(q,face.a,ctor,nf,tails,d+1) &&
               project_tube(q,face.b,ctor,nf,tails,d+1);
    unsigned env=cur_cof.env,mark=cof_used;
    if(env>=DEPTH) fail("context limit");
    CofCtx *clauses=cof_alloc(MAX_DNF);
    unsigned nc=cof_dnf(&cur_cof,phi,env,clauses,MAX_DNF,d+1);
    CofCtx saved=cur_cof;
    if(nc==1) cur_cof=clauses[0];
    cof_used=mark;
    if(!nc) return true;
    Id old=ctx[env],args[2*FIELDS],h;
    (void)cof_push_env(env);
    ctx[env]=0;
    unsigned n=appl_args(head(t[t[q].a].b,d+1),args,2*FIELDS,&h,NULL);
    ctx[env]=old;
    cur_cof=saved;
    if(h!=ctor || n!=nf) return false;
    for(unsigned i=0;i<nf;i++) {
        *tails[i]=copy_hint(node(HCOM_SYS,node(ENDS,phi,args[i]),0),q);
        tails[i]=&t[*tails[i]].b;
    }
    return true;
}
static Id compose_plain(Id x,Id ty,Id r,Id s,Id sys,Id cap,unsigned d) {
    Id params[2*FIELDS],sort,levels;
    unsigned np=appl_args(ty,params,2*FIELDS,&sort,&levels);
    if(t[sort].k!=SORT) return x;
    Data *sd=&data[t[sort].b];
    if(!sd->group_id || np!=sd->nparam || !is_plain_group(&groups[sd->group_id-1])) return x;
    Id fields[2*FIELDS],ctor,cl;
    unsigned nf=appl_args(head(cap,d+1),fields,2*FIELDS,&ctor,&cl);
    if(t[ctor].k!=CTOR) return x;
    Data *c=&data[t[ctor].b];
    if(c->owner!=sort || nf!=c->fields) return x;
    Id systems[FIELDS]={0},*tails[FIELDS];
    for(unsigned i=0;i<nf;i++) tails[i]=&systems[i];
    for(Id q=sys;q;q=t[q].b)
        if(!project_tube(q,t[t[q].a].a,ctor,nf,tails,d+1)) return x;
    unsigned lvls[FIELDS];
    unsigned nl=levels ? collect_levels(levels,lvls,FIELDS) : 0;
    Id result=cl ? node(LAPPLY,ctor,cl) : ctor;
    Id fillers[FIELDS],previous[FIELDS];
    for(unsigned j=0;j<np;j++) params[j]=walk(params[j],0,false,1,d+1);
    for(unsigned i=0;i<nf;i++) {
        bool dep=i && scan_vars_set(c->domain[i],0,previous,i,d+1);
        previous[i]=i;
        Id line=walk(c->domain[i],np+i,false,1,d+1);
        if(nl) line=subst_levels(line,sd->levelatom,lvls,nl,d+1);
        line=subst_params_fields(line,i,params,np,fillers);
        Id value=compose_field(r,s,line,systems[i],fields[i],dep,d+1);
        result=app(result,value);
        if(i+1<nf)
            fillers[i]=compose_field(walk(r,0,false,1,d+1),var(0),
                walk(line,1,false,1,d+1),walk(systems[i],0,false,1,d+1),
                walk(fields[i],0,false,1,d+1),dep,d+1);
    }
    return result;
}
/* Reduce hcom r s A sys cap when r == s, some face holds in cur_cof,
   or A has a canonical head former. */
static Id reduce_hcom(Id x,unsigned d) {
    step(d);
    Term rs=t[t[x].a], a_sc=t[t[x].b], sc=t[a_sc.b];
    Id r=rs.a, s=rs.b, ty=a_sc.a, sys=sc.a, cap=sc.b;
    if(cof_dims_equal(&cur_cof,r,s,cur_cof.env)) return cap;
    for(Id cur=sys;cur;cur=t[cur].b) {
        Term pb=t[t[cur].a];
        if(cof_entails(&cur_cof,pb.a,cur_cof.env))
            return instantiate(pb.b,s);
    }
    Id A=head(ty,d+1);
    Term e=t[A];
    if(e.k==PI && !is_ext_sort(t[e.a].k)) {
        Id r1=walk(r,0,false,1,d+1), s1=walk(s,0,false,1,d+1);
        Id cap1=app(walk(cap,0,false,1,d+1),var(0));
        Id nsys=0, *tail=&nsys;
        for(Id cur=sys;cur;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            Id phi1=walk(pb.a,0,false,1,d+1);
            Id body1=app(walk(pb.b,1,false,1,d+1),var(1));
            *tail=copy_hint(node(HCOM_SYS,node(ENDS,phi1,body1),0),cur);
            tail=&t[*tail].b;
        }
        return node(LAM,0,make_hcom(r1,s1,e.b,nsys,cap1));
    }
    if(e.k==PATH) {
        Term ends=t[e.b];
        Id r1=walk(r,0,false,1,d+1), s1=walk(s,0,false,1,d+1);
        Id cap1=node(AT,walk(cap,0,false,1,d+1),var(0));
        Id nsys=0, *tail=&nsys;
        for(unsigned side=0;side<2;side++) {
            Id end=side ? ends.b : ends.a;
            if(!end) continue;
            Id phi=node(COF_EQ,var(0),node(POINT,side,0));
            Id body=walk(end,0,false,2,d+1);
            Id hsn=node(HCOM_SYS,node(ENDS,phi,body),0);
            node_hint[hsn]=0xFFFFu;
            *tail=hsn;
            tail=&t[*tail].b;
        }
        for(Id cur=sys;cur;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            Id phi1=walk(pb.a,0,false,1,d+1);
            Id body1=node(AT,walk(pb.b,1,false,1,d+1),var(1));
            *tail=copy_hint(node(HCOM_SYS,node(ENDS,phi1,body1),0),cur);
            tail=&t[*tail].b;
        }
        return node(PLAM,0,make_hcom(r1,s1,e.a,nsys,cap1));
    }
    if(e.k==CUBE) {
        unsigned arity=e.a+1;
        Id cbody=t[e.b].a, csys=t[e.b].b;
        Id r_a=walk(r,0,false,arity,d+1), s_a=walk(s,0,false,arity,d+1);
        Id coords0=0, coords1=0;
        if(arity==1) { coords0=var(0); coords1=var(1); }
        else for(unsigned k=arity;k;k--) {
            coords0=node(ENDS,var(k-1),coords0);
            coords1=node(ENDS,var(k),coords1);
        }
        Id cap_at=node(AT,walk(cap,0,false,arity,d+1),coords0);
        Id nsys=0, *tail=&nsys;
        for(Id cur=csys;cur && t[cur].k==SYS && t[cur].a;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            Id u_body=walk(pb.b,0,false,1,d+1);
            Id hsn=node(HCOM_SYS,node(ENDS,pb.a,u_body),0);
            node_hint[hsn]=0xFFFFu;
            *tail=hsn;
            tail=&t[*tail].b;
        }
        for(Id cur=sys;cur;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            Id phi_a=walk(pb.a,0,false,arity,d+1);
            Id body_a=node(AT,walk(pb.b,1,false,arity,d+1),coords1);
            *tail=copy_hint(node(HCOM_SYS,node(ENDS,phi_a,body_a),0),cur);
            tail=&t[*tail].b;
        }
        return node(PLAM,e.a,make_hcom(r_a,s_a,cbody,nsys,cap_at));
    }
    if(e.k==VTYPE) {
        Term vra=t[e.a], vbe=t[e.b];
        Id r_v=vra.a, vA=vra.b, vB=vbe.a, ve=vbe.b;
        Id r1=walk(r,0,false,1,d+1);
        Id r_v1=walk(r_v,0,false,1,d+1), vA1=walk(vA,0,false,1,d+1), vB1=walk(vB,0,false,1,d+1), ve1=walk(ve,0,false,1,d+1);
        Id cap_v=make_vproj(r_v,vA,vB,ve,cap);
        Id cap_v1=walk(cap_v,0,false,1,d+1);
        Id cap1=walk(cap,0,false,1,d+1);
        Id O_s=make_hcom(r,s,vA,sys,cap);
        Id O_y=make_hcom(r1,var(0),vA1,walk(sys,0,false,1,d+1),cap1);
        Id vproj_sys=0, *vtail=&vproj_sys;
        for(Id cur=sys;cur;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            Id vp_body=make_vproj(r_v1,vA1,vB1,ve1,pb.b);
            *vtail=copy_hint(node(HCOM_SYS,node(ENDS,pb.a,vp_body),0),cur);
            vtail=&t[*vtail].b;
        }
        Id vproj_sys1=walk(vproj_sys,0,false,1,d+1);
        Id vsys=vproj_sys, *tail=&vsys;
        while(*tail) tail=&t[*tail].b;
        Id t0=app(node(PROJ,ve1,prim_label_0),O_y);
        *tail=node(HCOM_SYS,node(ENDS,node(COF_EQ,r_v,node(POINT,0,0)),t0),0);
        tail=&t[*tail].b;
        Id t1=make_hcom(r1,var(0),vB1,vproj_sys1,cap_v1);
        *tail=node(HCOM_SYS,node(ENDS,node(COF_EQ,r_v,node(POINT,1,0)),t1),0);
        Id hB=make_hcom(r,s,vB,vsys,cap_v);
        return make_vin(r_v,vA,vB,ve,O_s,hB);
    }
    if(e.k==HCOM && t[head(t[e.b].a,d+1)].k==U) {
        /* Formal composite type F := hcom s s' (Type l) [phi -> z. B] A_cap.
           App. B p. 164 (universe.md). */
        Term frs=t[e.a], fa_sc=t[e.b], fsc=t[fa_sc.b];
        Id s0=frs.a, s1=frs.b, fsys=fsc.a, fA=fsc.b;
        Id r1=walk(r,0,false,1,d+1), s0_1=walk(s0,0,false,1,d+1), s1_1=walk(s1,0,false,1,d+1);
        Id fA_1=walk(fA,0,false,1,d+1);
        Id sys_1=walk(sys,0,false,1,d+1), cap_1=walk(cap,0,false,1,d+1);
        Id bsys=0, *btail=&bsys;
        Id qsys=0, *qtail=&qsys;
        for(Id cur=sys;cur;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            Id fsys_1=walk(fsys,0,false,1,d+1);
            Id cs=make_cap(s0_1,s1_1,fA_1,fsys_1,pb.b);
            *qtail=copy_hint(node(HCOM_SYS,node(ENDS,pb.a,cs),0),cur);
            qtail=&t[*qtail].b;
        }
        for(Id cur=fsys;cur;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            Id B_s1=instantiate(pb.b,s1);
            Id P_s=make_hcom(r,s,B_s1,sys,cap);
            *btail=copy_hint(node(BOX_SYS,node(ENDS,pb.a,node(ENDS,pb.b,P_s)),0),cur);
            btail=&t[*btail].b;
            Id B_w=walk(pb.b,1,false,1,d+1);
            Id B_s1_1=walk(B_s1,0,false,1,d+1);
            Id P_w=make_hcom(r1,var(0),B_s1_1,sys_1,cap_1);
            Id qbody=make_coe(s1_1,s0_1,B_w,P_w);
            *qtail=copy_hint(node(HCOM_SYS,node(ENDS,pb.a,qbody),0),cur);
            qtail=&t[*qtail].b;
        }
        Id diag_body=make_hcom(r1,var(0),fA_1,sys_1,cap_1);
        *qtail=node(HCOM_SYS,node(ENDS,node(COF_EQ,s0,s1),diag_body),0);
        Id qcap=make_cap(s0,s1,fA,fsys,cap);
        Id Q=make_hcom(r,s,fA,qsys,qcap);
        return make_box(s0,s1,fA,bsys,Q);
    }
    if(e.k==SORT || e.k==APP || e.k==LAPPLY) {
        Id result=compose_plain(x,A,r,s,sys,cap,d+1);
        if(result!=x) return result;
    }
    if(e.k==ROW || e.k==RSORT || e.k==APP || e.k==LAPPLY) {
        Id row=e.k==ROW ? A : instantiate_record(A);
        if(!row || t[row].k!=ROW) return x;
        if(!t[row].a) return node(REC,0,0);
        Id root=node(REC,0,0), end=root;
        Id fvals[FIELDS];
        unsigned nf=0;
        for(Id cur=row;t[cur].a;cur=t[cur].b) {
            if(nf>=FIELDS) return x;
            Term fld=t[t[cur].a];
            if(!nf) {
                Id fsys=0, *tail=&fsys;
                for(Id sc2=sys;sc2;sc2=t[sc2].b) {
                    Term pb=t[t[sc2].a];
                    *tail=node(HCOM_SYS,node(ENDS,pb.a,node(PROJ,pb.b,fld.b)),0);
                    tail=&t[*tail].b;
                }
                Id val=make_hcom(r,s,fld.a,fsys,node(PROJ,cap,fld.b));
                Id fsys_z=walk(fsys,0,false,1,d+1);
                fvals[nf++]=make_hcom(walk(r,0,false,1,d+1),var(0),walk(fld.a,0,false,1,d+1),fsys_z,walk(node(PROJ,cap,fld.b),0,false,1,d+1));
                t[end].a=node(FIELD,val,fld.b);
                t[end].b=node(REC,0,0);
                end=t[end].b;
            } else {
                Id fline=walk(fld.a,nf,false,1,d+1);
                for(unsigned j=0;j<nf;j++)
                    fline=walk(fline,nf-1-j,true,fvals[j],d+1);
                Id fty_s=instantiate(fline,s);
                Id fsys=0, *tail=&fsys;
                for(Id sc2=sys;sc2;sc2=t[sc2].b) {
                    Term pb=t[t[sc2].a];
                    Id tb=node(PROJ,pb.b,fld.b);
                    Id tcoe=make_coe(var(0),walk(s,0,false,1,d+1),walk(fline,1,false,1,d+1),tb);
                    *tail=node(HCOM_SYS,node(ENDS,pb.a,tcoe),0);
                    tail=&t[*tail].b;
                }
                Id ccoe=make_coe(r,s,fline,node(PROJ,cap,fld.b));
                Id val=make_hcom(r,s,fty_s,fsys,ccoe);
                Id fty_z=fline;
                Id fline_z=walk(fline,1,false,1,d+1);
                Id fsys_z=0, *ztail=&fsys_z;
                for(Id sc2=sys;sc2;sc2=t[sc2].b) {
                    Term pb=t[t[sc2].a];
                    Id tb_z=walk(node(PROJ,pb.b,fld.b),1,false,1,d+1);
                    Id phi_z=walk(pb.a,0,false,1,d+1);
                    Id tcoe_z=make_coe(var(0),var(1),walk(fline_z,1,false,1,d+1),tb_z);
                    *ztail=node(HCOM_SYS,node(ENDS,phi_z,tcoe_z),0);
                    ztail=&t[*ztail].b;
                }
                Id ccoe_z=make_coe(walk(r,0,false,1,d+1),var(0),fline_z,walk(node(PROJ,cap,fld.b),0,false,1,d+1));
                fvals[nf++]=make_hcom(walk(r,0,false,1,d+1),var(0),fty_z,fsys_z,ccoe_z);
                t[end].a=node(FIELD,val,fld.b);
                t[end].b=node(REC,0,0);
                end=t[end].b;
            }
        }
        return root;
    }
    return x;
}
