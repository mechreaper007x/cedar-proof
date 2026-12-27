/* Cartesian cubical core: equation-only cofibration union-find over
   de Bruijn levels, DNF splitting, coe, and hcom with per-former
   computation rules (Type, Pi, Path/Ext, Cube, Record/RSort, closed
   Data). Uses fixed bounded storage; exceeding a limit fails closed. */
enum { MAX_DNF=64, COF_NODES=DEPTH+2 };
typedef struct {
    bool active;
    unsigned env;                 /* de Bruijn context length equations refer to */
    uint16_t parent[COF_NODES];   /* 0=POINT(0), 1=POINT(1), 2+lvl=dim var at level lvl */
} CofCtx;

static CofCtx cur_cof;

static void cof_init(CofCtx *c,unsigned env) {
    c->active=false;
    c->env=env;
    for(unsigned i=0;i<COF_NODES;i++) c->parent[i]=(uint16_t)i;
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
    if(t[a].k==t[b].k && (t[a].k==POINT || t[a].k==VAR) && t[a].a==t[b].a) return true;
    if(!c || !c->active || c->env!=env) return false;
    unsigned na=0, nb=0;
    if(!dim_to_node(a,env,&na) || !dim_to_node(b,env,&nb)) return false;
    return cof_find(c,na)==cof_find(c,nb);
}
static bool cof_entails(CofCtx *c,Id phi,unsigned env) {
    Term e=t[phi];
    switch(e.k) {
    case COF_TOP: return true;
    case COF_BOT: return false;
    case COF_EQ: return cof_dims_equal(c,e.a,e.b,env);
    case COF_AND: return cof_entails(c,e.a,env) && cof_entails(c,e.b,env);
    case COF_OR: return cof_entails(c,e.a,env) || cof_entails(c,e.b,env);
    default: return false;
    }
}
/* Compute surviving consistent DNF clauses of phi under base. */
static unsigned cof_dnf(CofCtx *base,Id phi,unsigned env,CofCtx *out,unsigned cap) {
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
    if(e.k==COF_OR) {
        unsigned n1=cof_dnf(base,e.a,env,out,cap);
        unsigned n2=cof_dnf(base,e.b,env,out+n1,cap-n1);
        return n1+n2;
    }
    if(e.k==COF_AND) {
        CofCtx left[MAX_DNF];
        unsigned nl=cof_dnf(base,e.a,env,left,MAX_DNF);
        unsigned total=0;
        for(unsigned i=0;i<nl;i++) {
            unsigned nr=cof_dnf(&left[i],e.b,env,out+total,cap-total);
            total+=nr;
        }
        return total;
    }
    fail("invalid cofibration");
}
static CofCtx cof_push_env(unsigned env) {
    CofCtx saved=cur_cof;
    if(env<DEPTH) cur_cof.parent[2+env]=(uint16_t)(2+env);
    cur_cof.env=env+1;
    return saved;
}
static Id make_coe(Id r,Id s,Id body,Id arg) {
    return node(COE,node(ENDS,r,s),node(ENDS,body,arg));
}
static Id make_hcom(Id r,Id s,Id ty,Id sys,Id cap) {
    return node(HCOM,node(ENDS,r,s),node(ENDS,ty,node(ENDS,sys,cap)));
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
    if(e.k==COF_TOP || e.k==COF_BOT || e.k==U || e.k==POINT || e.k==INTERVAL || e.k==PRETYPE || e.k==SORT || e.k==RSORT || e.k==CTOR || e.k==PARAM || e.k==GLOBAL || e.k==ELIM || e.k==LEVEL) return x;
    if((e.k==ROW || e.k==REC) && !e.a) return x;
    if(e.k==CUBE || e.k==PLAM) {
        Id b=swap01(e.b,base+e.a+1,d+1);
        return b==e.b ? x : node(e.k,e.a,b);
    }
    if(e.k==FIELD || e.k==PROJ) {
        Id a=swap01(e.a,base,d+1);
        return a==e.a ? x : node(e.k,a,e.b);
    }
    if(e.k==LAPPLY) return x;
    if(e.k==COE) {
        Term rs=t[e.a], ba=t[e.b];
        Id r=swap01(rs.a,base,d+1), s=swap01(rs.b,base,d+1);
        Id A=swap01(ba.a,base+1,d+1), arg=swap01(ba.b,base,d+1);
        return (r==rs.a && s==rs.b && A==ba.a && arg==ba.b) ? x : make_coe(r,s,A,arg);
    }
    if(e.k==HCOM) {
        Term rs=t[e.a], a_sc=t[e.b], sc=t[a_sc.b];
        Id r=swap01(rs.a,base,d+1), s=swap01(rs.b,base,d+1);
        Id ty=swap01(a_sc.a,base,d+1), sys=swap01(sc.a,base,d+1), cap=swap01(sc.b,base,d+1);
        return (r==rs.a && s==rs.b && ty==a_sc.a && sys==sc.a && cap==sc.b) ? x : make_hcom(r,s,ty,sys,cap);
    }
    if(e.k==HCOM_SYS) {
        Term pb=t[e.a];
        Id phi=swap01(pb.a,base,d+1), body=swap01(pb.b,base+1,d+1), rest=swap01(e.b,base,d+1);
        return (phi==pb.a && body==pb.b && rest==e.b) ? x : node(HCOM_SYS,node(ENDS,phi,body),rest);
    }
    Id a=(e.k==LAM) ? e.a : swap01(e.a,base+(e.k==PATH),d+1);
    Id b=swap01(e.b,base+(e.k==PI || e.k==LAM || e.k==LET || e.k==ROW),d+1);
    return (a==e.a && b==e.b) ? x : node(e.k,a,b);
}
/* Reduce coe r s (z. A) arg when r == s or A has a canonical head former. */
static Id reduce_coe(Id x,unsigned d) {
    step(d);
    Term rs=t[t[x].a], ba=t[t[x].b];
    Id r=rs.a, s=rs.b, line=ba.a, arg=ba.b;
    if(cof_dims_equal(&cur_cof,r,s,cur_cof.env)) return arg;
    CofCtx saved=cof_push_env(cur_cof.env);
    Id A=head(line,d+1);
    cur_cof=saved;
    Term e=t[A];
    if(e.k==U) return arg;
    if(e.k==SORT) {
        Data *sd=&data[e.b];
        if(sd->nparam || sd->nindex) return x;
        MutualGroup *g=&groups[sd->group_id-1];
        for(unsigned i=0;i<g->nsorts;i++)
            if(data[g->sorts[i]].nparam || data[g->sorts[i]].nindex) return x;
        return arg;
    }
    if(e.k==PI && t[e.a].k!=INTERVAL) {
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
        return node(LAM,0,make_coe(r1,s1,cod_line,call));
    }
    if(e.k==PATH) {
        Id fam=e.a;
        Term ends=t[e.b];
        Id r1=walk(r,0,false,1,d+1), s1=walk(s,0,false,1,d+1);
        Id arg1=walk(arg,0,false,1,d+1);
        Id fam_s=walk(fam,1,true,s1,d+1);
        Id sys=0;
        for(unsigned side=2;side--;) {
            Id end=side ? ends.b : ends.a;
            if(!end) continue;
            Id end_body=walk(end,1,false,1,d+1);
            Id fam_end=walk(fam,0,true,node(POINT,side,0),d+1);
            Id fam_end_line=walk(fam_end,1,false,2,d+1);
            Id s2=walk(s1,0,false,1,d+1);
            Id face_body=make_coe(var(0),s2,fam_end_line,end_body);
            Id phi=node(COF_EQ,var(0),node(POINT,side,0));
            sys=node(HCOM_SYS,node(ENDS,phi,face_body),sys);
        }
        Id cap_line=swap01(fam,0,d+1);
        Id cap_body=make_coe(r1,s1,cap_line,node(AT,arg1,var(0)));
        return node(PLAM,0,make_hcom(r1,s1,fam_s,sys,cap_body));
    }
    if(e.k==CUBE && e.a==0) {
        Id r1=walk(r,0,false,1,d+1), s1=walk(s,0,false,1,d+1);
        Id arg1=walk(arg,0,false,1,d+1);
        Id cap_line=swap01(e.b,0,d+1);
        return node(PLAM,0,make_coe(r1,s1,cap_line,node(AT,arg1,var(0))));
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
    if(e.k==PI && t[e.a].k!=INTERVAL) {
        Id r1=walk(r,0,false,1,d+1), s1=walk(s,0,false,1,d+1);
        Id cap1=app(walk(cap,0,false,1,d+1),var(0));
        Id nsys=0, *tail=&nsys;
        for(Id cur=sys;cur;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            Id phi1=walk(pb.a,0,false,1,d+1);
            Id body1=app(walk(pb.b,1,false,1,d+1),var(1));
            *tail=node(HCOM_SYS,node(ENDS,phi1,body1),0);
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
            *tail=node(HCOM_SYS,node(ENDS,phi,body),0);
            tail=&t[*tail].b;
        }
        for(Id cur=sys;cur;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            Id phi1=walk(pb.a,0,false,1,d+1);
            Id body1=node(AT,walk(pb.b,1,false,1,d+1),var(1));
            *tail=node(HCOM_SYS,node(ENDS,phi1,body1),0);
            tail=&t[*tail].b;
        }
        return node(PLAM,0,make_hcom(r1,s1,e.a,nsys,cap1));
    }
    if(e.k==CUBE && e.a==0) {
        Id r1=walk(r,0,false,1,d+1), s1=walk(s,0,false,1,d+1);
        Id cap1=node(AT,walk(cap,0,false,1,d+1),var(0));
        Id nsys=0, *tail=&nsys;
        for(Id cur=sys;cur;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            Id phi1=walk(pb.a,0,false,1,d+1);
            Id body1=node(AT,walk(pb.b,1,false,1,d+1),var(1));
            *tail=node(HCOM_SYS,node(ENDS,phi1,body1),0);
            tail=&t[*tail].b;
        }
        return node(PLAM,0,make_hcom(r1,s1,e.b,nsys,cap1));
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
                Id fline=fld.a;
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
