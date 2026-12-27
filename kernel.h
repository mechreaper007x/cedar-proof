/* C17. Closed definitions, de Bruijn indices, predicative universes.
   All allocation and normalization limits fail closed. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <stdbool.h>

enum { NODES=1<<22, DEPTH=256, LINE=65536, DEFINITIONS=8192 };
typedef uint32_t Id;
enum Kind { U, VAR, PI, LAM, APP, ASC, LET, ROW, REC, FIELD, PROJ, PATH, ENDS, PLAM, AT, CUBE, POINT, INTERVAL, PRETYPE, GLOBAL, SORT, CTOR, ELIM, PARAM, RSORT };
typedef struct { enum Kind k; Id a,b; } Term;
static Term t[NODES];
static Id used=1,ctx[DEPTH];
static unsigned line, fuel, assumptions;
static const char *checking="";
static _Noreturn void fail(const char *msg) {
    fprintf(stderr,"line %u: %s [%s]\n",line,msg,checking);
    exit(1);
}
static void step(unsigned d) {
    if(d>=DEPTH || !fuel) fail("resource limit");
    --fuel;
}
static Id node(enum Kind k, Id a, Id b) {
    if(used==NODES) fail("arena exhausted");
    t[used]=(Term){k,a,b};
    return used++;
}
/* Substitute the deleted binder at cutoff c, or weaken free variables
   by n when sub is false. Inserted terms must cross c local binders. */
static Id walk(Id x, unsigned c, bool sub, Id n, unsigned d) {
    step(d);
    if(!x) return 0;
    Term e=t[x];
    if((e.k==ROW || e.k==REC) && !e.a) return x;
    if(e.k==CUBE || e.k==PLAM) {
        Id body=walk(e.b,c+e.a+1,sub,n,d+1);
        return body==e.b ? x : node(e.k,e.a,body);
    }
    if(e.k==FIELD || e.k==PROJ) {
        Id v=walk(e.a,c,sub,n,d+1);
        return v==e.a ? x : node(e.k,v,e.b);
    }
    if(e.k==U || e.k>=POINT) return x;
    if(e.k==VAR) {
        if(e.a<c) return x;
        if(sub && e.a==c) return walk(n,0,false,c,d+1);
        if(!sub && e.a>UINT32_MAX-n) fail("index overflow");
        return node(VAR,sub ? e.a-1 : e.a+n,0);
    }
    Id a=(e.k==LAM) ? e.a : walk(e.a,c+(e.k==PATH),sub,n,d+1);
    Id b=walk(e.b,c+(e.k==PI || e.k==LAM || e.k==LET || e.k==ROW),sub,n,d+1);
    return a==e.a && b==e.b ? x : node(e.k,a,b);
}
static Id instantiate(Id body,Id arg) {
    return walk(body,0,true,arg,0);
}
/* Multiple coordinates are stored in reverse order. Insert an outer
   variable under all remaining binders before eliminating the next one. */
static Id cube_at(Id body,Id coords,unsigned arity) {
    for(unsigned k=arity;k;k--) {
        if(!coords) fail("too few coordinates");
        Id arg=arity==1 ? coords : t[coords].a;
        body=instantiate(body,walk(arg,0,false,k-1,0));
        coords=arity==1 ? 0 : t[coords].b;
    }
    if(coords) fail("too many coordinates");
    return body;
}
/* Lift variables by segment. bound[r] is the first index of segment
   r+1 and inc[r] the extra shift that segment receives over the
   previous one; segments are applied from the outermost inward so
   every segment accumulates exactly its total shift. */
static Id lift_telescope(Id x,unsigned *bound,unsigned *inc,unsigned nseg) {
    for(unsigned r=nseg;r;) { unsigned i=--r; if(inc[i]) x=walk(x,bound[i],false,inc[i],0); }
    return x;
}
/* Traversals mirroring walk's binder offsets. scan_vars reports a
   variable referring to one of the first `limit` binders from the
   inside, ignoring variables bound within the term itself. */
static bool scan_vars(Id x,unsigned depth,unsigned limit,unsigned d) {
    step(d);
    if(!x) return false;
    Term e=t[x];
    if((e.k==ROW || e.k==REC) && !e.a) return false;
    if(e.k==CUBE || e.k==PLAM) return scan_vars(e.b,depth+e.a+1,limit,d+1);
    if(e.k==FIELD || e.k==PROJ) return scan_vars(e.a,depth,limit,d+1);
    if(e.k==VAR) return e.a>=depth && e.a-depth<limit;
    if(e.k==U || e.k>=POINT) return false;
    unsigned ad=(e.k==PATH) ? depth+1 : depth;
    unsigned bd=(e.k==PI || e.k==LAM || e.k==LET || e.k==ROW) ? depth+1 : depth;
    if(e.k!=LAM && scan_vars(e.a,ad,limit,d+1)) return true;
    return scan_vars(e.b,bd,limit,d+1);
}
static bool scan_vars_set(Id x,unsigned depth,Id *bad,unsigned nbad,unsigned d) {
    step(d);
    if(!x) return false;
    Term e=t[x];
    if((e.k==ROW || e.k==REC) && !e.a) return false;
    if(e.k==CUBE || e.k==PLAM) return scan_vars_set(e.b,depth+e.a+1,bad,nbad,d+1);
    if(e.k==FIELD || e.k==PROJ) return scan_vars_set(e.a,depth,bad,nbad,d+1);
    if(e.k==VAR) {
        if(e.a<depth) return false;
        unsigned rel=e.a-depth;
        for(unsigned i=0;i<nbad;i++) if(bad[i]==rel) return true;
        return false;
    }
    if(e.k==U || e.k>=POINT) return false;
    unsigned ad=(e.k==PATH) ? depth+1 : depth;
    unsigned bd=(e.k==PI || e.k==LAM || e.k==LET || e.k==ROW) ? depth+1 : depth;
    if(e.k!=LAM && scan_vars_set(e.a,ad,bad,nbad,d+1)) return true;
    return scan_vars_set(e.b,bd,bad,nbad,d+1);
}
static bool mentions_sort(Id x,unsigned decl,unsigned d) {
    step(d);
    if(!x) return false;
    Term e=t[x];
    if(e.k==SORT && e.b==decl) return true;
    if((e.k==ROW || e.k==REC) && !e.a) return false;
    if(e.k==CUBE || e.k==PLAM) return mentions_sort(e.b,decl,d+1);
    if(e.k==FIELD || e.k==PROJ) return mentions_sort(e.a,decl,d+1);
    if(e.k==U || e.k>=POINT) return false;
    if(e.k!=LAM && mentions_sort(e.a,decl,d+1)) return true;
    return mentions_sort(e.b,decl,d+1);
}
static Id globals[DEFINITIONS];
#include "inductive.h"
static Id head(Id x,unsigned d) {
    while(t[x].k==APP || t[x].k==GLOBAL || t[x].k==ASC || t[x].k==LET || t[x].k==PROJ || t[x].k==AT) {
        if(t[x].k==AT) {
            step(d);
            Id fn=head(t[x].a,d+1);
            if(t[fn].k!=PLAM) return fn==t[x].a ? x : node(AT,fn,t[x].b);
            x=cube_at(t[fn].b,t[x].b,t[fn].a+1);
            continue;
        }
        if(t[x].k==PROJ) {
            step(d);
            Id obj=head(t[x].a,d+1);
            if(t[obj].k!=REC) return obj==t[x].a ? x : node(PROJ,obj,t[x].b);
            Id row=obj;
            while(t[row].a && t[t[row].a].b!=t[x].b) row=t[row].b;
            if(!t[row].a) fail("missing projection");
            x=t[t[row].a].a;
            continue;
        }
        if(t[x].k==ASC) { step(d); x=t[x].b; continue; }
        if(t[x].k==LET) { step(d); x=instantiate(t[x].b,t[x].a); continue; }
        if(t[x].k==GLOBAL) { step(d); x=t[x].b; continue; }
        step(d);
        Id fn=head(t[x].a,d+1);
        if(t[fn].k!=LAM) {
            Id stuck=fn==t[x].a ? x : app(fn,t[x].b);
            x=reduce_case(stuck,d);
            if(x==stuck) return x;
            continue;
        }
        x=instantiate(t[fn].b,t[x].b);
    }
    return x;
}
static bool equal(Id x,Id y,unsigned d) {
    step(d);
    if(x==y) return true;
    if(!x || !y) return false;
    x=head(x,0);
    y=head(y,0);
    Term a=t[x], b=t[y];
    if(a.k!=b.k) {
        /* Both sides are already checked at the same type. Compare an
           introduction with a neutral by its eliminations, under a fresh
           binder for functions. A fresh variable cannot capture an outer one. */
        if(b.k==LAM || b.k==PLAM || b.k==REC) {
            if(a.k==LAM || a.k==PLAM || a.k==REC) return false;
            return equal(y,x,d+1);
        }
        if(a.k==LAM || a.k==PLAM) {
            unsigned arity=a.k==LAM ? 1 : a.a+1;
            Id raised=walk(y,0,false,arity,0);
            Id args=0;
            if(arity==1) args=var(0);
            else for(unsigned k=arity;k;k--) args=node(ENDS,var(k-1),args);
            Id applied=node(a.k==LAM ? APP : AT,raised,args);
            return equal(a.b,applied,d+1);
        }
        if(a.k==REC) {
            for(Id r=x;t[r].a;r=t[r].b) {
                Term field=t[t[r].a];
                if(!equal(field.a,node(PROJ,y,field.b),d+1)) return false;
            }
            return true;
        }
        return false;
    }
    if(a.k==INTERVAL) return true;
    if(a.k==LAM) return (a.a&1u)==(b.a&1u) && equal(a.b,b.b,d+1);
    if(a.k==CUBE || a.k==PLAM) return a.a==b.a && equal(a.b,b.b,d+1);
    if(a.k==FIELD || a.k==PROJ) return a.b==b.b && equal(a.a,b.a,d+1);
    if((a.k==ROW || a.k==REC) && (!a.a || !b.a)) return a.a==b.a;
    if(a.k==SORT || a.k==CTOR || a.k==PARAM || a.k==RSORT) return a.b==b.b;
    if(a.k==ELIM) return a.b==b.b && equal(a.a,b.a,d+1);
    if(a.k==U || a.k==VAR || a.k==POINT) return a.a==b.a;
    return (a.k==LAM || a.k==PLAM || equal(a.a,b.a,d+1)) && equal(a.b,b.b,d+1);
}
static Id infer(Id x,unsigned env,unsigned d);
/* A dimension function can appear in a signature but is never itself
   an element of a universe. This sentinel is above all input levels. */
enum { LARGE=65536 };
static unsigned formation(Id x,unsigned env,unsigned d) {
    Term ty=t[head(infer(x,env,d+1),0)];
    if(ty.k==PRETYPE) return LARGE;
    if(ty.k!=U) fail("expected a type or pretype");
    return ty.a;
}
static void dimension(Id r,unsigned env) {
    Term e=t[r];
    if(e.k!=POINT && (e.k!=VAR || e.a>=env || ctx[env-1-e.a]))
        fail("expected dimension");
}
static unsigned universe(Id x,unsigned env,unsigned d) {
    Term ty=t[head(infer(x,env,d+1),0)];
    if(ty.k!=U) fail("expected a type");
    return ty.a;
}
static void check(Id x,Id expected,unsigned env,unsigned d) {
    step(d);
    if(env>=DEPTH) fail("context limit");
    /* Point constructors do not spell their uniform parameters or
       indices. Recover both from the expected sort application and
       verify the constructor's result indices against it. Never
       synthesize them as free variables. */
    if(t[x].k==APP || t[x].k==CTOR) {
        Id ctor=x, args[FIELDS];
        unsigned n=0;
        while(t[ctor].k==APP && n<FIELDS) {
            args[n++]=t[ctor].b;
            ctor=t[ctor].a;
        }
        if(t[ctor].k==CTOR) {
            Data *c=&data[t[ctor].b];
            Id owner=c->owner;
            Data *o=&data[t[owner].b];
            if(o->nparam || o->nindex) {
                if(n!=c->fields) fail("type mismatch");
                Id fargs[FIELDS];
                for(unsigned k=0;k<n;k++) fargs[k]=args[n-1-k];
                Id wargs[2*FIELDS];
                Id whead;
                unsigned wn=appl_args(head(expected,0),wargs,2*FIELDS,&whead);
                if(whead!=owner || wn!=o->nparam+o->nindex) fail("type mismatch");
                Id rargs[2*FIELDS];
                Id rhead;
                appl_args(c->result,rargs,2*FIELDS,&rhead);
                for(unsigned k=0;k<o->nindex;k++) {
                    Id idx=subst_params_fields(rargs[o->nparam+k],c->fields,wargs,o->nparam,fargs);
                    if(!equal(idx,wargs[o->nparam+k],0)) fail("type mismatch");
                }
                for(unsigned f=0;f<c->fields;f++) {
                    Id ty=subst_params_fields(c->domain[f],f,wargs,o->nparam,fargs);
                    check(fargs[f],ty,env,d+1);
                }
                return;
            }
        }
    }
    if(t[x].k==PLAM) {
        Term path=t[head(expected,0)];
        if(path.k==CUBE) {
            if(path.a!=t[x].a || path.a+1>=DEPTH-env) fail("wrong dimension count");
            for(unsigned i=0;i<=path.a;i++) ctx[env+i]=0;
            check(t[x].b,path.b,env+path.a+1,d+1);
            return;
        }
        if(path.k!=PATH || t[x].a) fail("expected path type");
        ctx[env]=0; /* Reserved slot denotes an interval variable. */
        Id body=t[x].b;
        check(body,path.a,env+1,d+1);
        Term ends=t[path.b];
        for(unsigned side=0;side<2;side++) {
            if(!(side ? ends.b : ends.a)) continue;
            Id face=instantiate(body,node(POINT,side,0));
            if(!equal(face,side ? ends.b : ends.a,0)) fail("path boundary mismatch");
        }
        return;
    }
    if(t[x].k==REC) {
        Id row=head(expected,0);
        if(t[row].k==APP || t[row].k==RSORT) row=instantiate_record(row);
        if(!row || t[row].k!=ROW) fail("expected record type");
        for(;t[x].a;x=t[x].b) {
            step(d);
            Term item=t[t[x].a];
            if(!t[row].a || t[t[row].a].b!=item.b) fail("wrong field");
            check(item.a,t[t[row].a].a,env,d+1);
            row=instantiate(t[row].b,item.a);
        }
        if(t[row].a) fail("incomplete record");
        return;
    }
    if(t[x].k==LET) {
        (void)infer(t[x].a,env,d+1);
        check(instantiate(t[x].b,t[x].a),expected,env,d+1);
        return;
    }
    if(t[x].k==LAM) {
        Term p=t[head(expected,0)];
        if(p.k!=PI) fail("expected function type");
        bool dim=t[p.a].k==INTERVAL;
        if(dim!=((t[x].a&1u)!=0)) fail("wrong binder sort");
        ctx[env]=dim ? 0 : p.a;
        check(t[x].b,p.b,env+1,d+1);
    } else if(!equal(infer(x,env,d+1),expected,0)) fail("type mismatch");
}
static Id infer(Id x,unsigned env,unsigned d) {
    step(d);
    if(env>=DEPTH) fail("context limit");
    Term e=t[x];
    switch(e.k) {
    case CTOR:
        if(data[t[data[e.b].owner].b].nparam || data[t[data[e.b].owner].b].nindex) fail("constructor needs expected type");
        return e.a;
    case PARAM: case SORT: case ELIM: case GLOBAL: case RSORT: return e.a;
    case INTERVAL: case PRETYPE: fail("pretype used as a term");
    case ENDS: case POINT: case PLAM: fail("invalid interval term");
    case CUBE: {
        if(e.a+1>=DEPTH-env) fail("cube depth");
        for(unsigned i=0;i<=e.a;i++) ctx[env+i]=0;
        return node(U,universe(e.b,env+e.a+1,d+1),0);
    }
    case PATH: {
        ctx[env]=0;
        unsigned level=universe(e.a,env+1,d+1);
        Term ends=t[e.b];
        for(unsigned side=0;side<2;side++) {
            if(!(side ? ends.b : ends.a)) continue;
            Id ty=instantiate(e.a,node(POINT,side,0));
            check(side ? ends.b : ends.a,ty,env,d+1);
        }
        return node(U,level,0);
    }
    case AT: {
        Term path=t[head(infer(e.a,env,d+1),0)];
        if(path.k==CUBE) {
            Id coords=e.b;
            for(unsigned i=0;i<=path.a;i++) {
                if(!coords || t[coords].k!=ENDS) fail("expected path");
                dimension(t[coords].a,env);
                coords=t[coords].b;
            }
            if(coords) fail("expected path");
            return cube_at(path.b,e.b,path.a+1);
        }
        if(path.k!=PATH || t[e.b].k==ENDS) fail("expected path");
        dimension(e.b,env);
        return instantiate(path.a,e.b);
    }
    case FIELD: case REC: fail("record needs expected type");
    case ROW: {
        unsigned level=0;
        for(Id r=x;t[r].a;r=t[r].b) {
            if(env>=DEPTH) fail("record depth");
            Id field=t[t[r].a].a;
            unsigned k=universe(field,env,d+1);
            if(level<k) level=k;
            ctx[env++]=field;
        }
        return node(U,level,0);
    }
    case PROJ: {
        Id row=head(infer(e.a,env,d+1),0);
        if(t[row].k==APP || t[row].k==RSORT) {
            Id named=instantiate_record(row);
            if(named) row=named;
        }
        if(t[row].k!=ROW) fail("expected record");
        while(t[row].a) {
            Term f=t[t[row].a];
            if(f.b==e.b) return f.a;
            row=instantiate(t[row].b,node(PROJ,e.a,f.b));
        }
        fail("unknown field");
    }
    case ASC:
        universe(e.a,env,d+1);
        check(e.b,e.a,env,d+1);
        return e.a;
    case LET:
        (void)infer(e.a,env,d+1);
        return infer(instantiate(e.b,e.a),env,d+1);
    case U:
        if(e.a>=65535) fail("universe limit");
        return node(U,e.a+1,0);
    case VAR:
        if(e.a>=env || !ctx[env-1-e.a]) fail("expected term variable");
        return walk(ctx[env-1-e.a],0,false,e.a+1,0);
    case PI: {
        bool dim=t[e.a].k==INTERVAL;
        unsigned a=dim ? LARGE : formation(e.a,env,d);
        ctx[env]=dim ? 0 : e.a;
        unsigned b=formation(e.b,env+1,d);
        if(a==LARGE || b==LARGE) return node(PRETYPE,0,0);
        return node(U,a>b?a:b,0);
    }
    case APP: {
        Term p=t[head(infer(e.a,env,d+1),0)];
        if(p.k!=PI) fail("application of nonfunction");
        if(t[p.a].k==INTERVAL) dimension(e.b,env);
        else check(e.b,p.a,env,d+1);
        return instantiate(p.b,e.b);
    }
    case LAM: fail("lambda needs expected type");
    }
    fail("invalid term");
}

