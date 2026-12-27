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
enum Kind { U, VAR, PI, LAM, APP, ASC, LET, ROW, REC, FIELD, PROJ, PATH, ENDS, PLAM, AT, CUBE, POINT, INTERVAL, PRETYPE, GLOBAL, SORT, CTOR, ELIM, PARAM };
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
    if(a.k==CUBE || a.k==PLAM || a.k==LAM) return a.a==b.a && equal(a.b,b.b,d+1);
    if(a.k==FIELD || a.k==PROJ) return a.b==b.b && equal(a.a,b.a,d+1);
    if((a.k==ROW || a.k==REC) && (!a.a || !b.a)) return a.a==b.a;
    if(a.k==SORT || a.k==CTOR || a.k==PARAM) return a.b==b.b;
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
    /* Point constructors do not spell their uniform parameter. Recover
       it from the expected sort. Never synthesize it as a free variable. */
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
            if(data[t[owner].b].parameter) {
                Id want=head(expected,0);
                if(t[want].k!=APP || t[want].a!=owner || n!=c->fields)
                    fail("type mismatch");
                for(unsigned k=0;k<n;k++) {
                    Id field=c->domain[k];
                    Id ty=field==owner ? want : field ? field : t[want].b;
                    check(args[n-1-k],ty,env,d+1);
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
        if(t[row].k!=ROW) fail("expected record type");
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
        if(dim!=(t[x].a!=0)) fail("wrong binder sort");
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
        if(data[t[data[e.b].owner].b].parameter) fail("constructor needs expected type");
        return e.a;
    case PARAM: case SORT: case ELIM: case GLOBAL: return e.a;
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

typedef char Name[64];
static Name local[DEPTH],names[DEFINITIONS],tok;

static unsigned count;
static char buf[LINE], *pos;
static bool is(const char *s) { return !strcmp(tok,s); }
static bool letter(unsigned char c) { return isalpha(c) || c=='_'; }
static bool identifier(void) {
    return letter(tok[0]) || !strcmp(tok,"ℕ") || !strcmp(tok,"ℤ") || !strcmp(tok,"𝔹");
}
static void next(void) {
    while(*pos==' ') ++pos;
    char *start=pos;
    if(!*pos || !strncmp(pos,"--",2)) { tok[0]=0; return; }
    if(!strncmp(pos,"→",3) || !strncmp(pos,"↦",3) || !strncmp(pos,"⟨",3) || !strncmp(pos,"⟩",3)) pos+=3;
    else if(!strncmp(pos,"λ",2) || !strncmp(pos,"×",2)) pos+=2;
    else if(!strncmp(pos,"ℕ",3) || !strncmp(pos,"ℤ",3)) pos+=3;
    else if(!strncmp(pos,"𝔹",4) || !strncmp(pos,"𝕀",4)) pos+=4;
    else if(letter(*pos) || isdigit((unsigned char)*pos)) {
        do { ++pos; } while(letter(*pos) || isdigit((unsigned char)*pos));
    } else if(strchr("():=.{};@[]|",*pos)) ++pos;
    else fail("unsupported token");
    size_t n=(size_t)(pos-start);
    if(n>=sizeof tok) fail("token too long");
    memcpy(tok,start,n);
    tok[n]=0;
}
static bool take(const char *s) {
    if(!is(s)) return false;
    next();
    return true;
}
static void need(const char *s) { if(!take(s)) fail("unexpected token"); }
static void name(Name out) {
    if(!identifier() || is("in") || is("let") || is("the") || is("elim") || is("Type") || is("_")) fail("expected identifier");
    strcpy(out,tok);
    next();
}
static Id expr(unsigned env,unsigned d);
static unsigned number(void) {
        if(tok[0]=='0' && tok[1]) fail("leading zero");
        if(!tok[0] || strspn(tok,"0123456789")!=strlen(tok) || strlen(tok)>5)
            fail("bad universe level");
        unsigned level=(unsigned)strtoul(tok,NULL,10);
        if(level>=65535) fail("universe limit");
        next();
        return level;
}
static Name labels[DEFINITIONS];
static unsigned label_count;
static Id intern_label(const char *key) {
    for(unsigned i=0;i<label_count;i++) if(!strcmp(key,labels[i])) return i;
    if(label_count==DEFINITIONS) fail("label limit");
    strcpy(labels[label_count],key);
    return label_count++;
}
static Id label(void) {
    Name key;
    if(isdigit((unsigned char)*tok)) {
        if(strspn(tok,"0123456789")!=strlen(tok) || (tok[0]=='0' && tok[1]) || strlen(tok)>9)
            fail("invalid label");
        strcpy(key,tok);
        next();
    } else name(key);
    return intern_label(key);
}
static Id row_expr(unsigned env,unsigned d,bool literal) {
    enum Kind kind=literal ? REC : ROW;
    Id root=node(kind,0,0), end=root;
    need("{");
    if(take("}")) return root;
    for(;;) {
        step(d);
        if(env>=DEPTH) fail("too many fields");
        Id key=label();
        for(Id r=root;r!=end;r=t[r].b)
            if(t[t[r].a].b==key) fail("duplicate label");
        need(literal ? "=" : ":");
        Id value=expr(env,d+1);
        t[end].a=node(FIELD,value,key);
        t[end].b=node(kind,0,0);
        end=t[end].b;
        if(take("}")) break;
        need(";");
        if(!literal) strcpy(local[env++],labels[key]);
    }
    return root;
}
static Id atom(unsigned env,unsigned d);
static Id simple(unsigned env,unsigned d) {
    if(is("{")) return row_expr(env,d,false);
    if(take("record")) return row_expr(env,d,true);
    step(d);
    if(take("(")) {
        Id x=expr(env,d+1);
        need(")");
        return x;
    }
    if(take("𝕀")) return node(INTERVAL,0,0);
    if(is("0") || is("1")) return node(POINT,number(),0);
    if(take("Type")) {
        unsigned level=number();
        return node(U,level,0);
    }
    if(take("Ext")) {
        if(env>=DEPTH) fail("extension limit");
        need("(");
        unsigned n=env;
        do {
            if(n>=DEPTH) fail("dimension limit");
            if(take("_")) local[n++][0]=0;
            else name(local[n++]);
        } while(!is("."));
        Name key;
        strcpy(key,local[env]);
        if(!is(".") || *pos!=' ') fail("bad extension binder");
        next();
        Id family=expr(n,d+1);
        need(")");
        need("[");
        if(n>env+1) {
            need("]");
            return node(CUBE,n-env-1,family);
        }
        Id ends[2]={0,0};
        if(!take("]")) {
            do {
                if(!key[0]) fail("unnamed face");
                need(key);
                need("=");
                unsigned side=number();
                if(side>1 || ends[side]) fail("invalid extension face");
                need("↦");
                Id value=expr(env+1,d+1);
                ends[side]=instantiate(value,node(POINT,side,0));
            } while(take("|"));
            need("]");
        }
        return node(PATH,family,node(ENDS,ends[0],ends[1]));
    }
    if(is("Path") || is("PathP")) {
        bool dependent=is("PathP");
        next();
        Id family;
        if(dependent) {
            if(env>=DEPTH) fail("path depth");
            need("(");
            if(take("_")) local[env][0]=0;
            else name(local[env]);
            if(!is(".") || *pos!=' ') fail("bad path binder");
            next();
            family=expr(env+1,d+1);
            need(")");
        } else family=walk(atom(env,d+1),0,false,1,0);
        Id left=atom(env,d+1);
        Id right=atom(env,d+1);
        return node(PATH,family,node(ENDS,left,right));
    }
    if(take("the")) {
        Id type=atom(env,d+1);
        return node(ASC,type,atom(env,d+1));
    }
    if(take("elim")) {
        Id sort=atom(env,d+1);
        if(t[sort].k!=SORT) fail("expected sort");
        need("{");
        unsigned level=number();
        need("}");
        return eliminator(sort,level);
    }
    Name s;
    name(s);
    for(unsigned i=env;i;i--) if(!strcmp(local[i-1],s)) return node(VAR,env-i,0);
    for(unsigned i=0;i<count;i++) if(!strcmp(names[i],s)) return globals[i];
    fail("unknown name");
}
static Id atom(unsigned env,unsigned d) {
    Id x=simple(env,d);
    while(is(".")) {
        if(pos-buf<2 || pos[-2]==' ' || *pos==' ') fail("projection whitespace");
        next();
        x=node(PROJ,x,label());
    }
    return x;
}
static Id spine(unsigned env,unsigned d) {
    Id x=atom(env,d+1);
    unsigned args=0;
    Id root=x;
    while(is("(") || is("{") || is("0") || is("1") || (identifier() && !is("in"))) {
        Id arg=atom(env,d+1);
        if(t[arg].k==CTOR && data[t[arg].b].fields) fail("constructor arity");
        if(t[arg].k==ELIM) fail("eliminator arity");
        x=app(x,arg);
        args++;
    }
    if(t[root].k==CTOR && args!=data[t[root].b].fields) fail("constructor arity");
    if(t[root].k==ELIM && args!=data[t[root].b].cases+2+(data[t[root].b].parameter!=0)) fail("eliminator arity");
    if(take("@")) {
        Id coords=0;
        unsigned n=0;
        do {
        Id r;
        if(is("0") || is("1")) r=node(POINT,number(),0);
        else {
            if(!identifier()) fail("expected dimension name");
            Name key;
            name(key);
            unsigned i=env;
            while(i && strcmp(local[i-1],key)) --i;
            if(!i) fail("unknown dimension");
            r=var(env-i);
        }
        if(++n>=DEPTH) fail("coordinate limit");
        coords=node(ENDS,r,coords);
        } while((identifier() && !is("in")) || is("0") || is("1"));
        x=node(AT,x,n==1 ? t[coords].a : coords);
    }
    return x;
}
#include "product.h"
static Id expr(unsigned env,unsigned d) {
    step(d);
    if(env>=DEPTH) fail("binder limit");
    if(take("⟨")) {
        unsigned n=env;
        do {
            if(n>=DEPTH) fail("dimension limit");
            if(take("_")) local[n++][0]=0;
            else name(local[n++]);
        } while(!is("⟩"));
        next();
        return node(PLAM,n-env-1,expr(n,d+1));
    }
    if(take("let")) {
        Name binder;
        name(binder);
        need(":");
        Id type=expr(env,d+1);
        need("=");
        Id value=expr(env,d+1);
        need("in");
        strcpy(local[env],binder);
        Id body=expr(env+1,d+1);
        return node(LET,node(ASC,type,value),body);
    }
    if(take("λ")) {
        unsigned n=env;
        bool dim[DEPTH];
        do {
            bool group=take("(");
            do {
                if(n>=DEPTH) fail("binder limit");
                dim[n]=group;
                if(take("_")) local[n++][0]=0;
                else name(local[n++]);
            } while(group && !is(":"));
            if(group) { need(":"); need("𝕀"); need(")"); }
        } while(!is("."));
        if(*pos!=' ') fail("missing space after binder");
        next();
        Id body=expr(n,d+1);
        while(n>env) { --n; body=node(LAM,dim[n],body); }
        return body;
    }
    if(is("(") && !named_component(false)) {
        char *saved=pos;
        next();
        unsigned width=0;
        while(identifier() && !is("Type") && !is("in") && !is("let") && !is("the") && !is("elim")) {
            ++width;
            next();
        }
        if(width && take(":")) {
            if(width>=DEPTH-env) fail("parameter group limit");
            Id domain=expr(env,d+1);
            need(")");
            char *after=pos;
            Name token;
            strcpy(token,tok);
            pos=saved;
            next();
            for(unsigned j=0;j<width;j++) {
                if(take("_")) local[env+j][0]=0;
                else name(local[env+j]);
            }
            pos=after;
            strcpy(tok,token);
            if(!take("→")) {
                char *again=pos;
                need("(");
                if(!identifier()) fail("missing arrow");
                while(identifier()) next();
                if(!is(":")) fail("missing arrow");
                pos=again;
                strcpy(tok,"(");
            }
            Id body=expr(env+width,d+1);
            while(width) {
                --width;
                body=pi(width ? walk(domain,0,false,width,0) : domain,body);
            }
            return body;
        }
        pos=saved;
        strcpy(tok,"(");
    }
    Name binder;
    Id x=component(env,d,binder);
    if(is("×")) x=product(env,d+1,x,binder);
    if(take("→")) {
        local[env][0]=0;
        return node(PI,x,expr(env+1,d+1));
    }
    return x;
}
#include "layout.h"
#include "declarations.h"
int main(int argc,char **argv) {
    bool open=argc==2 && !strcmp(argv[1],"--allow-axioms");
    if(argc!=1 && !open) fail("usage: cedar [--allow-axioms]");
    bool more=read_line();
    while(more) {
        fuel=1000000;
        if(buf[0]==' ') fail("unexpected indentation");
        checking="";
        if(take("data")) { more=datatype(); continue; }
        bool axiom=take("axiom");
        if(axiom && !open) fail("assumptions disabled");
        fresh_name();
        checking=names[count];
        need(":");
        Id type=expr(0,0);
        if(tok[0]) fail("extra signature input");
        Id mark=used;
        formation(type,0,0);
        used=mark;
        if(axiom) {
            fprintf(stderr,"assumption %s at line %u\n",names[count],line);
            globals[count]=node(PARAM,type,count);
            ++count;
            ++assumptions;
            more=read_line();
            continue;
        }
        if(!read_line() || buf[0]==' ') fail("missing definition");
        need(names[count]);
        unsigned n=0;
        while(!is("=")) {
            if(n>=DEPTH) fail("parameter limit");
            name(local[n++]);
        }
        need("=");
        Id body=expr(n,0);
        if(tok[0]) fail("extra body input");
        while(n) { --n; body=node(LAM,0,body); }
        mark=used;
        check(body,type,0,0);
        used=mark;
        globals[count++]=node(GLOBAL,type,body);
        more=read_line();
    }
    if(!count) fail("empty module");
    if(assumptions) printf("Conditional on %u assumptions. ",assumptions);
    printf("Checked %u definitions, %u retained nodes\n",count,used);
    return 0;
}
