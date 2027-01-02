/* C17. Closed definitions, de Bruijn indices, predicative universes.
   All allocation and normalization limits fail closed. */
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <stdbool.h>

enum { NODES=1<<22, DEPTH=832, TRAVERSAL_LIMIT=640, STEP_LIMIT=4000000, LINE=65536, DEFINITIONS=8192 };
typedef uint32_t Id;
enum Kind { U, VAR, PI, LAM, APP, ASC, LET, ROW, REC, FIELD, PROJ, PATH, ENDS, PLAM, AT, CUBE, SUB, IN_S, OUT_S, PROOF_SORT, SYS, BOX, BOX_SYS, CAP, VTYPE, VIN, VPROJ, POINT, INTERVAL, PRETYPE, GLOBAL, SORT, CTOR, ELIM, PARAM, RSORT, LEVEL, LAPPLY, COF_TOP, COF_BOT, COF_EQ, COF_AND, COF_OR, COE, HCOM, HCOM_SYS, FCOE, TCOE, COF_TYPE, STAR, SYM, SEALED };
enum DomSort { DOM_TERM=0, DOM_DIM=1, DOM_COF=2, DOM_PROOF=3 };
static bool is_ext_sort(enum Kind k) {
    return k==INTERVAL || k==COF_TYPE || k==PROOF_SORT;
}
/* Pack metadata alongside the tag. Both payload words retain all 32 bits.
   bound is a conservative upper bound on free de Bruijn indices plus one.
   UINT8_MAX means unknown, including for nodes patched after allocation. */
typedef struct { uint8_t k,bound; uint16_t hint; Id a,b; } Term;
_Static_assert(SEALED<=UINT8_MAX,"term tag width");
_Static_assert(sizeof(Term)==12,"unexpected term padding");
static Term t[NODES];
static Id used=1,ctx[DEPTH];
static unsigned line, fuel, assumptions;
static const char *checking="";
static bool diagnostic_tsv,surface_diagnostics;
static struct {
    uint64_t allocations,steps;
    unsigned peak_nodes,peak_cof,depth;
} metrics;
static void diagnostic(const char *kind,const char *rule,unsigned at,const char *decl) {
    if(!diagnostic_tsv) return;
    /* The surface checker reports failed constructor unification at
       the expected type. Core callers distinguish its index judgment. */
    if(surface_diagnostics) {
        if(!strcmp(kind,"IndexMismatch")) kind="TypeMismatch";
        else if(!strcmp(kind,"UnboundName")) kind="Scope";
        else if(!strcmp(kind,"ExpectedFunction")) kind="ExpectedFunctionType";
    }
    fprintf(stderr,"@cedar\t%s\t%u\t%s\t",kind,at,rule);
    for(const unsigned char *p=(const unsigned char *)decl;*p;p++) {
        if(*p<32 || *p==127 || *p=='%') fprintf(stderr,"%%%02X",(unsigned)*p);
        else fputc(*p,stderr);
    }
    fputc('\n',stderr);
}
#define reject_as(kind,msg) fail_at((kind),__func__,line,checking,(msg))
#define fail(msg) reject_as("Unclassified",(msg))
#define parse_error(msg) fail_at("Parse",__func__,line,checking,(msg))
static _Noreturn void fail_at(const char *kind,const char *rule,unsigned at,const char *decl,const char *msg) {
    diagnostic(kind,rule,at,decl);
    fprintf(stderr,"line %u: %s [%s]\n",at,msg,decl);
    exit(1);
}
static void spend_step(unsigned d,const char *site) {
    if(d>=TRAVERSAL_LIMIT || !fuel) {
        diagnostic("ResourceLimit",site,line,checking);
        fprintf(stderr,"line %u: %s limit in %s [%s]\n",line,
                d>=TRAVERSAL_LIMIT ? "depth" : "step",site,checking);
        exit(1);
    }
    --fuel;
    ++metrics.steps;
    if(d>metrics.depth) metrics.depth=d;
}
#define step(d) spend_step((d),__func__)
static Id node(enum Kind k, Id a, Id b) {
    if(used==NODES) fail("arena exhausted");
    t[used]=(Term){.k=(uint8_t)k,.a=a,.b=b};
    unsigned bound=UINT8_MAX;
    switch(k) {
    case VAR:
        if(a<UINT8_MAX-1) bound=a+1;
        break;
    case U: case POINT: case GLOBAL: case CTOR: case ELIM: case SORT:
    case PARAM: case RSORT: case SEALED: case LEVEL:
    case COF_TOP: case COF_BOT: case INTERVAL: case PRETYPE:
    case SYM: case COF_TYPE: case STAR:
        /* These heads are atomic in walk_term. */
        bound=0;
        break;
    case FIELD: case PROJ:
        /* b is a label, not a term. */
        if(a && a<used) bound=t[a].bound;
        break;
    case PI: case LET:
        if(a && b && a<used && b<used && t[b].bound!=UINT8_MAX) {
            unsigned outer=t[b].bound ? t[b].bound-1u : 0;
            bound=t[a].bound>outer ? t[a].bound : outer;
        }
        break;
    case PLAM: case CUBE:
        if(b && b<used && t[b].bound!=UINT8_MAX)
            bound=t[b].bound>a ? t[b].bound-a-1u : 0;
        break;
    /* Restrict propagation to immutable children. List tails, record
       rows and systems can be patched after node() returns. */
    case LAPPLY: case COF_EQ: case COF_AND: case COF_OR: case ASC:
    case APP:
        if(a && b && a<used && b<used)
            bound=t[a].bound>t[b].bound ? t[a].bound : t[b].bound;
        break;
    case LAM:
        if((a&3u)!=DOM_PROOF && b && b<used && t[b].bound!=UINT8_MAX)
            bound=t[b].bound ? t[b].bound-1u : 0;
        break;
    default: break;
    }
    t[used].bound=(uint8_t)bound;
    ++metrics.allocations;
    if(used+1>metrics.peak_nodes) metrics.peak_nodes=used+1;
    return used++;
}
static Id copy_hint(Id dst,Id src) {
    t[dst].hint=t[src].hint;
    return dst;
}
/* Levels are saturated max-plus forms: a constant and per-variable
   offsets, canonicalized (maximum offset per variable, a constant
   dominated by a variable offset is dropped) and interned, so level
   equality is id equality. formation() returns a level id, or
   LARGE for a pretype. a <= b holds, for all valuations of the
   variables, exactly when every term of a is matched in b: a
   constant by b's constant or a variable offset reaching it, and a
   variable only by the same variable at no smaller offset. */
enum { LARGE=65536, LEVEL_VARS=8, LEVEL_LIMIT=8192 };
/* Source numerals are bounded separately. Composing level substitutions
   across declarations may produce offsets wider than any literal. */
typedef uint64_t Offset;
typedef struct { Offset c,off[LEVEL_VARS]; unsigned n,var[LEVEL_VARS]; } LevelForm;
static LevelForm levels[LEVEL_LIMIT];
static unsigned level_count, level_atoms_used;
static unsigned fresh_level_atom(void) {
    if(level_atoms_used>=LEVEL_LIMIT) fail("level parameter limit");
    return level_atoms_used++;
}
static unsigned level_intern(Offset c,unsigned *vars,Offset *offs,unsigned n) {
    unsigned mv[LEVEL_VARS];
    Offset mo[LEVEL_VARS];
    unsigned mn=0;
    for(unsigned i=0;i<n;i++) {
        unsigned j;
        for(j=0;j<mn;j++) if(mv[j]==vars[i]) { if(offs[i]>mo[j]) mo[j]=offs[i]; break; }
        if(j==mn) {
            if(mn>=LEVEL_VARS) fail("level limit");
            mv[mn]=vars[i]; mo[mn]=offs[i]; ++mn;
        }
    }
    for(unsigned i=1;i<mn;i++) {
        unsigned v=mv[i], j=i;
        Offset o=mo[i];
        while(j>0 && mv[j-1]>v) { mv[j]=mv[j-1]; mo[j]=mo[j-1]; --j; }
        mv[j]=v; mo[j]=o;
    }
    if(c) for(unsigned i=0;i<mn;i++) if(mo[i]>=c) { c=0; break; }
    for(unsigned i=0;i<level_count;i++) {
        LevelForm *f=&levels[i];
        if(f->c!=c || f->n!=mn) continue;
        unsigned j;
        for(j=0;j<mn;j++) if(f->var[j]!=mv[j] || f->off[j]!=mo[j]) break;
        if(j==mn) return i;
    }
    if(level_count>=LEVEL_LIMIT) fail("level limit");
    LevelForm *f=&levels[level_count];
    f->c=c; f->n=mn;
    for(unsigned i=0;i<mn;i++) { f->var[i]=mv[i]; f->off[i]=mo[i]; }
    return level_count++;
}
static unsigned level_const(Offset c) { return level_intern(c,NULL,NULL,0); }
static unsigned level_var(unsigned atom) { Offset o=0; return level_intern(0,&atom,&o,1); }
static unsigned level_shift(unsigned id,Offset k) {
    if(!k) return id;
    LevelForm *f=&levels[id];
    unsigned vars[LEVEL_VARS];
    Offset offs[LEVEL_VARS];
    if(f->c>UINT64_MAX-k) fail("level limit");
    for(unsigned i=0;i<f->n;i++) {
        if(f->off[i]>UINT64_MAX-k) fail("level limit");
        vars[i]=f->var[i]; offs[i]=f->off[i]+k;
    }
    return level_intern(f->c+k,vars,offs,f->n);
}
static unsigned level_join(unsigned a,unsigned b) {
    if(a==b) return a;
    LevelForm *fa=&levels[a], *fb=&levels[b];
    unsigned vars[2*LEVEL_VARS];
    Offset offs[2*LEVEL_VARS];
    unsigned n=0;
    for(unsigned i=0;i<fa->n;i++) { vars[n]=fa->var[i]; offs[n]=fa->off[i]; ++n; }
    for(unsigned i=0;i<fb->n;i++) { vars[n]=fb->var[i]; offs[n]=fb->off[i]; ++n; }
    return level_intern(fa->c>fb->c?fa->c:fb->c,vars,offs,n);
}
static bool level_leq(unsigned a,unsigned b) {
    if(a==LARGE || b==LARGE) return false;
    LevelForm *fa=&levels[a], *fb=&levels[b];
    if(fa->c>fb->c) {
        bool ok=false;
        for(unsigned i=0;i<fb->n;i++) if(fa->c<=fb->off[i]) ok=true;
        if(!ok) return false;
    }
    for(unsigned i=0;i<fa->n;i++) {
        bool ok=false;
        for(unsigned j=0;j<fb->n;j++)
            if(fb->var[j]==fa->var[i] && fa->off[i]<=fb->off[j]) ok=true;
        if(!ok) return false;
    }
    return true;
}
static unsigned level_subst(unsigned id,unsigned *atoms,unsigned *vals,unsigned n) {
    LevelForm *f=&levels[id];
    unsigned r=level_const(f->c);
    for(unsigned i=0;i<f->n;i++) {
        unsigned k;
        for(k=0;k<n;k++) if(atoms[k]==f->var[i]) break;
        unsigned t=k<n ? level_shift(vals[k],f->off[i]) : level_intern(0,&f->var[i],&f->off[i],1);
        r=level_join(r,t);
    }
    return r;
}
/* Substitute the deleted binder at cutoff c, or weaken free variables
   by n when sub is false. Inserted terms must cross c local binders. */
/* A shared subterm has the same substitution only at the same cutoff,
   with the same argument and mode. A cache generation lasts one walk.
   No entry can survive a rollback of the scratch arena. */
enum { WALK_SLOTS=16384 };
typedef struct { unsigned generation,cutoff; Id x,arg,result; bool substitute; } WalkEntry;
static WalkEntry walks[WALK_SLOTS];
static unsigned walk_generation;
static Id walk_term(Id x,unsigned c,bool sub,Id n,unsigned d);
static Id walk_cached(Id x,unsigned c,bool sub,Id n,unsigned d) {
    if(!x || (!sub && !n)) return x;
    if(t[x].bound!=UINT8_MAX && t[x].bound<=c) return x;
    unsigned hash=x*2654435761u ^ c*2246822519u ^ n*3266489917u ^ (unsigned)sub;
    WalkEntry *entry=&walks[hash % WALK_SLOTS];
    if(entry->generation==walk_generation && entry->x==x && entry->cutoff==c &&
       entry->substitute==sub && entry->arg==n) return entry->result;
    Id result=walk_term(x,c,sub,n,d);
    *entry=(WalkEntry){walk_generation,c,x,n,result,sub};
    return result;
}
static Id walk(Id x,unsigned c,bool sub,Id n,unsigned d) {
    if(++walk_generation==0) {
        memset(walks,0,sizeof walks);
        ++walk_generation;
    }
    return walk_cached(x,c,sub,n,d);
}
static Id walk_term(Id x, unsigned c, bool sub, Id n, unsigned d) {
    step(d);
    if(!x) return 0;
    Term e=t[x];
    if((e.k==ROW || e.k==REC) && !e.a) return x;
    if(e.k==CUBE || e.k==PLAM) {
        Id body=walk_cached(e.b,c+e.a+1,sub,n,d+1);
        return body==e.b ? x : copy_hint(node(e.k,e.a,body),x);
    }
    if(e.k==LAPPLY) {
        Id a=walk_cached(e.a,c,sub,n,d+1);
        Id b=walk_cached(e.b,c,sub,n,d+1);
        return a==e.a && b==e.b ? x : node(LAPPLY,a,b);
    }
    if(e.k==FIELD || e.k==PROJ) {
        Id v=walk_cached(e.a,c,sub,n,d+1);
        return v==e.a ? x : node(e.k,v,e.b);
    }
    if(e.k==COF_TOP || e.k==COF_BOT) return x;
    if(e.k==COF_EQ || e.k==COF_AND || e.k==COF_OR) {
        Id a=walk_cached(e.a,c,sub,n,d+1), b=walk_cached(e.b,c,sub,n,d+1);
        return a==e.a && b==e.b ? x : node(e.k,a,b);
    }
    if(e.k==COE || e.k==FCOE) {
        Term rs=t[e.a], ba=t[e.b];
        Id r=walk_cached(rs.a,c,sub,n,d+1), s=walk_cached(rs.b,c,sub,n,d+1);
        Id A=walk_cached(ba.a,c+1,sub,n,d+1), arg=walk_cached(ba.b,c,sub,n,d+1);
        return (r==rs.a && s==rs.b && A==ba.a && arg==ba.b) ? x : copy_hint(node(e.k,node(ENDS,r,s),node(ENDS,A,arg)),x);
    }
    if(e.k==TCOE) {
        Term rs=t[e.a], sa=t[e.b], si=t[sa.a];
        Id r=walk_cached(rs.a,c,sub,n,d+1), s=walk_cached(rs.b,c,sub,n,d+1);
        Id sl=walk_cached(si.a,c+1,sub,n,d+1), idx=walk_cached(si.b,c,sub,n,d+1), arg=walk_cached(sa.b,c,sub,n,d+1);
        return (r==rs.a && s==rs.b && sl==si.a && idx==si.b && arg==sa.b) ? x : copy_hint(node(TCOE,node(ENDS,r,s),node(ENDS,node(ENDS,sl,idx),arg)),x);
    }
    if(e.k==HCOM || e.k==BOX || e.k==CAP) {
        Term rs=t[e.a], a_sc=t[e.b], sc=t[a_sc.b];
        Id r=walk_cached(rs.a,c,sub,n,d+1), s=walk_cached(rs.b,c,sub,n,d+1);
        Id ty=walk_cached(a_sc.a,c,sub,n,d+1), sys=walk_cached(sc.a,c,sub,n,d+1), cap=walk_cached(sc.b,c,sub,n,d+1);
        return (r==rs.a && s==rs.b && ty==a_sc.a && sys==sc.a && cap==sc.b) ? x : node(e.k,node(ENDS,r,s),node(ENDS,ty,node(ENDS,sys,cap)));
    }
    if(e.k==BOX_SYS) {
        Term pbu=t[e.a], bu=t[pbu.b];
        Id phi=walk_cached(pbu.a,c,sub,n,d+1), bl=walk_cached(bu.a,c+1,sub,n,d+1), u=walk_cached(bu.b,c,sub,n,d+1), rest=walk_cached(e.b,c,sub,n,d+1);
        return (phi==pbu.a && bl==bu.a && u==bu.b && rest==e.b) ? x : copy_hint(node(BOX_SYS,node(ENDS,phi,node(ENDS,bl,u)),rest),x);
    }
    if(e.k==HCOM_SYS) {
        Term pb=t[e.a];
        Id phi=walk_cached(pb.a,c,sub,n,d+1), body=walk_cached(pb.b,c+1,sub,n,d+1), rest=walk_cached(e.b,c,sub,n,d+1);
        return (phi==pb.a && body==pb.b && rest==e.b) ? x : copy_hint(node(HCOM_SYS,node(ENDS,phi,body),rest),x);
    }
    if(e.k==U || e.k>=POINT) return x;
    if(e.k==VAR) {
        if(e.a<c) return x;
        if(sub && e.a==c) return walk_cached(n,0,false,c,d+1);
        if(!sub && e.a>UINT32_MAX-n) fail("index overflow");
        return node(VAR,sub ? e.a-1 : e.a+n,0);
    }
    if(e.k==LAM && (e.a&3u)==DOM_PROOF) {
        Term pb=t[e.b];
        Id p=walk_cached(pb.a,c,sub,n,d+1), b=walk_cached(pb.b,c+1,sub,n,d+1);
        return (p==pb.a && b==pb.b) ? x : copy_hint(node(LAM,e.a,node(ENDS,p,b)),x);
    }
    Id a=(e.k==LAM) ? e.a : walk_cached(e.a,c+(e.k==PATH),sub,n,d+1);
    Id b=walk_cached(e.b,c+(e.k==PI || e.k==LAM || e.k==LET || e.k==ROW),sub,n,d+1);
    if(a==e.a && b==e.b) return x;
    Id result=copy_hint(node(e.k,a,b),x);
    /* Rows are linked incrementally when parsed, so node() cannot
       assume their tails are final. A row rebuilt by substitution
       has a complete tail. Record closedness only when every field
       is already closed, even without using the row's binders. */
    if(e.k==ROW && a && b && t[a].k==FIELD && !t[a].bound &&
       t[b].k==ROW && (!t[b].a || !t[b].bound))
        t[result].bound=0;
    return result;
}
static Id instantiate(Id body,Id arg) {
    return walk(body,0,true,arg,0);
}
/* Read exactly n adjacent dimension binders, independent of grouping.
   Regrouping preserves binder order and hence all de Bruijn indices.
   Leave surplus binders for checking at the resulting family. */
static Id dimension_body(Id x,unsigned n,unsigned d) {
    while(n) {
        step(d);
        if(!x || t[x].k!=PLAM) fail("wrong dimension count");
        unsigned width=t[x].a+1;
        if(width>n) return node(PLAM,width-n-1,t[x].b);
        n-=width;
        x=t[x].b;
    }
    return x;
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
/* Substitute level variables throughout a term. Level arguments
   are atoms; every universe and level node is rewritten through
   level_subst, binders pass through unchanged. */
static Id subst_levels(Id x,unsigned *atoms,unsigned *vals,unsigned n,unsigned d) {
    step(d);
    if(!x) return x;
    Term e=t[x];
    if(e.k==U || e.k==LEVEL) {
        unsigned v=level_subst(e.a,atoms,vals,n);
        return v==e.a ? x : node(e.k,v,0);
    }
    if((e.k==ROW || e.k==REC) && !e.a) return x;
    if(e.k==CUBE || e.k==PLAM) {
        Id body=subst_levels(e.b,atoms,vals,n,d+1);
        return body==e.b ? x : node(e.k,e.a,body);
    }
    if(e.k==FIELD || e.k==PROJ) {
        Id v=subst_levels(e.a,atoms,vals,n,d+1);
        return v==e.a ? x : node(e.k,v,e.b);
    }
    if(e.k==LAPPLY) {
        Id a=subst_levels(e.a,atoms,vals,n,d+1);
        Id b=subst_levels(e.b,atoms,vals,n,d+1);
        return a==e.a && b==e.b ? x : node(LAPPLY,a,b);
    }
    if(e.k==COE || e.k==FCOE || e.k==TCOE || e.k==HCOM || e.k==HCOM_SYS || e.k==BOX || e.k==BOX_SYS || e.k==CAP) {
        Id a=subst_levels(e.a,atoms,vals,n,d+1);
        Id b=subst_levels(e.b,atoms,vals,n,d+1);
        return a==e.a && b==e.b ? x : copy_hint(node(e.k,a,b),x);
    }
    if(e.k==ELIM) {
        Id a=subst_levels(e.a,atoms,vals,n,d+1);
        return a==e.a ? x : node(ELIM,a,e.b);
    }
    if(e.k==VAR || e.k>=POINT) return x;
    if(e.k==LAM && (e.a&3u)==DOM_PROOF) {
        Term pb=t[e.b];
        Id p=subst_levels(pb.a,atoms,vals,n,d+1), b=subst_levels(pb.b,atoms,vals,n,d+1);
        return (p==pb.a && b==pb.b) ? x : copy_hint(node(LAM,e.a,node(ENDS,p,b)),x);
    }
    Id a=(e.k==LAM) ? e.a : subst_levels(e.a,atoms,vals,n,d+1);
    Id b=subst_levels(e.b,atoms,vals,n,d+1);
    return a==e.a && b==e.b ? x : copy_hint(node(e.k,a,b),x);
}
/* Level argument chain (ENDS of LEVEL nodes, last argument first)
   collected in argument order. */
static unsigned collect_levels(Id chain,unsigned *out,unsigned max) {
    unsigned rev[DEPTH];
    unsigned n=0;
    for(Id c=chain;c;) {
        if(t[c].k!=ENDS) fail("bad level arguments");
        if(n>=DEPTH || n>=max) fail("level argument limit");
        if(t[t[c].a].k!=LEVEL) fail("bad level arguments");
        rev[n++]=t[t[c].a].a;
        c=t[c].b;
    }
    for(unsigned i=0;i<n;i++) out[i]=rev[n-1-i];
    return n;
}
/* If the spine head of x carries level arguments, collect them. */
static bool level_chain(Id x,unsigned *out,unsigned *n,unsigned max) {
    Id h=x;
    while(t[h].k==APP) h=t[h].a;
    if(t[h].k!=LAPPLY) { *n=0; return false; }
    *n=collect_levels(t[h].b,out,max);
    return true;
}
/* Lift variables by segment. bound[r] is the first index of segment
   r+1 and inc[r] the extra shift that segment receives over the
   previous one; segments are applied from the outermost inward so
   every segment accumulates exactly its total shift. */
static Id lift_telescope(Id x,unsigned *bound,unsigned *inc,unsigned nseg) {
    for(unsigned r=nseg;r;) { unsigned i=--r; if(inc[i]) x=walk(x,bound[i],false,inc[i],0); }
    return x;
}
/* Traversals mirroring walk's binder offsets. scan_vars_set reports
   a variable referring to one of the given binder positions from
   the inside, ignoring variables bound within the term itself. */
static bool scan_vars_set(Id x,unsigned depth,Id *bad,unsigned nbad,unsigned d) {
    step(d);
    if(!x) return false;
    Term e=t[x];
    if((e.k==ROW || e.k==REC) && !e.a) return false;
    if(e.k==CUBE || e.k==PLAM) return scan_vars_set(e.b,depth+e.a+1,bad,nbad,d+1);
    if(e.k==FIELD || e.k==PROJ) return scan_vars_set(e.a,depth,bad,nbad,d+1);
    if(e.k==LAPPLY) return scan_vars_set(e.a,depth,bad,nbad,d+1) || scan_vars_set(e.b,depth,bad,nbad,d+1);
    if(e.k==VAR) {
        if(e.a<depth) return false;
        unsigned rel=e.a-depth;
        for(unsigned i=0;i<nbad;i++) if(bad[i]==rel) return true;
        return false;
    }
    if(e.k==COF_TOP || e.k==COF_BOT) return false;
    if(e.k==COF_EQ || e.k==COF_AND || e.k==COF_OR) return scan_vars_set(e.a,depth,bad,nbad,d+1) || scan_vars_set(e.b,depth,bad,nbad,d+1);
    if(e.k==COE || e.k==FCOE) {
        Term rs=t[e.a], ba=t[e.b];
        return scan_vars_set(rs.a,depth,bad,nbad,d+1) || scan_vars_set(rs.b,depth,bad,nbad,d+1)
            || scan_vars_set(ba.a,depth+1,bad,nbad,d+1) || scan_vars_set(ba.b,depth,bad,nbad,d+1);
    }
    if(e.k==TCOE) {
        Term rs=t[e.a], sa=t[e.b], si=t[sa.a];
        return scan_vars_set(rs.a,depth,bad,nbad,d+1) || scan_vars_set(rs.b,depth,bad,nbad,d+1)
            || scan_vars_set(si.a,depth+1,bad,nbad,d+1) || scan_vars_set(si.b,depth,bad,nbad,d+1)
            || scan_vars_set(sa.b,depth,bad,nbad,d+1);
    }
    if(e.k==HCOM || e.k==BOX || e.k==CAP) {
        Term rs=t[e.a], a_sc=t[e.b], sc=t[a_sc.b];
        return scan_vars_set(rs.a,depth,bad,nbad,d+1) || scan_vars_set(rs.b,depth,bad,nbad,d+1)
            || scan_vars_set(a_sc.a,depth,bad,nbad,d+1) || scan_vars_set(sc.a,depth,bad,nbad,d+1)
            || scan_vars_set(sc.b,depth,bad,nbad,d+1);
    }
    if(e.k==BOX_SYS) {
        Term pbu=t[e.a], bu=t[pbu.b];
        return scan_vars_set(pbu.a,depth,bad,nbad,d+1) || scan_vars_set(bu.a,depth+1,bad,nbad,d+1)
            || scan_vars_set(bu.b,depth,bad,nbad,d+1) || scan_vars_set(e.b,depth,bad,nbad,d+1);
    }
    if(e.k==HCOM_SYS) {
        Term pb=t[e.a];
        return scan_vars_set(pb.a,depth,bad,nbad,d+1) || scan_vars_set(pb.b,depth+1,bad,nbad,d+1)
            || scan_vars_set(e.b,depth,bad,nbad,d+1);
    }
    if(e.k==ELIM) return scan_vars_set(e.a,depth,bad,nbad,d+1);
    if(e.k==U || e.k>=POINT) return false;
    if(e.k==LAM && (e.a&3u)==DOM_PROOF) {
        Term pb=t[e.b];
        return scan_vars_set(pb.a,depth,bad,nbad,d+1) || scan_vars_set(pb.b,depth+1,bad,nbad,d+1);
    }
    unsigned ad=(e.k==PATH) ? depth+1 : depth;
    unsigned bd=(e.k==PI || e.k==LAM || e.k==LET || e.k==ROW) ? depth+1 : depth;
    if(e.k!=LAM && scan_vars_set(e.a,ad,bad,nbad,d+1)) return true;
    return scan_vars_set(e.b,bd,bad,nbad,d+1);
}
static Id globals[DEFINITIONS];
static Id global_body[DEFINITIONS];
static Id sealed_phi[DEFINITIONS];
enum { PRIM_FIBER_IDX=DEFINITIONS-3, PRIM_ISCONTR_IDX=DEFINITIONS-2, PRIM_EQUIV_IDX=DEFINITIONS-1 };
static Id prim_label_0, prim_label_1;
static unsigned prim_atom;
static Id make_vtype(Id r,Id A,Id B,Id e) {
    return node(VTYPE,node(ENDS,r,A),node(ENDS,B,e));
}
static Id make_vin(Id r,Id A,Id B,Id e,Id u,Id v) {
    return node(VIN,node(ENDS,r,A),node(ENDS,B,node(ENDS,e,node(ENDS,u,v))));
}
static Id make_vproj(Id r,Id A,Id B,Id e,Id pr) {
    return node(VPROJ,node(ENDS,r,A),node(ENDS,B,node(ENDS,e,pr)));
}
static Id apply_equiv(unsigned lvl,Id A,Id B) {
    Id h=node(LAPPLY,globals[PRIM_EQUIV_IDX],node(ENDS,node(LEVEL,lvl,0),0));
    return node(APP,node(APP,h,A),B);
}
#include "inductive.h"
static Id head_ep(Id x,unsigned env,unsigned d);
static Id known_boundary(Id x,unsigned env,unsigned d);
#include "cubical.h"
static Id head(Id x,unsigned d) {
    while(t[x].k==APP || t[x].k==GLOBAL || t[x].k==SEALED || t[x].k==ASC || t[x].k==LET || t[x].k==PROJ || t[x].k==AT || t[x].k==LAPPLY || t[x].k==COE || t[x].k==FCOE || t[x].k==TCOE || t[x].k==HCOM || t[x].k==BOX || t[x].k==CAP || t[x].k==VTYPE || t[x].k==VIN || t[x].k==VPROJ || t[x].k==OUT_S || t[x].k==SYS) {
        if(t[x].k==VTYPE) {
            Term ra=t[t[x].a], be=t[t[x].b];
            if(cof_dims_equal(&cur_cof,ra.a,node(POINT,0,0),cur_cof.env)) { x=ra.b; continue; }
            if(cof_dims_equal(&cur_cof,ra.a,node(POINT,1,0),cur_cof.env)) { x=be.a; continue; }
            return x;
        }
        if(t[x].k==VIN) {
            Term ra=t[t[x].a], b_eu=t[t[x].b], e_uv=t[b_eu.b], uv=t[e_uv.b];
            if(cof_dims_equal(&cur_cof,ra.a,node(POINT,0,0),cur_cof.env)) { x=uv.a; continue; }
            if(cof_dims_equal(&cur_cof,ra.a,node(POINT,1,0),cur_cof.env)) { x=uv.b; continue; }
            return x;
        }
        if(t[x].k==VPROJ) {
            Term ra=t[t[x].a], b_ep=t[t[x].b], ep=t[b_ep.b];
            if(cof_dims_equal(&cur_cof,ra.a,node(POINT,0,0),cur_cof.env)) { x=app(node(PROJ,ep.a,prim_label_0),ep.b); continue; }
            if(cof_dims_equal(&cur_cof,ra.a,node(POINT,1,0),cur_cof.env)) { x=ep.b; continue; }
            Id pv=head(ep.b,d+1);
            if(t[pv].k==VIN) { x=t[t[t[t[pv].b].b].b].b; continue; }
            return pv==ep.b ? x : make_vproj(ra.a,ra.b,b_ep.a,ep.a,pv);
        }
        if(t[x].k==BOX) {
            Term rs=t[t[x].a], a_sc=t[t[x].b], sc=t[a_sc.b];
            if(cof_dims_equal(&cur_cof,rs.a,rs.b,cur_cof.env)) { x=sc.b; continue; }
            for(Id cur=sc.a;cur;cur=t[cur].b) {
                Term pbu=t[t[cur].a];
                if(cof_entails(&cur_cof,pbu.a,cur_cof.env)) { x=t[pbu.b].b; goto box_step; }
            }
            return x;
        box_step:
            continue;
        }
        if(t[x].k==CAP) {
            Term rs=t[t[x].a], a_sc=t[t[x].b], sc=t[a_sc.b];
            if(cof_dims_equal(&cur_cof,rs.a,rs.b,cur_cof.env)) { x=sc.b; continue; }
            for(Id cur=sc.a;cur;cur=t[cur].b) {
                Term pb=t[t[cur].a];
                if(cof_entails(&cur_cof,pb.a,cur_cof.env)) { x=make_coe(rs.b,rs.a,pb.b,sc.b); goto cap_step; }
            }
            Id pv=head(sc.b,d+1);
            if(t[pv].k==BOX) { x=t[t[t[pv].b].b].b; continue; }
            return pv==sc.b ? x : make_cap(rs.a,rs.b,a_sc.a,sc.a,pv);
        cap_step:
            continue;
        }
        if(t[x].k==SEALED) {
            if(cof_entails(&cur_cof,sealed_phi[t[x].b],cur_cof.env)) {
                x=global_body[t[x].b];
                continue;
            }
            return x;
        }
        if(t[x].k==LAPPLY && t[t[x].a].k==SEALED) {
            unsigned idx=t[t[x].a].b;
            if(cof_entails(&cur_cof,sealed_phi[idx],cur_cof.env)) {
                Data *s=&data[idx];
                unsigned lvls[FIELDS];
                unsigned nl=collect_levels(t[x].b,lvls,FIELDS);
                if(nl==s->nlevel) {
                    x=subst_levels(global_body[idx],s->levelatom,lvls,nl,d+1);
                    continue;
                }
            }
            return x;
        }
        if(t[x].k==OUT_S) {
            Id inner=head(t[x].a,d+1);
            if(t[inner].k==IN_S) { x=t[inner].a; continue; }
            return inner==t[x].a ? x : node(OUT_S,inner,0);
        }
        if(t[x].k==SYS) {
            for(Id cur=x;cur && t[cur].k==SYS && t[cur].a;cur=t[cur].b) {
                Term pb=t[t[cur].a];
                if(cof_entails(&cur_cof,pb.a,cur_cof.env)) { x=pb.b; goto sys_step; }
            }
            return x;
        sys_step:
            continue;
        }
        if(t[x].k==COE) {
            Id r=reduce_coe(x,d);
            if(r==x) return x;
            x=r;
            continue;
        }
        if(t[x].k==FCOE) {
            Id r=reduce_fcoe(x,d);
            if(r==x) return x;
            x=r;
            continue;
        }
        if(t[x].k==TCOE) {
            Id r=reduce_tcoe(x,d);
            if(r==x) return x;
            x=r;
            continue;
        }
        if(t[x].k==HCOM) {
            Id r=reduce_hcom(x,d);
            if(r==x) return x;
            x=r;
            continue;
        }
        if(t[x].k==LAPPLY) {
            step(d);
            if(t[t[x].a].k==GLOBAL) {
                Data *s=&data[t[t[x].a].b];
                unsigned lvls[FIELDS];
                unsigned nl=collect_levels(t[x].b,lvls,FIELDS);
                if(nl!=s->nlevel) fail("level argument arity");
                x=subst_levels(global_body[t[t[x].a].b],s->levelatom,lvls,nl,d+1);
                continue;
            }
            Id fn=head(t[x].a,d+1);
            if(fn==t[x].a) return x;
            x=node(LAPPLY,fn,t[x].b);
            continue;
        }
        if(t[x].k==AT) {
            step(d);
            /* On a face the checked signature can determine an endpoint
               without unfolding a recursive definition at a generic point. */
            if(cur_cof.active) {
                Id base=t[x].a;
                while(t[base].k==APP) { step(d); base=t[base].a; }
                if(t[base].k==GLOBAL) {
                    Id mark=used;
                    Id value=known_boundary(x,cur_cof.env,d+1);
                    if(value) { x=value; continue; }
                    used=mark;
                }
            }
            Id fn=head(t[x].a,d+1);
            if(t[fn].k!=PLAM) return fn==t[x].a ? x : node(AT,fn,t[x].b);
            unsigned n=1;
            if(t[t[x].b].k==ENDS) {
                n=0;
                for(Id q=t[x].b;q;q=t[q].b) {
                    if(t[q].k!=ENDS || ++n>=DEPTH) fail("coordinate limit");
                }
            }
            x=cube_at(dimension_body(fn,n,d+1),t[x].b,n);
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
        if(t[x].k==GLOBAL) {
            if(data[t[x].b].nlevel) return x;
            step(d);
            x=global_body[t[x].b];
            continue;
        }
        step(d);
        Id fn=head(t[x].a,d+1);
        if(t[fn].k!=LAM) {
            Id stuck=fn==t[x].a ? x : app(fn,t[x].b);
            /* Path constructor boundary reduction (CH Fig. 5): c {lvls} ps x̄ r̄ ≡ ⟦mₖ⟧ under φₖ[r̄]. */
            Id sp=stuck, sargs_rev[2*FIELDS];
            Id clvl=0;
            unsigned sn=0;
            while(t[sp].k==APP && sn<2*FIELDS) { sargs_rev[sn++]=t[sp].b; sp=t[sp].a; }
            if(t[sp].k==LAPPLY) { clvl=t[sp].b; sp=t[sp].a; }
            if(t[sp].k==CTOR && data[t[sp].b].boundary) {
                Data *bc=&data[t[sp].b];
                Data *bo=&data[t[bc->owner].b];
                if(sn==bo->nparam+bc->fields) {
                    unsigned clvls[FIELDS];
                    unsigned nclv=clvl ? collect_levels(clvl,clvls,FIELDS) : 0;
                    Id bparams[FIELDS], bfargs[FIELDS];
                    for(unsigned j=0;j<bo->nparam;j++) bparams[j]=sargs_rev[sn-1-j];
                    for(unsigned j=0;j<bc->fields;j++) bfargs[j]=sargs_rev[sn-1-bo->nparam-j];
                    for(Id cur=bc->boundary;cur;cur=t[cur].b) {
                        Term pb=t[t[cur].a];
                        Id phi_sub=subst_params_fields(pb.a,bc->fields,bparams,bo->nparam,bfargs);
                        if(cof_entails(&cur_cof,phi_sub,cur_cof.env)) {
                            step(d);
                            Id rhs=subst_params_fields(pb.b,bc->fields,bparams,bo->nparam,bfargs);
                            if(nclv) rhs=subst_levels(rhs,bo->levelatom,clvls,nclv,d+1);
                            x=rhs;
                            goto head_next;
                        }
                    }
                }
            }
            x=reduce_case(stuck,d);
            if(x==stuck) return x;
            continue;
        }
        x=instantiate((t[fn].a&3u)==DOM_PROOF ? t[t[fn].b].b : t[fn].b,t[x].b);
        head_next: ;
    }
    return x;
}
static enum DomSort dom_sort(Id dom) {
    enum Kind k=t[dom].k;
    if(k==INTERVAL) return DOM_DIM;
    if(k==COF_TYPE) return DOM_COF;
    if(k==PROOF_SORT) return DOM_PROOF;
    return DOM_TERM;
}
static bool equal(Id x,Id y,unsigned d);
/* Each live clause must be covered by a tube on the other side.
   A system was already checked for agreement on overlaps. Checking
   both inclusions also rules out extra live faces on either side. */
static bool equal_at(Id x,Id y,Id ty,unsigned env,unsigned d);
static bool tubes_included(Id left,Id right,Id ty,unsigned d) {
    unsigned env=cur_cof.env;
    if(env>=DEPTH) fail("context limit");
    CofCtx original=cur_cof;
    for(Id q=left;q;q=t[q].b) {
        Term pb=t[t[q].a];
        unsigned mark=cof_used;
        CofCtx *clauses=cof_alloc(MAX_DNF);
        unsigned n=cof_dnf(&original,pb.a,env,clauses,MAX_DNF,d+1);
        for(unsigned i=0;i<n;i++) {
            cur_cof=clauses[i];
            bool covered=false;
            for(Id u=right;u;u=t[u].b) {
                step(d);
                Term other=t[t[u].a];
                if(!cof_entails(&cur_cof,other.a,env)) continue;
                Id old=ctx[env];
                ctx[env]=0;
                (void)cof_push_env(env);
                covered=ty ? equal_at(pb.b,other.b,walk(ty,0,false,1,d+1),env+1,d+1)
                           : equal(pb.b,other.b,d+1);
                ctx[env]=old;
                break;
            }
            cur_cof=original;
            if(!covered) { cof_used=mark; return false; }
        }
        cof_used=mark;
    }
    return true;
}
static bool equal(Id x,Id y,unsigned d) {
    step(d);
    if(x==y) return true;
    if(!x || !y) return false;
    x=head(x,0);
    y=head(y,0);
    if(x==y || cof_dims_equal(&cur_cof,x,y,cur_cof.env)) return true;
    Term a=t[x], b=t[y];
    if(((a.k>=COF_TOP && a.k<=COF_OR) || a.k==SYM) && ((b.k>=COF_TOP && b.k<=COF_OR) || b.k==SYM))
        return cof_equiv(&cur_cof,x,y,cur_cof.env,d+1);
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
            unsigned be=cur_cof.env;
            bool is_dim=(a.k==PLAM) || ((a.a&3u)==DOM_DIM);
            bool is_proof=(a.k==LAM) && ((a.a&3u)==DOM_PROOF);
            CofCtx saved_cof=cur_cof;
            Id saved_ctx[DEPTH];
            for(unsigned i=0;i<arity && be+i<DEPTH;i++) {
                saved_ctx[i]=ctx[be+i];
                ctx[be+i]=is_dim ? 0 : nondim_id;
                (void)cof_push_env(be+i);
            }
            bool ok=equal(is_proof ? t[a.b].b : a.b,applied,d+1);
            for(unsigned i=0;i<arity && be+i<DEPTH;i++) ctx[be+i]=saved_ctx[i];
            cur_cof=saved_cof;
            return ok;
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
    if(a.k==INTERVAL || a.k==COF_TYPE || a.k==STAR) return true;
    if(a.k==PROOF_SORT) return cof_equiv(&cur_cof,a.a,b.a,cur_cof.env,d+1);
    if(a.k==SUB) {
        Term apu=t[a.b], bpu=t[b.b];
        return equal(a.a,b.a,d+1) && cof_equiv(&cur_cof,apu.a,bpu.a,cur_cof.env,d+1) && equal(apu.b,bpu.b,d+1);
    }
    if(a.k==IN_S || a.k==OUT_S) return equal(a.a,b.a,d+1);
    if(a.k==SYS) {
        if(!a.a || !b.a) return a.a==b.a;
        Term apb=t[a.a], bpb=t[b.a];
        return cof_equiv(&cur_cof,apb.a,bpb.a,cur_cof.env,d+1) && equal(apb.b,bpb.b,d+1) && equal(a.b,b.b,d+1);
    }
    if(a.k==LAM) {
        if((a.a&3u)!=(b.a&3u)) return false;
        unsigned be=cur_cof.env;
        bool is_proof=(a.a&3u)==DOM_PROOF;
        if(is_proof && !cof_equiv(&cur_cof,t[a.b].a,t[b.b].a,be,d+1)) return false;
        Id sc=be<DEPTH ? ctx[be] : 0;
        if(be<DEPTH) ctx[be]=((a.a&3u)==DOM_DIM) ? 0 : nondim_id;
        CofCtx saved_cof=cof_push_env(be);
        bool ok=equal(is_proof ? t[a.b].b : a.b,is_proof ? t[b.b].b : b.b,d+1);
        if(be<DEPTH) ctx[be]=sc;
        cur_cof=saved_cof;
        return ok;
    }
    if(a.k==CUBE || a.k==PLAM) {
        if(a.a!=b.a) return false;
        unsigned be=cur_cof.env;
        unsigned arity=a.a+1;
        CofCtx saved_cof=cur_cof;
        Id saved_ctx[DEPTH];
        for(unsigned i=0;i<arity && be+i<DEPTH;i++) {
            saved_ctx[i]=ctx[be+i];
            ctx[be+i]=0;
            (void)cof_push_env(be+i);
        }
        bool ok=equal(a.b,b.b,d+1);
        for(unsigned i=0;i<arity && be+i<DEPTH;i++) ctx[be+i]=saved_ctx[i];
        cur_cof=saved_cof;
        return ok;
    }
    if(a.k==PATH) {
        /* Endpoints are in the ambient context. Only the family binds i. */
        unsigned be=cur_cof.env;
        if(be>=DEPTH) fail("context limit");
        if(!equal(a.b,b.b,d+1)) return false;
        Id old=ctx[be];
        ctx[be]=0;
        CofCtx saved=cof_push_env(be);
        bool ok=equal(a.a,b.a,d+1);
        cur_cof=saved;
        ctx[be]=old;
        return ok;
    }
    if(a.k==PI || a.k==ROW) {
        if(a.k==ROW && (!a.a || !b.a)) return a.a==b.a;
        if(!equal(a.a,b.a,d+1)) return false;
        unsigned be=cur_cof.env;
        bool is_dim=a.k==PI && t[head(a.a,0)].k==INTERVAL;
        Id sc=be<DEPTH ? ctx[be] : 0;
        if(be<DEPTH) ctx[be]=is_dim ? 0 : nondim_id;
        CofCtx saved_cof=cof_push_env(be);
        bool ok=equal(a.b,b.b,d+1);
        if(be<DEPTH) ctx[be]=sc;
        cur_cof=saved_cof;
        return ok;
    }
    if(a.k==COE || a.k==FCOE) {
        Term ars=t[a.a], brs=t[b.a], aba=t[a.b], bba=t[b.b];
        if(!equal(ars.a,brs.a,d+1) || !equal(ars.b,brs.b,d+1) || !equal(aba.b,bba.b,d+1)) return false;
        unsigned be=cur_cof.env;
        Id sc=be<DEPTH ? ctx[be] : 0;
        if(be<DEPTH) ctx[be]=0;
        CofCtx saved_cof=cof_push_env(be);
        bool ok=equal(aba.a,bba.a,d+1);
        if(be<DEPTH) ctx[be]=sc;
        cur_cof=saved_cof;
        return ok;
    }
    if(a.k==TCOE) {
        Term ars=t[a.a], brs=t[b.a], asa=t[a.b], bsa=t[b.b], asi=t[asa.a], bsi=t[bsa.a];
        if(!equal(ars.a,brs.a,d+1) || !equal(ars.b,brs.b,d+1) || !equal(asi.b,bsi.b,d+1) || !equal(asa.b,bsa.b,d+1)) return false;
        unsigned be=cur_cof.env;
        Id sc=be<DEPTH ? ctx[be] : 0;
        if(be<DEPTH) ctx[be]=0;
        CofCtx saved_cof=cof_push_env(be);
        bool ok=equal(asi.a,bsi.a,d+1);
        if(be<DEPTH) ctx[be]=sc;
        cur_cof=saved_cof;
        return ok;
    }
    if(a.k==VTYPE || a.k==VIN || a.k==VPROJ) {
        Term ra=t[a.a],rb=t[b.a],pa=t[a.b],pb=t[b.b];
        if(!cof_dims_equal(&cur_cof,ra.a,rb.a,cur_cof.env) && !equal(ra.a,rb.a,d+1)) return false;
        /* B, the projected principal and vin's second component live
           in the ambient context. A, e and the first component do not. */
        if(!equal(pa.a,pb.a,d+1)) return false;
        Id ea=pa.b,eb=pb.b,ua=0,ub=0;
        if(a.k!=VTYPE) {
            ea=t[pa.b].a;
            eb=t[pb.b].a;
            Id va=t[pa.b].b,vb=t[pb.b].b;
            if(a.k==VIN) {
                ua=t[va].a;
                ub=t[vb].a;
                va=t[va].b;
                vb=t[vb].b;
            }
            if(!equal(va,vb,d+1)) return false;
        }
        unsigned axis;
        if(!dim_to_node(ra.a,cur_cof.env,&axis)) return false;
        CofCtx saved=cur_cof;
        bool live=cof_add_eq(&cur_cof,axis,0);
        bool ok=!live || (equal(ra.b,rb.b,d+1) && equal(ea,eb,d+1) &&
                          (a.k!=VIN || equal(ua,ub,d+1)));
        cur_cof=saved;
        return ok;
    }
    if(a.k==HCOM || a.k==BOX || a.k==CAP) {
        Term ars=t[a.a], brs=t[b.a], aa_sc=t[a.b], ba_sc=t[b.b], asc=t[aa_sc.b], bsc=t[ba_sc.b];
        if(!cof_dims_equal(&cur_cof,ars.a,brs.a,cur_cof.env) && !equal(ars.a,brs.a,d+1)) return false;
        if(!cof_dims_equal(&cur_cof,ars.b,brs.b,cur_cof.env) && !equal(ars.b,brs.b,d+1)) return false;
        if(!equal(aa_sc.a,ba_sc.a,d+1) || !equal(asc.b,bsc.b,d+1)) return false;
        if(a.k==BOX || asc.a==bsc.a) return equal(asc.a,bsc.a,d+1);
        return tubes_included(asc.a,bsc.a,0,d+1) && tubes_included(bsc.a,asc.a,0,d+1);
    }
    if(a.k==BOX_SYS) {
        Term apbu=t[a.a], bpbu=t[b.a], abu=t[apbu.b], bbu=t[bpbu.b];
        if(!cof_equiv(&cur_cof,apbu.a,bpbu.a,cur_cof.env,d+1) || !equal(abu.b,bbu.b,d+1) || !equal(a.b,b.b,d+1)) return false;
        unsigned be=cur_cof.env;
        Id sc=be<DEPTH ? ctx[be] : 0;
        if(be<DEPTH) ctx[be]=0;
        CofCtx saved_cof=cof_push_env(be);
        bool ok=equal(abu.a,bbu.a,d+1);
        if(be<DEPTH) ctx[be]=sc;
        cur_cof=saved_cof;
        return ok;
    }
    if(a.k==HCOM_SYS) {
        Term apb=t[a.a], bpb=t[b.a];
        if(!cof_equiv(&cur_cof,apb.a,bpb.a,cur_cof.env,d+1) || !equal(a.b,b.b,d+1)) return false;
        unsigned be=cur_cof.env;
        Id sc=be<DEPTH ? ctx[be] : 0;
        if(be<DEPTH) ctx[be]=0;
        CofCtx saved_cof=cof_push_env(be);
        bool ok=equal(apb.b,bpb.b,d+1);
        if(be<DEPTH) ctx[be]=sc;
        cur_cof=saved_cof;
        return ok;
    }
    if(a.k==FIELD || a.k==PROJ) return a.b==b.b && equal(a.a,b.a,d+1);
    if(a.k==REC && (!a.a || !b.a)) return a.a==b.a;
    if(a.k==SORT || a.k==CTOR || a.k==PARAM || a.k==RSORT || a.k==SEALED || a.k==SYM) return a.b==b.b;
    if(a.k==ELIM) return a.b==b.b && equal(a.a,b.a,d+1);
    if(a.k==U || a.k==LEVEL) return a.a==b.a;
    if(a.k==VAR || a.k==POINT) return a.a==b.a;
    return equal(a.a,b.a,d+1) && equal(a.b,b.b,d+1);
}
static Id infer(Id x,unsigned env,unsigned d);

/* Non-rechecking type synthesis for neutral terms. Never calls check()
   on arguments and returns 0 when the head type cannot be determined
   without an expected type (e.g. parameterized constructors or bare
   level-polymorphic definitions). */
static Id synth_neutral(Id x,unsigned env,unsigned d) {
    step(d);
    if(!x || env>=DEPTH) return 0;
    Term e=t[x];
    switch(e.k) {
    case VAR:
        if(e.a>=env || !ctx[env-1-e.a]) return 0;
        return walk(ctx[env-1-e.a],0,false,e.a+1,d+1);
    case GLOBAL: case PARAM: case SEALED:
        if(data[e.b].nlevel) return 0;
        return e.a;
    case SORT: case RSORT: case ELIM:
        return e.a;
    case CTOR: {
        Data *c=&data[e.b];
        Data *o=&data[t[c->owner].b];
        if(c->ndim) return o->nlevel ? 0 : e.a;
        if(o->nparam || o->nindex || o->nlevel) return 0;
        return e.a;
    }
    case LAPPLY: {
        unsigned lvls[FIELDS];
        unsigned nl=collect_levels(e.b,lvls,FIELDS);
        if(t[e.a].k==GLOBAL || t[e.a].k==PARAM || t[e.a].k==SEALED) {
            Data *s=&data[t[e.a].b];
            if(nl!=s->nlevel) return 0;
            return subst_levels(t[e.a].a,s->levelatom,lvls,nl,d+1);
        }
        Id fn=head(e.a,d+1);
        Term h=t[fn];
        if(h.k==SORT || h.k==RSORT || h.k==ELIM) {
            Data *s=&data[h.b];
            if(nl!=s->nlevel) return 0;
            return subst_levels(h.a,s->levelatom,lvls,nl,d+1);
        }
        if(h.k==CTOR) {
            Data *o=&data[t[data[h.b].owner].b];
            if(nl!=o->nlevel) return 0;
            return subst_levels(h.a,o->levelatom,lvls,nl,d+1);
        }
        return 0;
    }
    case APP: {
        Id fty=synth_neutral(e.a,env,d+1);
        if(!fty) return 0;
        Term p=t[head_ep(fty,env,d+1)];
        if(p.k!=PI) return 0;
        return instantiate(p.b,e.b);
    }
    case PROJ: {
        Id rty=synth_neutral(e.a,env,d+1);
        if(!rty) return 0;
        Id row=head_ep(rty,env,d+1);
        if(t[row].k==APP || t[row].k==RSORT || t[row].k==LAPPLY) {
            Id named=instantiate_record(row);
            if(named) row=named;
        }
        if(t[row].k!=ROW) return 0;
        while(t[row].a) {
            Term f=t[t[row].a];
            if(f.b==e.b) return f.a;
            row=instantiate(t[row].b,node(PROJ,e.a,f.b));
        }
        return 0;
    }
    case COE: case FCOE: {
        Term rs=t[e.a], ba=t[e.b];
        return instantiate(ba.a,rs.b);
    }
    case TCOE: {
        Term rs=t[e.a], sa=t[e.b], si=t[sa.a];
        Id sort_s=instantiate(si.a,rs.b);
        return sort_s;
    }
    case OUT_S: {
        Id sty=synth_neutral(e.a,env,d+1);
        if(!sty) return 0;
        sty=head_ep(sty,env,d+1);
        return t[sty].k==SUB ? t[sty].a : 0;
    }
    case HCOM: case CAP: case VPROJ: {
        return t[e.b].a;
    }
    case AT: {
        Id pty=synth_neutral(e.a,env,d+1);
        if(!pty) return 0;
        Term path=t[head_ep(pty,env,d+1)];
        if(path.k==PATH && t[e.b].k!=ENDS) return instantiate(path.a,e.b);
        if(path.k==CUBE) return cube_at(t[path.b].a,e.b,path.a+1);
        return 0;
    }
    default: return 0;
    }
}
/* Return zero when the current equations do not force a component. */
static Id known_boundary(Id x,unsigned env,unsigned d) {
    Id ty=synth_neutral(t[x].a,env,d+1);
    if(!ty) return 0;
    Term path=t[head_ep(ty,env,d+1)];
    Id r=t[x].b;
    if(path.k==PATH && t[r].k!=ENDS) {
        Term ends=t[path.b];
        if(cof_dims_equal(&cur_cof,r,node(POINT,0,0),env)) return ends.a;
        if(cof_dims_equal(&cur_cof,r,node(POINT,1,0),env)) return ends.b;
    }
    if(path.k==CUBE && (t[r].k==ENDS || !path.a)) {
        for(Id cur=t[path.b].b;cur && t[cur].k==SYS && t[cur].a;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            Id phi=cube_at(pb.a,r,path.a+1);
            if(cof_entails(&cur_cof,phi,env)) return cube_at(pb.b,r,path.a+1);
        }
    }
    return 0;
}
static Id endpoint_step(Id x,unsigned env,unsigned d) {
    step(d);
    if(t[x].k==APP) {
        /* A face may reveal a constructor after an eliminator was stuck.
           Inspect only its subject, never a method or unrelated argument. */
        Id base=x;
        unsigned count=0;
        while(t[base].k==APP && count<MAX_ELIM_ARGS) {
            base=t[base].a;
            ++count;
        }
        if(t[base].k==ELIM) {
            Data *sd=&data[t[base].b];
            MutualGroup *g=&groups[sd->group_id-1];
            if(count==sd->nparam+g->nsorts+g->nctors+sd->nindex+1) {
                Id subject=head(t[x].b,d+1);
                Id reduced=endpoint_step(subject,env,d+1);
                if(reduced!=subject) return app(t[x].a,reduced);
            }
            return x;
        }
        Id ha=head(t[x].a,d+1);
        Id r0=endpoint_step(ha,env,d+1);
        if(r0!=ha) return app(r0,t[x].b);
        return x;
    }
    if(t[x].k==PROJ) {
        Id ha=head(t[x].a,d+1);
        Id r0=endpoint_step(ha,env,d+1);
        if(r0!=ha) return node(PROJ,r0,t[x].b);
        return x;
    }
    if(t[x].k==COE || t[x].k==FCOE) {
        Term ba=t[t[x].b];
        Id hb=head(ba.b,d+1);
        Id r0=endpoint_step(hb,env,d+1);
        if(r0!=hb) return copy_hint(node(t[x].k,t[x].a,node(ENDS,ba.a,r0)),x);
        return x;
    }
    if(t[x].k==TCOE) {
        Term sa=t[t[x].b];
        Id hb=head(sa.b,d+1);
        Id r0=endpoint_step(hb,env,d+1);
        if(r0!=hb) return copy_hint(node(TCOE,t[x].a,node(ENDS,sa.a,r0)),x);
        return x;
    }
    if(t[x].k==VPROJ) {
        Term ra=t[t[x].a], b_ep=t[t[x].b], ep=t[b_ep.b];
        Id hb=head(ep.b,d+1);
        Id r0=endpoint_step(hb,env,d+1);
        if(r0!=hb) return make_vproj(ra.a,ra.b,b_ep.a,ep.a,r0);
        return x;
    }
    if(t[x].k==CAP) {
        Term rs=t[t[x].a], a_sc=t[t[x].b], sc=t[a_sc.b];
        Id hb=head(sc.b,d+1);
        Id ep=endpoint_step(hb,env,d+1);
        if(ep!=hb) return make_cap(rs.a,rs.b,a_sc.a,sc.a,ep);
        return x;
    }
    if(t[x].k==OUT_S) {
        Id sty=synth_neutral(t[x].a,env,d+1);
        if(sty) {
            sty=head_ep(sty,env,d+1);
            if(t[sty].k==SUB) {
                Term pu=t[t[sty].b];
                if(cof_entails(&cur_cof,pu.a,env)) return pu.b;
            }
        }
        Id ha=head(t[x].a,d+1);
        Id r0=endpoint_step(ha,env,d+1);
        if(r0!=ha) return node(OUT_S,r0,0);
        return x;
    }
    if(t[x].k!=AT) return x;
    Id boundary=known_boundary(x,env,d);
    if(boundary) return boundary;
    Id r=t[x].b;
    Id ha=head(t[x].a,d+1);
    Id r0=endpoint_step(ha,env,d+1);
    if(r0!=ha) return node(AT,r0,r);
    return x;
}
static Id head_ep(Id x,unsigned env,unsigned d) {
    for(unsigned i=0;i<DEPTH;i++) {
        Id h=head(x,d);
        Id e=endpoint_step(h,env,d+1);
        if(e==h) return h;
        x=e;
    }
    fail("endpoint reduction limit");
}
static bool sys_covered(Id sys,unsigned env,unsigned d);
static bool equal_at(Id x,Id y,Id ty,unsigned env,unsigned d);
/* Decompose two matching neutral spines (APP with same head, or PROJ
   with same label over matching neutral spines). Never re-expands
   ROW/PI eta on the base itself, preventing projection ping-pong. */
static bool equal_spine(Id a,Id b,unsigned env,unsigned d) {
    /* Compare the principals of two neutral cube applications using
       their typed spines, without recursively expanding the cube. */
    if(t[a].k==AT && t[b].k==AT && equal(t[a].b,t[b].b,d+1))
        return equal_spine(t[a].a,t[b].a,env,d+1);
    if(t[a].k==APP && t[b].k==APP) {
        Id ha=a, hb=b, xargs[DEPTH], yargs[DEPTH];
        unsigned nx=0, ny=0;
        while(t[ha].k==APP && nx<DEPTH) { xargs[nx++]=t[ha].b; ha=t[ha].a; }
        while(t[hb].k==APP && ny<DEPTH) { yargs[ny++]=t[hb].b; hb=t[hb].a; }
        if(nx==ny && t[ha].k!=APP && t[hb].k!=APP && equal(ha,hb,d+1)) {
            Id hty=synth_neutral(ha,env,d+1);
            if(hty) {
                for(unsigned i=nx;i--;) {
                    Term p=t[head(hty,d+1)];
                    if(p.k!=PI) return false;
                    enum DomSort ds=dom_sort(p.a);
                    if(ds==DOM_DIM) {
                        if(!equal(xargs[i],yargs[i],d+1)) return false;
                    } else if(ds==DOM_COF) {
                        if(!cof_equiv(&cur_cof,xargs[i],yargs[i],env,d+1)) return false;
                    } else if(ds==DOM_PROOF) {
                        /* proof irrelevance */
                    } else if(!equal_at(xargs[i],yargs[i],p.a,env,d+1)) return false;
                    hty=instantiate(p.b,xargs[i]);
                }
                return true;
            }
        }
        return false;
    }
    if(t[a].k==OUT_S && t[b].k==OUT_S)
        return equal_spine(t[a].a,t[b].a,env,d+1);
    if(t[a].k==PROJ && t[b].k==PROJ && t[a].b==t[b].b)
        return equal_spine(t[a].a,t[b].a,env,d+1);
    return false;
}
/* Type-directed equality of two well-formed types at (env, ctx).
   Decomposes matching neutral spines before falling back to untyped
   equality so unit/record eta short-circuits before evaluating unused
   arguments. */
static bool equal_type(Id a,Id b,unsigned env,unsigned d);
/* Compare checked compositions, including compositions in a universe.
   A cap may be a path application that only reduces on the current face. */
static bool equal_hcom(Id x,Id y,unsigned env,unsigned d) {
    if(equal(x,y,d+1)) return true;
    Term a=t[t[x].a],b=t[t[y].a];
    Term l=t[t[x].b],r=t[t[y].b],ls=t[l.b],rs=t[r.b];
    return cof_dims_equal(&cur_cof,a.a,b.a,env)
        && cof_dims_equal(&cur_cof,a.b,b.b,env)
        && equal_type(l.a,r.a,env,d+1)
        && equal_at(ls.b,rs.b,l.a,env,d+1)
        && tubes_included(ls.a,rs.a,l.a,d+1)
        && tubes_included(rs.a,ls.a,l.a,d+1);
}
/* Reflexivity on already formed types. Only descend through ordinary
   applications and their explicit universe arguments. Distinct globals
   and all other nodes fall back to the normal conversion rules. */
static bool same_application(Id a,Id b,unsigned *budget,unsigned d) {
    if(a==b) return true;
    if(!a || !b || !*budget || d>=TRAVERSAL_LIMIT || t[a].k!=t[b].k) return false;
    --*budget;
    step(d);
    switch(t[a].k) {
    case U: case VAR: case LEVEL: return t[a].a==t[b].a;
    case APP: case LAPPLY: case ENDS:
        return same_application(t[a].a,t[b].a,budget,d+1) &&
               same_application(t[a].b,t[b].b,budget,d+1);
    default: return false;
    }
}
static bool equal_type(Id a,Id b,unsigned env,unsigned d) {
    if(a==b) return true;
    if(t[a].k==APP && t[b].k==APP) {
        unsigned budget=64;
        if(same_application(a,b,&budget,d+1)) return true;
    }
    step(d);
    if(!a || !b) return false;
    Id mark=used;
    bool ok=false;
    a=head(a,d+1);
    b=head(b,d+1);
    Id ea=endpoint_step(a,env,d+1);
    if(ea!=a) { ok=equal_type(ea,b,env,d+1); used=mark; return ok; }
    Id eb=endpoint_step(b,env,d+1);
    if(eb!=b) { ok=equal_type(a,eb,env,d+1); used=mark; return ok; }
    if((t[a].k==AT && t[b].k==AT) || (t[a].k==APP && t[b].k==APP) || (t[a].k==PROJ && t[b].k==PROJ && t[a].b==t[b].b) || (t[a].k==OUT_S && t[b].k==OUT_S)) {
        if(equal_spine(a,b,env,d+1)) { used=mark; return true; }
    }
    if(t[a].k==COF_TYPE && t[b].k==COF_TYPE) { used=mark; return true; }
    if(t[a].k==PROOF_SORT && t[b].k==PROOF_SORT) {
        ok=cof_equiv(&cur_cof,t[a].a,t[b].a,env,d+1);
        used=mark;
        return ok;
    }
    if(t[a].k==SUB && t[b].k==SUB) {
        Term apu=t[t[a].b], bpu=t[t[b].b];
        ok=equal_type(t[a].a,t[b].a,env,d+1) && cof_equiv(&cur_cof,apu.a,bpu.a,env,d+1);
        if(ok) {
            unsigned cmark=cof_used;
            CofCtx saved_cof=cur_cof;
            CofCtx *clauses=cof_alloc(MAX_DNF);
            unsigned nc=cof_dnf(&saved_cof,apu.a,env,clauses,MAX_DNF,d+1);
            for(unsigned ci=0;ci<nc && ok;ci++) {
                cur_cof=clauses[ci];
                ok=equal_at(apu.b,bpu.b,t[a].a,env,d+1);
            }
            cur_cof=saved_cof;
            cof_used=cmark;
        }
        used=mark;
        return ok;
    }
    if(t[a].k==PI && t[b].k==PI) {
        enum DomSort da=dom_sort(t[a].a), db=dom_sort(t[b].a);
        if(da!=db || env>=DEPTH) { used=mark; return false; }
        if(da==DOM_PROOF) {
            if(!cof_equiv(&cur_cof,t[head(t[a].a,0)].a,t[head(t[b].a,0)].a,env,d+1)) { used=mark; return false; }
            unsigned cmark=cof_used;
            CofCtx saved_cof=cur_cof;
            Id saved_ctx=ctx[env];
            CofCtx *clauses=cof_alloc(MAX_DNF);
            unsigned nc=cof_dnf(&saved_cof,t[head(t[a].a,0)].a,env,clauses,MAX_DNF,d+1);
            ok=true;
            for(unsigned ci=0;ci<nc && ok;ci++) {
                cur_cof=clauses[ci];
                ctx[env]=t[a].a;
                (void)cof_push_env(env);
                ok=equal_type(t[a].b,t[b].b,env+1,d+1);
            }
            ctx[env]=saved_ctx;
            cur_cof=saved_cof;
            cof_used=cmark;
            used=mark;
            return ok;
        }
        if(da==DOM_TERM && !equal_type(t[a].a,t[b].a,env,d+1)) { used=mark; return false; }
        Id saved_ctx=ctx[env];
        CofCtx saved_cof=cof_push_env(env);
        ctx[env]=(da==DOM_DIM) ? 0 : t[a].a;
        ok=equal_type(t[a].b,t[b].b,env+1,d+1);
        cur_cof=saved_cof;
        ctx[env]=saved_ctx;
        used=mark;
        return ok;
    }
    if(t[a].k==ROW && t[b].k==ROW) {
        Id ra=a, rb=b;
        unsigned e=env;
        Id saved[DEPTH];
        CofCtx saved_cof=cur_cof;
        ok=true;
        Id prev_a=0,prev_b=0;
        while(t[ra].a && t[rb].a) {
            Term fa=t[t[ra].a], fb=t[t[rb].a];
            /* Weakening by an ordinary record field preserves a
               comparison of the same two closed subtrees. Labels
               and the two row lengths still agree positionally. */
            bool shared=prev_a && fa.a==prev_a && fb.a==prev_b &&
                        !t[fa.a].bound && !t[fb.a].bound;
            if(fa.b!=fb.b || e>=DEPTH || (!shared && !equal_type(fa.a,fb.a,e,d+1))) { ok=false; break; }
            prev_a=fa.a;
            prev_b=fb.a;
            saved[e-env]=ctx[e];
            (void)cof_push_env(e);
            ctx[e++]=fa.a;
            ra=t[ra].b; rb=t[rb].b;
        }
        if(t[ra].a || t[rb].a) ok=false;
        while(e>env) { --e; ctx[e]=saved[e-env]; }
        cur_cof=saved_cof;
        used=mark;
        return ok;
    }
    if(t[a].k==SYS || t[b].k==SYS) {
        Id sys=t[a].k==SYS ? a : b;
        Id other=t[a].k==SYS ? b : a;
        if(!sys || !t[sys].a) { ok=cof_entails(&cur_cof,node(COF_BOT,0,0),env); used=mark; return ok; }
        unsigned cmark=cof_used;
        CofCtx saved_cof=cur_cof;
        ok=sys_covered(sys,env,d+1);
        for(Id cur=sys;ok && cur && t[cur].k==SYS && t[cur].a;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            CofCtx *clauses=cof_alloc(MAX_DNF);
            unsigned nc=cof_dnf(&saved_cof,pb.a,env,clauses,MAX_DNF,d+1);
            for(unsigned ci=0;ci<nc && ok;ci++) {
                cur_cof=clauses[ci];
                ok=equal_type(pb.b,other,env,d+1);
            }
        }
        cur_cof=saved_cof;
        cof_used=cmark;
        used=mark;
        return ok;
    }
    if((t[a].k==CUBE || t[a].k==PATH) && (t[b].k==CUBE || t[b].k==PATH) && env<DEPTH) {
        unsigned arity_a=(t[a].k==CUBE) ? t[a].a+1 : 1;
        unsigned arity_b=(t[b].k==CUBE) ? t[b].a+1 : 1;
        if(arity_a!=arity_b || env+arity_a>=DEPTH) { used=mark; return false; }
        Id body_a=(t[a].k==CUBE) ? t[t[a].b].a : t[a].a;
        Id body_b=(t[b].k==CUBE) ? t[t[b].b].a : t[b].a;
        Id sys_a=(t[a].k==CUBE) ? t[t[a].b].b : 0;
        if(t[a].k==PATH) {
            Term ends=t[t[a].b];
            if(ends.b) sys_a=node(SYS,node(ENDS,node(COF_EQ,var(0),node(POINT,1,0)),walk(ends.b,0,false,1,d+1)),sys_a);
            if(ends.a) sys_a=node(SYS,node(ENDS,node(COF_EQ,var(0),node(POINT,0,0)),walk(ends.a,0,false,1,d+1)),sys_a);
        }
        Id sys_b=(t[b].k==CUBE) ? t[t[b].b].b : 0;
        if(t[b].k==PATH) {
            Term ends=t[t[b].b];
            if(ends.b) sys_b=node(SYS,node(ENDS,node(COF_EQ,var(0),node(POINT,1,0)),walk(ends.b,0,false,1,d+1)),sys_b);
            if(ends.a) sys_b=node(SYS,node(ENDS,node(COF_EQ,var(0),node(POINT,0,0)),walk(ends.a,0,false,1,d+1)),sys_b);
        }
        Id saved_ctx[DEPTH];
        CofCtx saved_cof=cur_cof;
        unsigned nenv=env+arity_a;
        for(unsigned i=0;i<arity_a;i++) { saved_ctx[i]=ctx[env+i]; ctx[env+i]=0; (void)cof_push_env(env+i); }
        ok=equal_type(body_a,body_b,nenv,d+1);
        CofCtx base_cof=cur_cof;
        unsigned cmark=cof_used;
        for(Id ca=sys_a;ok && ca && t[ca].k==SYS && t[ca].a;ca=t[ca].b) {
            Term pa=t[t[ca].a];
            CofCtx *cla=cof_alloc(MAX_DNF);
            unsigned na=cof_dnf(&base_cof,pa.a,nenv,cla,MAX_DNF,d+1);
            for(unsigned ia=0;ia<na && ok;ia++) {
                cur_cof=cla[ia];
                if(!sys_covered(sys_b,nenv,d+1)) { ok=false; break; }
                for(Id cb=sys_b;ok && cb && t[cb].k==SYS && t[cb].a;cb=t[cb].b) {
                    Term pb=t[t[cb].a];
                    CofCtx *clb=cof_alloc(MAX_DNF);
                    unsigned nb=cof_dnf(&cla[ia],pb.a,nenv,clb,MAX_DNF,d+1);
                    for(unsigned ib=0;ib<nb && ok;ib++) {
                        cur_cof=clb[ib];
                        ok=equal_at(pa.b,pb.b,body_a,nenv,d+1);
                    }
                }
            }
        }
        for(Id cb=sys_b;ok && cb && t[cb].k==SYS && t[cb].a;cb=t[cb].b) {
            Term pb=t[t[cb].a];
            CofCtx *clb=cof_alloc(MAX_DNF);
            unsigned nb=cof_dnf(&base_cof,pb.a,nenv,clb,MAX_DNF,d+1);
            for(unsigned ib=0;ib<nb && ok;ib++) {
                cur_cof=clb[ib];
                if(!sys_covered(sys_a,nenv,d+1)) { ok=false; break; }
            }
        }
        cof_used=cmark;
        cur_cof=saved_cof;
        for(unsigned i=0;i<arity_a;i++) ctx[env+i]=saved_ctx[i];
        used=mark;
        return ok;
    }
    ok=(t[a].k==HCOM && t[b].k==HCOM)
        ? equal_hcom(a,b,env,d) : equal(a,b,d+1);
    used=mark;
    return ok;
}
/* A point constructor omits uniform parameters in its application.
   Recover them from the common type, then compare each field at the
   domain instantiated by the already equal prefix of the two spines. */
enum FieldComparison { NOT_APPLICABLE, FIELDS_DIFFER, FIELDS_EQUAL };
static enum FieldComparison equal_point_fields(Id x,Id y,Id ty,Id sort,unsigned env,unsigned d) {
    Id a=head(x,d+1),b=head(y,d+1);
    /* Strip matching unary constructors at their own type without
       adding an equality frame for every successor. Stuck tails
       still go through the full judgment at the same type. */
    if(ty==sort && !data[t[sort].b].nparam && !data[t[sort].b].nindex &&
       !data[t[sort].b].nlevel) {
        bool peeled=false;
        while(t[a].k==APP && t[b].k==APP && t[a].a==t[b].a && t[t[a].a].k==CTOR) {
            Data *unary=&data[t[t[a].a].b];
            if(unary->owner!=sort || unary->fields!=1 || unary->domain[0]!=sort || unary->ndim) break;
            step(d);
            peeled=true;
            if(t[a].b==t[b].b) return FIELDS_EQUAL;
            a=head(t[a].b,d+1);
            b=head(t[b].b,d+1);
        }
        if(peeled) return equal_at(a,b,ty,env,d+1) ? FIELDS_EQUAL : FIELDS_DIFFER;
    }
    Id ha=a,hb=b;
    while(t[ha].k==APP || t[ha].k==LAPPLY) ha=t[ha].a;
    while(t[hb].k==APP || t[hb].k==LAPPLY) hb=t[hb].a;
    if(ha!=hb || t[ha].k!=CTOR) return NOT_APPLICABLE;
    Data *c=&data[t[ha].b],*sd=&data[t[sort].b];
    if(c->owner!=sort || c->ndim) return NOT_APPLICABLE;
    Id ps[2*FIELDS],xs[FIELDS],ys[FIELDS],h,levels;
    if(appl_args(ty,ps,2*FIELDS,&h,&levels)!=sd->nparam+sd->nindex ||
       appl_args(a,xs,FIELDS,&h,NULL)!=c->fields ||
       appl_args(b,ys,FIELDS,&h,NULL)!=c->fields) return NOT_APPLICABLE;
    unsigned lvls[FIELDS];
    unsigned nl=levels ? collect_levels(levels,lvls,FIELDS) : 0;
    if(nl!=sd->nlevel) return NOT_APPLICABLE;
    for(unsigned i=0;i<c->fields;i++) {
        Id domain=c->domain[i];
        if(nl) domain=subst_levels(domain,sd->levelatom,lvls,nl,d+1);
        domain=subst_params_fields(domain,i,ps,sd->nparam,xs);
        if(!equal_at(xs[i],ys[i],domain,env,d+1)) return FIELDS_DIFFER;
    }
    return FIELDS_EQUAL;
}
/* Checked transport congruence (theory.md F6/J9; theory-data R12).
   The arguments of coe/fcoe inhabit the line at its SOURCE endpoint.
   Comparing their syntax, or comparing them at the target, can miss
   endpoint computation and eta at a source type. Both callers have
   already checked the transports at the same expected type. */
static bool equal_coercions_at(Id x,Id y,unsigned env,unsigned d) {
    step(d);
    Term ars=t[t[x].a],brs=t[t[y].a],aba=t[t[x].b],bba=t[t[y].b];
    if(!equal(ars.a,brs.a,d+1) || !equal(ars.b,brs.b,d+1) || env>=DEPTH) return false;
    Id old=ctx[env];
    ctx[env]=0;
    CofCtx saved=cof_push_env(env);
    bool same=equal_type(aba.a,bba.a,env+1,d+1);
    cur_cof=saved;
    ctx[env]=old;
    if(!same) return false;
    return equal_at(aba.b,bba.b,instantiate(aba.a,ars.a),env,d+1);
}
/* Total-space coercions are congruent when their parameter lines,
   source index telescopes and source elements are congruent. Their
   target indices are the *result* of mcoe, not the comparison type of
   the stored indices. Mirror TCOE inference's source substitutions. */
static bool equal_tcoe_at(Id x,Id y,unsigned env,unsigned d) {
    step(d);
    Term ars=t[t[x].a],brs=t[t[y].a],asa=t[t[x].b],bsa=t[t[y].b];
    Term asi=t[asa.a],bsi=t[bsa.a];
    if(!equal(ars.a,brs.a,d+1) || !equal(ars.b,brs.b,d+1) || env>=DEPTH) return false;
    Id pa[FIELDS],pb[FIELDS],ha,hb,la=0,lb=0;
    unsigned na=appl_args(asi.a,pa,FIELDS,&ha,&la),nb=appl_args(bsi.a,pb,FIELDS,&hb,&lb);
    if(t[ha].k!=SORT || t[hb].k!=SORT || t[ha].b!=t[hb].b) return false;
    Data *sd=&data[t[ha].b];
    if(!sd->nindex || na!=sd->nparam || nb!=na) return false;
    unsigned lvls[FIELDS],other[FIELDS];
    unsigned nl=la ? collect_levels(la,lvls,FIELDS) : 0;
    unsigned nr=lb ? collect_levels(lb,other,FIELDS) : 0;
    if(nl!=sd->nlevel || nr!=nl) return false;
    for(unsigned i=0;i<nl;i++) if(lvls[i]!=other[i]) return false;
    Id old=ctx[env];
    ctx[env]=0;
    CofCtx saved=cof_push_env(env);
    bool same=true;
    for(unsigned j=0;j<na && same;j++) {
        Id pty=sd->paramtype[j];
        for(unsigned i=0;i<j;i++) pty=walk(pty,j-1-i,true,pa[i],d+1);
        if(nl) pty=subst_levels(pty,sd->levelatom,lvls,nl,d+1);
        same=equal_at(pa[j],pb[j],pty,env+1,d+1);
    }
    cur_cof=saved;
    ctx[env]=old;
    if(!same) return false;
    Id ps[FIELDS],ia[FIELDS],ib[FIELDS];
    for(unsigned j=0;j<na;j++) ps[j]=instantiate(pa[j],ars.a);
    Id ac=asi.b,bc=bsi.b;
    for(unsigned i=0;i<sd->nindex;i++) {
        if(!ac || !bc || t[ac].k!=ENDS || t[bc].k!=ENDS) return false;
        ia[i]=t[ac].a; ib[i]=t[bc].a;
        ac=t[ac].b; bc=t[bc].b;
    }
    if(ac || bc) return false;
    for(unsigned i=0;i<sd->nindex;i++) {
        Id ity=subst_params_fields(sd->indextype[i],i,ps,sd->nparam,ia);
        if(nl) ity=subst_levels(ity,sd->levelatom,lvls,nl,d+1);
        if(!equal_at(ia[i],ib[i],ity,env,d+1)) return false;
    }
    Id source=build_sort_app(ha,sd,la,ps,ia);
    return equal_at(asa.b,bsa.b,source,env,d+1);
}
/* Cheap sufficient test for equality of checked terms. Unfold only
   transparent monomorphic definitions. Compare their syntax under
   binders without reducing applications, so shared computations never
   have to be expanded just to establish reflexivity. A miss is unknown. */
static bool same_unfolding(Id x,Id y,unsigned *remaining,unsigned d) {
    if(x==y) return true;
    if(!x || !y || !*remaining || d>=TRAVERSAL_LIMIT) return false;
    --*remaining;
    step(d);
    Term a=t[x], b=t[y];
    if(a.k==GLOBAL && !data[a.b].nlevel)
        return same_unfolding(global_body[a.b],y,remaining,d+1);
    if(b.k==GLOBAL && !data[b.b].nlevel)
        return same_unfolding(x,global_body[b.b],remaining,d+1);
    if(a.k!=b.k) return false;
    switch(a.k) {
    case VAR: case U: return a.a==b.a;
    case APP: case PI:
        return same_unfolding(a.a,b.a,remaining,d+1)
            && same_unfolding(a.b,b.b,remaining,d+1);
    case LAM:
        return (a.a&3u)==(b.a&3u) && (a.a&3u)!=DOM_PROOF
            && same_unfolding(a.b,b.b,remaining,d+1);
    case ELIM:
        return a.b==b.b && same_unfolding(a.a,b.a,remaining,d+1);
    default: return false;
    }
}
/* A finite value of an ordinary inductive sort cannot equal a unary
   constructor applied to itself. Only use this negative test when a
   transparent closed definition is visibly the same as the field.
   Indices, parameters, path constructors and open terms fall through. */
static bool proper_extension(Id value,Id wrapped,Id sort,unsigned d) {
    if(t[value].k!=GLOBAL || data[t[value].b].nlevel || t[wrapped].k!=APP)
        return false;
    Id fn=t[wrapped].a, field=t[wrapped].b;
    if(t[fn].k!=CTOR || t[field].k!=GLOBAL || data[t[field].b].nlevel) return false;
    Data *ctor=&data[t[fn].b], *owner=&data[t[sort].b];
    if(ctor->owner!=sort || ctor->fields!=1 || ctor->domain[0]!=sort ||
       owner->nlevel || owner->nparam || owner->nindex || !owner->group_id) return false;
    MutualGroup *group=&groups[owner->group_id-1];
    if(!group->complete || group->nsorts!=1 || !is_plain_group(group)) return false;
    unsigned remaining=2048;
    return same_unfolding(value,field,&remaining,d+1);
}
/* Type-directed definitional equality: both x and y must inhabit ty at
   (env, ctx). Checks unit/record/function eta BEFORE normalizing x or y,
   then decomposes matching neutral spines before untyped fallback. */
static bool equal_at(Id x,Id y,Id ty,unsigned env,unsigned d) {
    if(x==y) return true;
    step(d);
    if(!x || !y) return false;
    Id mark=used;
    bool ok=false;
    if(t[x].k==GLOBAL || t[y].k==GLOBAL) {
        unsigned remaining=2048;
        if(same_unfolding(x,y,&remaining,d+1)) return true;
    }
    /* Simplify path endpoints before a transport expands into a box.
       Its principal would otherwise be buried in every generated tube. */
    if(t[x].k==COE) {
        Id ex=endpoint_step(x,env,d+1);
        if(ex!=x) { ok=equal_at(ex,y,ty,env,d+1); used=mark; return ok; }
    }
    if(t[y].k==COE) {
        Id ey=endpoint_step(y,env,d+1);
        if(ey!=y) { ok=equal_at(x,ey,ty,env,d+1); used=mark; return ok; }
    }
    if(ty && env<DEPTH) {
        Id r=head(ty,d+1);
        Id er=endpoint_step(r,env,d+1);
        if(er!=r) r=head(er,d+1);
        Term e=t[r];
        if(e.k==U) {
            ok=equal_type(x,y,env,d+1);
            used=mark;
            return ok;
        }
        /* Eta at extension types. Use the body's expected type under
           fresh coordinates so path endpoints and record eta still fire. */
        if(e.k==PATH || e.k==CUBE) {
            /* Compare the checked lines before eta expands one split
               boundary and two separate faces into different syntax.
               A failed congruence test still permits pointwise equality. */
            Id before=used;
            if((t[x].k==COE && t[y].k==COE && equal_coercions_at(x,y,env,d+1))
               || (t[x].k==HCOM && t[y].k==HCOM && equal_hcom(x,y,env,d+1))) {
                used=mark;
                return true;
            }
            used=before;
            unsigned n=e.k==PATH ? 1 : e.a+1;
            if(n>=DEPTH-env) fail("context limit");
            Id coords=n==1 ? var(0) : 0;
            if(n>1) for(unsigned i=n;i;i--) coords=node(ENDS,var(i-1),coords);
            Id a=node(AT,walk(x,0,false,n,d+1),coords);
            Id b=node(AT,walk(y,0,false,n,d+1),coords);
            Id saved[DEPTH];
            CofCtx original=cur_cof;
            for(unsigned i=0;i<n;i++) {
                saved[i]=ctx[env+i];
                ctx[env+i]=0;
                (void)cof_push_env(env+i);
            }
            ok=equal_at(a,b,e.k==PATH ? e.a : t[e.b].a,env+n,d+1);
            for(unsigned i=0;i<n;i++) ctx[env+i]=saved[i];
            cur_cof=original;
            used=mark;
            return ok;
        }
        /* E5 compares two already typed elements only at a fully
           applied, unindexed declaration with no constructors. */
        Id base=r;
        unsigned nargs=0;
        while(t[base].k==APP) { ++nargs; base=t[base].a; }
        if(t[base].k==LAPPLY) base=t[base].a;
        if(t[base].k==SORT) {
            Data *sd=&data[t[base].b];
            if(nargs==sd->nparam+sd->nindex) {
                if(r==base && (proper_extension(x,y,base,d) || proper_extension(y,x,base,d))) {
                    used=mark;
                    return false;
                }
                enum FieldComparison cmp=equal_point_fields(x,y,r,base,env,d+1);
                /* A known constructor mismatch is final. Retrying via
                   equal_spine duplicates the same recursive comparison. */
                if(cmp!=NOT_APPLICABLE) {
                    used=mark;
                    return cmp==FIELDS_EQUAL;
                }
            }
            if(sd->group_id && !sd->nindex && nargs==sd->nparam) {
                MutualGroup *g=&groups[sd->group_id-1];
                if(g->complete && !g->nctors) { used=mark; return true; }
            }
        }
        if(e.k==COF_TYPE) {
            ok=cof_equiv(&cur_cof,x,y,env,d+1);
            used=mark;
            return ok;
        }
        if(e.k==PROOF_SORT) { used=mark; return true; }
        if(e.k==SUB) {
            ok=equal_at(node(OUT_S,x,0),node(OUT_S,y,0),e.a,env,d+1);
            used=mark;
            return ok;
        }
        if(e.k==VTYPE) {
            Term ra=t[e.a], be=t[e.b];
            Id px=make_vproj(ra.a,ra.b,be.a,be.b,x);
            Id py=make_vproj(ra.a,ra.b,be.a,be.b,y);
            ok=equal_at(px,py,be.a,env,d+1);
            if(ok) {
                unsigned cmark=cof_used;
                CofCtx saved_cof=cur_cof;
                CofCtx *clauses=cof_alloc(MAX_DNF);
                unsigned nc=cof_dnf(&saved_cof,node(COF_EQ,ra.a,node(POINT,0,0)),env,clauses,MAX_DNF,d+1);
                for(unsigned ci=0;ci<nc && ok;ci++) {
                    cur_cof=clauses[ci];
                    ok=equal_at(x,y,ra.b,env,d+1);
                }
                cur_cof=saved_cof;
                cof_used=cmark;
            }
            used=mark;
            return ok;
        }
        if(e.k==HCOM && t[head(t[e.b].a,d+1)].k==U) {
            Term rs=t[e.a], a_sc=t[e.b], sc=t[a_sc.b];
            Id capA=sc.b;
            Id cx=make_cap(rs.a,rs.b,capA,sc.a,x);
            Id cy=make_cap(rs.a,rs.b,capA,sc.a,y);
            ok=equal_at(cx,cy,capA,env,d+1);
            for(Id cur=sc.a;cur && ok;cur=t[cur].b) {
                Term pb=t[t[cur].a];
                unsigned cmark=cof_used;
                CofCtx saved_cof=cur_cof;
                CofCtx *clauses=cof_alloc(MAX_DNF);
                unsigned nc=cof_dnf(&saved_cof,pb.a,env,clauses,MAX_DNF,d+1);
                Id b_s=instantiate(pb.b,rs.b);
                for(unsigned ci=0;ci<nc && ok;ci++) {
                    cur_cof=clauses[ci];
                    ok=equal_at(x,y,b_s,env,d+1);
                }
                cur_cof=saved_cof;
                cof_used=cmark;
            }
            used=mark;
            return ok;
        }
        if(e.k==APP || e.k==RSORT || e.k==LAPPLY) {
            Id named=instantiate_record(r);
            if(named) { r=named; e=t[r]; }
        }
        if(e.k==ROW) {
            ok=true;
            while(t[r].a) {
                Term field=t[t[r].a];
                Id px=node(PROJ,x,field.b), py=node(PROJ,y,field.b);
                if(!equal_at(px,py,field.a,env,d+1)) { ok=false; break; }
                r=t[r].b;
                if(!t[r].a) break;
                r=instantiate(r,px);
            }
            used=mark;
            return ok;
        }
        if(e.k==PI) {
            enum DomSort ds=dom_sort(e.a);
            if(ds==DOM_PROOF) {
                unsigned cmark=cof_used;
                CofCtx saved_cof=cur_cof;
                CofCtx *clauses=cof_alloc(MAX_DNF);
                unsigned nc=cof_dnf(&saved_cof,t[head(e.a,0)].a,env,clauses,MAX_DNF,d+1);
                Id st=node(STAR,0,0);
                Id lx=app(x,st), ly=app(y,st);
                Id cod=instantiate(e.b,st);
                ok=true;
                for(unsigned ci=0;ci<nc && ok;ci++) {
                    cur_cof=clauses[ci];
                    ok=equal_at(lx,ly,cod,env,d+1);
                }
                cur_cof=saved_cof;
                cof_used=cmark;
                used=mark;
                return ok;
            }
            {
                Id saved_ctx=ctx[env];
                CofCtx saved_cof=cof_push_env(env);
                ctx[env]=(ds==DOM_DIM) ? 0 : e.a;
                Id lx=app(walk(x,0,false,1,d+1),var(0));
                Id ly=app(walk(y,0,false,1,d+1),var(0));
                ok=equal_at(lx,ly,e.b,env+1,d+1);
                cur_cof=saved_cof;
                ctx[env]=saved_ctx;
                used=mark;
                return ok;
            }
        }
    }
    x=head(x,d+1);
    y=head(y,d+1);
    Id ex=endpoint_step(x,env,d+1);
    if(ex!=x) { ok=equal_at(ex,y,ty,env,d+1); used=mark; return ok; }
    Id ey=endpoint_step(y,env,d+1);
    if(ey!=y) { ok=equal_at(x,ey,ty,env,d+1); used=mark; return ok; }
    if(x==y) { used=mark; return true; }
    if(t[x].k==HCOM && t[y].k==HCOM) {
        ok=equal_hcom(x,y,env,d);
        used=mark;
        return ok;
    }
    if(t[x].k==t[y].k && (t[x].k==COE || t[x].k==FCOE)) {
        ok=equal_coercions_at(x,y,env,d+1);
        used=mark;
        return ok;
    }
    if(t[x].k==TCOE && t[y].k==TCOE) {
        ok=equal_tcoe_at(x,y,env,d+1);
        used=mark;
        return ok;
    }
    if((t[x].k==AT && t[y].k==AT) || (t[x].k==APP && t[y].k==APP) || (t[x].k==PROJ && t[y].k==PROJ && t[x].b==t[y].b) || (t[x].k==OUT_S && t[y].k==OUT_S)) {
        if(equal_spine(x,y,env,d+1)) { used=mark; return true; }
    }
    ok=equal(x,y,d+1);
    used=mark;
    return ok;
}
/* A dimension function can appear in a signature but is never itself
   an element of a universe. This sentinel is above all input levels. */
static void dimension(Id r,unsigned env);
static bool is_seal_cof(Id x) {
    Term e=t[x];
    if(e.k==SYM || e.k==COF_TOP) return true;
    if(e.k==COF_AND) return is_seal_cof(e.a) && is_seal_cof(e.b);
    return false;
}
static void check_cof(Id x,unsigned env,unsigned d) {
    step(d);
    Term e=t[x];
    if(e.k==COF_TOP || e.k==COF_BOT || e.k==SYM) return;
    if(e.k==COF_EQ) {
        dimension(e.a,env);
        dimension(e.b,env);
        return;
    }
    if(e.k==COF_AND || e.k==COF_OR) {
        check_cof(e.a,env,d+1);
        check_cof(e.b,env,d+1);
        return;
    }
    if(e.k==ASC) fail("expected cofibration");
    Id ty=head(infer(x,env,d+1),0);
    if(t[ty].k!=COF_TYPE) fail("expected cofibration");
}
static void walk_raw(Id x,unsigned env,bool is_type,unsigned d) {
    step(d);
    if(env>=DEPTH) fail("context limit");
    if(!x) return;
    Term e=t[x];
    if(is_ext_sort(e.k) || e.k==PRETYPE || e.k==STAR) fail("pretype used as a term");
    if(e.k==POINT || e.k==SYM || (e.k>=COF_TOP && e.k<=COF_OR)) fail("invalid term");
    if(e.k==VAR) {
        if(e.a>=env || !ctx[env-1-e.a]) fail("expected term variable");
        enum Kind ck=t[ctx[env-1-e.a]].k;
        if(ck==COF_TYPE || ck==PROOF_SORT) fail("expected term variable");
        return;
    }
    if(e.k==SUB) {
        if(!is_type) fail("pretype used as a term");
        walk_raw(e.a,env,true,d+1);
        check_cof(t[e.b].a,env,d+1);
        walk_raw(t[e.b].b,env,false,d+1);
        return;
    }
    if(e.k==PI) {
        enum DomSort ds=dom_sort(e.a);
        if(!is_type && ds!=DOM_TERM) fail("pretype used as a term");
        if(ds==DOM_PROOF) check_cof(t[e.a].a,env,d+1);
        else if(ds==DOM_TERM) walk_raw(e.a,env,is_type,d+1);
        Id sc=ctx[env];
        ctx[env]=(ds==DOM_DIM) ? 0 : (ds==DOM_TERM ? nondim_id : e.a);
        walk_raw(e.b,env+1,is_type,d+1);
        ctx[env]=sc;
        return;
    }
    if(e.k==LAM) {
        unsigned tag=e.a&3u;
        Id sc=ctx[env];
        if(tag==DOM_PROOF) {
            check_cof(t[e.b].a,env,d+1);
            ctx[env]=node(PROOF_SORT,t[e.b].a,0);
            walk_raw(t[e.b].b,env+1,false,d+1);
        } else {
            ctx[env]=(tag==DOM_DIM) ? 0 : (tag==DOM_COF ? node(COF_TYPE,0,0) : nondim_id);
            walk_raw(e.b,env+1,false,d+1);
        }
        ctx[env]=sc;
        return;
    }
    if(e.k==SYS) {
        for(Id cur=x;cur && t[cur].k==SYS && t[cur].a;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            check_cof(pb.a,env,d+1);
            walk_raw(pb.b,env,is_type,d+1);
        }
        return;
    }
    if(e.k==ASC) {
        walk_raw(e.a,env,true,d+1);
        walk_raw(e.b,env,false,d+1);
        return;
    }
    if(e.k==LET) {
        walk_raw(t[e.a].a,env,true,d+1);
        walk_raw(t[e.a].b,env,false,d+1);
        Id sc=ctx[env];
        ctx[env]=nondim_id;
        walk_raw(e.b,env+1,is_type,d+1);
        ctx[env]=sc;
        return;
    }
    if(e.k==COE || e.k==FCOE) {
        Term rs=t[e.a], ba=t[e.b];
        dimension(rs.a,env);
        dimension(rs.b,env);
        Id sc=ctx[env];
        ctx[env]=0;
        walk_raw(ba.a,env+1,true,d+1);
        ctx[env]=sc;
        walk_raw(ba.b,env,false,d+1);
        return;
    }
    if(e.k==TCOE) {
        Term rs=t[e.a], sa=t[e.b], si=t[sa.a];
        dimension(rs.a,env);
        dimension(rs.b,env);
        Id sc=ctx[env];
        ctx[env]=0;
        walk_raw(si.a,env+1,true,d+1);
        ctx[env]=sc;
        for(Id cur=si.b;cur;cur=t[cur].b) walk_raw(t[cur].a,env,false,d+1);
        walk_raw(sa.b,env,false,d+1);
        return;
    }
    if(e.k==VTYPE) {
        Term ra=t[e.a], be=t[e.b];
        dimension(ra.a,env);
        walk_raw(ra.b,env,true,d+1);
        walk_raw(be.a,env,true,d+1);
        walk_raw(be.b,env,false,d+1);
        return;
    }
    if(e.k==VIN) {
        Term ra=t[e.a], b_eu=t[e.b], e_uv=t[b_eu.b], uv=t[e_uv.b];
        dimension(ra.a,env);
        walk_raw(ra.b,env,true,d+1);
        walk_raw(b_eu.a,env,true,d+1);
        walk_raw(e_uv.a,env,false,d+1);
        walk_raw(uv.a,env,false,d+1);
        walk_raw(uv.b,env,false,d+1);
        return;
    }
    if(e.k==VPROJ) {
        Term ra=t[e.a], b_ep=t[e.b], ep=t[b_ep.b];
        dimension(ra.a,env);
        walk_raw(ra.b,env,true,d+1);
        walk_raw(b_ep.a,env,true,d+1);
        walk_raw(ep.a,env,false,d+1);
        walk_raw(ep.b,env,false,d+1);
        return;
    }
    if(e.k==CAP) {
        Term rs=t[e.a], a_sc=t[e.b], sc2=t[a_sc.b];
        dimension(rs.a,env);
        dimension(rs.b,env);
        walk_raw(a_sc.a,env,true,d+1);
        for(Id cur=sc2.a;cur;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            check_cof(pb.a,env,d+1);
            Id sc=ctx[env];
            ctx[env]=0;
            walk_raw(pb.b,env+1,true,d+1);
            ctx[env]=sc;
        }
        walk_raw(sc2.b,env,false,d+1);
        return;
    }
    if(e.k==BOX) {
        Term rs=t[e.a], a_sc=t[e.b], sc2=t[a_sc.b];
        dimension(rs.a,env);
        dimension(rs.b,env);
        walk_raw(a_sc.a,env,true,d+1);
        for(Id cur=sc2.a;cur;cur=t[cur].b) {
            Term pbu=t[t[cur].a], bu=t[pbu.b];
            check_cof(pbu.a,env,d+1);
            Id sc=ctx[env];
            ctx[env]=0;
            walk_raw(bu.a,env+1,true,d+1);
            ctx[env]=sc;
            walk_raw(bu.b,env,false,d+1);
        }
        walk_raw(sc2.b,env,false,d+1);
        return;
    }
    if(e.k==HCOM) {
        Term rs=t[e.a], a_sc=t[e.b], sc2=t[a_sc.b];
        dimension(rs.a,env);
        dimension(rs.b,env);
        walk_raw(a_sc.a,env,true,d+1);
        for(Id cur=sc2.a;cur;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            check_cof(pb.a,env,d+1);
            Id sc=ctx[env];
            ctx[env]=0;
            walk_raw(pb.b,env+1,false,d+1);
            ctx[env]=sc;
        }
        walk_raw(sc2.b,env,false,d+1);
        return;
    }
    if(e.k==IN_S || e.k==OUT_S || e.k==PROJ) { walk_raw(e.a,env,false,d+1); return; }
    if(e.k==APP) {
        walk_raw(e.a,env,false,d+1);
        Term ae=t[e.b];
        if(ae.k!=POINT && ae.k!=STAR && !(ae.k>=COF_TOP && ae.k<=COF_OR) && ae.k!=VAR)
            walk_raw(e.b,env,false,d+1);
        return;
    }
    if(e.k==AT) { walk_raw(e.a,env,false,d+1); return; }
    if(e.k==PATH) {
        Id sc=ctx[env]; ctx[env]=0;
        walk_raw(e.a,env+1,false,d+1);
        ctx[env]=sc;
        Term ends=t[e.b];
        if(ends.a) walk_raw(ends.a,env,false,d+1);
        if(ends.b) walk_raw(ends.b,env,false,d+1);
        return;
    }
    if(e.k==PLAM || e.k==CUBE) {
        if(e.a+1>=DEPTH-env) fail("cube depth");
        Id saved[DEPTH];
        for(unsigned i=0;i<=e.a;i++) { saved[i]=ctx[env+i]; ctx[env+i]=0; }
        if(e.k==CUBE) {
            walk_raw(t[e.b].a,env+e.a+1,true,d+1);
            for(Id cur=t[e.b].b;cur && t[cur].k==SYS && t[cur].a;cur=t[cur].b) {
                Term pb=t[t[cur].a];
                check_cof(pb.a,env+e.a+1,d+1);
                walk_raw(pb.b,env+e.a+1,false,d+1);
            }
        } else walk_raw(e.b,env+e.a+1,false,d+1);
        for(unsigned i=0;i<=e.a;i++) ctx[env+i]=saved[i];
        return;
    }
    if(e.k==ROW || e.k==REC) {
        for(Id r=x;t[r].a;r=t[r].b) walk_raw(t[t[r].a].a,env,e.k==ROW,d+1);
        return;
    }
}
static bool sys_covered(Id sys,unsigned env,unsigned d) {
    step(d);
    if(!sys || !t[sys].a) return cof_entails(&cur_cof,node(COF_BOT,0,0),env);
    Id disj=0;
    for(Id cur=sys;cur && t[cur].k==SYS && t[cur].a;cur=t[cur].b) {
        Id phi=t[t[cur].a].a;
        check_cof(phi,env,d+1);
        disj=disj ? node(COF_OR,disj,phi) : phi;
    }
    return cof_entails(&cur_cof,disj,env);
}
enum FormationGoal { ANY_FORM, UNIVERSE_FORM, KAN_FORM };
static unsigned formation_mode(Id x,unsigned env,unsigned d,enum FormationGoal goal) {
    bool allow_pretype=goal==ANY_FORM;
    if(env>=DEPTH) fail("context limit");
    step(d);
    while(t[x].k==LET) {
        step(d);
        (void)infer(t[x].a,env,d+1);
        x=instantiate(t[x].b,t[x].a);
    }
    /* Consume a telescope in a single frame. Proof domains still go
       through infer, which checks each live clause independently. */
    if(t[x].k==PI && dom_sort(t[x].a)!=DOM_PROOF) {
        CofCtx outer=cur_cof;
        unsigned base=env, level=level_const(0);
        Id saved[DEPTH];
        while(t[x].k==PI && dom_sort(t[x].a)!=DOM_PROOF) {
            step(d);
            if(env>=DEPTH) fail("context limit");
            Id dom=t[x].a;
            enum DomSort ds=dom_sort(dom);
            if(!allow_pretype && ds!=DOM_TERM) fail("expected a type");
            unsigned dl=ds==DOM_TERM ? formation_mode(dom,env,d+1,allow_pretype ? ANY_FORM : UNIVERSE_FORM) : LARGE;
            level=(dl==LARGE || level==LARGE) ? LARGE : level_join(level,dl);
            saved[env-base]=ctx[env];
            ctx[env]=ds==DOM_DIM ? 0 : dom;
            (void)cof_push_env(env);
            ++env;
            x=t[x].b;
        }
        unsigned result=formation_mode(x,env,d+1,allow_pretype ? ANY_FORM : UNIVERSE_FORM);
        while(env>base) { --env; ctx[env]=saved[env-base]; }
        cur_cof=outer;
        return (level==LARGE || result==LARGE) ? LARGE : level_join(level,result);
    }
    if(!allow_pretype && t[x].k==PI) fail("expected a type");
    /* Only an explicit system needs clause-by-clause formation.
       For applications infer the sort without evaluating the term:
       a family may be cheap only once a face has been assumed. */
    if(t[x].k==SYS) {
        if(!sys_covered(x,env,d+1)) fail("uncovered system");
        unsigned sort=0;
        bool has_sort=false;
        CofCtx saved_cof=cur_cof;
        Id prev_phi[MAX_DNF], prev_ty[MAX_DNF];
        unsigned nprev=0;
        for(Id cur=x;cur && t[cur].k==SYS && t[cur].a;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            if(!allow_pretype && t[pb.b].k==SUB) fail_at("IllSorted",__func__,line,checking,"pretype used as a term");
            unsigned cmark=cof_used;
            CofCtx *clauses=cof_alloc(MAX_DNF);
            unsigned nc=cof_dnf(&saved_cof,pb.a,env,clauses,MAX_DNF,d+1);
            if(!nc) walk_raw(pb.b,env,allow_pretype,d+1);
            for(unsigned ci=0;ci<nc;ci++) {
                cur_cof=clauses[ci];
                unsigned s=formation_mode(pb.b,env,d+1,allow_pretype ? ANY_FORM : UNIVERSE_FORM);
                if(!allow_pretype && s==LARGE) fail("expected a type");
                if(!has_sort) { sort=s; has_sort=true; }
                /* A sort disagreement on an overlap violates boundary
                   agreement. Disjoint components must still share a sort. */
                for(unsigned pj=0;pj<nprev;pj++) {
                    unsigned omark=cof_used;
                    CofCtx *ov=cof_alloc(MAX_DNF);
                    unsigned no=cof_dnf(&clauses[ci],prev_phi[pj],env,ov,MAX_DNF,d+1);
                    for(unsigned oi=0;oi<no;oi++) {
                        cur_cof=ov[oi];
                        if(sort!=s || !equal_type(prev_ty[pj],pb.b,env,d+1)) reject_as("BoundaryMismatch","system type mismatch");
                    }
                    cof_used=omark;
                }
                if(sort!=s) fail("system sort mismatch");
            }
            cof_used=cmark;
            cur_cof=saved_cof;
            if(nprev>=MAX_DNF) fail("cofibration limit");
            prev_phi[nprev]=pb.a;
            prev_ty[nprev]=pb.b;
            ++nprev;
        }
        cur_cof=saved_cof;
        return has_sort ? sort : LARGE;
    }
    /* A neutral path of universes can expose a universe at an
       endpoint without doing so at a fresh transport dimension. */
    Id inferred=head(infer(x,env,d+1),0);
    if(t[inferred].k==AT) inferred=head_ep(inferred,env,d+1);
    Term ty=t[inferred];
    if(ty.k==PRETYPE) {
        if(!allow_pretype) fail("expected a type");
        return LARGE;
    }
    if(ty.k!=U && goal==KAN_FORM) fail_at("NotKan",__func__,line,checking,"transport requires a Kan type");
    if(ty.k!=U) fail("expected a type or pretype");
    return ty.a;
}
static unsigned formation(Id x,unsigned env,unsigned d) {
    return formation_mode(x,env,d,ANY_FORM);
}
static void dimension(Id r,unsigned env) {
    Term e=t[r];
    if(e.k!=POINT && (e.k!=VAR || e.a>=env || ctx[env-1-e.a]))
        fail("expected dimension");
}
static unsigned universe(Id x,unsigned env,unsigned d) {
    unsigned lv=formation_mode(x,env,d+1,UNIVERSE_FORM);
    if(lv==LARGE) fail("expected a type");
    return lv;
}
/* Substituting a let preserves the identity of its ascription at
   cutoff zero. Rechecking a shared pair at every projection can
   otherwise multiply work exponentially. Keep only active bindings,
   after checking the value, and require the very same judgment.
   Rebuilding under a binder or changing a face forces a fresh check.
   All entries leave scope before their arena slots can be reused. */
enum { LET_SLOTS=64 };
static struct CheckedLet {
    Id value,context[DEPTH];
    unsigned env;
    CofCtx faces;
} checked_lets[LET_SLOTS];
static unsigned let_count;
static bool checked_let(Id value,unsigned env) {
    for(unsigned i=let_count;i;i--) {
        const struct CheckedLet *saved=&checked_lets[i-1];
        if(saved->value==value && saved->env==env &&
           !memcmp(ctx,saved->context,env*sizeof *ctx) &&
           !memcmp(&cur_cof,&saved->faces,sizeof cur_cof)) return true;
    }
    return false;
}
static void check(Id x,Id expected,unsigned env,unsigned d) {
    step(d);
    if(env>=DEPTH) fail("context limit");
    bool plain_constructor=false;
    /* Point constructors do not spell their uniform parameters or
       indices. Recover both from the expected sort application and
       verify the constructor's result indices against it. Never
       synthesize them as free variables. */
    if(t[x].k==APP || t[x].k==CTOR || t[x].k==LAPPLY) {
        Id peek=x;
        while(t[peek].k==APP || t[peek].k==LAPPLY) peek=t[peek].a;
        if(t[peek].k==CTOR) {
            Id args[2*FIELDS];
            Id chead;
            Id clvl=0;
            unsigned n=appl_args(x,args,2*FIELDS,&chead,&clvl);
            Data *c=&data[t[chead].b];
            Id owner=c->owner;
            Data *o=&data[t[owner].b];
            /* Ordinary nullary and fully applied constructors infer
               their closed data sort. Partial applications infer Pi
               types and retain the ordinary conversion diagnostic. */
            plain_constructor=!c->ndim && !o->nparam && !o->nindex &&
                              !o->nlevel && n==c->fields;
            if(c->ndim && n==o->nparam+c->fields) {
                /* Path constructors spell their uniform parameters ps in the spine. */
                unsigned clvls[FIELDS];
                unsigned nclv=0;
                if(clvl) {
                    nclv=collect_levels(clvl,clvls,FIELDS);
                    if(nclv!=o->nlevel) fail("level argument arity");
                } else if(o->nlevel) {
                    fail("level argument arity");
                }
                Id pvals[FIELDS], fvals[FIELDS];
                for(unsigned j=0;j<o->nparam;j++) {
                    Id pty=o->paramtype[j];
                    for(unsigned k=0;k<j;k++) pty=walk(pty,j-1-k,true,pvals[k],0);
                    if(nclv) pty=subst_levels(pty,o->levelatom,clvls,nclv,0);
                    check(args[j],pty,env,d+1);
                    pvals[j]=args[j];
                }
                unsigned nterm=c->fields-c->ndim;
                for(unsigned f=0;f<nterm;f++) {
                    Id fty=c->domain[f];
                    fty=subst_params_fields(fty,f,pvals,o->nparam,fvals);
                    if(nclv) fty=subst_levels(fty,o->levelatom,clvls,nclv,0);
                    check(args[o->nparam+f],fty,env,d+1);
                    fvals[f]=args[o->nparam+f];
                }
                for(unsigned f=nterm;f<c->fields;f++) {
                    dimension(args[o->nparam+f],env);
                    fvals[f]=args[o->nparam+f];
                }
                Id actual=subst_params_fields(c->result,c->fields,pvals,o->nparam,fvals);
                if(nclv) actual=subst_levels(actual,o->levelatom,clvls,nclv,0);
                if(!equal_type(actual,expected,env,d+1)) reject_as("TypeMismatch","type mismatch");
                return;
            }
            if(!c->ndim && (o->nparam || o->nindex || o->nlevel)) {
                if(n!=c->fields) reject_as("TypeMismatch","type mismatch");
                Id wargs[2*FIELDS];
                Id whead;
                Id wlvl=0;
                unsigned wn=appl_args(head(expected,0),wargs,2*FIELDS,&whead,&wlvl);
                if(whead!=owner || wn!=o->nparam+o->nindex) reject_as("ExpectedDataType","expected data type");
                unsigned clvls[FIELDS], elvls[FIELDS];
                unsigned nclv=0, nelv=0;
                if(clvl) {
                    nclv=collect_levels(clvl,clvls,FIELDS);
                    if(nclv!=o->nlevel) fail("level argument arity");
                }
                if(wlvl) {
                    nelv=collect_levels(wlvl,elvls,FIELDS);
                    if(nelv!=o->nlevel) fail("level argument arity");
                }
                if(clvl && wlvl)
                    for(unsigned i=0;i<nclv;i++)
                        if(clvls[i]!=elvls[i]) reject_as("TypeMismatch","type mismatch");
                unsigned *useLv=wlvl?elvls:clvl?clvls:NULL;
                unsigned nUse=wlvl?nelv:nclv;
                /* Conversion at an index type assumes well-typed arguments. */
                for(unsigned f=0;f<c->fields;f++) {
                    Id ty=subst_params_fields(c->domain[f],f,wargs,o->nparam,args);
                    if(useLv) ty=subst_levels(ty,o->levelatom,useLv,nUse,0);
                    check(args[f],ty,env,d+1);
                }
                Id rargs[2*FIELDS];
                Id rhead;
                appl_args(c->result,rargs,2*FIELDS,&rhead,NULL);
                for(unsigned k=0;k<o->nindex;k++) {
                    Id idx=subst_params_fields(rargs[o->nparam+k],c->fields,wargs,o->nparam,args);
                    if(useLv) idx=subst_levels(idx,o->levelatom,useLv,nUse,0);
                    Id idxTy=subst_params_fields(o->indextype[k],k,wargs,o->nparam,wargs+o->nparam);
                    if(useLv) idxTy=subst_levels(idxTy,o->levelatom,useLv,nUse,0);
                    if(!equal_at(idx,wargs[o->nparam+k],idxTy,env,d+1)) reject_as("IndexMismatch","constructor index mismatch");
                }
                return;
            }
        }
    }
    if(t[x].k==PLAM) {
        Id h_exp=head_ep(expected,env,d+1);
        if(t[h_exp].k==SYS) {
            if(!sys_covered(h_exp,env,d+1)) fail("uncovered system");
            unsigned cmark=cof_used;
            CofCtx saved_cof=cur_cof;
            for(Id cur=h_exp;cur && t[cur].k==SYS && t[cur].a;cur=t[cur].b) {
                Term pb=t[t[cur].a];
                CofCtx *clauses=cof_alloc(MAX_DNF);
                unsigned nc=cof_dnf(&saved_cof,pb.a,env,clauses,MAX_DNF,d+1);
                for(unsigned ci=0;ci<nc;ci++) {
                    cur_cof=clauses[ci];
                    check(x,pb.b,env,d+1);
                }
            }
            cur_cof=saved_cof;
            cof_used=cmark;
            return;
        }
        Term path=t[h_exp];
        if(path.k==CUBE || path.k==PATH) {
            unsigned width=path.k==PATH ? 1 : path.a+1;
            if(t[x].a+1!=width)
                x=node(PLAM,width-1,dimension_body(x,width,d+1));
        }
        if(path.k==CUBE) {
            if(path.a!=t[x].a || path.a+1>=DEPTH-env) fail("wrong dimension count");
            Id cbody=t[path.b].a, csys=t[path.b].b;
            unsigned nenv=env+path.a+1;
            CofCtx saved_cof=cur_cof;
            for(unsigned i=0;i<=path.a;i++) { ctx[env+i]=0; (void)cof_push_env(env+i); }
            check(t[x].b,cbody,nenv,d+1);
            CofCtx base_cof=cur_cof;
            for(Id cur=csys;cur && t[cur].k==SYS && t[cur].a;cur=t[cur].b) {
                Term pb=t[t[cur].a];
                unsigned cmark=cof_used;
                CofCtx *clauses=cof_alloc(MAX_DNF);
                unsigned nc=cof_dnf(&base_cof,pb.a,nenv,clauses,MAX_DNF,d+1);
                for(unsigned ci=0;ci<nc;ci++) {
                    cur_cof=clauses[ci];
                    if(!equal_at(t[x].b,pb.b,cbody,nenv,d+1)) reject_as("BoundaryMismatch","path boundary mismatch");
                }
                cof_used=cmark;
                cur_cof=base_cof;
            }
            cur_cof=saved_cof;
            return;
        }
        if(path.k!=PATH || t[x].a) fail("expected path type");
        ctx[env]=0; /* Reserved slot denotes an interval variable. */
        CofCtx saved_cof=cof_push_env(env);
        Id body=t[x].b;
        check(body,path.a,env+1,d+1);
        cur_cof=saved_cof;
        Term ends=t[path.b];
        for(unsigned side=0;side<2;side++) {
            if(!(side ? ends.b : ends.a)) continue;
            Id face=instantiate(body,node(POINT,side,0));
            Id endTy=instantiate(path.a,node(POINT,side,0));
            if(!equal_at(face,side ? ends.b : ends.a,endTy,env,d+1)) reject_as("BoundaryMismatch","path boundary mismatch");
        }
        return;
    }
    if(t[x].k==REC) {
        Id row=head_ep(expected,env,d+1);
        if(t[row].k==APP || t[row].k==RSORT || t[row].k==LAPPLY) row=instantiate_record(row);
        if(!row || t[row].k!=ROW) reject_as("ExpectedRecord","expected record type");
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
        Id binding=t[x].a;
        (void)infer(binding,env,d+1);
        unsigned mark=let_count;
        if(t[binding].k==ASC && let_count<LET_SLOTS) {
            struct CheckedLet *entry=&checked_lets[let_count++];
            entry->value=binding;
            entry->env=env;
            memcpy(entry->context,ctx,env*sizeof *ctx);
            memcpy(&entry->faces,&cur_cof,sizeof cur_cof);
        }
        check(instantiate(t[x].b,binding),expected,env,d+1);
        let_count=mark;
        return;
    }
    if(t[x].k==VIN) {
        Id V=head(expected,0);
        Term ra=t[t[x].a], b_eu=t[t[x].b], e_uv=t[b_eu.b], uv=t[e_uv.b];
        Id r=ra.a, A=ra.b, B=b_eu.a, ev=e_uv.a, u=uv.a, v=uv.b;
        Id Vin=make_vtype(r,A,B,ev);
        (void)universe(Vin,env,d+1);
        if(!equal_type(Vin,V,env,d+1)) {
            /* Compare the computed goal with the written dimension,
               even if the introduction itself computes at an end. */
            if(t[V].k==VTYPE) {
                if(cof_dims_equal(&cur_cof,r,t[t[V].a].a,env)) fail("vin annotation mismatch");
                fail("expected V type");
            }
            if(cof_dims_equal(&cur_cof,r,node(POINT,0,0),env) ||
               cof_dims_equal(&cur_cof,r,node(POINT,1,0),env)) reject_as("TypeMismatch","type mismatch");
            fail("expected V type");
        }
        check(v,B,env,d+1);
        unsigned cmark=cof_used;
        CofCtx saved_cof=cur_cof;
        CofCtx *clauses=cof_alloc(MAX_DNF);
        unsigned nc=cof_dnf(&saved_cof,node(COF_EQ,r,node(POINT,0,0)),env,clauses,MAX_DNF,d+1);
        if(!nc) walk_raw(u,env,false,d+1);
        for(unsigned ci=0;ci<nc;ci++) {
            cur_cof=clauses[ci];
            check(u,A,env,d+1);
            if(!equal_at(app(node(PROJ,ev,prim_label_0),u),v,B,env,d+1)) reject_as("BoundaryMismatch","path boundary mismatch");
        }
        cur_cof=saved_cof;
        cof_used=cmark;
        return;
    }
    if(t[x].k==BOX) {
        Id F=head(expected,0);
        Term rs=t[t[x].a], a_sc=t[t[x].b], sc=t[a_sc.b];
        dimension(rs.a,env);
        dimension(rs.b,env);
        Id A=a_sc.a, bsys=sc.a, u0=sc.b;
        unsigned lvl=universe(A,env,d+1);
        Id hsys=0, *htail=&hsys;
        for(Id cur=bsys;cur;cur=t[cur].b) {
            Term pbu=t[t[cur].a], bu=t[pbu.b];
            *htail=node(HCOM_SYS,node(ENDS,pbu.a,bu.a),0);
            htail=&t[*htail].b;
        }
        Id F_box=make_hcom(rs.a,rs.b,node(U,lvl,0),hsys,A);
        (void)universe(F_box,env,d+1);
        if(!equal_type(F_box,F,env,d+1)) {
            if(t[F].k==HCOM) {
                Term ends=t[t[F].a];
                if(cof_dims_equal(&cur_cof,rs.a,ends.a,env) &&
                   cof_dims_equal(&cur_cof,rs.b,ends.b,env)) fail("box annotation mismatch");
            }
            /* A diagonal or a holding tube computes the carried type.
               Its reduct may itself be another composite. */
            if(cof_dims_equal(&cur_cof,rs.a,rs.b,env)) reject_as("TypeMismatch","type mismatch");
            for(Id cur=bsys;cur;cur=t[cur].b)
                if(cof_entails(&cur_cof,t[t[cur].a].a,env)) reject_as("TypeMismatch","type mismatch");
            fail("expected composite type");
        }
        check(u0,A,env,d+1);
        CofCtx saved_cof=cur_cof;
        Id prev_phi[MAX_DNF], prev_u[MAX_DNF];
        unsigned nprev=0;
        for(Id cur=bsys;cur;cur=t[cur].b) {
            Term pbu=t[t[cur].a], bu=t[pbu.b];
            Id phi=pbu.a, B_line=bu.a, u_k=bu.b;
            check_cof(phi,env,d+1);
            unsigned cmark=cof_used;
            CofCtx *clauses=cof_alloc(MAX_DNF);
            unsigned nc=cof_dnf(&saved_cof,phi,env,clauses,MAX_DNF,d+1);
            if(!nc) walk_raw(u_k,env,false,d+1);
            Id B_s=instantiate(B_line,rs.b);
            for(unsigned ci=0;ci<nc;ci++) {
                cur_cof=clauses[ci];
                check(u_k,B_s,env,d+1);
                if(!equal_at(make_coe(rs.b,rs.a,B_line,u_k),u0,A,env,d+1))
                    reject_as("BoundaryMismatch","path boundary mismatch");
                for(unsigned pj=0;pj<nprev;pj++) {
                    unsigned omark=cof_used;
                    CofCtx *ov=cof_alloc(MAX_DNF);
                    unsigned no=cof_dnf(&clauses[ci],prev_phi[pj],env,ov,MAX_DNF,d+1);
                    for(unsigned oi=0;oi<no;oi++) {
                        cur_cof=ov[oi];
                        if(!equal_at(prev_u[pj],u_k,B_s,env,d+1)) reject_as("BoundaryMismatch","path boundary mismatch");
                    }
                    cof_used=omark;
                }
            }
            cof_used=cmark;
            cur_cof=saved_cof;
            if(nprev>=MAX_DNF) fail("cofibration limit");
            prev_phi[nprev]=phi;
            prev_u[nprev]=u_k;
            ++nprev;
        }
        cur_cof=saved_cof;
        return;
    }
    if(t[x].k==IN_S) {
        Id sty=head(expected,0);
        if(t[sty].k!=SUB) fail("expected subtype");
        Term pu=t[t[sty].b];
        check(t[x].a,t[sty].a,env,d+1);
        unsigned cmark=cof_used;
        CofCtx saved_cof=cur_cof;
        CofCtx *clauses=cof_alloc(MAX_DNF);
        unsigned nc=cof_dnf(&saved_cof,pu.a,env,clauses,MAX_DNF,d+1);
        for(unsigned ci=0;ci<nc;ci++) {
            cur_cof=clauses[ci];
            if(!equal_at(t[x].a,pu.b,t[sty].a,env,d+1)) reject_as("BoundaryMismatch","path boundary mismatch");
        }
        cur_cof=saved_cof;
        cof_used=cmark;
        return;
    }
    if(t[x].k==SYS) {
        if(!sys_covered(x,env,d+1)) fail("uncovered system");
        CofCtx saved_cof=cur_cof;
        Id prev_phi[MAX_DNF], prev_body[MAX_DNF];
        unsigned nprev=0;
        for(Id cur=x;cur && t[cur].k==SYS && t[cur].a;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            unsigned cmark=cof_used;
            CofCtx *clauses=cof_alloc(MAX_DNF);
            unsigned nc=cof_dnf(&saved_cof,pb.a,env,clauses,MAX_DNF,d+1);
            if(!nc) walk_raw(pb.b,env,false,d+1);
            for(unsigned ci=0;ci<nc;ci++) {
                cur_cof=clauses[ci];
                check(pb.b,expected,env,d+1);
                for(unsigned pj=0;pj<nprev;pj++) {
                    unsigned omark=cof_used;
                    CofCtx *ov=cof_alloc(MAX_DNF);
                    unsigned no=cof_dnf(&clauses[ci],prev_phi[pj],env,ov,MAX_DNF,d+1);
                    for(unsigned oi=0;oi<no;oi++) {
                        cur_cof=ov[oi];
                        if(!equal_at(prev_body[pj],pb.b,expected,env,d+1))
                            fail_at("BoundaryMismatch",__func__,line,checking,"system mismatch");
                    }
                    cof_used=omark;
                }
            }
            cof_used=cmark;
            cur_cof=saved_cof;
            if(nprev>=MAX_DNF) fail("cofibration limit");
            prev_phi[nprev]=pb.a;
            prev_body[nprev]=pb.b;
            ++nprev;
        }
        cur_cof=saved_cof;
        return;
    }
    if(t[x].k==LAM && (t[x].a&3u)!=DOM_PROOF) {
        /* Ordinary binders form one telescope. A proof binder still
           branches over its clauses and must be checked separately. */
        CofCtx outer=cur_cof;
        unsigned base=env;
        Id saved[DEPTH];
        do {
            step(d);
            if(env>=DEPTH) fail("context limit");
            Term p=t[head_ep(expected,env,d+1)];
            if(p.k!=PI) reject_as("ExpectedFunction","expected function type");
            enum DomSort ds=dom_sort(p.a);
            if((t[x].a&3u)!=ds) reject_as("ExpectedFunction","wrong binder sort");
            saved[env-base]=ctx[env];
            ctx[env]=ds==DOM_DIM ? 0 : p.a;
            (void)cof_push_env(env);
            ++env;
            x=t[x].b;
            expected=p.b;
        } while(t[x].k==LAM && (t[x].a&3u)!=DOM_PROOF);
        check(x,expected,env,d+1);
        while(env>base) { --env; ctx[env]=saved[env-base]; }
        cur_cof=outer;
        return;
    }
    if(t[x].k==LAM) {
        Term p=t[head_ep(expected,env,d+1)];
        if(p.k!=PI) reject_as("ExpectedFunction","expected function type");
        if(dom_sort(p.a)!=DOM_PROOF) reject_as("ExpectedFunction","wrong binder sort");
        Id lphi=t[t[x].b].a, lbody=t[t[x].b].b;
        check_cof(lphi,env,d+1);
        if(!cof_equiv(&cur_cof,lphi,t[p.a].a,env,d+1)) reject_as("TypeMismatch","type mismatch");
        unsigned cmark=cof_used;
        CofCtx saved_cof=cur_cof;
        Id saved_ctx=ctx[env];
        CofCtx *clauses=cof_alloc(MAX_DNF);
        unsigned nc=cof_dnf(&saved_cof,t[p.a].a,env,clauses,MAX_DNF,d+1);
        if(!nc) {
            ctx[env]=p.a;
            walk_raw(lbody,env+1,false,d+1);
        }
        for(unsigned ci=0;ci<nc;ci++) {
            cur_cof=clauses[ci];
            ctx[env]=p.a;
            (void)cof_push_env(env);
            check(lbody,p.b,env+1,d+1);
        }
        ctx[env]=saved_ctx;
        cur_cof=saved_cof;
        cof_used=cmark;
        return;
    } else {
        Id he=head(expected,0);
        if(t[he].k==COF_TYPE) { check_cof(x,env,d+1); return; }
        if(t[he].k==PROOF_SORT) {
            if(t[x].k!=STAR) fail("expected proof");
            if(!cof_entails(&cur_cof,t[he].a,env)) fail("cofibration not entailed");
            return;
        }
        Id actual=infer(x,env,d+1);
        if(!equal_type(actual,expected,env,d+1)) {
            /* A pretype may occur in formation judgments, but cannot
               serve as an element of a universe or an ordinary term. */
            if(t[actual].k==PRETYPE) fail("pretype used as a term");
            if(t[x].k==SYM) fail("cofibration symbol used as a term");
            if(t[actual].k==COF_TYPE && t[x].k==VAR) fail("cofibration variable used as a term");
            if(t[x].k>=COF_TOP && t[x].k<=COF_OR) fail("cofibration used as a term");
            if(plain_constructor) reject_as("ExpectedDataType","expected data type");
            reject_as("TypeMismatch","type mismatch");
        }
    }
}
static void check_ext_cof(Id phi,unsigned arity,unsigned d) {
    step(d);
    Term e=t[phi];
    switch(e.k) {
    case COF_TOP: case COF_BOT: return;
    case COF_AND: case COF_OR:
        check_ext_cof(e.a,arity,d+1);
        check_ext_cof(e.b,arity,d+1);
        return;
    case COF_EQ: {
        Id a=e.a, b=e.b;
        bool ok_a=(t[a].k==POINT && t[a].a<=1) || (t[a].k==VAR && a && t[a].a<arity);
        bool ok_b=(t[b].k==POINT && t[b].a<=1) || (t[b].k==VAR && b && t[b].a<arity);
        if(!ok_a || !ok_b) fail("extension face mentions ambient dimension");
        return;
    }
    default: fail("extension face mentions non-dimension");
    }
}
static Id infer(Id x,unsigned env,unsigned d) {
    step(d);
    if(env>=DEPTH) fail("context limit");
    Term e=t[x];
    switch(e.k) {
    case CTOR: {
        Data *c=&data[e.b];
        Data *o=&data[t[c->owner].b];
        if(c->ndim) {
            if(o->nlevel) fail("level argument arity");
            return e.a;
        }
        if(o->nparam || o->nindex || o->nlevel) fail("constructor needs expected type");
        return e.a;
    }
    case GLOBAL: case PARAM: case SEALED:
        if(data[e.b].nlevel) fail("level argument arity");
        return e.a;
    case SORT:
        /* Within its declaration a sort inherits the group levels. */
        if(data[e.b].nlevel && (!data[e.b].group_id || groups[data[e.b].group_id-1].complete))
            fail("level argument arity");
        return e.a;
    case RSORT:
        if(data[e.b].nlevel) fail("level argument arity");
        return e.a;
    case ELIM: return e.a;
    case LAPPLY: {
        if(t[e.a].k==GLOBAL || t[e.a].k==PARAM || t[e.a].k==SEALED) {
            Data *s=&data[t[e.a].b];
            unsigned lvls[FIELDS];
            unsigned nl=collect_levels(e.b,lvls,FIELDS);
            if(nl!=s->nlevel) fail("level argument arity");
            return subst_levels(t[e.a].a,s->levelatom,lvls,nl,0);
        }
        Id fn=head(e.a,0);
        Term h=t[fn];
        unsigned lvls[FIELDS];
        unsigned nl=collect_levels(e.b,lvls,FIELDS);
        if(h.k==SORT || h.k==RSORT || h.k==ELIM) {
            Data *s=&data[h.b];
            if(nl!=s->nlevel) fail("level argument arity");
            return subst_levels(h.a,s->levelatom,lvls,nl,0);
        }
        if(h.k==CTOR) {
            Data *o=&data[t[data[h.b].owner].b];
            if(nl!=o->nlevel) fail("level argument arity");
            return subst_levels(h.a,o->levelatom,lvls,nl,0);
        }
        fail("unexpected level arguments");
    }
    case INTERVAL: case PRETYPE: case COF_TYPE: case PROOF_SORT: case STAR: fail("pretype used as a term");
    case FCOE: {
        Term rs=t[e.a], ba=t[e.b];
        dimension(rs.a,env);
        dimension(rs.b,env);
        ctx[env]=0;
        CofCtx saved_cof=cof_push_env(env);
        universe(ba.a,env+1,d+1);
        Id hl=head(ba.a,d+1);
        Id largs[2*FIELDS], lhead=0, lvlchain=0;
        unsigned ln=appl_args(hl,largs,2*FIELDS,&lhead,&lvlchain);
        if(t[lhead].k!=SORT) reject_as("ExpectedDataType","expected data type");
        Data *sd=&data[t[lhead].b];
        if(!sd->nindex || ln!=sd->nparam+sd->nindex) reject_as("ExpectedDataType","expected indexed data type");
        unsigned lvls[FIELDS];
        unsigned nl=lvlchain ? collect_levels(lvlchain,lvls,FIELDS) : 0;
        if(nl!=sd->nlevel) fail("level argument arity");
        for(unsigned j=0;j<sd->nparam;j++) {
            Id pty=sd->paramtype[j];
            for(unsigned k=0;k<j;k++) pty=walk(pty,j-1-k,true,largs[k],d+1);
            if(nl) pty=subst_levels(pty,sd->levelatom,lvls,nl,d+1);
            Id pr=walk(instantiate(largs[j],rs.a),0,false,1,d+1);
            if(!equal_at(largs[j],pr,pty,env+1,d+1)) reject_as("TypeMismatch","type mismatch");
        }
        cur_cof=saved_cof;
        check(ba.b,instantiate(ba.a,rs.a),env,d+1);
        return instantiate(ba.a,rs.b);
    }
    case TCOE: {
        Term rs=t[e.a], sa=t[e.b], si=t[sa.a];
        dimension(rs.a,env);
        dimension(rs.b,env);
        ctx[env]=0;
        CofCtx saved_cof=cof_push_env(env);
        Id pargs[FIELDS], lhead=0, lvlchain=0;
        unsigned np=appl_args(si.a,pargs,FIELDS,&lhead,&lvlchain);
        if(t[lhead].k!=SORT) fail_at("IllSorted",__func__,line,checking,"tcoe line requires a sort head");
        Data *sd=&data[t[lhead].b];
        if(!sd->nindex || np!=sd->nparam) reject_as("ExpectedDataType","expected data type");
        unsigned lvls[FIELDS];
        unsigned nl=lvlchain ? collect_levels(lvlchain,lvls,FIELDS) : 0;
        if(nl!=sd->nlevel) fail("level argument arity");
        for(unsigned j=0;j<sd->nparam;j++) {
            Id pty=sd->paramtype[j];
            for(unsigned k=0;k<j;k++) pty=walk(pty,j-1-k,true,pargs[k],d+1);
            if(nl) pty=subst_levels(pty,sd->levelatom,lvls,nl,d+1);
            check(pargs[j],pty,env+1,d+1);
        }
        cur_cof=saved_cof;
        Id e_in[FIELDS], e_out[FIELDS], ps_r[FIELDS], ps_s[FIELDS];
        unsigned ni=0;
        for(Id cur=si.b;cur;cur=t[cur].b) {
            if(t[cur].k!=ENDS || ni>=FIELDS) fail("index limit");
            e_in[ni++]=t[cur].a;
        }
        if(ni!=sd->nindex) reject_as("IndexMismatch","tcoe index arity mismatch");
        for(unsigned j=0;j<sd->nparam;j++) {
            ps_r[j]=instantiate(pargs[j],rs.a);
            ps_s[j]=instantiate(pargs[j],rs.b);
        }
        for(unsigned m=0;m<sd->nindex;m++) {
            Id ity=subst_params_fields(sd->indextype[m],m,ps_r,sd->nparam,e_in);
            if(nl) ity=subst_levels(ity,sd->levelatom,lvls,nl,d+1);
            check(e_in[m],ity,env,d+1);
        }
        check(sa.b,build_sort_app(lhead,sd,lvlchain,ps_r,e_in),env,d+1);
        mcoe_indices(rs.a,rs.b,sd,pargs,e_in,e_out,lvls,nl,d+1,t[x].hint);
        return build_sort_app(lhead,sd,lvlchain,ps_s,e_out);
    }
    case ENDS: case POINT: case PLAM: case LEVEL: case HCOM_SYS: fail("invalid interval term");
    case COF_TOP: case COF_BOT: case COF_EQ: case COF_AND: case COF_OR: case SYM:
        check_cof(x,env,d+1);
        return node(COF_TYPE,0,0);
    case SUB: {
        formation(e.a,env,d+1);
        Term pu=t[e.b];
        check_cof(pu.a,env,d+1);
        unsigned cmark=cof_used;
        CofCtx saved_cof=cur_cof;
        CofCtx *clauses=cof_alloc(MAX_DNF);
        unsigned nc=cof_dnf(&saved_cof,pu.a,env,clauses,MAX_DNF,d+1);
        if(!nc) walk_raw(pu.b,env,false,d+1);
        for(unsigned ci=0;ci<nc;ci++) {
            cur_cof=clauses[ci];
            check(pu.b,e.a,env,d+1);
        }
        cur_cof=saved_cof;
        cof_used=cmark;
        return node(PRETYPE,0,0);
    }
    case VTYPE: {
        Term ra=t[e.a], be=t[e.b];
        Id r=ra.a, A=ra.b, B=be.a, ev=be.b;
        dimension(r,env);
        unsigned lvl=universe(B,env,d+1);
        unsigned cmark=cof_used;
        CofCtx saved_cof=cur_cof;
        CofCtx *clauses=cof_alloc(MAX_DNF);
        unsigned nc=cof_dnf(&saved_cof,node(COF_EQ,r,node(POINT,0,0)),env,clauses,MAX_DNF,d+1);
        if(!nc) { walk_raw(A,env,true,d+1); walk_raw(ev,env,false,d+1); }
        for(unsigned ci=0;ci<nc;ci++) {
            cur_cof=clauses[ci];
            check(A,node(U,lvl,0),env,d+1);
            check(ev,apply_equiv(lvl,A,B),env,d+1);
        }
        cur_cof=saved_cof;
        cof_used=cmark;
        return node(U,lvl,0);
    }
    case VIN: fail("vin needs expected type");
    case VPROJ: {
        Term ra=t[e.a], b_ep=t[e.b], ep=t[b_ep.b];
        Id r=ra.a, A=ra.b, B=b_ep.a, ev=ep.a, pr=ep.b;
        Id Vt=make_vtype(r,A,B,ev);
        (void)universe(Vt,env,d+1);
        check(pr,Vt,env,d+1);
        return B;
    }
    case BOX: fail("box needs expected type");
    case BOX_SYS: fail("invalid interval term");
    case CAP: {
        Term rs=t[e.a], a_sc=t[e.b], sc=t[a_sc.b];
        dimension(rs.a,env);
        dimension(rs.b,env);
        Id A=a_sc.a, sys=sc.a, principal=sc.b;
        unsigned lvl=universe(A,env,d+1);
        Id F=make_hcom(rs.a,rs.b,node(U,lvl,0),sys,A);
        (void)universe(F,env,d+1);
        check(principal,F,env,d+1);
        return A;
    }
    case IN_S: fail("in_s needs expected type");
    case OUT_S: {
        Id sty=head(infer(e.a,env,d+1),0);
        if(t[sty].k!=SUB) fail("expected subtype");
        return t[sty].a;
    }
    case SYS: fail("system needs expected type");
    case CUBE: {
        if(e.a+1>=DEPTH-env) fail("cube depth");
        Id cbody=t[e.b].a, csys=t[e.b].b;
        unsigned nenv=env+e.a+1;
        CofCtx saved_cof=cur_cof;
        for(unsigned i=0;i<=e.a;i++) { ctx[env+i]=0; (void)cof_push_env(env+i); }
        unsigned level=universe(cbody,nenv,d+1);
        CofCtx base_cof=cur_cof;
        Id prev_phi[MAX_DNF], prev_m[MAX_DNF];
        unsigned nprev=0;
        for(Id cur=csys;cur && t[cur].k==SYS && t[cur].a;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            check_ext_cof(pb.a,e.a+1,d+1);
            check_cof(pb.a,nenv,d+1);
            unsigned emark=cof_used;
            CofCtx empty_c;
            cof_init(&empty_c,nenv);
            CofCtx *ecl=cof_alloc(MAX_DNF);
            unsigned enc=cof_dnf(&empty_c,pb.a,nenv,ecl,MAX_DNF,d+1);
            cof_used=emark;
            if(!enc) fail("unsatisfiable extension face");
            unsigned cmark=cof_used;
            CofCtx *clauses=cof_alloc(MAX_DNF);
            unsigned nc=cof_dnf(&base_cof,pb.a,nenv,clauses,MAX_DNF,d+1);
            if(!nc) walk_raw(pb.b,nenv,false,d+1);
            for(unsigned ci=0;ci<nc;ci++) {
                cur_cof=clauses[ci];
                check(pb.b,cbody,nenv,d+1);
                for(unsigned pj=0;pj<nprev;pj++) {
                    unsigned omark=cof_used;
                    CofCtx *ov=cof_alloc(MAX_DNF);
                    unsigned no=cof_dnf(&clauses[ci],prev_phi[pj],nenv,ov,MAX_DNF,d+1);
                    for(unsigned oi=0;oi<no;oi++) {
                        cur_cof=ov[oi];
                        if(!equal_at(prev_m[pj],pb.b,cbody,nenv,d+1)) reject_as("BoundaryMismatch","path boundary mismatch");
                    }
                    cof_used=omark;
                }
            }
            cof_used=cmark;
            cur_cof=base_cof;
            if(nprev<MAX_DNF) { prev_phi[nprev]=pb.a; prev_m[nprev]=pb.b; ++nprev; }
            else fail("extension face limit");
        }
        cur_cof=saved_cof;
        return node(U,level,0);
    }
    case PATH: {
        ctx[env]=0;
        CofCtx saved_cof=cof_push_env(env);
        unsigned level=universe(e.a,env+1,d+1);
        cur_cof=saved_cof;
        Term ends=t[e.b];
        for(unsigned side=0;side<2;side++) {
            if(!(side ? ends.b : ends.a)) continue;
            Id ty=instantiate(e.a,node(POINT,side,0));
            check(side ? ends.b : ends.a,ty,env,d+1);
        }
        return node(U,level,0);
    }
    case COE: {
        Term rs=t[e.a], ba=t[e.b];
        dimension(rs.a,env);
        dimension(rs.b,env);
        ctx[env]=0;
        CofCtx saved_cof=cof_push_env(env);
        if(formation_mode(ba.a,env+1,d+2,KAN_FORM)==LARGE) fail("expected a type");
        cur_cof=saved_cof;
        check(ba.b,instantiate(ba.a,rs.a),env,d+1);
        return instantiate(ba.a,rs.b);
    }
    case HCOM: {
        Term rs=t[e.a], a_sc=t[e.b], sc=t[a_sc.b];
        dimension(rs.a,env);
        dimension(rs.b,env);
        Id ty=a_sc.a, sys=sc.a, cap=sc.b;
        if(formation_mode(ty,env,d+2,KAN_FORM)==LARGE) fail("expected a type");
        check(cap,ty,env,d+1);
        Id prev_phi[MAX_DNF], prev_body[MAX_DNF];
        unsigned nprev=0;
        CofCtx base_cof=cur_cof;
        for(Id cur=sys;cur;cur=t[cur].b) {
            Term pb=t[t[cur].a];
            check_cof(pb.a,env,d+1);
            if(is_ext_sort(t[pb.b].k) || t[pb.b].k==PRETYPE || t[pb.b].k==STAR) fail("pretype used as a term");
            if(t[pb.b].k==POINT || (t[pb.b].k==VAR && (t[pb.b].a==0 || (t[pb.b].a-1<env && !ctx[env-t[pb.b].a]))))
                fail("expected term variable");
            unsigned cmark=cof_used;
            CofCtx *clauses=cof_alloc(MAX_DNF);
            unsigned nc=cof_dnf(&base_cof,pb.a,env,clauses,MAX_DNF,d+1);
            if(!nc) {
                Id sc=ctx[env];
                ctx[env]=0;
                walk_raw(pb.b,env+1,false,d+1);
                ctx[env]=sc;
            }
            for(unsigned ci=0;ci<nc;ci++) {
                ctx[env]=0;
                cur_cof=clauses[ci];
                (void)cof_push_env(env);
                check(pb.b,walk(ty,0,false,1,d+1),env+1,d+1);
                cur_cof=clauses[ci];
                Id at_r=instantiate(pb.b,rs.a);
                if(!equal_at(at_r,cap,ty,env,d+1)) reject_as("BoundaryMismatch","hcom cap mismatch");
                for(unsigned pj=0;pj<nprev;pj++) {
                    unsigned omark=cof_used;
                    CofCtx *ov=cof_alloc(MAX_DNF);
                    unsigned no=cof_dnf(&clauses[ci],prev_phi[pj],env,ov,MAX_DNF,d+1);
                    for(unsigned oi=0;oi<no;oi++) {
                        ctx[env]=0;
                        cur_cof=ov[oi];
                        (void)cof_push_env(env);
                        if(!equal_at(prev_body[pj],pb.b,walk(ty,0,false,1,d+1),env+1,d+1))
                            reject_as("BoundaryMismatch","hcom tube mismatch");
                    }
                    cof_used=omark;
                }
            }
            cof_used=cmark;
            cur_cof=base_cof;
            if(nprev<MAX_DNF) {
                prev_phi[nprev]=pb.a;
                prev_body[nprev]=pb.b;
                ++nprev;
            } else fail("hcom tube limit");
        }
        cur_cof=base_cof;
        return ty;
    }
    case AT: {
        Term path=t[head_ep(infer(e.a,env,d+1),env,d+1)];
        for(Id p=e.b;p && t[p].k==ENDS;p=t[p].b) dimension(t[p].a,env);
        if(path.k==CUBE) {
            if(path.a==0 && t[e.b].k!=ENDS) {
                dimension(e.b,env);
                return cube_at(t[path.b].a,e.b,1);
            }
            Id coords=e.b;
            for(unsigned i=0;i<=path.a;i++) {
                if(!coords || t[coords].k!=ENDS) fail("expected path");
                dimension(t[coords].a,env);
                coords=t[coords].b;
            }
            if(coords) fail("expected path");
            return cube_at(t[path.b].a,e.b,path.a+1);
        }
        if(path.k!=PATH || t[e.b].k==ENDS) fail("expected path");
        dimension(e.b,env);
        return instantiate(path.a,e.b);
    }
    case FIELD: case REC: fail("record needs expected type");
    case ROW: {
        unsigned level=level_const(0);
        CofCtx saved_cof=cur_cof;
        Id previous=0;
        for(Id r=x;t[r].a;r=t[r].b) {
            if(env>=DEPTH) fail("record depth");
            Id field=t[t[r].a].a;
            /* Repeating the very same closed field type adds no
               universe constraint. Open fields must be rechecked
               because the same index may refer to a new binder. */
            if(!previous || field!=previous || t[field].bound) {
                unsigned k=universe(field,env,d+1);
                level=level_join(level,k);
            }
            previous=field;
            (void)cof_push_env(env);
            ctx[env++]=field;
        }
        cur_cof=saved_cof;
        return node(U,level,0);
    }
    case PROJ: {
        Id row=head_ep(infer(e.a,env,d+1),env,d+1);
        if(t[row].k==APP || t[row].k==RSORT || t[row].k==LAPPLY) {
            Id named=instantiate_record(row);
            if(named) row=named;
        }
        if(t[row].k!=ROW) reject_as("ExpectedRecord","expected record");
        while(t[row].a) {
            Term f=t[t[row].a];
            if(f.b==e.b) return f.a;
            row=instantiate(t[row].b,node(PROJ,e.a,f.b));
        }
        fail("unknown field");
    }
    case ASC:
        if(checked_let(x,env)) return e.a;
        formation(e.a,env,d+1);
        check(e.b,e.a,env,d+1);
        return e.a;
    case LET:
        (void)infer(e.a,env,d+1);
        return infer(instantiate(e.b,e.a),env,d+1);
    case U:
        return node(U,level_shift(e.a,1),0);
    case VAR:
        if(e.a>=env || !ctx[env-1-e.a] || t[head(ctx[env-1-e.a],0)].k==PROOF_SORT) fail("expected term variable");
        return walk(ctx[env-1-e.a],0,false,e.a+1,0);
    case PI: {
        enum DomSort ds=dom_sort(e.a);
        unsigned a=LARGE;
        if(ds==DOM_PROOF) {
            Id phi=t[head(e.a,0)].a;
            check_cof(phi,env,d+1);
            unsigned cmark=cof_used;
            CofCtx saved_cof=cur_cof;
            Id saved_ctx=ctx[env];
            CofCtx *clauses=cof_alloc(MAX_DNF);
            unsigned nc=cof_dnf(&saved_cof,phi,env,clauses,MAX_DNF,d+1);
            if(!nc) {
                ctx[env]=e.a;
                walk_raw(e.b,env+1,true,d+1);
            }
            for(unsigned ci=0;ci<nc;ci++) {
                cur_cof=clauses[ci];
                ctx[env]=e.a;
                (void)cof_push_env(env);
                (void)formation(e.b,env+1,d+1);
            }
            ctx[env]=saved_ctx;
            cur_cof=saved_cof;
            cof_used=cmark;
            return node(PRETYPE,0,0);
        }
        if(ds==DOM_TERM) a=formation(e.a,env,d+1);
        ctx[env]=(ds==DOM_DIM) ? 0 : e.a;
        CofCtx saved_cof=cof_push_env(env);
        unsigned b=formation(e.b,env+1,d+1);
        cur_cof=saved_cof;
        if(a==LARGE || b==LARGE) return node(PRETYPE,0,0);
        return node(U,level_join(a,b),0);
    }
    case APP: {
        /* Peel the application spine, then instantiate dependent
           codomains from left to right after checking each argument. */
        Id prefix=t[x].a;
        Id args[TRAVERSAL_LIMIT];
        unsigned n=0;
        while(t[x].k==APP) {
            step(d);
            if(n==TRAVERSAL_LIMIT) fail("application limit");
            args[n++]=t[x].b;
            x=t[x].a;
        }
        Id ty=infer(x,env,d+1);
        while(n) {
            Id arg=args[--n];
            Term p=t[head_ep(ty,env,d+1)];
            if(p.k!=PI && t[x].k==CTOR) fail_at("CannotInfer",__func__,line,checking,"constructor applied beyond its fields");
            if(p.k!=PI) fail("application of nonfunction");
            enum DomSort ds=dom_sort(p.a);
            if(ds==DOM_DIM) dimension(arg,env);
            else if(ds==DOM_COF) check_cof(arg,env,d+1);
            else if(ds==DOM_PROOF) {
                if(t[arg].k!=STAR) {
                    if(t[arg].k==VAR && t[arg].a<env && t[ctx[env-1-t[arg].a]].k==PROOF_SORT)
                        fail_at("IllSorted",__func__,line,checking,"proof variable used as argument");
                    fail_at("TypeMismatch",__func__,line,checking,"expected proof");
                }
                if(!cof_entails(&cur_cof,t[head(p.a,0)].a,env)) fail("cofibration not entailed");
            } else {
                /* For f (f (...)) with the identical checked prefix f,
                   a constant codomain equal to the domain proves each
                   intermediate application well typed by induction.
                   Retain the complete term for evaluation. */
                if(!n && t[arg].k==APP && t[arg].a==prefix &&
                   (!t[p.b].bound || (t[p.b].k==VAR && t[p.b].a>0)) &&
                   equal_type(instantiate(p.b,arg),p.a,env,d+1)) {
                    do {
                        step(d);
                        arg=t[arg].b;
                    } while(t[arg].k==APP && t[arg].a==prefix);
                }
                check(arg,p.a,env,d+1);
            }
            ty=instantiate(p.b,arg);
        }
        return ty;
    }
    case LAM: fail("lambda needs expected type");
    }
    fail("invalid term");
}

