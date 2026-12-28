/* An experimental finite-domain frontend. No imported specs or axioms.
   Each input is a value or a unique mutable slot. No aliasing or calls. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <stdbool.h>
#include <ctype.h>
#include <inttypes.h>

enum { PARAMS=6, MAX_TERMS=4096, MAX_STATES=1048576, MAX_DEPTH=128 };
typedef enum { BOOL, BYTE, PROP } Type;
typedef enum { NUM, OLD, CUR, RET, ADD, SUB, EQ, LT, LE, GT, GE,
               AND, OR, IMPL, IF, SET } Op;
typedef struct { Op op; Type type; int a,b,c,depth; } Node;
static Node ast[MAX_TERMS];
static int size,nargs,depth,current,body,pre,post;
static Type result;
static struct { char name[64]; Type type; bool mut; int before,now; } params[PARAMS];
static char input[65536],tok[64],*p;

/* Keep the command-line failure status stable. A parser miss alone
   cannot establish that a source file is invalid in the full language. */
static _Noreturn void refuse(const char *kind,const char *why) {
    fprintf(stderr,"%s: %s near '%s'\n",kind,why,tok);
    exit(1);
}
static _Noreturn void die(const char *why) { refuse("unclassified",why); }
static _Noreturn void unsupported(const char *why) { refuse("unsupported",why); }
static _Noreturn void exhausted(const char *why) { refuse("limit",why); }
static _Noreturn void invalid(const char *why) { refuse("invalid-fragment",why); }
static _Noreturn void witness(const char *why) {
    fprintf(stderr,"counterexample: %s",why);
    for(int i=0;i<nargs;i++) fprintf(stderr," %s=%d",params[i].name,params[i].before);
    fputc('\n',stderr);
    exit(2);
}
static bool is(const char *s) { return !strcmp(tok,s); }
static void next(void) {
    for(;;) {
        while(isspace((unsigned char)*p)) p++;
        if(strncmp(p,"//",2)) break;
        p+=strcspn(p,"\n");
    }
    char *start=p;
    const char *ops[]={"->","==","<=",">=","+=","-=","&&","||","≡","≤","≥","→","×",NULL};
    if(!*p) { tok[0]=0; return; }
    if(isalnum((unsigned char)*p)||*p=='_') {
        do ++p; while(isalnum((unsigned char)*p)||*p=='_');
    } else {
        for(int i=0;ops[i];i++) {
            size_t n=strlen(ops[i]);
            if(!strncmp(p,ops[i],n)) { p+=n; break; }
        }
        if(start==p) p++;
    }
    size_t n=(size_t)(p-start);
    if(n>=sizeof tok) exhausted("token too long");
    memcpy(tok,start,n);
    tok[n]=0;
}
static bool take(const char *s) { if(!is(s)) return false; next(); return true; }
static void need(const char *s) { if(!take(s)) die(s); }
static void enter(void) { if(++depth>MAX_DEPTH) exhausted("nested expression limit"); }
static Type scalar(void) {
    if(take("bool")) return BOOL;
    if(is("u16") || is("u32") || is("u64") || is("usize") ||
       is("i8") || is("i16") || is("i32") || is("i64")) unsupported("scalar type");
    need("u8");
    return BYTE;
}
static void ident(void) {
    if(!isalpha((unsigned char)tok[0]) || is("result")||is("if")||is("else")||
       is("true")||is("false")||is("fn")||is("mut")||is("pub")) die("identifier");
}
static int lookup(void) {
    for(int i=0;i<nargs;i++) if(is(params[i].name)) { next(); return i; }
    die("unknown parameter");
}
static int make(Op op,Type type,int a,int b,int c) {
    if(++size>=MAX_TERMS) exhausted("term limit");
    int d=1;
    if(op>=ADD) {
        if(op!=SET) d=ast[a].depth+1;
        if(ast[b].depth>=d) d=ast[b].depth+1;
        if(ast[c].depth>=d) d=ast[c].depth+1;
    }
    if(d>MAX_DEPTH) exhausted("expression depth");
    ast[size]=(Node){op,type,a,b,c,d};
    return size;
}
static void expect(int id,Type t) { if(ast[id].type!=t) invalid("type mismatch"); }
static int binary(Op op,int a,int b,bool spec) {
    Type ty=ast[a].type;
    expect(b,ty);
    if(op==AND || op==OR || op==IMPL) expect(a,spec ? PROP : BOOL);
    else if(op==EQ) { if(ty==PROP) unsupported("unsupported equality"); }
    else expect(a,BYTE);
    return make(op,op==ADD || op==SUB ? BYTE : (spec ? PROP : BOOL),a,b,0);
}
enum Mode { CODE, PRE, POST };
static int expr(enum Mode m,int min);
static int block(void);
static int primary(enum Mode m) {
    if(take("(")) { int v=expr(m,1); need(")"); return v; }
    if(m==CODE && take("if")) {
        int cond=expr(m,1);
        expect(cond,BOOL);
        int a=block();
        need("else");
        int b=is("if") ? expr(m,1) : block();
        expect(b,ast[a].type);
        return make(IF,ast[a].type,cond,a,b);
    }
    if(is("true")||is("false")) {
        int v=is("true");
        next();
        return make(NUM,BOOL,v,0,0);
    }
    if(isdigit((unsigned char)*tok)) {
        if(strlen(tok)>3 || strspn(tok,"0123456789")!=strlen(tok) || atoi(tok)>255)
            die("byte literal");
        int v=atoi(tok);
        next();
        return make(NUM,BYTE,v,0,0);
    }
    if(m==POST && take("result")) return make(RET,result,0,0,0);
    bool deref=m==CODE && take("*");
    int i=lookup();
    Op op=CUR;
    if(m==CODE) {
        if(deref!=params[i].mut) invalid("reference mismatch");
    } else if(params[i].mut) {
        need(".");
        if(take("old")) op=OLD;
        else if(m!=POST || !take("new")) die("invalid reference phase");
    }
    return make(op,params[i].type,i,0,0);
}
static int expr(enum Mode m,int min) {
    enter();
    int x=primary(m);
    for(;;) {
        static const struct {const char *name; Op op; int prec,mode;} ops[]={
            {"→",IMPL,1,1},{"||",OR,2,0},{"×",AND,3,1},{"&&",AND,3,0},
            {"≡",EQ,4,1},{"==",EQ,4,0},{"≤",LE,4,1},{"≥",GE,4,1},
            {"<=",LE,4,0},{">=",GE,4,0},{"<",LT,4,2},{">",GT,4,2},
            {"+",ADD,5,2},{"-",SUB,5,0},{NULL,NUM,0,0}
        };
        int i=0;
        while(ops[i].name && !is(ops[i].name)) i++;
        if(!ops[i].name || ops[i].prec<min) break;
        if(ops[i].mode!=2 && ops[i].mode!=(m!=CODE)) die("wrong operator dialect");
        next();
        int y=expr(m,ops[i].prec+(ops[i].op!=IMPL));
        x=binary(ops[i].op,x,y,m!=CODE);
    }
    --depth;
    return x;
}
static int statements(void) {
    enter();
    if(is("*")) {
        char *save=p;
        next();
        int i=lookup();
        if(!params[i].mut) invalid("expected exclusive reference");
        if(is("=")||is("+=")||is("-=")) {
            Op op=is("=") ? SET : is("+=") ? ADD : SUB;
            next();
            int rhs=expr(CODE,1);
            expect(rhs,params[i].type);
            if(op!=SET) rhs=binary(op,make(CUR,params[i].type,i,0,0),rhs,false);
            need(";");
            int rest=statements();
            --depth;
            return make(SET,ast[rest].type,i,rhs,rest);
        }
        p=save;
        strcpy(tok,"*");
    }
    int v=expr(CODE,1);
    --depth;
    return v;
}
static int block(void) {
    need("{");
    int x=statements();
    need("}");
    return x;
}
static int clause(enum Mode m) {
    need("{");
    int x=expr(m,1);
    expect(x,PROP);
    need("}");
    return x;
}
static bool safety_only;
static unsigned parse(void) {
    size_t n=fread(input,1,sizeof input,stdin);
    if(ferror(stdin)||n==sizeof input||memchr(input,0,n)) die("invalid input length");
    p=input;
    next();
    bool explicit_safety=false;
    while(take("#")) {
        bool module=take("!");
        need("[");
        if(take("total") || take("never_panics")) explicit_safety=true;
        else if(module || !take("inline")) unsupported("unsupported attribute");
        need("]");
    }
    take("pub");
    if(is("use") || is("trait") || is("mod") || is("const") || is("struct") ||
       is("macro_rules") || is("ghost") || is("unsafe") || is("asm") ||
       is("enum") || is("impl") || is("type") || is("extern"))
        unsupported("top-level item");
    need("fn");
    ident();
    next();
    if(is("<")) unsupported("generic function");
    need("(");
    unsigned states=1;
    if(!is(")")) for(;;) {
        if(nargs==PARAMS) exhausted("parameter limit");
        ident();
        for(int i=0;i<nargs;i++) if(is(params[i].name)) invalid("duplicate parameter");
        strcpy(params[nargs].name,tok);
        next();
        need(":");
        if(take("&")) { need("mut"); params[nargs].mut=true; }
        params[nargs].type=scalar();
        states*=params[nargs].type==BYTE ? 256u : 2u;
        if(states>MAX_STATES) exhausted("state space too large");
        nargs++;
        if(!take(",")) break;
    }
    need(")");
    need("->");
    result=scalar();
    if(take("requires")) pre=clause(PRE);
    if(take("ensures")) post=clause(POST);
    else {
        if(!explicit_safety) unsupported("no supported specification");
        safety_only=true;
        post=make(NUM,PROP,1,0,0);
    }
    body=block();
    expect(body,result);
    if(tok[0]) die("trailing input");
    return states;
}
static int eval(int id,bool spec) {
    Node e=ast[id];
    switch(e.op) {
    case NUM: return e.a;
    case CUR: return params[e.a].now;
    case OLD: return params[e.a].before;
    case RET: return current;
    case SET:
        params[e.a].now=eval(e.b,false);
        return eval(e.c,false);
    case IF: return eval(e.a,false) ? eval(e.b,false) : eval(e.c,false);
    case AND: return eval(e.a,spec) && eval(e.b,spec);
    case OR: return eval(e.a,spec) || eval(e.b,spec);
    case IMPL: return !eval(e.a,spec) || eval(e.b,spec);
    default: break;
    }
    int a=eval(e.a,spec);
    int b=eval(e.b,spec);
    switch(e.op) {
    case EQ: return a==b;
    case LT: return a<b;
    case LE: return a<=b;
    case GT: return a>b;
    case GE: return a>=b;
    case ADD:
        if(!spec && a+b>255) witness("overflow");
        return a+b;
    case SUB:
        if(a<b) witness("underflow");
        return a-b;
    default: die("invalid expression");
    }
}
static void verify(unsigned states) {
    unsigned valid=0;
    for(unsigned k=0;k<states;k++) {
        unsigned rem=k;
        for(int i=0;i<nargs;i++) {
            unsigned radix=params[i].type==BOOL ? 2u : 256u;
            params[i].before=params[i].now=(int)(rem%radix);
            rem/=radix;
        }
        if(pre && !eval(pre,true)) continue;
        current=eval(body,false);
        if(!eval(post,true)) witness("postcondition");
        ++valid;
    }
    if(!valid) die("unsatisfiable precondition");
    fprintf(stderr,"checked %u admissible of %u total inputs\n",valid,states);
}
#include "lower.h"
int main(int argc,char **argv) {
    if(argc>2 || (argc==2 && strcmp(argv[1],"--emit-c"))) die("usage: finite [--emit-c]");
    unsigned states=parse();
    verify(states);
    if(safety_only) fprintf(stderr,"safety only: no functional postcondition\n");
    if(argc==2) emit();
    return 0;
}
