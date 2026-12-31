/* An experimental finite-domain frontend. No trusted external specs or axioms.
   Inputs are scalars or slots. Shared arguments may alias for the duration of a call. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <stdbool.h>
#include <ctype.h>
#include <inttypes.h>
#include <limits.h>

enum { PARAMS=6, MAX_FUNCTIONS=32, MAX_TERMS=4096, MAX_STATES=1048576, MAX_DEPTH=128 };
typedef enum { BOOL, BYTE, PROP } Type;
typedef enum { NUM, OLD, CUR, RET, CALL, LOCAL, ADD, SUB, MUL, DIV, REM, EQ, LT, LE, GT, GE,
               AND, OR, IMPL, IF, SET, STORE_LOCAL, BIND } Op;
typedef struct { Op op; Type type; int a,b,c,depth; } Node;
static Node ast[MAX_TERMS];
static int size,nargs,depth,current,body,pre,post;
static Type result;
typedef struct { char name[64]; Type type; bool mut,shared; int before,now; } Param;
typedef struct {
    char name[64];
    Param args[PARAMS];
    Type output;
    int arity,requires,ensures,code;
    bool exported,partial;
    int module;
    uint32_t calls;
    int last_caller;  /* zero for an unused function, callers have higher indices */
    unsigned states;
    /* Zero means excluded by the precondition, otherwise value + 1. */
    uint16_t *values;
    uint8_t *writes[PARAMS];
} Function;
static Function functions[MAX_FUNCTIONS];
static int nfunctions,active;
/* Each file has its own unqualified names and safety defaults. Modules
   are supplied in dependency order and never discovered from source. */
static const char *module_names[MAX_FUNCTIONS];
static int current_module,first_local;
static bool imported[MAX_FUNCTIONS];
/* Re-exports point at the original verified functions. The root may
   follow MAX_FUNCTIONS-1 modules, including import-only modules. */
static uint32_t reexports[MAX_FUNCTIONS+1];
static size_t live_bytes,peak_bytes;
static Param *params;
static int call_args[MAX_TERMS][PARAMS];
/* Each initializer owns one node, shared by its local reads. */
static struct { char name[64]; int init; bool mut,updating; } locals[MAX_DEPTH];
static int nlocals,local_values[MAX_TERMS];
/* A nested call can borrow the same binding again. Count by initializer
   node so a shadow with the same spelling is independent. */
static unsigned local_readers[MAX_TERMS];

static void select_function(int index) {
    active=index;
    Function *fn=&functions[index];
    params=fn->args;
    nargs=fn->arity;
    pre=fn->requires;
    post=fn->ensures;
    body=fn->code;
    result=fn->output;
}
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
    fprintf(stderr,"counterexample: %s in %s",why,functions[active].name);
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
    const char *ops[]={"\"Rattle\"","::","->","==","<=",">=","+=","-=","&&","||","≡","≤","≥","→","×","λ","⊤","⊥",NULL};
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
       is("true")||is("false")||is("let")||is("fn")||is("mut")||is("pub")) die("identifier");
}
static int local_index(void) {
    for(int i=nlocals;i;i--) if(is(locals[i-1].name)) return i-1;
    return -1;
}
static int local_init(void) {
    int i=local_index();
    return i<0 ? 0 : locals[i].init;
}
/* During argument parsing a slot passed exclusively to an earlier
   argument cannot be read, assigned or passed to another call. */
static unsigned borrowed,readers;
/* During a spec predicate, anonymous binders hide the source names.
   Bit PARAMS denotes the result binder. */
static unsigned anonymous;
/* Compound assignment reads its target before the RHS. Permit reads
   but reject a second write until the update is complete. */
static unsigned updating;
static void check_write(int slot) {
    if(readers & (1u<<slot)) invalid("conflicting shared borrow");
    if(updating & (1u<<slot)) invalid("conflicting compound update");
}
static int lookup(void) {
    if(local_init()) invalid("scalar local is not a reference");
    for(int i=0;i<nargs;i++) if(is(params[i].name)) {
        if(anonymous & (1u<<i)) invalid("anonymous parameter in predicate");
        if(borrowed & (1u<<i)) invalid("conflicting mutable borrow");
        next();
        return i;
    }
    die("unknown parameter");
}
static int make(Op op,Type type,int a,int b,int c) {
    if(++size>=MAX_TERMS) exhausted("term limit");
    int d=1;
    if(op>=ADD) {
        if(op!=SET && op!=STORE_LOCAL) d=ast[a].depth+1;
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
    return make(op,op>=ADD && op<=REM ? BYTE : (spec ? PROP : BOOL),a,b,0);
}
enum Mode { CODE, PRE, POST };
static int expr(enum Mode m,int min);
static int block(void);
/* Leave the function token current so calls and use declarations
   share the same visibility check. */
static int module_prefix(void) {
    int module=0;
    for(int i=1;i<current_module;i++) if(is(module_names[i])) module=i;
    if(!module) unsupported("module not linked");
    next();
    need("::");
    return module;
}
static int module_member(int module) {
    ident();
    for(int i=0;i<first_local;i++) {
        if(!is(functions[i].name)) continue;
        if(reexports[module] & (UINT32_C(1)<<i)) return i;
        if(functions[i].module!=module) continue;
        if(!functions[i].exported) invalid("private function");
        return i;
    }
    invalid("unknown module function");
}
static int qualified_function(void) {
    return module_member(module_prefix());
}
static void imports(void) {
    while(is("use") || is("pub")) {
        char *saved=p;
        bool publish=take("pub");
        if(!take("use")) {
            /* Restore pub for the first function declaration. */
            p=saved;
            strcpy(tok,"pub");
            break;
        }
        int module=module_prefix();
        bool group=take("{");
        do {
            int target=module_member(module);
            for(int i=0;i<first_local;i++)
                if(imported[i] && is(functions[i].name)) invalid("duplicate import");
            imported[target]=true;
            if(publish) reexports[current_module]|=UINT32_C(1)<<target;
            next();
        } while(group && take(",") && !is("}"));
        if(group) need("}");
        need(";");
    }
}
static bool qualified_name(void) {
    if(!isalpha((unsigned char)tok[0])) return false;
    char name[sizeof tok],*saved=p;
    strcpy(name,tok);
    next();
    bool qualified=is("::");
    p=saved;
    strcpy(tok,name);
    return qualified;
}
static int primary(enum Mode m);
/* The finite language cannot store or return references. A read-only
   argument is a scalar snapshot protected until this call completes. */
static int shared_arg(void) {
    bool address=take("&");
    bool deref=address && take("*");
    if(address && !deref && (local_init() || isdigit((unsigned char)*tok) ||
                              is("true") || is("false")))
        return primary(CODE);
    int slot=lookup();
    bool ref=params[slot].shared || params[slot].mut;
    if(ref!=(!address || deref)) invalid("expected shared reference");
    if(params[slot].mut) readers|=1u<<slot;
    return make(CUR,params[slot].type,slot,0,0);
}
static int call_expr(int index) {
    Function *fn=&functions[index];
    int args[PARAMS]={0}, height=1;
    unsigned outer=borrowed,outer_readers=readers;
    next();
    need("(");
    for(int i=0;i<fn->arity;i++) {
        if(i) need(",");
        if(fn->args[i].mut) {
            /* Accept a forwarded reference or an explicit &mut *slot.
               The CUR node also records the caller slot for writeback. */
            if(take("&")) { need("mut"); need("*"); }
            if(!isalpha((unsigned char)*tok)) invalid("expected mutable reference");
            int slot=lookup();
            if(!params[slot].mut) invalid("expected mutable reference");
            check_write(slot);
            borrowed|=1u<<slot;
            args[i]=make(CUR,params[slot].type,slot,0,0);
        } else if(fn->args[i].shared) {
            args[i]=shared_arg();
            Node arg=ast[args[i]];
            if(arg.op==LOCAL) ++local_readers[arg.a];
        }
        else args[i]=expr(CODE,1);
        expect(args[i],fn->args[i].type);
        if(ast[args[i]].depth>=height) height=ast[args[i]].depth+1;
    }
    need(")");
    for(int i=0;i<fn->arity;i++) {
        Node arg=ast[args[i]];
        if(fn->args[i].shared && arg.op==LOCAL) --local_readers[arg.a];
    }
    borrowed=outer;
    readers=outer_readers;
    if(height>MAX_DEPTH) exhausted("call expression depth");
    functions[nfunctions].calls |= UINT32_C(1)<<index;
    fn->last_caller=nfunctions;
    int id=make(CALL,fn->output,index,0,0);
    ast[id].depth=height;
    memcpy(call_args[id],args,sizeof args);
    return id;
}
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
    if(m==POST && take("result")) {
        if(anonymous & (1u<<PARAMS)) invalid("anonymous result in predicate");
        return make(RET,result,0,0,0);
    }
    if(m==CODE) {
        if(qualified_name()) return call_expr(qualified_function());
        int init=local_init();
        if(init) {
            next();
            return make(LOCAL,ast[init].type,init,0,0);
        }
        bool shadowed=false;
        for(int i=0;i<nargs;i++) if(is(params[i].name)) shadowed=true;
        if(!shadowed) for(int i=0;i<nfunctions;i++)
            if((i>=first_local || imported[i]) && is(functions[i].name)) return call_expr(i);
    }
    bool deref=m==CODE && take("*");
    int i=lookup();
    Op op=CUR;
    if(m==CODE) {
        if(deref!=(params[i].mut || params[i].shared)) invalid("reference mismatch");
    } else if(params[i].shared) {
        /* Shared slots are immutable throughout the invocation, so
           .now uses the same CUR node in both contract phases. */
        if(!take(".") || !take("now")) invalid("expected .now on shared reference");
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
            {"+",ADD,5,2},{"-",SUB,5,0},{"*",MUL,6,2},{"/",DIV,6,2},{"%",REM,6,0},{NULL,NUM,0,0}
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
    if(take("let")) {
        bool mut=take("mut");
        if(nlocals==MAX_DEPTH) exhausted("local limit");
        ident();
        char name[sizeof tok];
        strcpy(name,tok);
        next();
        bool annotated=take(":");
        Type declared=annotated ? scalar() : BOOL;
        need("=");
        int init=expr(CODE,1);
        if(annotated) expect(init,declared);
        need(";");
        /* Shadow only after the initializer has read the outer scope. */
        strcpy(locals[nlocals].name,name);
        locals[nlocals].mut=mut;
        locals[nlocals].updating=false;
        locals[nlocals++].init=init;
        int rest=statements();
        --nlocals;
        --depth;
        return make(BIND,ast[rest].type,init,rest,0);
    }
    int local=local_index();
    if(local>=0) {
        char *save=p;
        next();
        if(is("=")||is("+=")||is("-=")) {
            if(!locals[local].mut) invalid("assignment to immutable local");
            if(locals[local].updating) unsupported("nested compound target write");
            int slot=locals[local].init;
            if(local_readers[slot]) invalid("conflicting shared borrow");
            Type type=ast[slot].type;
            Op op=is("=") ? SET : is("+=") ? ADD : SUB;
            next();
            locals[local].updating=op!=SET;
            int rhs=expr(CODE,1);
            locals[local].updating=false;
            expect(rhs,type);
            if(op!=SET) rhs=binary(op,make(LOCAL,type,slot,0,0),rhs,false);
            need(";");
            int rest=statements();
            --depth;
            return make(STORE_LOCAL,ast[rest].type,slot,rhs,rest);
        }
        p=save;
        strcpy(tok,locals[local].name);
    }
    if(is("*")) {
        char *save=p;
        next();
        int i=lookup();
        if(is("=")||is("+=")||is("-=")) {
            if(!params[i].mut) invalid("expected exclusive reference");
            Op op=is("=") ? SET : is("+=") ? ADD : SUB;
            next();
            check_write(i);
            unsigned outer=updating;
            if(op!=SET) updating|=1u<<i;
            int rhs=expr(CODE,1);
            updating=outer;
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
/* Explicit specs bind the call context first, then the scalar inputs.
   Match binders positionally so no free name can leak in through lookup. */
static void spec_lambda(bool effects) {
    need("("); need("λ"); need("_");
    for(int i=0;i<nargs;i++) {
        if(take("_")) {
            if(!effects) anonymous|=1u<<i;
        } else if(!take(params[i].name)) invalid("spec binder mismatch");
    }
}
static int spec_predicate(enum Mode phase) {
    spec_lambda(false);
    if(phase==POST) {
        if(take("_")) anonymous|=1u<<PARAMS;
        else need("result");
    }
    need(".");
    int v;
    if(take("⊤")) v=make(NUM,PROP,1,0,0);
    else if(take("⊥")) v=make(NUM,PROP,0,0,0);
    else v=expr(phase,1);
    expect(v,PROP);
    anonymous=0;
    need(")");
    return v;
}
static void explicit_spec(Function *fn) {
    for(int i=0;i<nargs;i++)
        if(params[i].mut || params[i].shared || !strcmp(params[i].name,"run"))
            unsupported("explicit spec needs scalar inputs distinct from run");
    need("{"); need("λ"); need("run"); need(".");
    fn->partial=take("partial");
    if(!fn->partial && !take("total")) unsupported("spec modality");
    spec_lambda(true);
    if(!take(".")) unsupported("effect binders");
    if(fn->partial) {
        if(!take("any_effects")) unsupported("partial effect policy");
    } else if(!take("no_effects") && !(take("panics_only_if") && take("⊥"))) {
        unsupported("total effect policy");
    }
    need(")");
    pre=spec_predicate(PRE);
    need("run");
    post=spec_predicate(POST);
    need("}");
}
static bool safety_only,module_safety;
/* An extern declaration becomes a checked forwarding function. Only
   the declaration stays visible. All implementations have real bodies. */
static int bind_body(Function *decl,int start) {
    for(int j=start;j<first_local;j++) {
        Function *impl=&functions[j];
        if(!impl->exported || strcmp(impl->name,decl->name)) continue;
        if(impl->arity!=nargs || impl->output!=result) invalid("binding signature");
        int args[PARAMS]={0};
        for(int i=0;i<nargs;i++) {
            Param a=params[i], b=impl->args[i];
            if(a.type!=b.type || a.mut!=b.mut || a.shared!=b.shared)
                invalid("binding signature");
            args[i]=make(CUR,a.type,i,0,0);
        }
        decl->calls|=UINT32_C(1)<<j;
        impl->last_caller=nfunctions;
        int call=make(CALL,result,j,0,0);
        memcpy(call_args[call],args,sizeof args);
        return call;
    }
    invalid("missing public implementation");
}
static void parse_function(int binding_start) {
    if(nfunctions==MAX_FUNCTIONS) exhausted("function limit");
    Function *fn=&functions[nfunctions];
    select_function(nfunctions);
    bool explicit_safety=module_safety,marked=false;
    while(take("#")) {
        if(is("!")) invalid("late module attribute");
        need("[");
        if(take("total") || take("never_panics")) marked=explicit_safety=true;
        else if(!take("inline")) unsupported("unsupported attribute");
        need("]");
    }
    fn->module=current_module;
    fn->exported=take("pub");
    if(binding_start>=0 && (!fn->exported || !take("safe")))
        unsupported("binding requires pub safe fn");
    if(is("use") || is("trait") || is("mod") || is("const") || is("struct") ||
       is("macro_rules") || is("ghost") || is("unsafe") || is("asm") ||
       is("enum") || is("impl") || is("type") || is("extern"))
        unsupported("top-level item");
    need("fn");
    ident();
    for(int i=0;i<nfunctions;i++)
        if((i>=first_local || imported[i]) && is(functions[i].name)) invalid("duplicate function");
    strcpy(fn->name,tok);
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
        if(take("&")) {
            params[nargs].mut=take("mut");
            params[nargs].shared=!params[nargs].mut;
        }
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
    if(!pre && take("spec")) {
        if(marked || module_safety) unsupported("explicit spec beside safety mark");
        explicit_spec(fn);
    }
    else if(take("ensures")) post=clause(POST);
    else {
        if(!explicit_safety) unsupported("no supported specification");
        safety_only=true;
        post=make(NUM,PROP,1,0,0);
    }
    if(binding_start>=0) {
        need(";");
        body=bind_body(fn,binding_start);
    } else body=block();
    expect(body,result);
    fn->states=states;
    fn->arity=nargs;
    fn->output=result;
    fn->requires=pre;
    fn->ensures=post;
    fn->code=body;
    ++nfunctions;
}
static void parse_file(FILE *src,int binding_start) {
    size_t n=fread(input,1,sizeof input,src);
    if(ferror(src)||n==sizeof input||memchr(input,0,n)) die("invalid input length");
    /* Reads share this buffer. A shorter module must never inherit
       a suffix from the previous source. */
    input[n]='\0';
    first_local=nfunctions;
    memset(imported,0,sizeof imported);
    module_safety=false;
    p=input;
    next();
    if(binding_start>=0) {
        need("unsafe"); need("extern"); need("\"Rattle\""); need("{");
        do parse_function(binding_start); while(!is("}"));
        need("}");
        if(tok[0]) unsupported("trailing interface items");
        return;
    }
    /* File attributes apply to this file alone, including when imports
       precede its first function. Leave outer attributes for that item. */
    while(is("#")) {
        char *after_hash=p;
        next();
        if(!take("!")) {
            strcpy(tok,"#");
            p=after_hash;
            break;
        }
        need("[");
        if(!take("total") && !take("never_panics")) unsupported("unsupported attribute");
        need("]");
        module_safety=true;
    }
    imports();
    if(!tok[0] && reexports[current_module] && src!=stdin) return;
    do parse_function(-1); while(tok[0]);
}
static void link_module(const char *name,const char *path,const char *interface_path) {
    if(current_module>=MAX_FUNCTIONS-1) exhausted("module limit");
    if(!isalpha((unsigned char)*name) || strlen(name)>=sizeof tok) invalid("module name");
    for(const char *s=name;*s;s++)
        if(!isalnum((unsigned char)*s) && *s!='_') invalid("module name");
    for(int i=1;i<=current_module;i++)
        if(!strcmp(name,module_names[i])) invalid("duplicate module");
    module_names[++current_module]=name;
    FILE *src=fopen(path,"rb");
    if(!src) die("cannot open module");
    int start=nfunctions;
    parse_file(src,-1);
    if(fclose(src)) die("cannot close module");
    if(interface_path) {
        /* No module name resolves to zero. Even extra public helpers
           in the implementation cannot bypass the interface. */
        reexports[current_module]=0;
        for(int i=start;i<nfunctions;i++) functions[i].module=0;
        src=fopen(interface_path,"rb");
        if(!src) die("cannot open interface");
        parse_file(src,start);
        if(fclose(src)) die("cannot close interface");
    }
}
static _Noreturn void panic_case(const char *why) {
    /* The table requires a return value on every admissible input.
       A partial contract alone does not promise that. */
    if(functions[active].partial) unsupported("partial spec may panic");
    witness(why);
}
static int eval(int id,bool spec) {
    Node e=ast[id];
    switch(e.op) {
    case NUM: return e.a;
    case CUR: return params[e.a].now;
    case OLD: return params[e.a].before;
    case RET: return current;
    case LOCAL: return local_values[e.a];
    case BIND:
        local_values[e.a]=eval(e.a,false);
        return eval(e.b,false);
    case CALL: {
        /* Argument zero is the least significant digit, as in verify.
           Evaluate arguments once, in source order, in the caller. */
        Function *fn=&functions[e.a];
        unsigned key=0, stride=1;
        for(int i=0;i<fn->arity;i++) {
            int value=eval(call_args[id][i],false);
            key+=stride*(unsigned)value;
            stride*=fn->args[i].type==BOOL ? 2u : 256u;
        }
        if(!fn->values || key>=fn->states) die("invalid call state");
        if(!fn->values[key]) witness("callee precondition");
        for(int i=0;i<fn->arity;i++) if(fn->args[i].mut) {
            int slot=ast[call_args[id][i]].a;
            params[slot].now=fn->writes[i][key];
        }
        return (int)fn->values[key]-1;
    }
    case STORE_LOCAL:
        local_values[e.a]=eval(e.b,false);
        return eval(e.c,false);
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
        if(a>INT_MAX-b) exhausted("contract arithmetic range");
        if(!spec && a+b>255) panic_case("overflow");
        return a+b;
    case MUL:
        if(b && a>INT_MAX/b) exhausted("contract arithmetic range");
        if(!spec && a*b>255) panic_case("overflow");
        return a*b;
    case DIV: case REM:
        if(!b) {
            if(spec) unsupported("zero divisor in contract");
            panic_case("zero divisor");
        }
        return e.op==DIV ? a/b : a%b;
    case SUB:
        if(a<b) panic_case("underflow");
        return a-b;
    default: die("invalid expression");
    }
}
static void verify(int index) {
    select_function(index);
    Function *fn=&functions[index];
    unsigned states=fn->states;
    if(fn->last_caller) {
        fn->values=calloc(states,sizeof *fn->values);
        if(!fn->values) exhausted("call table allocation");
        live_bytes+=states*sizeof *fn->values;
        for(int i=0;i<nargs;i++) if(params[i].mut) {
            fn->writes[i]=calloc(states,sizeof *fn->writes[i]);
            if(!fn->writes[i]) exhausted("writeback table allocation");
            live_bytes+=states;
        }
        if(live_bytes>peak_bytes) peak_bytes=live_bytes;
    }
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
        if(fn->values) {
            fn->values[k]=(uint16_t)(current+1);
            for(int i=0;i<nargs;i++) if(params[i].mut)
                fn->writes[i][k]=(uint8_t)params[i].now;
        }
        ++valid;
    }
    if(!valid) die("unsatisfiable precondition");
    fprintf(stderr,"checked %u admissible of %u total inputs\n",valid,states);
}
#include "lower.h"
int main(int argc,char **argv) {
    bool emit_c=false;
    for(int i=1;i<argc;i++) {
        if(!strcmp(argv[i],"--emit-c") && !emit_c) emit_c=true;
        else if(!strcmp(argv[i],"--link") && i+2<argc) {
            link_module(argv[i+1],argv[i+2],NULL);
            i+=2;
        } else if(!strcmp(argv[i],"--bind") && i+3<argc) {
            link_module(argv[i+1],argv[i+3],argv[i+2]);
            i+=3;
        } else die("usage: finite [--emit-c] [--link NAME FILE | --bind NAME DECL IMPL]...");
    }
    ++current_module;
    parse_file(stdin,-1);
    for(int i=0;i<nfunctions;i++) {
        verify(i);
        /* Source-order calls form a DAG. Only direct callers use the
           table because their own outputs are cached independently. */
        for(int j=0;j<i;j++) {
            Function *fn=&functions[j];
            if(fn->last_caller!=i) continue;
            live_bytes-=fn->states*sizeof *fn->values;
            for(int a=0;a<fn->arity;a++) if(fn->writes[a]) {
                live_bytes-=fn->states;
                free(fn->writes[a]);
                fn->writes[a]=NULL;
            }
            free(fn->values);
            fn->values=NULL;
        }
    }
    if(live_bytes) die("call table lifetime");
    if(nfunctions>1) fprintf(stderr,"peak call table bytes: %zu\n",peak_bytes);
    if(safety_only) fprintf(stderr,"safety only: at least one function lacks a functional postcondition\n");
    if(emit_c) emit();
    return 0;
}
