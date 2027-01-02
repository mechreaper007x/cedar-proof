/* Emit sequential statements so mutation order matches eval, even in
   short-circuited subexpressions. No identifier comes from the input. */
static void lower(int id) {
    Node e=ast[id];
    static const char *const signs[]={
        [ADD]="+",[SUB]="-",[MUL]="*",[DIV]="/",[REM]="%",[EQ]="==",[LT]="<",[LE]="<=",[GT]=">",[GE]=">="
    };
    switch(e.op) {
    case NUM: printf(" v[%d]=%d;\n",id,e.a); return;
    case OLD: printf(" v[%d]=slots[%d];\n",id,e.a); return;
    case CUR: printf(" v[%d]=state[%d];\n",id,e.a); return;
    case RET: printf(" v[%d]=v[%d];\n",id,body); return;
    case LOCAL: printf(" v[%d]=v[%d];\n",id,e.a); return;
    case BIND:
        lower(e.a);
        lower(e.b);
        printf(" v[%d]=v[%d];\n",id,e.b);
        return;
    case CALL: {
        Function *fn=&functions[e.a];
        puts(" {");
        for(int i=0;i<fn->arity;i++) lower(call_args[id][i]);
        printf(" uint8_t args[%d]={0}, out=0;\n",PARAMS);
        for(int i=0;i<fn->arity;i++)
            printf(" args[%d]=(uint8_t)v[%d];\n",i,call_args[id][i]);
        printf(" if(!cedar_fn_%d(args,%d,&out)) return 0;\n",e.a,fn->arity);
        for(int i=0;i<fn->arity;i++) if(fn->args[i].mut)
            printf(" state[%d]=args[%d];\n",ast[call_args[id][i]].a,i);
        printf(" v[%d]=out;\n }\n",id);
        return;
    }
    case STORE_LOCAL: case SET:
        lower(e.b);
        printf(" %s[%d]=v[%d];\n",e.op==SET ? "state" : "v",e.a,e.b);
        lower(e.c);
        printf(" v[%d]=v[%d];\n",id,e.c);
        return;
    case IF:
        lower(e.a);
        printf(" if(v[%d]) {\n",e.a);
        lower(e.b);
        printf(" v[%d]=v[%d];\n } else {\n",id,e.b);
        lower(e.c);
        printf(" v[%d]=v[%d];\n }\n",id,e.c);
        return;
    case AND: case OR: case IMPL:
        lower(e.a);
        printf(" v[%d]=%d;\n",id,e.op!=AND);
        printf(" if(%sv[%d]) {\n",e.op==OR ? "!" : "",e.a);
        lower(e.b);
        printf(" v[%d]=v[%d];\n }\n",id,e.b);
        return;
    default:
        lower(e.a);
        lower(e.b);
        if(e.op==DIV || e.op==REM) printf(" if(!v[%d]) return 0;\n",e.b);
        if(e.op==MUL) printf(" if(v[%d] && v[%d]>INT_MAX/v[%d]) return 0;\n",e.b,e.a,e.b);
        if(e.op==ADD) printf(" if(v[%d]>INT_MAX-v[%d]) return 0;\n",e.a,e.b);
        printf(" v[%d]=v[%d]%sv[%d];\n",id,e.a,signs[e.op],e.b);
    }
}
static void emit_function(int index) {
    select_function(index);
    if(index+1==nfunctions) fputs("int cedar_call",stdout);
    else printf("%sint cedar_fn_%d",index<first_local ? "static " : "",index);
    puts("(uint8_t *slots, size_t len, uint8_t *ret) {");
    printf(" if(!ret || !slots || len!=%d) return 0;\n",nargs);
    printf(" int state[%d]={0}, v[%d]={0};\n (void)state;\n",PARAMS,size+1);
    for(int i=0;i<nargs;i++) {
        printf(" if(ret==slots+%d) return 0;\n",i);
        if(params[i].type==BOOL) printf(" if(slots[%d]>1) return 0;\n",i);
        printf(" state[%d]=slots[%d];\n",i,i);
    }
    if(pre) {
        lower(pre);
        printf(" if(!v[%d]) return 0;\n",pre);
    }
    lower(body);
    lower(post);
    printf(" if(!v[%d]) return 0;\n",post);
    for(int i=0;i<nargs;i++) if(params[i].mut)
        printf(" slots[%d]=(uint8_t)state[%d];\n",i,i);
    printf(" *ret=(uint8_t)v[%d];\n return 1;\n}\n",body);
}
static void emit(void) {
    puts("#include <stdint.h>\n#include <stddef.h>\n#include <limits.h>");
    /* Only root functions have an external ABI. Walk the backwards
       edges once to include exactly their linked dependencies. */
    uint32_t needed=0;
    for(int i=nfunctions-1;i>=0;i--)
        if(i>=first_local || (needed & (UINT32_C(1)<<i))) needed|=functions[i].calls;
    for(int i=0;i<nfunctions;i++)
        if(i>=first_local || (needed & (UINT32_C(1)<<i))) emit_function(i);
    if(fflush(stdout)||ferror(stdout)) die("write failed");
}
