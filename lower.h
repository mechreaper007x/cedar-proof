/* Emit sequential statements so mutation order matches eval, even in
   short-circuited subexpressions. No identifier comes from the input. */
static void lower(int id) {
    Node e=ast[id];
    static const char *const signs[]={
        [ADD]="+",[SUB]="-",[EQ]="==",[LT]="<",[LE]="<=",[GT]=">",[GE]=">="
    };
    switch(e.op) {
    case NUM: printf(" v[%d]=%d;\n",id,e.a); return;
    case OLD: printf(" v[%d]=slots[%d];\n",id,e.a); return;
    case CUR: printf(" v[%d]=state[%d];\n",id,e.a); return;
    case RET: printf(" v[%d]=v[%d];\n",id,body); return;
    case SET:
        lower(e.b);
        printf(" state[%d]=v[%d];\n",e.a,e.b);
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
        printf(" v[%d]=v[%d]%sv[%d];\n",id,e.a,signs[e.op],e.b);
    }
}
static void emit(void) {
    puts("#include <stdint.h>\n#include <stddef.h>");
    puts("int cedar_call(uint8_t *slots, size_t len, uint8_t *ret) {");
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
    if(fflush(stdout)||ferror(stdout)) die("write failed");
}
