#include "kernel.h"
typedef char Name[64];
static Name local[DEPTH],names[DEFINITIONS],sym_names[MAX_SYMS],tok;

static unsigned count,prelude_count;
/* Anonymous module members are closed by abstracting this prefix.
   Within the block, use its original slots even under shadowing. */
static unsigned module_depth,module_arity;
static struct { unsigned first,arity,levels,fixities,opens; size_t indent; } modules[FIELDS];
static Name module_names[FIELDS];
static bool module_hidden[FIELDS];
static Id module_types[FIELDS];
static bool surface;
static unsigned recursive_slots,recursive_prefix,recursive_base,recursive_left;
static Id recursive_line_orig,matrix_line_orig;
/* The original signature fixes hidden arguments captured by a split. */
static Id clause_pi[DEPTH];
static const char *recursive_name;
static bool recursive_slot[DEPTH];
static unsigned case_blocked[DEPTH],case_reentered[DEPTH],allow_blocked_call,blocked_ref_count;
static void check_recursive_capture(unsigned field) {
    if(case_reentered[field])
        fail_at("ScrutineeInCase",__func__,line,checking,"recursive field is a re-entered scrutinee");
    for(unsigned i=0;i<recursive_prefix;i++)
        if(case_reentered[i])
            fail_at("ScrutineeInCase",__func__,line,checking,"call captures a re-entered scrutinee");
}
static char buf[LINE], *pos;
static bool is(const char *s) { return !strcmp(tok,s); }
static bool letter(unsigned char c) { return isalpha(c) || c=='_'; }
static const char *greek[] = {
    "α","β","γ","δ","ε","ζ","η","θ","ι","κ","μ","ν","ξ","π","ρ","σ","τ","υ","φ","χ","ψ","ω",
    "Α","Β","Γ","Δ","Ε","Ζ","Η","Θ","Ι","Κ","Μ","Ν","Ξ","Ο","Π","Ρ","Σ","Τ","Υ","Φ","Χ","Ψ","Ω",
    NULL
};
static unsigned sup_len(const char *s) {
    if(!strncmp(s,"¹",2) || !strncmp(s,"²",2) || !strncmp(s,"³",2)) return 2;
    if(!strncmp(s,"⁰",3) || !strncmp(s,"⁴",3) || !strncmp(s,"⁵",3) || !strncmp(s,"⁶",3) ||
       !strncmp(s,"⁷",3) || !strncmp(s,"⁸",3) || !strncmp(s,"⁹",3) || !strncmp(s,"⁻",3) ||
       !strncmp(s,"ᴰ",3) || !strncmp(s,"₀",3) || !strncmp(s,"₁",3) || !strncmp(s,"₂",3) ||
       !strncmp(s,"₃",3) || !strncmp(s,"₄",3) || !strncmp(s,"₅",3) || !strncmp(s,"₆",3) ||
       !strncmp(s,"₇",3) || !strncmp(s,"₈",3) || !strncmp(s,"₉",3)) return 3;
    return 0;
}
static unsigned extra_letter_len(const char *s) {
    if(!strncmp(s,"ℵ",3) || !strncmp(s,"ℶ",3) || !strncmp(s,"ℕ",3) || !strncmp(s,"ℤ",3) || !strncmp(s,"ℓ",3)) return 3;
    if(!strncmp(s,"𝔹",4)) return 4;
    return 0;
}
static bool greek_at(const char *s) {
    for(unsigned i=0;greek[i];i++) if(!strncmp(s,greek[i],2)) return true;
    return false;
}
typedef struct {
    Name name;
    char token[64];
    uint32_t precedence;
    unsigned associativity; /* 0 non-associative, 1 left, 2 right */
} SurfaceFixity;
static SurfaceFixity surface_fixities[64];
static unsigned surface_fixity_count;
typedef struct { unsigned rec_def; SurfaceFixity fix; } RecordFixity;
static RecordFixity record_fixities[64];
static unsigned record_fixity_count;
typedef struct { unsigned arity; Name alias; Id term; } OpenAlias;
static OpenAlias open_aliases[64];
static unsigned open_alias_count;
static bool surface_infix_lhs,matrix_active;
static Name matrix_function;
static Id matrix_call(unsigned env,unsigned d);
static Id matrix_refinement(unsigned slot,unsigned env);
static Id block_call(const char *key,unsigned env,unsigned d);
static Id matrix_infix(Id a,Id b,unsigned env);
static Id specialize_result(Id body,Id expected,unsigned env);
static Id unpack_line_term(Id orig,Id term,unsigned d);
/* Only the written signature is needed while parsing its clauses.
   Keep binder visibility outside the kernel's term representation. */
static bool reading_signature;
static bool leading_type[DEFINITIONS];
static unsigned implicit_prefix[DEFINITIONS];
/* Position of the first hidden binder after an explicit prefix. */
static unsigned middle_implicit[DEFINITIONS];
static uint64_t implicit_mask[DEFINITIONS];
static bool implicit_arg(unsigned def,unsigned slot) {
    return slot<64 && ((implicit_mask[def]>>slot)&1ULL);
}
static Id surface_domain[DEPTH];
static Id implicit_pis[DEPTH];
static unsigned implicit_count;
static bool implicit_pi(Id p) {
    for(unsigned i=0;i<implicit_count;i++)
        if(implicit_pis[i]==p) return true;
    return false;
}
static bool operator_name_text(const char *s) {
    size_t n=strlen(s);
    return n>6 && !strncmp(s,"◌",3) && !strcmp(s+n-3,"◌");
}
static bool operator_spelling(const char *name,char *out) {
    if(!operator_name_text(name)) return false;
    size_t n=strlen(name)-6;
    if(n>=64) return false;
    memcpy(out,name+3,n);
    out[n]=0;
    return n!=0;
}
static int surface_fixity(const char *token) {
    for(unsigned i=0;i<surface_fixity_count;i++)
        if(!strcmp(surface_fixities[i].token,token)) return (int)i;
    return -1;
}
static bool declared_infix_token(const char *token) {
    return surface && surface_fixity(token)>=0;
}
static int surface_fixity_for_name(const char *name) {
    for(unsigned i=0;i<surface_fixity_count;i++)
        if(!strcmp(surface_fixities[i].name,name)) return (int)i;
    return -1;
}
/* A declared operator may be part of a longer name, e.g. z≤n.
   Preserve the core parser's compact bracket and dimension syntax. */
static size_t surface_word(const char *p) {
    if(!surface) return 0;
    if(!strncmp(p,"[]",2)) return 2;
    size_t n=0;
    while(p[n] && !strchr(" (){}.;,@\"[]",p[n]) &&
          strncmp(p+n,"⟨",3) && strncmp(p+n,"⟩",3) &&
          strncmp(p+n,"⦃",3) && strncmp(p+n,"⦄",3) &&
          strncmp(p+n,"«",2) && strncmp(p+n,"»",2)) ++n;
    return n;
}
static bool identifier(void) {
    if(tok[0]=='"' || operator_name_text(tok)) return true;
    if(!strcmp(tok,"Υ")) return false;
    if(surface) {
        if(!tok[0] || isdigit((unsigned char)tok[0]) || declared_infix_token(tok)) return false;
        if(is("[]")) return true;
        if(strchr("(){}.;,@[]",tok[0]) || is("=") || is(":") || is("|") ||
           is("→") || is("↦") || is("λ") || is("×") || is("⊔") || is("𝕀") ||
           is("𝔽") || is("⟨") || is("⟩") || is("∧") || is("∨") || is("+") ||
           is("*") || is("?")) return false;
        return !strstr(tok,"◌");
    }
    return letter(tok[0]) || greek_at(tok) || extra_letter_len(tok) || !strcmp(tok,"ℓ") || !strcmp(tok,"ℕ") || !strcmp(tok,"ℤ") || !strcmp(tok,"𝔹");
}
static Name lvlname[64];
static unsigned lvlatom[64];
static unsigned lvlcount;
static void next(void) {
    while(*pos==' ') ++pos;
    char *start=pos;
    if(!*pos || !strncmp(pos,"--",2)) { tok[0]=0; return; }
    size_t word_length=surface_word(pos);
    if(surface && !strncmp(pos,"«",2)) {
        pos+=2;
        char *word=pos;
        while(*pos && strncmp(pos,"»",2)) {
            if(*pos==' ' || *pos=='"' || *pos=='\\' || !strncmp(pos,"«",2))
                parse_error("invalid escaped name");
            ++pos;
        }
        size_t size=(size_t)(pos-word);
        if(!*pos || !size || size>sizeof tok-3) parse_error("invalid escaped name");
        tok[0]='"';
        memcpy(tok+1,word,size);
        tok[size+1]='"';
        tok[size+2]=0;
        pos+=2;
        return;
    }
    if(word_length) pos+=word_length;
    else if(!strncmp(pos,"→",3) || !strncmp(pos,"↦",3) || !strncmp(pos,"⟨",3) || !strncmp(pos,"⟩",3) || !strncmp(pos,"⊔",3) || !strncmp(pos,"∧",3) || !strncmp(pos,"∨",3) || !strncmp(pos,"⊤",3) || !strncmp(pos,"⊥",3) || !strncmp(pos,"≤",3)) pos+=3;
    else if(!strncmp(pos,"λ",2) || !strncmp(pos,"×",2)) pos+=2;
    else if(!strncmp(pos,"ℕ",3) || !strncmp(pos,"ℤ",3) || !strncmp(pos,"ℓ",3)) pos+=3;
    else if(!strncmp(pos,"𝔹",4) || !strncmp(pos,"𝕀",4) || !strncmp(pos,"𝔽",4)) pos+=4;
    else if(!strncmp(pos,"Υ",2)) pos+=2;
    else if(!strncmp(pos,"◌",3)) {
        pos+=3;
        char *middle=pos;
        while(*pos && strncmp(pos,"◌",3) && *pos!=' ') ++pos;
        if(pos==middle || strncmp(pos,"◌",3)) parse_error("invalid operator name");
        pos+=3;
    } else if(letter(*pos) || greek_at(pos) || extra_letter_len(pos)) {
        do {
            if(greek_at(pos) && strncmp(pos,"Υ",2)) pos+=2;
            else if(extra_letter_len(pos)) pos+=extra_letter_len(pos);
            else if(sup_len(pos)) pos+=sup_len(pos);
            else ++pos;
        } while(letter(*pos) || isdigit((unsigned char)*pos) || *pos=='\'' || (*pos=='-' && pos[1]!='-') || (greek_at(pos) && strncmp(pos,"Υ",2)) || extra_letter_len(pos) || sup_len(pos));
    } else if(*pos=='"') {
        ++pos;
        while(*pos && *pos!='"') {
            if(*pos=='\\' && pos[1]) ++pos;
            ++pos;
        }
        if(*pos!='"') parse_error("unterminated string");
        ++pos;
    } else if(isdigit((unsigned char)*pos)) {
        do { ++pos; } while(isdigit((unsigned char)*pos) || letter(*pos));
    } else if(strchr("():=.{};@[]|+,*",*pos)) ++pos;
    else if(*pos=='?') fail("metavariable in core");
    else if(*pos=='\\') parse_error("backslash outside quotes");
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
static void decode_name(const char *raw,Name out) {
    if(raw[0]!='"') {
        if(strlen(raw)>=sizeof(Name)) fail("token too long");
        strcpy(out,raw);
        return;
    }
    size_t len=strlen(raw);
    if(len<2 || raw[len-1]!='"') parse_error("unterminated string");
    if(len==2) { strcpy(out,"\x01" "E"); return; }
    size_t o=0;
    for(size_t i=1;i<len-1;) {
        unsigned cp=0;
        if(raw[i]=='\\' && i+1<len-1) {
            if(raw[i+1]=='u' && i+2<len-1 && raw[i+2]=='{') {
                size_t j=i+3;
                if(j>=len-1 || raw[j]=='}') parse_error("invalid escape");
                if(raw[j]=='0' && j+1<len-1 && raw[j+1]!='}') parse_error("invalid escape");
                while(j<len-1 && raw[j]!='}') {
                    char ch=raw[j++];
                    unsigned d;
                    if(ch>='0' && ch<='9') d=(unsigned)(ch-'0');
                    else if(ch>='a' && ch<='f') d=(unsigned)(ch-'a'+10);
                    else if(ch>='A' && ch<='F') d=(unsigned)(ch-'A'+10);
                    else parse_error("invalid escape");
                    if(cp>0x10FFFFu/16u) parse_error("invalid escape");
                    cp=cp*16u+d;
                }
                if(j>=len-1 || raw[j]!='}' || cp>0x10FFFFu) parse_error("invalid escape");
                if(cp>=0x20u && cp<0x7Fu && cp!='"' && cp!='\\') parse_error("unnecessary escape");
                i=j+1;
            } else {
                cp=(unsigned char)raw[i+1];
                i+=2;
            }
            if(cp==0 || cp==1) {
                if(o+2>=sizeof(Name)) fail("token too long");
                out[o++]='\x01';
                out[o++]=cp==0 ? '0' : '1';
            } else if(cp<0x80u) {
                if(o+1>=sizeof(Name)) fail("token too long");
                out[o++]=(char)cp;
            } else if(cp<0x800u) {
                if(o+2>=sizeof(Name)) fail("token too long");
                out[o++]=(char)(0xC0u|(cp>>6));
                out[o++]=(char)(0x80u|(cp&0x3Fu));
            } else if(cp<0x10000u) {
                if(o+3>=sizeof(Name)) fail("token too long");
                out[o++]=(char)(0xE0u|(cp>>12));
                out[o++]=(char)(0x80u|((cp>>6)&0x3Fu));
                out[o++]=(char)(0x80u|(cp&0x3Fu));
            } else {
                if(o+4>=sizeof(Name)) fail("token too long");
                out[o++]=(char)(0xF0u|(cp>>18));
                out[o++]=(char)(0x80u|((cp>>12)&0x3Fu));
                out[o++]=(char)(0x80u|((cp>>6)&0x3Fu));
                out[o++]=(char)(0x80u|(cp&0x3Fu));
            }
        } else {
            unsigned char ch=(unsigned char)raw[i++];
            if(ch==1) {
                if(o+2>=sizeof(Name)) fail("token too long");
                out[o++]='\x01';
                out[o++]='1';
            } else {
                if(o+1>=sizeof(Name)) fail("token too long");
                out[o++]=(char)ch;
            }
        }
    }
    out[o]=0;
}
static void name(Name out) {
    if(tok[0]=='"') {
        decode_name(tok,out);
        next();
        return;
    }
    if(!identifier() || is("in") || is("let") || (!surface && is("the")) || is("elim") || is("Type")) fail("expected identifier");
    strcpy(out,tok);
    next();
}
static Id expr(unsigned env,unsigned d);
static Id v_arg(unsigned env,unsigned d);
static unsigned number(void) {
        if(tok[0]=='0' && tok[1]) parse_error("leading zero");
        if(!tok[0] || strspn(tok,"0123456789")!=strlen(tok) || strlen(tok)>8)
            parse_error("bad universe level");
        unsigned level=(unsigned)strtoul(tok,NULL,10);
        if(level>16777216u) fail("universe limit");
        next();
        return level;
}
static void surface_fixity_declaration(void) {
    unsigned associativity;
    if(take("infixl")) associativity=1;
    else if(take("infixr")) associativity=2;
    else { need("infix"); associativity=0; }
    /* Fixity levels have a different range from universe literals. */
    if(!tok[0] || (tok[0]=='0' && tok[1])) parse_error("invalid precedence");
    uint32_t precedence=0;
    for(const char *p=tok;*p;p++) {
        if(*p<'0' || *p>'9') parse_error("invalid precedence");
        uint32_t digit=(uint32_t)(*p-'0');
        if(precedence>(UINT32_MAX-digit)/10u) parse_error("precedence overflow");
        precedence=precedence*10u+digit;
    }
    next();
    if(!tok[0]) fail("missing operator name");
    do {
        Name declared;
        name(declared);
        char token[64];
        if(!operator_spelling(declared,token) || !token[0] || strstr(token,"◌") ||
           strstr(token,"--"))
            fail("unsupported operator spelling");
        for(const unsigned char *p=(const unsigned char *)token;*p;p++)
            if(*p<0x80 && (isalnum(*p) || *p=='_' || isspace(*p)))
                fail("unsupported operator spelling");
        if(surface_fixity(token)>=0) fail("duplicate fixity");
        if(surface_fixity_count>=sizeof surface_fixities/sizeof surface_fixities[0])
            fail("fixity limit");
        SurfaceFixity *entry=&surface_fixities[surface_fixity_count++];
        strcpy(entry->name,declared);
        strcpy(entry->token,token);
        entry->precedence=precedence;
        entry->associativity=associativity;
    } while(tok[0]);
}
/* Level expressions: numerals, level variables in scope, successors
   with +, and joins with ⊔, parenthesized as needed. */
static unsigned level_expr(void) {
    /* Each open group saves just the join to its left. LARGE is not
       a level id. Consume postfix shifts before resuming that join. */
    unsigned left[TRAVERSAL_LIMIT], depth=0, acc=LARGE;
    for(;;) {
        unsigned id;
        while(take("(")) {
            if(depth==TRAVERSAL_LIMIT) fail("level nesting limit");
            left[depth++]=acc;
            acc=LARGE;
        }
        if(tok[0] && isdigit((unsigned char)tok[0])) {
            id=level_const(number());
        } else {
            Name lname;
            decode_name(tok,lname);
            unsigned i;
            for(i=lvlcount;i--;) if(!strcmp(lvlname[i],lname)) break;
            if(i>=lvlcount) fail("unknown level");
            unsigned atom=lvlatom[i];
            next();
            if(is("@")) parse_error("mark on level");
            id=level_var(atom);
        }
        for(;;) {
            while(take("+")) id=level_shift(id,number());
            acc=acc==LARGE ? id : level_join(acc,id);
            if(take("⊔")) break;
            if(!depth) return acc;
            need(")");
            id=acc;
            acc=left[--depth];
        }
    }
}
static Name labels[DEFINITIONS];
static unsigned label_count;
static Id intern_label(const char *key) {
    for(unsigned i=0;i<label_count;i++) if(!strcmp(key,labels[i])) return i;
    if(label_count==DEFINITIONS) fail("label limit");
    strcpy(labels[label_count],key);
    return label_count++;
}
static void field_name(Name out) {
    if(tok[0]=='"') { decode_name(tok,out); next(); return; }
    if(isdigit((unsigned char)*tok)) {
        if(strspn(tok,"0123456789")!=strlen(tok) || (tok[0]=='0' && tok[1]) || strlen(tok)>10)
            parse_error("invalid label");
        if(strlen(tok)==10 && strcmp(tok,"4294967295")>0)
            parse_error("invalid label");
        strcpy(out,tok);
        next();
        return;
    }
    if(identifier()) { strcpy(out,tok); next(); return; }
    fail("expected identifier");
}
static Id label(void) {
    Name key;
    field_name(key);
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
        if(is("@")) parse_error("mark on label");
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
static Id cof_expr(unsigned env,unsigned d);
static bool in_let_type, in_elim_sort;
static unsigned name_mark(void) {
    unsigned skip=0;
    if(is("@") && pos-buf>=2 && pos[-2]!=' ' && isdigit((unsigned char)*pos)) {
        if(in_elim_sort) parse_error("mark after elim");
        next();
        if(tok[0]=='0' && tok[1]) parse_error("leading zero");
        if(!tok[0] || strspn(tok,"0123456789")!=strlen(tok) || strlen(tok)>8) parse_error("invalid mark");
        skip=(unsigned)strtoul(tok,NULL,10);
        if(!skip) parse_error("invalid mark");
        next();
    }
    return skip;
}
static void sym_name(Name out) {
    if(tok[0]=='"') {
        strcpy(out,tok);
        next();
        return;
    }
    name(out);
}
static Id lookup_sym(void) {
    if(surface) fail("internal symbol in surface input");
    Name sname;
    if(!identifier()) parse_error("expected symbol name");
    sym_name(sname);
    if(is(".") || is("@") || is("{") || (identifier() && !is("in")))
        parse_error("unexpected argument after symbol");
    for(unsigned i=0;i<sym_count;i++) if(!strcmp(sym_names[i],sname)) return node(SYM,0,i);
    for(unsigned i=0;i<count;i++)
        if(!strcmp(names[i],sname) && t[globals[i]].k!=SORT && t[globals[i]].k!=RSORT) fail_at("ExpectedCofibration",__func__,line,checking,"ordinary name used as symbol");
    reject_as("UnboundName","unknown name");
}
static void add_sym_bound(unsigned id,Id psi) {
    Term e=t[psi];
    if(e.k==COF_TOP) return;
    if(e.k==SYM) {
        for(unsigned i=0;i<MAX_SYMS/64;i++) sym_closure[id][i] |= sym_closure[e.b][i];
        return;
    }
    if(e.k==COF_AND) { add_sym_bound(id,e.a); add_sym_bound(id,e.b); return; }
    fail("invalid seal");
}
static Id cof_atom(unsigned env,unsigned d) {
    step(d);
    if(is("]")) parse_error("missing cofibration");
    if(take("(")) {
        Id p=cof_expr(env,d+1);
        need(")");
        if(take("=")) return node(COF_EQ,p,atom(env,d+1));
        return p;
    }
    if(take("⊤")) return node(COF_TOP,0,0);
    if(take("⊥")) return node(COF_BOT,0,0);
    if(take("Υ")) return lookup_sym();
    Id r=atom(env,d+1);
    if(take("=")) {
        Id s=atom(env,d+1);
        return node(COF_EQ,r,s);
    }
    return r;
}
static Id cof_and(unsigned env,unsigned d) {
    Id p=cof_atom(env,d+1);
    while(take("∧")) p=node(COF_AND,p,cof_atom(env,d+1));
    return p;
}
static Id cof_expr(unsigned env,unsigned d) {
    Id p=cof_and(env,d+1);
    while(take("∨")) p=node(COF_OR,p,cof_and(env,d+1));
    return p;
}
/* Surface declarations and binders can use core path syntax names.
   Leave the token intact for ordinary scoped lookup in that case. */
static bool surface_bound_name(unsigned env) {
    if(!surface) return false;
    for(unsigned i=0;i<env;i++) if(is(local[i])) return true;
    for(unsigned i=prelude_count;i<count;i++) if(is(names[i])) return true;
    return false;
}
static Id operand_type(Id x,unsigned env);
/* Check agreement in the original line before transport. A target
   with record eta can otherwise identify distinct source values.
   The generated let carries an ordinary kernel-checked partial section
   over the union of the tube faces and the cap face j = r. Its value
   is unused, so reduction still computes exactly the lowered hcom. */
static Id com_agreement(Id r,Id family,Id source,Id tubes,Id result) {
    Id cover=node(COF_EQ,var(0),walk(r,0,false,1,0));
    Id section=node(SYS,node(ENDS,cover,walk(source,0,false,1,0)),0);
    for(Id tube=tubes;tube;tube=t[tube].b) {
        Term pair=t[t[tube].a];
        Id phi=walk(pair.a,0,false,1,0);
        cover=node(COF_OR,cover,phi);
        section=node(SYS,node(ENDS,phi,pair.b),section);
    }
    Id type=pi(node(INTERVAL,0,0),pi(node(PROOF_SORT,cover,0),walk(family,0,false,1,0)));
    Id value=node(LAM,DOM_DIM,node(LAM,DOM_PROOF,node(ENDS,cover,walk(section,0,false,1,0))));
    return node(LET,node(ASC,type,value),walk(result,0,false,1,0));
}

/* Each moving local records the one-based argument of the indexed
   family it represents. A branch refines that name to the corresponding
   constructor result, in the context just after the fields and IHs. */
static unsigned moving_index[DEPTH];
static Id refined_value[DEPTH];
static bool same_pattern_term(Id x,Id y,unsigned d);
static bool argument_name(Name key);
static bool binder_named(Id type,unsigned slot,const char *key);
static Id recursive_case_call(unsigned env,unsigned d) {
    Id indices[2*FIELDS]={0};
    for(unsigned j=recursive_base;j<recursive_prefix;j++) {
        bool hidden=implicit_pi(clause_pi[j]);
        if(hidden && !take("{")) continue;
        Name key;
        if(hidden && argument_name(key) && !binder_named(clause_pi[j],0,key))
            fail("implicit argument name mismatch");
        if(moving_index[j]) {
            if(!take("_")) indices[moving_index[j]-1]=atom(env,d+1);
        } else {
            Name fixed;
            name(fixed);
            unsigned i=env;
            while(i && strcmp(local[i-1],fixed)) --i;
            if(i!=j+1) reject_as("NotStructural","recursive prefix changed");
        }
        if(hidden) need("}");
    }
    Id spine=0,inputs[FIELDS],fn=0;
    unsigned supplied=0;
    if(is("(")) {
        spine=atom(env,d+1);
        Id chain=0;
        supplied=appl_args(spine,inputs,FIELDS,&fn,&chain);
        if(chain || t[fn].k!=VAR) reject_as("NotStructural","expected a recursive field");
    } else {
        Name field;
        name(field);
        unsigned i=env;
        while(i && strcmp(local[i-1],field)) --i;
        if(i) fn=var(env-i);
    }
    if(!fn || t[fn].a>=env) reject_as("NotStructural","unknown recursive field");
    unsigned slot=env-1-t[fn].a;
    if(slot+1>=env || slot+1>=recursive_slots || !recursive_slot[slot])
        reject_as("NotStructural","recursive call requires an immediate recursive field");
    check_recursive_capture(slot);
    Id call=var(env-slot-2);
    Id domain=walk(surface_domain[slot],0,false,env-slot,0);
    for(unsigned i=0;i<supplied;i++) {
        if(t[domain].k!=PI) reject_as("NotStructural","too many recursive field arguments");
        call=app(call,inputs[i]);
        domain=instantiate(t[domain].b,inputs[i]);
    }
    if(t[domain].k==PI) reject_as("NotStructural","missing recursive field arguments");
    /* The child may be a function applied to an index. Compare
       with the result after substituting its actual arguments. */
    Id args[2*FIELDS],root;
    unsigned n=appl_args(domain,args,2*FIELDS,&root,NULL);
    for(unsigned j=recursive_base;j<recursive_prefix;j++) {
        if(!moving_index[j]) continue;
        unsigned k=moving_index[j]-1;
        if(k>=n) fail("recursive index arity");
        if(indices[k] && !same_pattern_term(args[k],indices[k],0))
            reject_as("NotStructural","recursive index changed");
    }
    if(recursive_line_orig) {
        Id ty=walk(recursive_line_orig,1,false,env-recursive_prefix,0);
        ty=instantiate(ty,fn);
        return unpack_line_term(ty,call,0);
    }
    return call;
}
static Id simple(unsigned env,unsigned d) {
    if(is("{")) return row_expr(env,d,false);
    if(take("record")) return row_expr(env,d,true);
    step(d);
    if(take("(")) {
        bool outer_let=in_let_type;
        in_let_type=false;
        Id x=expr(env,d+1);
        if(surface && is(",")) {
            /* Tuple values are flat record literals. Unlike the product
               telescope, no component binds a name for the next one. */
            Id tuple=node(REC,0,0),tail=tuple;
            for(unsigned index=0;;index++) {
                if(index>=DEPTH-env) fail("tuple limit");
                char key[16];
                snprintf(key,sizeof key,"%u",index);
                t[tail].a=node(FIELD,x,intern_label(key));
                t[tail].b=node(REC,0,0);
                tail=t[tail].b;
                if(!take(",")) break;
                x=expr(env,d+1);
            }
            x=tuple;
        }
        in_let_type=outer_let;
        need(")");
        return x;
    }
    if(take("𝕀")) return node(INTERVAL,0,0);
    if(take("𝔽")) return node(COF_TYPE,0,0);
    if(is("⊤") && !surface_bound_name(env)) { next(); return node(COF_TOP,0,0); }
    if(is("⊥") && !surface_bound_name(env)) { next(); return node(COF_BOT,0,0); }
    if(take("Υ")) return lookup_sym();
    if(take("*")) return node(STAR,0,0);
    if(take("Sub")) {
        Id base=v_arg(env,d+1);
        need("[");
        Id phi=cof_expr(env,d+1);
        need("↦");
        Id u=expr(env,d+1);
        need("]");
        return node(SUB,base,node(ENDS,phi,u));
    }
    if(take("in_s")) return node(IN_S,atom(env,d+1),0);
    if(take("out_s")) return node(OUT_S,atom(env,d+1),0);
    if(is("0") || is("1")) return node(POINT,number(),0);
    if(isdigit((unsigned char)*tok)) parse_error("invalid interval literal");
    if(take("Type")) {
        unsigned level=level_expr();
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
            Id sys=0, *stail=&sys;
            if(!take("]")) {
                do {
                    Id phi=cof_expr(n,d+1);
                    need("↦");
                    Id body=expr(n,d+1);
                    *stail=node(SYS,node(ENDS,phi,body),0);
                    stail=&t[*stail].b;
                } while(take("|"));
                need("]");
            }
            return node(CUBE,n-env-1,node(ENDS,family,sys));
        }
        char *sp_ext=pos;
        Name st_ext;
        strcpy(st_ext,tok);
        Id ends[2]={0,0};
        bool simple_path=true;
        if(!take("]")) {
            do {
                Name ek;
                if(!key[0] || (!identifier() && !is(key))) { simple_path=false; break; }
                decode_name(tok,ek);
                if(strcmp(ek,key)) { simple_path=false; break; }
                next();
                if(!take("=")) { simple_path=false; break; }
                if(!is("0") && !is("1")) { simple_path=false; break; }
                unsigned side=number();
                if(side>1 || ends[side]) { simple_path=false; break; }
                if(!take("↦")) { simple_path=false; break; }
                Id value=expr(env+1,d+1);
                ends[side]=instantiate(value,node(POINT,side,0));
            } while(take("|"));
            if(simple_path) need("]");
        }
        if(simple_path) return node(PATH,family,node(ENDS,ends[0],ends[1]));
        pos=sp_ext;
        strcpy(tok,st_ext);
        Id sys=0, *stail=&sys;
        do {
            Id phi=cof_expr(n,d+1);
            need("↦");
            Id body=expr(n,d+1);
            *stail=node(SYS,node(ENDS,phi,body),0);
            stail=&t[*stail].b;
        } while(take("|"));
        need("]");
        return node(CUBE,0,node(ENDS,family,sys));
    }
    if((is("Path") || is("PathP")) && !surface_bound_name(env)) {
        bool dependent=is("PathP");
        next();
        Id family;
        Name hname={0};
        if(dependent) {
            if(env>=DEPTH) fail("path depth");
            need("(");
            if(take("_")) local[env][0]=0;
            else name(local[env]);
            strcpy(hname,local[env]);
            if(!is(".") || *pos!=' ') fail("bad path binder");
            next();
            family=expr(env+1,d+1);
            need(")");
        } else family=walk(v_arg(env,d+1),0,false,1,0);
        Id left=v_arg(env,d+1);
        Id right=v_arg(env,d+1);
        Id res=node(PATH,family,node(ENDS,left,right));
        if(hname[0]) t[res].hint=(uint16_t)(intern_label(hname)+1);
        return res;
    }
    if(take("coe") || is("fcoe")) {
        bool is_fcoe=is("fcoe");
        if(is_fcoe) next();
        Id r=atom(env,d+1);
        Id s=atom(env,d+1);
        if(env>=DEPTH) fail("coe depth");
        need("(");
        if(take("_")) local[env][0]=0;
        else name(local[env]);
        Name hname;
        strcpy(hname,local[env]);
        if(!is(".") || *pos!=' ') fail("bad coe binder");
        next();
        Id saved_dom=surface_domain[env];
        if(surface) surface_domain[env]=node(INTERVAL,0,0);
        Id line=expr(env+1,d+1);
        if(surface) surface_domain[env]=saved_dom;
        need(")");
        Id arg=v_arg(env,d+1);
        if(surface) arg=specialize_result(arg,instantiate(line,r),env);
        Id res=is_fcoe ? make_fcoe(r,s,line,arg) : make_coe(r,s,line,arg);
        if(hname[0]) { Id lid=intern_label(hname)+1; if(lid<65536) t[res].hint=(uint16_t)lid; }
        return res;
    }
    if(take("tcoe")) {
        Id r=atom(env,d+1);
        Id s=atom(env,d+1);
        if(env>=DEPTH) fail("tcoe depth");
        need("(");
        if(take("_")) local[env][0]=0;
        else name(local[env]);
        Name hname;
        strcpy(hname,local[env]);
        if(!is(".") || *pos!=' ') fail("bad tcoe binder");
        next();
        Id sort_line=expr(env+1,d+1);
        need(")");
        need("⟨");
        Id e_arr[FIELDS];
        unsigned ne=0;
        if(!take("⟩")) {
            do {
                if(ne>=FIELDS) fail("index limit");
                e_arr[ne++]=expr(env,d+1);
            } while(take(","));
            need("⟩");
        }
        Id idx_chain=0;
        for(unsigned m=ne;m;m--) idx_chain=node(ENDS,e_arr[m-1],idx_chain);
        Id arg=v_arg(env,d+1);
        Id res=make_tcoe(r,s,sort_line,idx_chain,arg);
        if(hname[0]) { Id lid=intern_label(hname)+1; if(lid<65536) t[res].hint=(uint16_t)lid; }
        return res;
    }
    if(is("[")) {
        char *sp=pos;
        Name st;
        strcpy(st,tok);
        next();
        if(take("]")) return node(SYS,0,0);
        pos=sp;
        strcpy(tok,st);
    }
    if(is("V") && !surface_bound_name(env)) {
        next();
        Id r=atom(env,d+1);
        Id A=v_arg(env,d+1);
        Id B=v_arg(env,d+1);
        Id ev=v_arg(env,d+1);
        return make_vtype(r,A,B,ev);
    }
    if(take("vin")) {
        Id r=atom(env,d+1);
        Id A=v_arg(env,d+1);
        Id B=v_arg(env,d+1);
        Id ev=v_arg(env,d+1);
        Id u=v_arg(env,d+1);
        Id v=v_arg(env,d+1);
        return make_vin(r,A,B,ev,u,v);
    }
    if(take("vproj")) {
        Id r=atom(env,d+1);
        Id A=v_arg(env,d+1);
        Id B=v_arg(env,d+1);
        Id ev=v_arg(env,d+1);
        Id pr=v_arg(env,d+1);
        return make_vproj(r,A,B,ev,pr);
    }
    if(is("box") && !surface_bound_name(env)) {
        next();
        Id r=atom(env,d+1);
        Id s=atom(env,d+1);
        Id A=v_arg(env,d+1);
        if(env>=DEPTH) fail("box depth");
        need("[");
        Id bsys=0, *tail=&bsys;
        if(!take("]")) {
            do {
                Id phi=cof_expr(env,d+1);
                need("↦");
                need("(");
                if(take("_")) local[env][0]=0;
                else name(local[env]);
                Name hname;
                strcpy(hname,local[env]);
                if(!is(".") || *pos!=' ') fail("bad box binder");
                next();
                Id B_line=expr(env+1,d+1);
                need(")");
                Id u=v_arg(env,d+1);
                Id sn=node(BOX_SYS,node(ENDS,phi,node(ENDS,B_line,u)),0);
                if(hname[0]) { Id lid=intern_label(hname)+1; if(lid<65536) t[sn].hint=(uint16_t)lid; }
                *tail=sn;
                tail=&t[*tail].b;
            } while(take("|"));
            need("]");
        }
        Id cap=v_arg(env,d+1);
        return make_box(r,s,A,bsys,cap);
    }
    if(is("cap") && !surface_bound_name(env)) {
        next();
        Id r=atom(env,d+1);
        Id s=atom(env,d+1);
        Id A=v_arg(env,d+1);
        if(env>=DEPTH) fail("cap depth");
        need("[");
        Id sys=0, *tail=&sys;
        if(!take("]")) {
            do {
                Id phi=cof_expr(env,d+1);
                need("↦");
                if(take("_")) local[env][0]=0;
                else name(local[env]);
                Name hname;
                strcpy(hname,local[env]);
                if(!is(".") || *pos!=' ') fail("bad cap binder");
                next();
                Id body=expr(env+1,d+1);
                Id hsn=node(HCOM_SYS,node(ENDS,phi,body),0);
                if(hname[0]) { Id lid=intern_label(hname)+1; if(lid<65536) t[hsn].hint=(uint16_t)lid; }
                *tail=hsn;
                tail=&t[*tail].b;
            } while(take("|"));
            need("]");
        }
        Id principal=v_arg(env,d+1);
        return make_cap(r,s,A,sys,principal);
    }
    bool dependent_com=surface && is("com") && !surface_bound_name(env);
    if(dependent_com || is("hcom")) {
        next();
        Id r=atom(env,d+1);
        Id s=atom(env,d+1);
        if(env>=DEPTH) fail("hcom depth");
        Id family=0;
        if(dependent_com) {
            need("(");
            if(take("_")) local[env][0]=0;
            else name(local[env]);
            need(".");
            family=expr(env+1,d+1);
            need(")");
        }
        Id ty=v_arg(env,d+1);
        need("[");
        Id sys=0, *tail=&sys,original=0;
        if(!take("]")) {
            do {
                Id phi=cof_expr(env,d+1);
                need("↦");
                if(take("_")) local[env][0]=0;
                else name(local[env]);
                if(!is(".") || *pos!=' ') fail("bad hcom binder");
                next();
                Id body=expr(env+1,d+1);
                /* Transport each tube from its own coordinate to s.
                   Its binder is outside the family's dimension. */
                if(family) {
                    original=node(HCOM_SYS,node(ENDS,phi,body),original);
                    body=make_coe(var(0),walk(s,0,false,1,d+1),
                                  walk(family,1,false,1,d+1),body);
                }
                Id hsn=node(HCOM_SYS,node(ENDS,phi,body),0);
                if(local[env][0]) { Id lid=intern_label(local[env])+1; if(lid<65536) t[hsn].hint=(uint16_t)lid; }
                *tail=hsn;
                tail=&t[*tail].b;
            } while(take("|"));
            need("]");
        }
        /* The surface form puts the cap before the tubes. Core writes
           the type there and supplies its cap after the tubes. */
        Id cap,source=ty;
        if(family) {
            cap=make_coe(r,s,family,ty);
            ty=instantiate(family,s);
        } else if(surface) {
            cap=ty;
            ty=operand_type(cap,env);
            if(!ty) fail_at("CannotInfer",__func__,line,checking,"cannot infer hcom cap type");
        } else cap=v_arg(env,d+1);
        Id result=make_hcom(r,s,ty,sys,cap);
        return original ? com_agreement(r,family,source,original,result) : result;
    }
    if(is("the") && !surface_bound_name(env)) {
        next();
        Id type;
        if(take("[")) {
            Id phi=cof_expr(env,d+1);
            need("]");
            type=node(PROOF_SORT,phi,0);
        } else type=atom(env,d+1);
        return node(ASC,type,v_arg(env,d+1));
    }
    if(take("elim")) {
        bool saved_elim=in_elim_sort;
        in_elim_sort=true;
        Id sort=atom(env,d+1);
        in_elim_sort=saved_elim;
        if(t[sort].k!=SORT) fail("expected sort");
        need("{");
        Data *sd=&data[t[sort].b];
        if(is("}")) parse_error("empty eliminator levels");
        if(identifier()) {
            const char *after=pos;
            while(*after==' ') ++after;
            if(*after==':') parse_error("record in eliminator levels");
        }
        unsigned lvls[FIELDS];
        unsigned nl=0;
        for(;;) {
            if(nl>=FIELDS) fail("level argument limit");
            lvls[nl++]=level_expr();
            if(take("}")) break;
            need(",");
        }
        /* Only the parsed prefix precedes the motive level. */
        unsigned supplied=nl-1;
        if(supplied!=sd->nlevel) fail("eliminator level arity");
        Id elim=eliminator(sort,lvls[supplied]);
        if(supplied) {
            Id ty=subst_levels(t[elim].a,sd->levelatom,lvls,supplied,0);
            elim=node(ELIM,ty,t[elim].b);
        }
        return elim;
    }
    bool was_quoted=(tok[0]=='"');
    Name s;
    name(s);
    unsigned skip=name_mark();
    if(surface && !was_quoted && !strcmp(s,"_"))
        reject_as("Unsolved","blank needs a constraint");

    Id found=0;
    for(unsigned i=env;i;i--) {
        if(!strcmp(local[i-1],s)) {
            if(!skip) {
                if(case_blocked[i-1]) {
                    if(!allow_blocked_call)
                        fail_at("ScrutineeInCase",__func__,line,checking,"scrutinee used in case");
                    ++blocked_ref_count;
                }
                if(matrix_active) {
                    Id value=matrix_refinement(i-1,env);
                    if(value) return value;
                }
                if(i<=recursive_prefix && moving_index[i-1]) {
                    if(env<recursive_slots) fail("refinement outside its branch");
                    return walk(refined_value[i-1],0,false,env-recursive_slots,0);
                }
                found=node(VAR,env-i,0);
                goto resolved_name;
            }
            --skip;
        }
    }
    if(surface && !skip) for(unsigned i=open_alias_count;i;i--) {
        if(!strcmp(open_aliases[i-1].alias,s) && env>=open_aliases[i-1].arity)
            return walk(open_aliases[i-1].term,0,false,env-open_aliases[i-1].arity,0);
    }
    if(matrix_active && !skip) {
        Id call=block_call(s,env,d);
        if(call) return call;
        if(!strcmp(s,matrix_function)) return matrix_call(env,d);
    }
    if(recursive_slots && !skip && !strcmp(s,recursive_name))
        return recursive_case_call(env,d);
    {
        bool seen_ctor=false;
        for(unsigned i=count;i;i--) {
            if(strcmp(names[i-1],s)) continue;
            if(t[globals[i-1]].k==CTOR) {
                if(!seen_ctor) {
                    seen_ctor=true;
                    if(!skip) {
                        for(unsigned j=i-1;j>prelude_count;j--) {
                            if(!strcmp(names[j-1],s) && t[globals[j-1]].k==CTOR)
                                fail("ambiguous name");
                        }
                        found=globals[i-1];
                        goto resolved_name;
                    }
                    --skip;
                }
            } else {
                if(!skip) { found=globals[i-1]; goto resolved_name; }
                --skip;
            }
        }
    }
    if(!was_quoted && skip==0 && !strcmp(s,"Prim") && is(".") && pos-buf>=2 && pos[-2]!=' ' && *pos!=' ') {
        next();
        Name q;
        field_name(q);
        for(unsigned i=0;i<prelude_count;i++)
            if(!strcmp(q,names[i])) { found=globals[i]; goto resolved_name; }
        if(!strcmp(q,"Fiber")) return globals[PRIM_FIBER_IDX];
        if(!strcmp(q,"IsContr")) return globals[PRIM_ISCONTR_IDX];
        if(!strcmp(q,"Equiv")) return globals[PRIM_EQUIV_IDX];
        reject_as("UnboundName","unknown name");
    }
    if(!skip && (!strcmp(s,"Fiber") || !strcmp(s,"IsContr") || !strcmp(s,"Equiv"))) {
        if(!strcmp(s,"Fiber")) found=globals[PRIM_FIBER_IDX];
        else if(!strcmp(s,"IsContr")) found=globals[PRIM_ISCONTR_IDX];
        else found=globals[PRIM_EQUIV_IDX];
        goto resolved_name;
    }
    for(unsigned i=0;i<sym_count;i++)
        if(!strcmp(sym_names[i],s)) fail_at("ExpectedCofibration",__func__,line,checking,"symbol needs its prefix");
    reject_as("UnboundName","unknown name");
resolved_name:
    if(t[found].k==SORT && is(".") && pos-buf>=2 && pos[-2]!=' ' && *pos!=' ') {
        char *dot_pos=pos;
        Name dot_tok;
        strcpy(dot_tok,tok);
        next();
        if(identifier() || isdigit((unsigned char)*tok)) {
            Name cname;
            field_name(cname);
            for(unsigned i=count;i;i--) {
                if(t[globals[i-1]].k==CTOR && data[i-1].owner==found && !strcmp(names[i-1],cname))
                    return globals[i-1];
            }
            fail_at("UnboundName",__func__,line,checking,"unknown constructor");
        }
        pos=dot_pos;
        strcpy(tok,dot_tok);
    }
    if(module_depth && (t[found].k==GLOBAL || t[found].k==SEALED ||
       t[found].k==PARAM || t[found].k==SORT || t[found].k==RSORT)) {
        /* Only the common enclosing scopes supply arguments. A
           sibling module's own parameters must still be explicit. */
        unsigned depth=module_depth;
        while(depth && t[found].b<modules[depth-1].first) --depth;
        unsigned capture=depth ? modules[depth-1].arity : 0;
        if(env<capture) fail("module parameter out of scope");
        /* The declaring data group adds its own level spine when
           closing constructor signatures. Other members capture the
           shared universe prefix before their ordinary arguments. */
        unsigned levels=depth ? modules[depth-1].levels : 0;
        bool forming=t[found].k==SORT && data[t[found].b].group_id &&
            !groups[data[t[found].b].group_id-1].complete;
        if(levels && !forming) {
            Id chain=0;
            for(unsigned i=0;i<levels;i++)
                chain=node(ENDS,node(LEVEL,level_var(lvlatom[i]),0),chain);
            found=node(LAPPLY,found,chain);
        }
        for(unsigned i=0;i<capture;i++) found=app(found,var(env-1-i));
    }
    return found;
}
static Id v_arg(unsigned env,unsigned d) {
    if(take("[")) {
        if(take("]")) return node(SYS,0,0);
        Id phi=cof_expr(env,d+1);
        need("↦");
        Id body=expr(env,d+1);
        Id sys=node(SYS,node(ENDS,phi,body),0);
        Id *tail=&t[sys].b;
        while(take("|")) {
            Id p2=cof_expr(env,d+1);
            need("↦");
            Id b2=expr(env,d+1);
            *tail=node(SYS,node(ENDS,p2,b2),0);
            tail=&t[*tail].b;
        }
        need("]");
        return sys;
    }
    return atom(env,d+1);
}
static Id atom(unsigned env,unsigned d) {
    Id x=simple(env,d);
    while(is(".")) {
        if(pos-buf<2 || pos[-2]==' ' || *pos==' ') parse_error("projection whitespace");
        next();
        x=node(PROJ,x,label());
    }
    return x;
}
static Id level_args(Id head) {
    need("{");
    Id chain=0;
    for(;;) {
        chain=node(ENDS,node(LEVEL,level_expr(),0),chain);
        if(take("}")) break;
        need(",");
    }
    return node(LAPPLY,head,chain);
}
static bool looks_like_level_args(void) {
    char *p=pos;
    bool saw=false;
    while(*p==' ') ++p;
    if(*p=='}') return false;
    while(*p && *p!='}') {
        if(*p==' ') { ++p; continue; }
        if(isdigit((unsigned char)*p)) {
            saw=true;
            do { ++p; } while(isdigit((unsigned char)*p));
            continue;
        }
        if(strchr("()+,",*p)) { ++p; continue; }
        if(*p=='+') { ++p; continue; }
        if(!strncmp(p,"⊔",3)) { p+=3; continue; }
        char *q=p;
        while(*q && *q!=' ' && *q!='}' && *q!='(' && *q!=')' && *q!='+' && *q!=',') {
            if(!strncmp(q,"⊔",3)) break;
            ++q;
        }
        if(q==p) return false;
        size_t n=(size_t)(q-p);
        bool level=false;
        for(unsigned i=0;i<lvlcount;i++)
            if(strlen(lvlname[i])==n && !memcmp(lvlname[i],p,n)) { level=true; break; }
        if(!level) return false;
        saw=true;
        p=q;
    }
    return saw && *p=='}';
}
/* Inside the declaring group the uniform arguments occupy the first
   slots, even under field binders that shadow their names. */
static Id insert_uniform(Id x,Data *sort,unsigned *args,unsigned env) {
    if(!sort || is("{")) return x;
    MutualGroup *g=&groups[sort->group_id-1];
    while(*args<sort->nparam && g->implicit_param[*args]) {
        /* Published families wait for the next explicit operand. */
        if(g->complete) break;
        if(env<sort->nparam) fail("uniform parameter out of scope");
        x=app(x,var(env-1-*args));
        ++*args;
    }
    return x;
}
/* An endpoint list belongs to the enclosing dimension binder.
   Leave ordinary system arguments and constructor boundaries alone. */
static unsigned path_env,path_width;
/* A boundary on a result sort under construction belongs to its
   constructor. Paths inside the field types still use surface syntax. */
static bool constructor_result(Id body) {
    if(!group_count || groups[group_count-1].complete) return false;
    while(t[body].k==APP || t[body].k==LAPPLY) body=t[body].a;
    return t[body].k==SORT && data[t[body].b].group_id==group_count;
}
static bool path_faces(unsigned env) {
    if(!env || env!=path_env || !is("[")) return false;
    char *saved=pos;
    next();
    bool matches=is("]");
    for(unsigned j=0;!matches && j<path_width;j++) {
        if(is(local[env-1-j])) { next(); matches=is("="); break; }
    }
    pos=saved;
    strcpy(tok,"[");
    return matches;
}
/* Surface lambdas use the same syntax for ordinary arguments and
   dimensions. Group exactly the dimensions required by the expected
   extension type, retaining any remaining term binders in its body. */
static Id extension_lambda(Id value,Id expected,unsigned d) {
    if(t[value].k!=LAM || (t[value].a&3u)!=DOM_TERM) return value;
    step(d);
    Term type=t[head(expected,d+1)];
    if(surface && type.k==PI) {
        enum DomSort ds=dom_sort(type.a);
        if(ds==DOM_DIM || ds==DOM_TERM) {
            Id body=extension_lambda(t[value].b,type.b,d+1);
            if(ds==DOM_DIM) return node(LAM,(t[value].a&~3u)|DOM_DIM,body);
            return body==t[value].b ? value : node(LAM,t[value].a,body);
        }
    }
    if(type.k!=PATH && type.k!=CUBE) return value;
    unsigned width=type.k==PATH ? 1 : type.a+1;
    Id body=value;
    for(unsigned j=0;j<width;j++) {
        if(t[body].k!=LAM || (t[body].a&3u)!=DOM_TERM) return value;
        body=t[body].b;
    }
    Id family=type.k==PATH ? type.a : t[type.b].a;
    Id result=node(PLAM,width-1,extension_lambda(body,family,d+1));
    if(width==1) t[result].hint=(uint16_t)(t[value].a>>2);
    return result;
}
static Id surface_cube(Id family,unsigned env,unsigned width,unsigned d) {
    need("[");
    Id sys=0,*tail=&sys;
    if(!take("]")) {
        do {
            Id phi=cof_expr(env,d+1);
            need("↦");
            Id value=extension_lambda(expr(env,d+1),family,d+1);
            *tail=node(SYS,node(ENDS,phi,value),0);
            tail=&t[*tail].b;
        } while(take("|"));
        need("]");
    }
    return node(CUBE,width-1,node(ENDS,family,sys));
}
static Id surface_path(Id family,unsigned env,unsigned d) {
    Id ends[2]={0};
    need("[");
    if(take("]")) return node(PATH,family,node(ENDS,0,0));
    do {
        need(local[env-1]);
        need("=");
        if(!is("0") && !is("1")) parse_error("expected path endpoint");
        unsigned side=number();
        if(ends[side]) parse_error("duplicate path endpoint");
        need("↦");
        Id value=extension_lambda(expr(env,d+1),family,d+1);
        ends[side]=instantiate(value,node(POINT,side,0));
    } while(take("|"));
    need("]");
    return node(PATH,family,node(ENDS,ends[0],ends[1]));
}
/* Search only application nodes. Crossing a binder would require
   lowering the candidate into the caller's scope. A candidate is
   provisional until the kernel checks the entire application. */
static Id argument_candidate(Id formal,Id actual,bool level,unsigned target,unsigned d) {
    step(d);
    if(!actual) return 0;
    /* Unfold aliases at the outer type only. A function inside a
       parameter need not be injective, even if both calls look alike. */
    Id fs[FIELDS],as[FIELDS],fh,ah,fl,al;
    unsigned n=appl_args(head(formal,d+1),fs,FIELDS,&fh,&fl);
    if(t[fh].k!=SORT && t[fh].k!=RSORT) return 0;
    if(n!=appl_args(head(actual,d+1),as,FIELDS,&ah,&al) || fh!=ah) return 0;
    if(level && fl && al && !t[fl].b && !t[al].b && t[t[fl].a].a==target) return al;
    for(unsigned i=0;i<n;i++) {
        Term f=t[fs[i]],a=t[as[i]];
        if(!level && f.k==VAR && f.a==target) return as[i];
        if(level && f.k==LAPPLY && a.k==LAPPLY && f.a==a.a &&
           t[f.a].k==SORT && !t[f.b].b && !t[a.b].b && t[t[f.b].a].a==target)
            return a.b;
    }
    return 0;
}
/* Read a universe from a family under the binders of its known
   domain. This is a candidate only. The fully specialized application
   is still checked at all arguments by the kernel. */
static Id family_kind(Id domain,Id value,unsigned env) {
    if(t[value].k!=LAM) {
        Id kind=operand_type(value,env);
        while(t[domain].k==PI && kind && t[kind].k==PI) {
            domain=t[domain].b;
            kind=t[kind].b;
        }
        return t[domain].k==U ? kind : 0;
    }
    if(env>=DEPTH || t[domain].k!=PI || (t[value].a&3u)==DOM_PROOF) return 0;
    Id old=surface_domain[env];
    surface_domain[env]=t[domain].a;
    Id kind=family_kind(t[domain].b,t[value].b,env+1);
    surface_domain[env]=old;
    return kind;
}
/* A Type l domain or a family ending in Type l determines one level. */
static Id infer_call_level(Id fn,Id type,unsigned env) {
    Term f=t[fn];
    if(f.k!=GLOBAL && f.k!=PARAM && f.k!=SEALED && f.k!=SORT && f.k!=RSORT) return fn;
    Data *decl=&data[f.b];
    if(decl->nlevel!=1 || t[f.a].k!=PI) return fn;
    Term domain=t[t[f.a].a];
    unsigned target=level_var(decl->levelatom[0]);
    if(domain.k==APP || domain.k==LAPPLY) {
        Id chain=argument_candidate(t[f.a].a,operand_type(type,env),true,target,0);
        return chain ? node(LAPPLY,fn,chain) : fn;
    }
    Id result=t[f.a].a;
    while(t[result].k==PI) result=t[result].b;
    if(t[result].k!=U || t[result].a!=target) return fn;
    Id kind=domain.k==PI ? family_kind(t[f.a].a,type,env) : operand_type(type,env);
    if(!kind || t[kind].k!=U) {
        if(domain.k==PI) return fn;
        fail("cannot infer call level");
    }
    return node(LAPPLY,fn,node(ENDS,node(LEVEL,t[kind].a,0),0));
}
/* Several level parameters can be fixed by different operands, e.g.
   the carrier and motive of J. Only direct occurrences of a declared
   level are evidence. The kernel checks all constraints on repeats. */
static Id spine_levels(Id term,Id fn,unsigned env) {
    Term f=t[fn];
    if(f.k!=GLOBAL && f.k!=PARAM && f.k!=SEALED && f.k!=SORT && f.k!=RSORT) return term;
    Data *decl=&data[f.b];
    unsigned n=decl->nlevel;
    if(n<2 || n>FIELDS) return term;
    Id args[FIELDS],root,chain;
    unsigned arity=appl_args(term,args,FIELDS,&root,&chain);
    if(root!=fn || chain) return term;
    bool known[FIELDS]={false};
    unsigned values[FIELDS]={0},missing=n;
    Id type=f.a;
    for(unsigned i=0;i<arity && missing && t[type].k==PI;i++) {
        Id dom=t[type].a,tail=dom;
        while(t[tail].k==PI) tail=t[tail].b;
        if(t[tail].k==U) for(unsigned j=0;j<n;j++) {
            if(known[j] || t[tail].a!=level_var(decl->levelatom[j])) continue;
            Id kind=family_kind(dom,args[i],env);
            if(kind && t[kind].k==U) {
                values[j]=t[kind].a;
                known[j]=true;
                --missing;
            }
        }
        type=instantiate(t[type].b,args[i]);
    }
    if(missing) return term;
    for(unsigned j=0;j<n;j++) chain=node(ENDS,node(LEVEL,values[j],0),chain);
    Id result=node(LAPPLY,fn,chain);
    for(unsigned j=0;j<arity;j++) result=app(result,args[j]);
    return result;
}
/* For {A B} -> (A -> B) -> A -> B, the second operand fixes A.
   Specialize the callback first, then read its codomain at that value. */
static Id higher_call(Id fn,Id callback,Id value,unsigned env) {
    Id sig=t[fn].a;
    Id second=t[sig].b;
    Id step_ty=t[second].b;
    if(t[t[sig].a].k!=U || t[t[second].a].k!=U || t[step_ty].k!=PI) return 0;
    Id domain=t[step_ty].a,rest=t[step_ty].b;
    if(t[rest].k!=PI) return 0;
    /* {X Y : Type l} -> X -> Y -> ... or (X -> C) -> Y -> ...
       Y is variable 1 beneath the first explicit binder. A callback's
       domain is outside its binder, so it can be reused without lifting. */
    Term y=t[t[rest].a];
    if(y.k==VAR && y.a==1 && t[t[sig].a].a==t[t[second].a].a) {
        bool function=t[domain].k==PI;
        Term formal=t[function ? t[domain].a : domain];
        if(formal.k!=VAR || formal.a!=1) return 0;
        Id a=operand_type(callback,env),b=operand_type(value,env);
        if(!a || !b) return 0;
        if(function) {
            if(t[a].k!=PI) return 0;
            a=t[a].a;
        }
        /* Prefer a known universe. The kernel verifies both arguments
           at this level, including any constraint on the other type. */
        Id kind=operand_type(b,env);
        Id fn_at_level=infer_call_level(fn,kind && t[kind].k==U ? b : a,env);
        return app(app(app(app(fn_at_level,a),b),callback),value);
    }
    if(t[domain].k!=PI) return 0;
    Term input=t[t[domain].a],output=t[t[domain].b],arg=t[t[rest].a],result=t[t[rest].b];
    if(input.k!=VAR || input.a!=1 || output.k!=VAR || output.a!=1) return 0;
    /* A non-dependent callback states both type arguments, even
       when they occur under type constructors in the remaining spine.
       Resolve each prenex universe from its own domain annotation. */
    Id cb_type=operand_type(callback,env);
    Id zero=0;
    if(cb_type && t[cb_type].k==PI && !scan_vars_set(t[cb_type].b,0,&zero,1,0)) {
        Id a=t[cb_type].a,b=instantiate(t[cb_type].b,0);
        Data *decl=&data[t[fn].b];
        Id chain=0;
        if(decl->nlevel>2) return 0;
        for(unsigned j=0;j<decl->nlevel;j++) {
            unsigned lev=level_var(decl->levelatom[j]);
            Id type=t[t[sig].a].a==lev ? a : (t[t[second].a].a==lev ? b : 0);
            Id kind=type ? operand_type(type,env) : 0;
            if(!kind || t[kind].k!=U) return 0;
            chain=node(ENDS,node(LEVEL,t[kind].a,0),chain);
        }
        Id head=chain ? node(LAPPLY,fn,chain) : fn;
        return app(app(app(app(head,a),b),callback),value);
    }
    if(arg.k!=VAR || arg.a!=2 || result.k!=VAR || result.a!=2) return 0;
    Id a=operand_type(value,env);
    if(!a) return 0;
    Term cb=t[callback];
    if((cb.k==GLOBAL || cb.k==PARAM || cb.k==SEALED) && leading_type[cb.b])
        callback=app(infer_call_level(callback,a,env),a);
    Id ty=operand_type(callback,env);
    if(!ty || t[ty].k!=PI) return 0;
    Id b=instantiate(t[ty].b,value);
    Id call=app(app(infer_call_level(fn,a,env),a),b);
    return app(app(call,callback),value);
}
/* For {A [B]} -> (A -> ... -> B) -> A -> B, read the value
   before elaborating a parenthesized lambda. Every callback input
   must be the same type and the kernel rechecks the complete call. */
static Id lambda_call(Id fn,unsigned env,unsigned d) {
    if(!is("(")) return 0;
    Term f=t[fn];
    if(f.k!=GLOBAL && f.k!=PARAM && f.k!=SEALED) return 0;
    unsigned hidden=implicit_prefix[f.b];
    if(hidden!=1 && hidden!=2) return 0;
    Id sig=f.a;
    for(unsigned j=0;j<hidden;j++) {
        if(t[t[sig].a].k!=U) return 0;
        sig=t[sig].b;
    }
    if(t[sig].k!=PI) return 0;
    Id cb=t[sig].a,rest=t[sig].b;
    if(t[rest].k!=PI || t[t[rest].a].k!=VAR || t[t[rest].a].a!=hidden ||
       t[t[rest].b].k!=VAR || t[t[rest].b].a!=2) return 0;
    unsigned width=0;
    while(t[cb].k==PI) {
        Term input=t[t[cb].a];
        if(input.k!=VAR || input.a!=hidden-1+width) return 0;
        ++width;
        cb=t[cb].b;
    }
    if(!width || t[cb].k!=VAR || t[cb].a!=width) return 0;
    if(env>=DEPTH || width>=DEPTH-env) fail("callback depth limit");
    char *open=pos;
    next();
    if(!take("λ")) { pos=open; strcpy(tok,"("); return 0; }
    char *begin=pos;
    Name first;
    strcpy(first,tok);
    unsigned nesting=1;
    while(nesting) {
        step(d);
        if(!tok[0]) parse_error("unfinished callback");
        if(is("(")) ++nesting;
        if(is(")")) --nesting;
        next();
    }
    if(!is("(") && (!identifier() || is("in") || declared_infix_token(tok))) {
        pos=open; strcpy(tok,"("); return 0;
    }
    Id value=atom(env,d+1);
    Id a=operand_type(value,env);
    Name last;
    strcpy(last,tok);
    char *end=pos;
    pos=begin;
    strcpy(tok,first);
    for(unsigned j=0;j<width;j++) {
        bool annotated=!j && take("(");
        Name binder;
        if(take("_")) binder[0]=0;
        else name(binder);
        if(annotated) {
            need(":");
            /* Supply the written type as the implicit argument so the
               kernel checks both the lambda and the later value at it. */
            a=expr(env,d+1);
            need(")");
        }
        if(!a) fail("cannot infer callback input");
        strcpy(local[env+j],binder);
        surface_domain[env+j]=walk(a,0,false,j,0);
    }
    need(".");
    Id body=expr(env+width,d+1);
    need(")");
    Id call=app(infer_call_level(fn,a,env),a);
    if(hidden==2) {
        Id b=operand_type(body,env+width);
        if(!b) fail("cannot infer callback result");
        for(unsigned j=0;j<width;j++) b=instantiate(b,value);
        call=app(call,b);
    }
    while(width) {
        unsigned slot=env+--width;
        surface_domain[slot]=0;
        Id hint=local[slot][0] ? intern_label(local[slot])+1 : 0;
        body=node(LAM,4*hint,body);
    }
    pos=end;
    strcpy(tok,last);
    return app(app(call,body),value);
}
/* Repeated plain calls such as f A (f A (...)) have the same scope
   and prefix at every level. Share the prefix, never the application
   result. Fall back to normal parsing if any intermediate call has a
   suffix (projection, operator, another argument) or quoted text. */
static unsigned repeated_calls(const char *start) {
    size_t width=(size_t)(pos-start);
    for(const char *s=start;s<pos-1;s++)
        if(!letter(*s) && !isdigit((unsigned char)*s) && *s!=' ') return 0;
    char *inner=pos;
    unsigned copies=0;
    while(!strncmp(inner,start,width)) {
        inner+=width;
        ++copies;
    }
    if(!copies) return 0;
    unsigned depth=1;
    const char *s=inner;
    while(depth) {
        if(!*s || *s=='"' || !strncmp(s,"«",2)) return 0;
        if(*s=='(') ++depth;
        if(*s==')') --depth;
        ++s;
    }
    for(unsigned j=0;j<copies;j++) {
        while(*s==' ') ++s;
        if(*s!=')') return 0;
        ++s;
    }
    pos=inner;
    return copies;
}
/* Check-directed syntax for a callback that reads a path and may
   omit a trailing proof binder. Lift its body under the fresh proof. */
static Id path_callback(Id value,Id expected,unsigned d) {
    if(t[value].k!=LAM || (t[value].a&3u)!=DOM_TERM) return value;
    Term fn=t[head(expected,d+1)];
    if(fn.k!=PI || t[head(fn.a,d+1)].k!=PATH) return value;
    Id body=t[value].b;
    if(t[body].k==APP && t[t[body].a].k==VAR && !t[t[body].a].a)
        body=node(AT,t[body].a,t[body].b);
    Term rest=t[fn.b];
    if(rest.k==PI && t[rest.a].k==PROOF_SORT && t[body].k!=LAM)
        body=node(LAM,DOM_PROOF,node(ENDS,t[rest.a].a,walk(body,0,false,1,d+1)));
    return node(LAM,t[value].a,body);
}
/* Under the hidden argument and one explicit argument, variable 1
   denotes the hole. Only a direct endpoint occurrence determines it.
   The kernel independently checks the reconstructed application. */
static Id path_argument_call(Id prefix,Id first,Id last,unsigned env,unsigned d) {
    if(t[last].k!=LAM || (t[last].a&3u)!=DOM_TERM) return 0;
    Id sig=operand_type(prefix,env);
    if(!sig || t[sig].k!=PI) return 0;
    Id a=t[sig].b;
    if(t[a].k!=PI || t[t[a].b].k!=PI) return 0;
    Term path=t[head(t[t[a].b].a,d+1)];
    if(path.k!=PATH) return 0;
    Term ends=t[path.b];
    for(unsigned side=0;side<2;side++) {
        Id end=side ? ends.b : ends.a;
        if(!end || t[end].k!=VAR || t[end].a!=1) continue;
        Id candidate=instantiate(t[last].b,node(POINT,side,0));
        Id specialized=instantiate(a,candidate);
        Id callback=path_callback(first,t[specialized].a,d+1);
        return app(app(app(prefix,candidate),callback),node(PLAM,0,t[last].b));
    }
    return 0;
}
/* Proof arguments are silent in surface calls. The inserted star
   still goes through the kernel's cofibration entailment check. */
static Id silent_proofs(Id x,Id signature,unsigned *args) {
    for(unsigned i=0;i<*args;i++) {
        if(t[signature].k!=PI) return x;
        signature=t[signature].b;
    }
    while(t[signature].k==PI && t[t[signature].a].k==PROOF_SORT && !is("*")) {
        x=app(x,node(STAR,0,0));
        ++*args;
        signature=t[signature].b;
    }
    return x;
}
/* {B : A -> Type l} -> ((x : A) -> B x -> R) -> ...
   The actual second domain already lives under the binder for x.
   Abstract that precise domain, without moving it out of scope. */
static Id callback_family_call(Id fn,Id value,unsigned env) {
    Term sig=t[t[fn].a];
    Term family=t[sig.a];
    if(family.k!=PI || t[family.b].k!=U || t[sig.b].k!=PI) return fn;
    Term formal=t[t[sig.b].a];
    if(formal.k!=PI || t[formal.b].k!=PI) return fn;
    Term use=t[t[formal.b].a];
    if(use.k!=APP || t[use.a].k!=VAR || t[use.a].a!=1 ||
       t[use.b].k!=VAR || t[use.b].a!=0) return fn;
    Id ty=operand_type(value,env);
    if(!ty || t[ty].k!=PI || t[t[ty].b].k!=PI || env>=DEPTH) return fn;
    Id domain=t[t[ty].b].a;
    if(dom_sort(domain)!=DOM_TERM) return fn;
    Data *decl=&data[t[fn].b];
    if(decl->nlevel) {
        if(decl->nlevel!=1 || t[family.b].a!=level_var(decl->levelatom[0])) return fn;
        Id saved=surface_domain[env];
        surface_domain[env]=t[ty].a;
        Id kind=operand_type(domain,env+1);
        surface_domain[env]=saved;
        if(!kind || t[kind].k!=U) return fn;
        fn=node(LAPPLY,fn,node(ENDS,node(LEVEL,t[kind].a,0),0));
    }
    return app(fn,node(LAM,0,domain));
}
/* For {X : Type l} -> (X -> R) -> ... the callback's input type
   determines X. Peeling a proof binder also emits its application:
   the kernel must establish that face in the caller's context. */
static Id callback_domain_call(Id fn,Id *value,unsigned env) {
    Term sig=t[t[fn].a];
    if(sig.k!=PI || t[sig.b].k!=PI) return fn;
    Id domain=t[sig.b].a;
    if(t[domain].k==APP) {
        Id arg=argument_candidate(domain,operand_type(*value,env),false,0,0);
        if(arg) {
            if(t[sig.a].k==U) fn=infer_call_level(fn,arg,env);
            return app(fn,arg);
        }
    }
    if(t[sig.a].k!=U) return callback_family_call(fn,*value,env);
    Term formal=t[domain];
    if(formal.k!=PI || t[formal.a].k!=VAR || t[formal.a].a!=0) return fn;
    Id cb=*value,ty=operand_type(cb,env);
    while(ty && t[ty].k==PI && dom_sort(t[ty].a)==DOM_PROOF) {
        Id proof=node(STAR,0,0);
        cb=app(cb,proof);
        ty=instantiate(t[ty].b,proof);
    }
    if(!ty || t[ty].k!=PI || dom_sort(t[ty].a)!=DOM_TERM) return fn;
    Id input=t[ty].a;
    *value=cb;
    return app(infer_call_level(fn,input,env),input);
}
#include "points.h"
/* A published family's implicit uniform parameters can be read from
   rigid positions in the type of the next explicit argument. Use the
   original telescope so the missing variables retain their offsets. */
static Id uniform_from_operand(Id fn,Id root,Data *s,unsigned *at,Id arg,unsigned env) {
    MutualGroup *g=&groups[s->group_id-1];
    unsigned first=*at,end=first;
    while(end<s->nparam && g->implicit_param[end]) ++end;
    if(end==first) return fn;
    Id formal=binder_at(t[root].a,end);
    Id actual=operand_type(arg,env);
    if(!formal || !actual) reject_as("Unsolved","cannot infer uniform argument");
    for(unsigned j=first;j<end;j++) {
        Id candidate=rigid_candidate(t[formal].a,actual,end-1-j,0);
        if(!candidate) reject_as("Unsolved","cannot infer uniform argument");
        if(fn==root) fn=infer_call_level(fn,candidate,env);
        fn=app(fn,candidate);
    }
    *at=end;
    return fn;
}
static Id spine(unsigned env,unsigned d) {
    const char *start=surface && identifier() ? pos-strlen(tok) : NULL;
    bool paren=is("(");
    bool allow_levels=!paren;
    Id x=atom(env,d+1);
    unsigned args=0;
    Id root=x;
    bool infer_pair=false, pending_middle=false;
    if(surface && !paren) {
        Id applied=lambda_call(root,env,d+1);
        if(applied) { x=applied; args=2; allow_levels=false; }
    }
    if(is("{") && looks_like_level_args()) {
        if(!allow_levels || t[root].k==PROJ) parse_error("levels require a name");
        x=level_args(x);
    }
    Data *sort=surface && !paren && t[root].k==SORT && data[t[root].b].group_id
        ? &data[t[root].b] : NULL;
    x=insert_uniform(x,sort,&args,env);
    Term named=t[root];
    bool point=surface && !paren && named.k==CTOR && !data[named.b].ndim;
    uint8_t slots[MEMBER_LIMIT];
    Id signature=surface && !paren &&
        (named.k==GLOBAL || named.k==PARAM || named.k==SEALED) &&
        !implicit_prefix[named.b] && !middle_implicit[named.b] ? named.a : 0;
    if(signature) x=silent_proofs(x,signature,&args);
    while(!(surface && declared_infix_token(tok)) &&
          (is("(") || (is("{") && (!surface || !looks_like_level_args())) || is("0") || is("1") || is("*") || is("⊤") || is("⊥") || (identifier() && !is("in")) || (is("[") && !path_faces(env) && t[root].k!=SORT && t[root].k!=U))) {
        bool written_implicit=is("{");
        Term f=t[root];
        if(signature && args && args<FIELDS && is("_")) {
            Id remaining=operand_type(x,env);
            if(remaining && t[remaining].k==PI && t[t[remaining].b].k==PI) {
                next();
                Id value=atom(env,d+1);
                Id formal=t[t[remaining].b].a;
                Id candidate=argument_candidate(formal,operand_type(value,env),false,0,d+1);
                if(!candidate) fail_at("Unsolved",__func__,line,checking,"cannot resolve blank after prefix");
                x=app(app(x,candidate),value);
                args+=2;
                x=silent_proofs(x,signature,&args);
                continue;
            }
        }
        if(surface && !args && !paren && is("_") &&
           (f.k==GLOBAL || f.k==PARAM || f.k==SEALED) &&
           !implicit_prefix[f.b] && t[f.a].k==PI && t[t[f.a].b].k==PI) {
            next();
            if(is("in") || is("_") || declared_infix_token(tok))
                fail("missing argument after blank");
            Id value=atom(env,d+1);
            Id formal=t[t[f.a].b].a;
            Id candidate=argument_candidate(formal,operand_type(value,env),false,0,d+1);
            if(!candidate) fail_at("Unsolved",__func__,line,checking,"cannot resolve blank from next argument");
            x=app(app(infer_call_level(x,candidate,env),candidate),value);
            args=2;
            if(signature) x=silent_proofs(x,signature,&args);
            continue;
        }
        Id arg;
        if(start && is("(") && args && !infer_pair && f.k==GLOBAL && t[x].k==APP) {
            unsigned copies=repeated_calls(start);
            if(copies) {
                Id nested=simple(env,d+1);
                while(copies--) {
                    nested=app(x,nested);
                    need(")");
                }
                x=app(x,nested);
                ++args;
                continue;
            }
        }
        if(point && args>=MEMBER_LIMIT) parse_error("constructor arity");
        unsigned field=point && args ? slots[args-1]+1u : 0;
        if(point && !written_implicit)
            slots[args]=(uint8_t)point_field(root,field,false,NULL);
        if(is("[")) arg=v_arg(env,d+1);
        else if(surface && is("{")) {
            next();
            Name key;
            bool assigned=argument_name(key);
            if(point) slots[args]=(uint8_t)point_field(root,field,true,assigned ? key : NULL);
            else if(assigned) {
                bool hidden=(sort && args<sort->nparam && groups[sort->group_id-1].implicit_param[args]) ||
                    ((f.k==GLOBAL || f.k==PARAM || f.k==SEALED) &&
                     (implicit_arg(f.b,args) || (args && args==middle_implicit[f.b])));
                if(!hidden || !binder_named(f.a,args,key)) fail("implicit argument name mismatch");
            }
            arg=expr(env,d+1);
            need("}");
        } else arg=atom(env,d+1);
        if(t[arg].k==CTOR && !data[t[arg].b].ndim && data[t[arg].b].fields) {
            if(!surface) fail("constructor arity");
            Id ty=operand_type(x,env);
            arg=specialize_point(arg,ty && t[ty].k==PI ? t[ty].a : 0,env);
        }
        if(surface && !args && !paren &&
           (t[root].k==GLOBAL || t[root].k==PARAM || t[root].k==SEALED)) {
            unsigned index=t[root].b;
            infer_pair=implicit_prefix[index]==2 && !written_implicit && x==root;
            Id solved=!written_implicit && implicit_prefix[index] ?
                hidden_from_operand(x,root,arg,env) : 0;
            if(solved) { x=solved; infer_pair=false; }
            else if(leading_type[index] && !written_implicit) {
                Id type=operand_type(arg,env);
                if(!type) fail("cannot infer call domain");
                x=app(infer_call_level(x,type,env),type);
            } else if(written_implicit || !implicit_prefix[index])
                x=infer_call_level(x,arg,env);
            else if(implicit_prefix[index]==1 && x==root)
                x=callback_domain_call(root,&arg,env);
        }
        if(pending_middle && !written_implicit && t[x].k==APP) {
            Id solved=path_argument_call(t[x].a,t[x].b,arg,env,d+1);
            pending_middle=false;
            if(solved) {
                x=solved;
                args+=2;
                continue;
            }
        }
        if(surface && !paren && !written_implicit && args &&
           (t[root].k==GLOBAL || t[root].k==PARAM || t[root].k==SEALED)) {
            unsigned applied=0,hidden_n=0;
            for(Id p=x;t[p].k==APP;p=t[p].a) ++applied;
            Id b=binder_at(t[root].a,applied);
            while(b && implicit_arg(t[root].b,applied+hidden_n)) {
                ++hidden_n;
                b=binder_at(t[root].a,applied+hidden_n);
            }
            if(hidden_n) {
                Id rem=operand_type(x,env),actual=operand_type(arg,env);
                Id solved=rem && actual ? solve_hidden_block(x,root,rem,hidden_n,actual,0,env) : 0;
                if(solved) { x=solved; args=applied+hidden_n; }
            }
        }
        pending_middle=surface && !paren && !written_implicit && args && args<FIELDS &&
            (f.k==GLOBAL || f.k==PARAM || f.k==SEALED) && middle_implicit[f.b]==args;
        if(sort && !written_implicit && groups[sort->group_id-1].complete)
            x=uniform_from_operand(x,root,sort,&args,arg,env);
        /* Only published sorts infer levels here. Recursive constructor
           signatures are closed separately by wrap_sort_levels_group. */
        if(surface && !args && !paren && x==root &&
           (f.k==RSORT || (sort && groups[sort->group_id-1].complete)))
            x=infer_call_level(x,arg,env);
        Id pair=infer_pair && args==1 ? higher_call(root,t[x].b,arg,env) : 0;
        /* Surface path application uses ordinary juxtaposition. Only
           select AT for a known path, leaving dimension validation to
           the kernel. A Pi over the interval remains an ordinary APP. */
        Id domain=0;
        if(surface && !pair && !written_implicit &&
           (t[arg].k==VAR || t[arg].k==POINT) &&
           (t[x].k==GLOBAL || t[x].k==PARAM || t[x].k==SEALED || t[x].k==VAR ||
            t[x].k==APP || t[x].k==PROJ || t[x].k==AT))
            domain=operand_type(x,env);
        if(surface && !pair && !written_implicit && t[arg].k==LAM && (t[arg].a&3u)==DOM_TERM) {
            Id fn_ty=domain ? domain : operand_type(x,env);
            if(fn_ty) {
                Id fhead=head(fn_ty,d+1);
                if(t[fhead].k==PI) arg=extension_lambda(arg,t[fhead].a,d+1);
            }
        }
        if(domain && t[head(domain,d+1)].k==PATH) x=node(AT,x,arg);
        else if(!pair && !paren && (recursive_line_orig || matrix_line_orig) &&
                t[x].k==LAM && (t[x].a&3u)!=DOM_PROOF)
            x=instantiate(t[x].b,arg);
        else x=pair ? pair : app(x,arg);
        args++;
        if(signature) x=silent_proofs(x,signature,&args);
        x=insert_uniform(x,sort,&args,env);
    }
    if(sort && args<sort->nparam && groups[sort->group_id-1].implicit_param[args])
        reject_as("Unsolved","missing uniform argument");
    if(surface && args && !paren) x=spine_levels(x,root,env);
    if(!paren && t[root].k==CTOR && !data[t[root].b].ndim) {
        Data *rc=&data[t[root].b];
        if(args!=rc->fields) {
            if(!point) parse_error("constructor arity");
            x=finish_point(x,slots,args,env,0);
        }
    }
    while(take("@")) {
        Id coords=0;
        unsigned n=0;
        do {
        Id r;
        if(is("(")) r=atom(env,d+1);
        else if(is("0") || is("1")) r=node(POINT,number(),0);
        else {
            if(!identifier()) fail("expected dimension name");
            Name key;
            name(key);
            unsigned i=env,skip=name_mark();
            while(i) {
                if(!strcmp(local[i-1],key)) {
                    if(!skip) break;
                    --skip;
                }
                --i;
            }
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
static Id infix_function(const SurfaceFixity *fixity,unsigned env) {
    if(surface) for(unsigned i=env;i;i--)
        if(!strcmp(local[i-1],fixity->name)) return var(env-i);
    if(surface) for(unsigned i=open_alias_count;i;i--)
        if(!strcmp(open_aliases[i-1].alias,fixity->name) && env>=open_aliases[i-1].arity)
            return walk(open_aliases[i-1].term,0,false,env-open_aliases[i-1].arity,0);
    Id found=0;
    bool saw_ctor=false;
    for(unsigned i=count;i;i--) {
        if(strcmp(names[i-1],fixity->name)) continue;
        if(t[globals[i-1]].k==CTOR) {
            if(saw_ctor) fail("ambiguous operator name");
            saw_ctor=true;
            found=globals[i-1];
        } else return globals[i-1];
    }
    if(!found) fail("unknown operator name");
    return found;
}
/* Solve {A : Type l} from an operand whose declared domain is A.
   Only use directly scoped variables and monomorphic closed heads. */
/* Infer product, path and record universes without running the kernel
   under a partially elaborated context. Restore every borrowed slot. */
static Id product_kind(Id x,unsigned env) {
    if(env>=DEPTH) return 0;
    Term e=t[x];
    if(e.k==ROW && !e.a) return node(U,level_const(0),0);
    Id saved=surface_domain[env];
    if(e.k==PATH) {
        surface_domain[env]=node(INTERVAL,0,0);
        Id kind=operand_type(e.a,env+1);
        surface_domain[env]=saved;
        return kind && t[kind].k==U ? kind : 0;
    }
    Id domain=e.k==ROW ? t[e.a].a : e.a;
    if(dom_sort(domain)!=DOM_TERM) return 0;
    Id a=operand_type(domain,env);
    if(!a || t[a].k!=U) return 0;
    surface_domain[env]=domain;
    Id b=operand_type(e.b,env+1);
    surface_domain[env]=saved;
    if(!b || t[b].k!=U) return 0;
    return node(U,level_join(t[a].a,t[b].a),0);
}
static Id operand_type(Id x,unsigned env) {
    Term e=t[x];
    if(e.k==U) return node(U,level_shift(e.a,1),0);
    if(e.k==PI || e.k==PATH || e.k==ROW) return product_kind(x,env);
    if(e.k==LAPPLY) {
        Term f=t[e.a];
        if(f.k!=GLOBAL && f.k!=PARAM && f.k!=SEALED && f.k!=SORT && f.k!=RSORT) return 0;
        Data *decl=&data[f.b];
        unsigned values[FIELDS];
        unsigned n=collect_levels(e.b,values,FIELDS);
        if(n!=decl->nlevel) return 0;
        return subst_levels(f.a,decl->levelatom,values,n,0);
    }
    if(e.k==ASC) return e.a;
    if(e.k==HCOM) return t[e.b].a;
    if(e.k==PROJ) {
        Id ty=operand_type(e.a,env);
        if(!ty) return 0;
        Id row=head(ty,0);
        if(t[row].k==APP || t[row].k==RSORT || t[row].k==LAPPLY)
            row=instantiate_record(row);
        /* Each later field can refer to earlier projections. */
        while(row && t[row].k==ROW && t[row].a) {
            Term field=t[t[row].a];
            if(field.b==e.b) return field.a;
            row=instantiate(t[row].b,node(PROJ,e.a,field.b));
        }
        return 0;
    }
    if(e.k==AT && t[e.b].k!=ENDS) {
        Id ty=operand_type(e.a,env);
        if(!ty) return 0;
        Term path=t[head(ty,0)];
        if(path.k!=PATH) return 0;
        Id res=instantiate(path.a,e.b);
        for(unsigned steps=0;steps<64 && t[res].k==APP && t[t[res].a].k==LAM && (t[t[res].a].a&3u)!=DOM_PROOF;steps++)
            res=instantiate(t[t[res].a].b,t[res].b);
        return res;
    }
    if(e.k==LET && t[e.a].k==ASC && env<DEPTH) {
        Id saved=surface_domain[env];
        surface_domain[env]=t[e.a].a;
        Id ty=operand_type(e.b,env+1);
        surface_domain[env]=saved;
        return ty ? instantiate(ty,e.a) : 0;
    }
    if(e.k==APP) {
        Id args[FIELDS],base,levels_arg;
        unsigned n=appl_args(x,args,FIELDS,&base,&levels_arg);
        /* A boundary in the declaring group still has its uniform
           parameters in scope. Do not synthesize replacements there. */
        if(t[base].k==CTOR && !data[t[base].b].ndim &&
           data[t[data[t[base].b].owner].b].nparam &&
           groups[data[t[base].b].group_id-1].complete) {
            static unsigned nesting;
            if(nesting>=48) return 0;
            ++nesting;
            Id inferred=point_sort(base,args,n,levels_arg,env);
            --nesting;
            return inferred;
        }
        Id ty;
        if(levels_arg) {
            Term f=t[base];
            if(f.k!=GLOBAL && f.k!=PARAM && f.k!=SEALED && f.k!=SORT && f.k!=RSORT) return 0;
            Data *decl=&data[f.b];
            unsigned values[FIELDS];
            unsigned nl=collect_levels(levels_arg,values,FIELDS);
            if(nl!=decl->nlevel) return 0;
            ty=subst_levels(f.a,decl->levelatom,values,nl,0);
        } else ty=operand_type(base,env);
        for(unsigned j=0;j<n;j++) {
            if(!ty) return 0;
            if(t[ty].k!=PI) ty=head(ty,0);
            if(t[ty].k!=PI) return 0;
            ty=instantiate(t[ty].b,args[j]);
        }
        return ty;
    }
    if(e.k==VAR && e.a<env) {
        unsigned slot=env-1-e.a;
        if(surface_domain[slot]) return walk(surface_domain[slot],0,false,env-slot,0);
    }
    if((e.k==GLOBAL || e.k==PARAM || e.k==SEALED || e.k==SORT || e.k==RSORT) && !data[e.b].nlevel)
        return e.a;
    if(e.k==CTOR) {
        Data *owner=&data[t[data[e.b].owner].b];
        if(!owner->nlevel && !owner->nparam) return e.a;
        /* A point constructor inside its own group still shares the
           declaration's uniform slots. Lift across fields and tubes. */
        if(!owner->nlevel && !data[e.b].ndim && owner->group_id &&
           !groups[owner->group_id-1].complete && env>=owner->nparam)
            return walk(e.a,0,false,env-owner->nparam,0);
    }
    return 0;
}
static Id operator_application(Id fn,Id left,Id right,unsigned env) {
    Id orig_fn=fn;
    Term f=t[fn];
    if(f.k==SORT && data[f.b].group_id) {
        Data *s=&data[f.b];
        MutualGroup *g=&groups[s->group_id-1];
        unsigned at=0;
        if(g->complete) fn=uniform_from_operand(fn,fn,s,&at,left,env);
        else {
            if(env<s->nparam) fail("uniform parameter out of scope");
            while(at<s->nparam && g->implicit_param[at]) {
                fn=app(fn,var(env-1-at));
                ++at;
            }
        }
    }
    if((f.k==GLOBAL || f.k==SEALED || f.k==PARAM) && leading_type[f.b]) {
        Id type=operand_type(left,env);
        if(!type) type=operand_type(right,env);
        if(!type) fail("cannot infer operator domain");
        fn=app(infer_call_level(fn,type,env),type);
    } else if(surface && (f.k==GLOBAL || f.k==SEALED || f.k==PARAM) && implicit_prefix[f.b]) {
        Id lty=path_ctor_cube(left),rty=path_ctor_cube(right);
        if(!lty) lty=operand_type(left,env);
        if(!rty) rty=operand_type(right,env);
        Id solved=solve_hidden_block(fn,fn,f.a,implicit_prefix[f.b],lty,rty,env);
        if(solved) fn=solved;
    }
    if(surface && (path_ctor_cube(left) || path_ctor_cube(right))) {
        Id fty=operand_type(fn,env);
        if(fty && t[fty].k==PI) {
            left=eta_path_ctor(left,t[fty].a);
            fty=instantiate(t[fty].b,left);
            if(t[fty].k==PI) right=eta_path_ctor(right,t[fty].a);
        }
    }
    Id applied=app(app(fn,left),right);
    if(surface && fn==orig_fn) applied=spine_levels(applied,orig_fn,env);
    return applied;
}
static Id infix_expression(unsigned env,unsigned d,uint64_t minimum,Name binder) {
    Id left=component(env,d,binder);
    for(;;) {
        int index=surface_fixity(tok);
        if(index<0 || surface_fixities[index].precedence<minimum) break;
        SurfaceFixity fixity=surface_fixities[index];
        next();
        Name right_binder;
        /* Left and non-associative operators can require UINT32_MAX+1. */
        uint64_t next_minimum=(uint64_t)fixity.precedence+(fixity.associativity==2 ? 0u : 1u);
        Id right=infix_expression(env,d+1,next_minimum,right_binder);
        if(fixity.associativity==0) {
            int following=surface_fixity(tok);
            if(following>=0 && surface_fixities[following].precedence==fixity.precedence)
                fail("non-associative operator chain");
        }
        if(matrix_active && !strcmp(fixity.name,matrix_function))
            left=matrix_infix(left,right,env);
        else if(recursive_slots && !recursive_base && !strcmp(fixity.name,recursive_name)) {
            if(recursive_left && moving_index[recursive_left-1])
                fail("infix recursive index");
            if(recursive_left && (t[left].k!=VAR || t[left].a!=env-recursive_left))
                reject_as("NotStructural","recursive prefix changed");
            Id field=recursive_left ? right : left;
            if(t[field].k!=VAR || t[field].a>=env)
                reject_as("NotStructural","recursive call requires an immediate recursive field");
            unsigned slot=env-t[field].a-1;
            if(slot>=recursive_slots || !recursive_slot[slot] || slot+1>=env)
                reject_as("NotStructural","recursive call requires an immediate recursive field");
            check_recursive_capture(slot);
            left=recursive_left ? var(env-slot-2) : app(var(env-slot-2),right);
        } else left=operator_application(infix_function(&fixity,env),left,right,env);
        binder[0]=0;
    }
    return left;
}
static Id expr(unsigned env,unsigned d) {
    step(d);
    if(env>=DEPTH) fail("binder limit");
    if(surface && take("unfold")) {
        Name key;
        name(key);
        unsigned i=0;
        while(i<count && strcmp(names[i],key)) ++i;
        if(i==count || (t[globals[i]].k!=PARAM && t[globals[i]].k!=GLOBAL))
            fail("unsupported local unfolding target");
        need("in");
        return expr(env,d+1);
    }
    if(take("⟨")) {
        unsigned n=env;
        do {
            if(n>=DEPTH) fail("dimension limit");
            if(take("_")) local[n++][0]=0;
            else name(local[n++]);
        } while(!is("⟩"));
        next();
        Id body=expr(n,d+1);
        Id res=node(PLAM,n-env-1,body);
        if(n-env==1 && local[env][0]) { Id lid=intern_label(local[env])+1; if(lid<65536) t[res].hint=(uint16_t)lid; }
        return res;
    }
    if(take("[")) {
        if(take("]")) {
            if(is("→")) fail("invalid cofibration");
            return node(SYS,0,0);
        }
        Id phi=cof_expr(env,d+1);
        if(take("]")) {
            if(take("→")) {
                local[env][0]=0;
                return node(PI,node(PROOF_SORT,phi,0),expr(env+1,d+1));
            }
            return node(PROOF_SORT,phi,0);
        }
        need("↦");
        Id body=expr(env,d+1);
        Id sys=node(SYS,node(ENDS,phi,body),0);
        Id *tail=&t[sys].b;
        while(take("|")) {
            Id p2=cof_expr(env,d+1);
            need("↦");
            Id b2=expr(env,d+1);
            *tail=node(SYS,node(ENDS,p2,b2),0);
            tail=&t[*tail].b;
        }
        need("]");
        if(take("→")) {
            if(env>=DEPTH) fail("context limit");
            local[env][0]=0;
            return node(PI,sys,expr(env+1,d+1));
        }
        return sys;
    }
    if(take("let")) {
        Name binder;
        name(binder);
        Id type=0;
        if(!surface || !is("=")) {
            need(":");
            bool saved_let=in_let_type;
            in_let_type=true;
            type=expr(env,d+1);
            in_let_type=saved_let;
        }
        need("=");
        Id value=expr(env,d+1);
        need("in");
        if(!type) {
            type=operand_type(value,env);
            if(!type) fail_at("CannotInfer",__func__,line,checking,"cannot infer let type");
        }
        strcpy(local[env],binder);
        Id saved=surface_domain[env];
        surface_domain[env]=type;
        Id body=expr(env+1,d+1);
        surface_domain[env]=saved;
        return node(LET,node(ASC,type,value),body);
    }
    if(take("λ")) {
        unsigned n=env;
        unsigned tag[DEPTH];
        Id pf_phi[DEPTH];
        do {
            if(take("[")) {
                if(n>=DEPTH) fail("binder limit");
                pf_phi[n]=cof_expr(n,d+1);
                need("]");
                tag[n]=DOM_PROOF;
                strcpy(local[n++],"*");
                continue;
            }
            bool group=take("(");
            if(group && is(":")) parse_error("empty binder group");
            unsigned start=n;
            do {
                if(n>=DEPTH) fail("binder limit");
                tag[n]=DOM_TERM;
                pf_phi[n]=0;
                if(take("_")) local[n++][0]=0;
                else name(local[n++]);
                if(is("@")) parse_error("mark on binder");
            } while(group && !is(":"));
            if(group) {
                need(":");
                if(take("𝕀")) { for(unsigned j=start;j<n;j++) tag[j]=DOM_DIM; }
                else if(take("𝔽")) { for(unsigned j=start;j<n;j++) tag[j]=DOM_COF; }
                else if(take("[")) {
                    Id p=cof_expr(start,d+1);
                    need("]");
                    for(unsigned j=start;j<n;j++) { tag[j]=DOM_PROOF; pf_phi[j]=p; }
                } else fail("unexpected token");
                need(")");
            }
        } while(!is("."));
        if(*pos!=' ') parse_error("missing space after binder");
        next();
        Id body=expr(n,d+1);
        while(n>env) {
            --n;
            Id hint=local[n][0] ? intern_label(local[n])+1 : 0;
            if(tag[n]==DOM_PROOF) body=node(LAM,4*hint+DOM_PROOF,node(ENDS,pf_phi[n],body));
            else body=node(LAM,4*hint+tag[n],body);
        }
        return body;
    }
    if((surface && is("{")) || (is("(") && !named_component(false))) {
        bool implicit=is("{");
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
            need(implicit ? "}" : ")");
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
                if(is("[")) {
                    /* chained proof binder: (α : 𝔽) [α] → K */
                } else {
                    bool braces=surface && is("{");
                    need(braces ? "{" : "(");
                    if(!identifier()) fail("missing arrow");
                    while(identifier()) next();
                    if(!is(":")) fail("missing arrow");
                    pos=again;
                    strcpy(tok,braces ? "{" : "(");
                }
            }
            unsigned outer_path=path_env,outer_width=path_width;
            bool dimension=surface && !implicit && t[domain].k==INTERVAL && local[env][0];
            if(dimension) { path_env=env+width; path_width=width; }
            if(surface) for(unsigned j=0;j<width;j++)
                surface_domain[env+j]=j ? walk(domain,0,false,j,0) : domain;
            Id body=expr(env+width,d+1);
            if(surface) for(unsigned j=0;j<width;j++) surface_domain[env+j]=0;
            path_env=outer_path;
            path_width=outer_width;
            if(dimension && is("[") && !constructor_result(body))
                return width==1 ? surface_path(body,env+1,d) : surface_cube(body,env+width,width,d);
            while(width) {
                --width;
                Id p=pi(width ? walk(domain,0,false,width,0) : domain,body);
                if(implicit && reading_signature) {
                    if(implicit_count>=DEPTH) fail("implicit binder limit");
                    implicit_pis[implicit_count++]=p;
                }
                if(local[env+width][0]) t[p].hint=(uint16_t)(intern_label(local[env+width])+1);
                body=p;
            }
            return body;
        }
        pos=saved;
        strcpy(tok,implicit ? "{" : "(");
    }
    Name binder;
    Id x=infix_expression(env,d,0,binder);
    if(!in_let_type && (is("=") || is("∧") || is("∨"))) {
        if(take("=")) x=node(COF_EQ,x,atom(env,d+1));
        while(take("∧")) x=node(COF_AND,x,cof_atom(env,d+1));
        while(take("∨")) x=node(COF_OR,x,cof_and(env,d+1));
        return x;
    }
    if(is("×")) x=product(env,d+1,x,binder);
    if(take("→")) {
        local[env][0]=0;
        return node(PI,x,expr(env+1,d+1));
    }
    return x;
}
#include "layout.h"
#include "declarations.h"
#include "normal.h"
#include "surface.h"
#include "block.h"
static void init_prim(void) {
    prim_label_0=intern_label("0");
    prim_label_1=intern_label("1");
    prim_atom=fresh_level_atom();
    Id Ua=node(U,level_var(prim_atom),0);
    /* Fiber {a} : (A B : Type a) -> (A -> B) -> B -> Type a */
    Id f_ty=pi(Ua,pi(Ua,pi(pi(var(1),var(1)),pi(var(1),Ua))));
    Id f_row=node(ROW,node(FIELD,var(3),prim_label_0),
        node(ROW,node(FIELD,node(PATH,var(4),node(ENDS,app(var(2),var(0)),var(1))),prim_label_1),
        node(ROW,0,0)));
    Id f_body=node(LAM,0,node(LAM,0,node(LAM,0,node(LAM,0,f_row))));
    data[PRIM_FIBER_IDX].nlevel=1;
    data[PRIM_FIBER_IDX].levelatom[0]=prim_atom;
    global_body[PRIM_FIBER_IDX]=f_body;
    globals[PRIM_FIBER_IDX]=node(GLOBAL,f_ty,PRIM_FIBER_IDX);
    /* IsContr {a} : (C : Type a) -> Type a */
    Id ic_ty=pi(Ua,Ua);
    Id ic_row=node(ROW,node(FIELD,var(0),prim_label_0),
        node(ROW,node(FIELD,pi(var(1),node(PATH,var(3),node(ENDS,var(0),var(1)))),prim_label_1),
        node(ROW,0,0)));
    Id ic_body=node(LAM,0,ic_row);
    data[PRIM_ISCONTR_IDX].nlevel=1;
    data[PRIM_ISCONTR_IDX].levelatom[0]=prim_atom;
    global_body[PRIM_ISCONTR_IDX]=ic_body;
    globals[PRIM_ISCONTR_IDX]=node(GLOBAL,ic_ty,PRIM_ISCONTR_IDX);
    /* Equiv {a} : (A B : Type a) -> Type a */
    Id eq_ty=pi(Ua,pi(Ua,Ua));
    Id ic_app=node(LAPPLY,globals[PRIM_ISCONTR_IDX],node(ENDS,node(LEVEL,level_var(prim_atom),0),0));
    Id fib_app=node(LAPPLY,globals[PRIM_FIBER_IDX],node(ENDS,node(LEVEL,level_var(prim_atom),0),0));
    Id eq_row=node(ROW,node(FIELD,pi(var(1),var(1)),prim_label_0),
        node(ROW,node(FIELD,pi(var(1),app(ic_app,app(app(app(app(fib_app,var(3)),var(2)),var(1)),var(0)))),prim_label_1),
        node(ROW,0,0)));
    Id eq_body=node(LAM,0,node(LAM,0,eq_row));
    data[PRIM_EQUIV_IDX].nlevel=1;
    data[PRIM_EQUIV_IDX].levelatom[0]=prim_atom;
    global_body[PRIM_EQUIV_IDX]=eq_body;
    globals[PRIM_EQUIV_IDX]=node(GLOBAL,eq_ty,PRIM_EQUIV_IDX);
}
/* Check the surface imports as ordinary core declarations. In
   particular refl is an indexed constructor, never a trusted axiom.
   Argument order follows AnTT Prim (Apache-2.0, Anthropic PBC). */
static const char surface_prelude[]=
    "data Id {l} (A : Type l) (a : A) : A → Type l where\n"
    "  refl : Id {l} A a a\n"
    "J {l k} : (A : Type l) (a : A) (P : (b : A) → Id {l} A a b → Type k) → P a refl → (b : A) (p : Id {l} A a b) → P b p\n"
    "J A a P d b p = elim Id {l, k} A a P d b p\n"
    "tr {l k} : (A : Type l) (a : A) (P : A → Type k) (b : A) → Id {l} A a b → P b → P a\n"
    "tr A a P b e = J {l, k} A a (λ y q. P y → P a) (λ x. x) b e\n"
    "record Unit {l} : Type l where\n"
    "tt {l} : Unit {l}\n"
    "tt = record {}\n"
    "Path {l} : (A : Type l) → A → A → Type l\n"
    "Path A a b = Path A a b\n"
    "IsProp {l} : Type l → Type l\n"
    "IsProp A = (x y : A) → Path A x y\n"
    "IsSet {l} : Type l → Type l\n"
    "IsSet A = (x y : A) → IsProp {l} (Path A x y)\n";
static void open_declaration(void) {
    for(unsigned j=0;j<module_arity;j++) {
        strcpy(local[j],module_names[j]);
        surface_domain[j]=module_types[j];
    }
    Id target=atom(module_arity,0);
    Id ty=operand_type(target,module_arity);
    for(unsigned j=0;j<module_arity;j++) surface_domain[j]=0;
    if(!ty) fail_at("CannotInfer",__func__,line,checking,"cannot infer opened record");
    Id rhead=head(ty,0),root=rhead;
    while(t[root].k==APP || t[root].k==LAPPLY) root=t[root].a;
    if(t[root].k!=RSORT) fail("expected record value");
    Data *s=&data[t[root].b];
    need("use");
    unsigned start_opens=open_alias_count,start_fix=surface_fixity_count;
    unsigned block_first=module_depth ? modules[module_depth-1].first : prelude_count;
    unsigned block_opens=module_depth ? modules[module_depth-1].opens : 0;
    Name first_alias={0};
    do {
        Name field,alias;
        name(field);
        strcpy(alias,field);
        if(take("as")) name(alias);
        if(!first_alias[0]) strcpy(first_alias,alias);
        for(unsigned j=0;j<module_arity;j++) if(!strcmp(module_names[j],alias)) {
            open_alias_count=start_opens;
            surface_fixity_count=start_fix;
            checking=first_alias;
            reject_as("Scope","opened name shadowed by variable in scope");
        }
        for(unsigned j=block_first;j<count;j++) if(!strcmp(names[j],alias)) {
            open_alias_count=start_opens;
            surface_fixity_count=start_fix;
            checking=first_alias;
            reject_as("Scope","opened name clashes with declaration in block");
        }
        for(unsigned j=block_opens;j<open_alias_count;j++) if(!strcmp(open_aliases[j].alias,alias)) {
            open_alias_count=start_opens;
            surface_fixity_count=start_fix;
            checking=first_alias;
            reject_as("Scope","duplicate opened name in block");
        }
        Id label=intern_label(field);
        unsigned fi=0;
        while(fi<s->fields && s->reclabel[fi]!=label) ++fi;
        if(fi==s->fields) fail("unknown record field");
        if(open_alias_count>=sizeof open_aliases/sizeof open_aliases[0])
            fail("open alias limit");
        OpenAlias *oa=&open_aliases[open_alias_count++];
        oa->arity=module_arity;
        strcpy(oa->alias,alias);
        oa->term=node(PROJ,target,label);
        for(unsigned k=0;k<record_fixity_count;k++) {
            if(record_fixities[k].rec_def!=t[root].b) continue;
            if(strcmp(record_fixities[k].fix.name,field)) continue;
            if(surface_fixity(record_fixities[k].fix.token)>=0) continue;
            if(surface_fixity_count>=sizeof surface_fixities/sizeof surface_fixities[0])
                fail("fixity limit");
            SurfaceFixity entry=record_fixities[k].fix;
            strcpy(entry.name,alias);
            surface_fixities[surface_fixity_count++]=entry;
        }
    } while(take(","));
    if(tok[0]) parse_error("extra open input");
}
int main(int argc,char **argv) {
    if(argc>1 && !strcmp(argv[1],"--diagnostic-tsv")) {
        diagnostic_tsv=true;
        --argc;
        ++argv;
    }
    surface=argc>1 && !strcmp(argv[1],"--surface");
    surface_diagnostics=surface;
    if(surface) { --argc; ++argv; }
    bool stats=argc>1 && !strcmp(argv[1],"--stats");
    if(stats) { --argc; ++argv; }
    bool open=argc==2 && !strcmp(argv[1],"--allow-axioms");
    bool nf=argc==3 && !strcmp(argv[1],"--nf");
    if(argc!=1 && !open && (!nf || stats)) fail("usage: cedar [--diagnostic-tsv] [--surface] [--stats [--allow-axioms] | --allow-axioms | --nf name]");
    nondim_id=node(PRETYPE,0,0);
    init_prim();
    if(surface) {
        prelude_source=surface_prelude;
        surface=false;
    }
    bool more=read_line();
    while(more || prelude_source) {
        if(!more) {
            prelude_source=NULL;
            prelude_count=count;
            surface=true;
            line=start=physical=0;
            checking="";
            more=read_line();
            continue;
        }
        /* Lookahead can leave a module while checking the preceding
           member. Restore the active universe scope at dispatch. */
        lvlcount=module_depth ? modules[module_depth-1].levels : 0;
        fuel=STEP_LIMIT;
        cof_used=0;
        cof_init(&cur_cof,0);
        if(buf[0]==' ') parse_error("unexpected indentation");
        checking="";
        if(surface && take("mod")) {
            module_header();
            more=read_line();
            if(more) module_unfolding();
            continue;
        }
        if(surface) (void)take("pub");
        if(module_depth && (is("infixl") || is("infixr") || is("infix")))
            fail("unsupported module fixity");
        if(surface && (is("infixl") || is("infixr") || is("infix"))) {
            surface_fixity_declaration();
            more=read_line();
            continue;
        }
        if(surface && take("open")) {
            open_declaration();
            more=read_line();
            continue;
        }
        if(take("data")) { more=datatype(); continue; }
        if(take("record")) { more=record_decl(); continue; }
        bool transparent=surface && take("abbrev");
        if(surface && take("mutual")) {
            function_block(transparent);
            more=read_line();
            continue;
        }
        if(surface && (is("unfolding") || is("unfoldable") || is("instance")))
            fail("unsupported surface declaration");
        if(!surface && take("symbol")) {
            if(sym_count>=MAX_SYMS) fail("symbol limit");
            unsigned id=sym_count;
            char *sname=sym_names[id];
            sym_name(sname);
            checking=sname;
            for(unsigned i=0;i<sym_count;i++) if(!strcmp(sym_names[i],sname)) fail("duplicate definition");
            for(unsigned i=0;i<count;i++) if(!strcmp(names[i],sname)) fail("duplicate definition");
            Id bound=node(COF_TOP,0,0);
            if(take("≤")) {
                bound=cof_expr(0,0);
                if(!is_seal_cof(bound)) fail("invalid seal");
            }
            if(tok[0]) fail("extra signature input");
            /* Publish only after checking the bound against earlier symbols. */
            sym_closure[id][id>>6] |= (1ULL<<(id&63));
            add_sym_bound(id,bound);
            ++sym_count;
            more=read_line();
            continue;
        }
        bool is_sealed=!surface && take("sealed");
        bool axiom=!transparent && !is_sealed && take("axiom");
        if(axiom && !open) fail("assumptions disabled");
        if(!axiom && !is_sealed && count && is(names[count-1]) &&
           (t[globals[count-1]].k==PARAM || t[globals[count-1]].k==SEALED)) {
            const char *after=pos;
            while(*after==' ') ++after;
            if(*after=='=') parse_error("equation after bodyless declaration");
        }
        fresh_name();
        for(unsigned i=0;i<sym_count;i++) if(!strcmp(sym_names[i],names[count])) fail("duplicate definition");
        checking=names[count];
        unsigned savedLvl=0;
        level_binders(&data[count],&savedLvl);
        need(":");
        implicit_count=0;
        reading_signature=surface;
        unsigned captured=module_arity,scope_depth=module_depth;
        for(unsigned j=0;j<captured;j++) {
            strcpy(local[j],module_names[j]);
            surface_domain[j]=module_types[j];
        }
        Id type=expr(captured,0);
        for(unsigned j=captured;j;j--) {
            type=pi(module_types[j-1],type);
            if(module_hidden[j-1]) {
                if(implicit_count>=DEPTH) fail("implicit binder limit");
                implicit_pis[implicit_count++]=type;
                t[type].hint=(uint16_t)(intern_label(module_names[j-1])+1);
            }
            surface_domain[j-1]=0;
        }
        reading_signature=false;
        if(surface) {
            implicit_mask[count]=0;
            unsigned offset=0;
            for(Id p=type;t[p].k==PI;p=t[p].b,++offset)
                if(implicit_pi(p) && offset<64) implicit_mask[count]|=1ULL<<offset;
            for(Id p=type;t[p].k==PI && implicit_pi(p);p=t[p].b)
                ++implicit_prefix[count];
        }
        if(surface && !implicit_prefix[count]) {
            unsigned offset=0;
            for(Id p=type;t[p].k==PI;p=t[p].b,++offset) {
                if(implicit_pi(p)) { middle_implicit[count]=offset; break; }
            }
        }
        if(surface && implicit_pi(type) && t[t[type].a].k==U) {
            Id rest=t[type].b;
            leading_type[count]=t[rest].k==PI && !implicit_pi(rest) &&
                t[t[rest].a].k==VAR && t[t[rest].a].a==0;
        }
        if(tok[0]) fail("extra signature input");
        Id mark=used;
        if(is_sealed) {
            if(t[type].k!=SUB || !is_seal_cof(t[t[type].b].a)) fail("invalid seal");
            formation(type,0,0);
            used=mark;
            sealed_phi[count]=t[t[type].b].a;
            global_body[count]=t[t[type].b].b;
            globals[count]=node(SEALED,t[type].a,count);
            ++count;
            lvlcount=savedLvl;
            more=read_line();
            continue;
        }
        unsigned sort_level=formation(type,0,0);
        if(surface && axiom && sort_level==LARGE)
            fail_at("ExpectedType",__func__,line,checking,"axiom requires a type in a universe");
        used=mark;
        if(axiom) {
            fprintf(stderr,"assumption %s at line %u\n",names[count],line);
            globals[count]=node(PARAM,type,count);
            ++count;
            ++assumptions;
            lvlcount=savedLvl;
            more=read_line();
            continue;
        }
        if(!read_line() || buf[0]==' ') parse_error("missing definition");
        Id guard=surface ? surface_guard(transparent) : 0;
        if(scope_depth!=module_depth) parse_error("equation outside module");
        bool infix_lhs=surface && surface_fixity_for_name(names[count])>=0 && !is(names[count]);
        if(!infix_lhs) {
            Name defn;
            name(defn);
            if(strcmp(defn,names[count])) fail("unexpected token");
        }
        surface_infix_lhs=infix_lhs;
        Id body;
        if(surface) body=surface_clause(type);
        else {
            unsigned n=0;
            while(!is("=")) {
                if(n>=DEPTH) fail("parameter limit");
                name(local[n++]);
            }
            need("=");
            body=expr(n,0);
            if(tok[0]) fail("extra body input");
            while(n) { --n; body=node(LAM,4*(intern_label(local[n])+1),body); }
        }
        surface_infix_lhs=false;
        mark=used;
        check(body,type,0,0);
        used=mark;
        global_body[count]=body;
        sealed_phi[count]=guard;
        globals[count]=node(guard ? SEALED : GLOBAL,type,count);
        ++count;
        lvlcount=savedLvl;
        more=read_line();
    }
    if(count==prelude_count) fail("empty module");
    if(nf) { print_nf(argv[2]); return 0; }
    if(stats)
        fprintf(stderr,"@stats\t%u\t%u\t%" PRIu64 "\t%u\t%u\t%" PRIu64 "\n",
                used,metrics.peak_nodes,metrics.allocations,metrics.peak_cof,
                metrics.depth,metrics.steps);
    if(assumptions) printf("Conditional on %u assumptions. ",assumptions);
    printf("Checked %u definitions, %u retained nodes\n",count-prelude_count,used);
    return 0;
}
