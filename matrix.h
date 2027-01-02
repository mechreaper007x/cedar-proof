/* Multi-column clauses. Patterns are stored separately from the
   checked terms. A branch expands one column into constructor fields.
   Only a kernel-supplied induction hypothesis can implement a call. */
enum { MATRIX_ARGS=32, MATRIX_ROWS=128, MATRIX_COLUMNS=192,
       MATRIX_PATTERNS=8192, MATRIX_DEPTH=40 };
typedef struct {
    Name name;
    unsigned child,next;
    bool ctor,tuple;
} MatchPattern;
typedef struct {
    unsigned patterns[MATRIX_ARGS],line,offset;
    bool used;
} MatchRow;
typedef struct {
    unsigned slot,parent,first,ctor,tuple;
    Id refined;
    unsigned scope;
    bool split,fixed;
} MatchColumn;
typedef struct {
    unsigned size,field[MATRIX_COLUMNS],suffix[MATRIX_COLUMNS];
    Id label[MATRIX_COLUMNS],function[MATRIX_COLUMNS];
    unsigned ctor[MATRIX_COLUMNS],width[MATRIX_COLUMNS];
} MemoPlan;
static MemoPlan memo_plans[MATRIX_DEPTH];
typedef struct {
    MemoPlan *plan;
    unsigned column,child,slot,ngen,gen[MATRIX_ARGS];
    unsigned moving[MATRIX_ARGS];
} MatchHyp;
typedef struct {
    MatchColumn col[MATRIX_COLUMNS];
    MatchHyp ih[MATRIX_COLUMNS];
    unsigned rows[MATRIX_ROWS],nr,nc,nh;
} MatchState;
static MatchPattern mp[MATRIX_PATTERNS];
static MatchRow mr[MATRIX_ROWS];
static MatchState branches[MATRIX_DEPTH+1],*leaf;
static unsigned num_patterns,num_rows,columns;
static char bodies[LINE*8];
static Id matrix_result,matrix_line_orig,matrix_domain[MATRIX_ARGS],matrix_binder[MATRIX_ARGS];
static bool matrix_hidden;
static uint32_t matrix_dependencies[MATRIX_ARGS];
static int matrix_operator;
static unsigned matrix_start;
static size_t matrix_indent;

/* Determine which arguments are fixed by a dependent telescope. */
static bool matrix_independent(Id type,unsigned n) {
    if(n>MATRIX_ARGS) return false;
    /* An unknown scope bound can be a closed level application or
       record. Ask the binder-aware traversal before rejecting it. */
    if(!n || !t[type].bound) return true;
    Id arguments[MATRIX_ARGS];
    for(unsigned i=0;i<n;i++) arguments[i]=i;
    return !scan_vars_set(type,0,arguments,n,0);
}
/* Keep leading implicit binders as columns when a later non-data
   argument depends on one, so recursive calls must determine it
   instead of silently reusing the outer clause's value. */
static bool hidden_in_non_data(Id sig,unsigned base) {
    for(unsigned i=0;i<base && t[sig].k==PI;i++) sig=t[sig].b;
    unsigned lead=0;
    Id p=sig;
    for(;t[p].k==PI && implicit_pi(p);p=t[p].b) ++lead;
    if(!lead) return false;
    for(unsigned col=lead;t[p].k==PI;p=t[p].b,++col) {
        Id dom=t[p].a,root=dom;
        while(t[root].k==APP || t[root].k==LAPPLY) root=t[root].a;
        if(t[root].k==SORT && data[t[root].b].nparam) {
            Id args[2*FIELDS],r2;
            unsigned n=appl_args(dom,args,2*FIELDS,&r2,NULL);
            bool plain=true;
            for(unsigned k=0;k<n;k++) if(t[args[k]].k!=VAR) { plain=false; break; }
            if(plain) continue;
        }
        for(unsigned i=0;i<lead;i++) {
            Id db=col-1-i;
            if(scan_vars_set(dom,0,&db,1,0)) return true;
        }
    }
    return false;
}
static bool matrix_signature(Id sig,unsigned base) {
    /* Module variables, enclosing locals, and omitted leading implicits
       are fixed. Dependence on these is allowed throughout the tree. */
    /* Omitted index variables may have to move with the subject.
       Retain them as columns, including those preceding the first
       visible argument, if a family in this telescope has indices. */
    if(matrix_operator<0 && !matrix_hidden) {
        for(Id p=sig;t[p].k==PI;p=t[p].b) {
            Id x=t[p].a;
            while(t[x].k==APP || t[x].k==LAPPLY) x=t[x].a;
            if(t[x].k==SORT && data[t[x].b].nindex) matrix_hidden=true;
        }
        if(!matrix_hidden && hidden_in_non_data(sig,base)) matrix_hidden=true;
    }
    matrix_start=base;
    while(t[sig].k==PI && (matrix_start<module_arity || (!matrix_hidden && implicit_pi(sig)))) {
        if(matrix_start>=DEPTH || dom_sort(t[sig].a)!=DOM_TERM) return false;
        ++matrix_start;
        sig=t[sig].b;
    }
    columns=0;
    for(;t[sig].k==PI;sig=t[sig].b) {
        if(columns==MATRIX_ARGS || dom_sort(t[sig].a)!=DOM_TERM) return false;
        matrix_binder[columns]=sig;
        Id dom=t[sig].a;
        uint32_t deps=0;
        if(!matrix_independent(dom,columns)) for(unsigned i=0;i<columns;i++) {
            Id db=columns-1-i;
            if(scan_vars_set(dom,0,&db,1,0))
                deps|=(UINT32_C(1)<<i)|matrix_dependencies[i];
        }
        matrix_domain[columns]=dom;
        matrix_dependencies[columns++]=deps;
    }
    matrix_result=sig;
    return columns && matrix_start+columns<DEPTH;
}

static unsigned ctor_named(const char *key) {
    for(unsigned i=count;i;i--) {
        if(strcmp(names[i-1],key)) continue;
        return t[globals[i-1]].k==CTOR ? i : 0;
    }
    return 0;
}

/* Count constructors only on an equation of this function. Leave
   lookahead, the current token and the physical input line untouched. */
static int matrix_line(char *text) {
    if(!*text || strspn(text," ")!=matrix_indent) return -1;
    Name saved;
    strcpy(saved,tok);
    char *p=pos;
    pos=text;
    next();
    int ct=0;
    bool found=false,tuple=false,hidden_ctor=false;
    if(matrix_operator<0) {
        if(!is(matrix_function)) goto done;
        next();
        if(is(":")) goto done;
        found=true;
    }
    unsigned braces=0,parens=0;
    while(tok[0] && (braces || !is("="))) {
        if(is(":")) { found=false; break; }
        if(is("(")) ++parens;
        if(is(")") && parens) --parens;
        if(is("{")) {
            if(!parens) matrix_hidden=true;
            ++braces;
        }
        if(is("}") && braces) --braces;
        if(is(",")) tuple=true;
        int op=surface_fixity(tok);
        if(op>=0 && op==matrix_operator) found=true;
        else if(ctor_named(op<0 ? tok : surface_fixities[op].name)) {
            ++ct;
            hidden_ctor|=braces!=0;
        }
        next();
    }
done:
    if(!is("=")) found=false;
    pos=p;
    strcpy(tok,saved);
    return !found ? -1 : (tuple || hidden_ctor) ? MATRIX_PATTERNS : ct;
}

static unsigned new_pattern(const char *key) {
    if(num_patterns==MATRIX_PATTERNS) fail("pattern limit");
    unsigned p=num_patterns++;
    mp[p]=(MatchPattern){0};
    strcpy(mp[p].name,key);
    mp[p].ctor=ctor_named(key)!=0;
    return p;
}
static unsigned operator_pattern(unsigned depth,uint64_t minimum);
static unsigned read_pattern(unsigned depth,bool fields) {
    if(depth>=MATRIX_DEPTH) fail("pattern depth limit");
    if(take("(")) {
        unsigned left=operator_pattern(depth+1,0);
        if(is(",")) {
            unsigned p=new_pattern("");
            mp[p].tuple=mp[p].ctor=true;
            mp[p].child=left;
            unsigned last=left;
            while(take(",")) {
                unsigned next=operator_pattern(depth+1,0);
                mp[last].next=next;
                last=next;
            }
            left=p;
        }
        need(")");
        return left;
    }
    Name key;
    name(key);
    unsigned p=new_pattern(key);
    if(mp[p].ctor) {
        unsigned index=ctor_named(key)-1;
        Data *c=&data[index];
        unsigned *tail=&mp[p].child;
        for(unsigned j=0;j<c->fields;j++) {
            if(c->hidden[j]) {
                if(fields && enter_hidden_field(globals[index],j)) {
                    *tail=operator_pattern(depth+1,0);
                    need("}");
                } else *tail=new_pattern("_");
            } else {
                if(!fields) break;
                *tail=read_pattern(depth+1,false);
            }
            tail=&mp[*tail].next;
        }
    }
    return p;
}
static unsigned operator_pattern(unsigned depth,uint64_t minimum) {
    unsigned left=read_pattern(depth,true);
    for(;;) {
        int index=surface_fixity(tok);
        if(index<0 || index==matrix_operator || surface_fixities[index].precedence<minimum)
            return left;
        SurfaceFixity op=surface_fixities[index];
        unsigned p=new_pattern(op.name);
        if(!mp[p].ctor) fail("expected constructor operator");
        next();
        uint64_t limit=(uint64_t)op.precedence+(op.associativity!=2);
        unsigned right=operator_pattern(depth+1,limit);
        Data *c=&data[ctor_named(op.name)-1];
        unsigned *tail=&mp[p].child,visible=0;
        for(unsigned j=0;j<c->fields;j++) {
            if(c->hidden[j]) *tail=new_pattern("_");
            else if(++visible==1) *tail=left;
            else if(visible==2) *tail=right;
            else fail("constructor operator arity");
            tail=&mp[*tail].next;
        }
        if(visible!=2) fail("constructor operator arity");
        if(!op.associativity) {
            int next_op=surface_fixity(tok);
            if(next_op>=0 && surface_fixities[next_op].precedence==op.precedence)
                fail("non-associative pattern chain");
        }
        left=p;
    }
}
static size_t used_bytes;
static void start_patterns(void) {
    num_patterns=1;
    num_rows=0;
    used_bytes=0;
}
static void read_matrix(bool partial) {
    unsigned begin=num_rows;
    do {
        if(num_rows==MATRIX_ROWS) fail("clause limit");
        if(num_rows>begin) {
            unsigned scope=module_depth;
            if(!read_line() || module_depth!=scope) fail("missing clause");
            if(matrix_operator<0) need(matrix_function);
        }
        MatchRow *row=&mr[num_rows++];
        row->used=false;
        row->line=line;
        for(unsigned j=0;j<columns;j++) {
            /* Remaining arrows can be implemented by the RHS itself.
               Keep that whole telescope as the motive's result. */
            if(partial && num_rows==begin+1 && j && is("=")) {
                matrix_result=matrix_binder[j];
                columns=j;
                break;
            }
            if(matrix_operator>=0 && j==1) need(surface_fixities[matrix_operator].token);
            Id binder=matrix_binder[j];
            if(omitted_pattern(binder)) row->patterns[j]=new_pattern("_");
            else if(implicit_pi(binder)) {
                need("{");
                Name key;
                if(argument_name(key) && !binder_named(binder,0,key))
                    fail("implicit argument name mismatch");
                row->patterns[j]=operator_pattern(0,0);
                need("}");
            } else row->patterns[j]=matrix_operator>=0 ? operator_pattern(0,0) : read_pattern(0,false);
        }
        if(!is("=")) parse_error("expected clause body");
        size_t len=strlen(pos)+1;
        if(len>sizeof bodies-used_bytes) fail("clause text limit");
        row->offset=(unsigned)used_bytes;
        memcpy(bodies+used_bytes,pos,len);
        used_bytes+=len;
    } while(pending_depth==module_depth && matrix_line(pending)>=0);
}

/* Column indices are stable down the tree. A variable at an ancestor
   covers every descendant and contributes no field pattern. */
static unsigned column_pattern(const MatchState *st,unsigned row,unsigned col) {
    if(col<columns) return mr[row].patterns[col];
    unsigned parent=st->col[col].parent;
    unsigned p=column_pattern(st,row,parent);
    if(!mp[p].ctor) return 0;
    p=mp[p].child;
    for(unsigned j=st->col[parent].first;j<col && p;j++) p=mp[p].next;
    return p;
}
/* A bounded course-of-values motive is a tuple. Component zero
   computes the answer. For each additional path i :: ps, its value
   is the field i induction hypothesis projected at ps. A constructor
   without such a child uses its own answer as padding. The lookup
   below only exposes paths witnessed by the branch's actual patterns.
   This uses ordinary records and the existing data eliminator. */
static unsigned function_width(Id type) {
    unsigned n=0;
    while(t[type].k==PI) { ++n; type=t[type].b; }
    return n;
}
static void memo_path(MemoPlan *plan,unsigned *path,unsigned n) {
    unsigned suffix=0;
    while(n) {
        unsigned step=path[--n],ctor=step/FIELDS,field=step%FIELDS,j=1;
        while(j<plan->size && (plan->ctor[j]!=ctor ||
              plan->field[j]!=field || plan->suffix[j]!=suffix)) ++j;
        if(j==plan->size) {
            if(j>=MATRIX_COLUMNS) fail("course of values limit");
            plan->ctor[j]=ctor;
            plan->field[j]=field;
            plan->suffix[j]=suffix;
            plan->function[j]=suffix ? plan->function[suffix] : data[ctor].domain[field];
            plan->width[j]=function_width(plan->function[j]);
            ++plan->size;
        }
        suffix=j;
    }
}
static void collect_paths(MemoPlan *plan,MutualGroup *g,unsigned p,
                          unsigned *path,unsigned depth) {
    if(!mp[p].ctor) return;
    if(depth>=MATRIX_DEPTH) fail("pattern depth limit");
    unsigned ci=0;
    while(ci<g->nctors && strcmp(mp[p].name,names[g->ctors[ci]])) ++ci;
    if(ci==g->nctors) fail("wrong recursive constructor");
    Data *c=&data[g->ctors[ci]];
    unsigned arg=mp[p].child;
    for(unsigned i=0;i<c->fields && arg;i++,arg=mp[arg].next) {
        unsigned rec=rec_field_group(c->domain[i],g,NULL,NULL);
        if(!rec) continue;
        /* A shared component can bind a function's own arguments,
           but cannot depend on other fields of just one constructor. */
        if(rec>1 && (t[c->domain[i]].bound || rec>FIELDS)) continue;
        /* The first step is the hypothesis's own subject. */
        if(depth) {
            path[depth-1]=g->ctors[ci]*FIELDS+i;
            memo_path(plan,path,depth);
        }
        if(rec==1) collect_paths(plan,g,arg,path,depth+1);
    }
}
static void plan_paths(MemoPlan *plan,MatchState *st,unsigned col,MutualGroup *g) {
    plan->size=1;
    if(!is_plain_group(g) || (col>=columns && !st->col[st->col[col].parent].tuple)) return;
    unsigned path[MATRIX_DEPTH];
    for(unsigned j=0;j<st->nr;j++)
        collect_paths(plan,g,column_pattern(st,st->rows[j],col),path,0);
    if(plan->size>1) {
        for(unsigned j=0;j<plan->size;j++) {
            char label_text[16];
            snprintf(label_text,sizeof label_text,"%u",j);
            plan->label[j]=intern_label(label_text);
        }
    }
}
static Id memo_type(MemoPlan *plan,Id codomain) {
    if(plan->size==1) return codomain;
    Id row=node(ROW,0,0);
    for(unsigned i=plan->size;i;i--) {
        unsigned j=i-1,k=plan->width[j];
        Id ty=walk(codomain,0,false,j+k,0);
        if(k) {
            Id telescope=plan->function[j],domains[FIELDS];
            if(k>FIELDS) fail("memo field arity");
            for(unsigned p=0;p<k;p++) {
                domains[p]=t[telescope].a;
                telescope=t[telescope].b;
            }
            while(k) { --k; ty=pi(domains[k],ty); }
        }
        row=node(ROW,node(FIELD,ty,plan->label[j]),row);
    }
    return row;
}
static Id memo_value(MemoPlan *plan,Id answer,unsigned *ih,unsigned env,unsigned ctor) {
    if(plan->size==1) return answer;
    Id rec=node(REC,0,0);
    for(unsigned i=plan->size;i;i--) {
        unsigned j=i-1;
        Id value=answer;
        if(j && plan->ctor[j]==ctor && ih[plan->field[j]]) {
            unsigned slot=ih[plan->field[j]]-1;
            unsigned k=plan->suffix[j] ? 0 : plan->width[j];
            Id child=var(env+k-1-slot);
            for(unsigned p=k;p;p--) child=app(child,var(p-1));
            value=node(PROJ,child,plan->label[plan->suffix[j]]);
            while(k) { --k; value=node(LAM,0,value); }
        } else if(j && plan->width[j]) {
            unsigned k=plan->width[j];
            value=walk(value,0,false,k,0);
            while(k) { --k; value=node(LAM,0,value); }
        }
        rec=node(REC,node(FIELD,value,plan->label[j]),rec);
    }
    return rec;
}
static unsigned memo_descendant(const MatchState *st,const MatchHyp *h,unsigned j) {
    unsigned col=h->child;
    while(j) {
        MatchColumn current=st->col[col];
        if(!current.split) return MATRIX_COLUMNS;
        unsigned field=h->plan->field[j];
        Data *c=&data[current.ctor];
        if(h->plan->ctor[j]!=current.ctor || field>=c->fields ||
           !rec_field_group(c->domain[field],&groups[c->group_id-1],NULL,NULL))
            return MATRIX_COLUMNS;
        col=current.first+field;
        j=h->plan->suffix[j];
    }
    return col;
}
/* Find a column whose recursive field is passed by every call.
   This affects split order only. Hypothesis lookup at the leaf
   still compares every kept argument and checks structural descent. */
static bool named_descendant(unsigned p,const char *key) {
    if(!mp[p].ctor) return false;
    unsigned ref=ctor_named(mp[p].name);
    if(!ref) return false;
    Data *c=&data[ref-1];
    MutualGroup *g=&groups[c->group_id-1];
    unsigned child=mp[p].child;
    for(unsigned j=0;j<c->fields && child;j++,child=mp[child].next) {
        if(rec_field_group(c->domain[j],g,NULL,NULL)!=1) continue;
        if(mp[child].ctor) {
            if(named_descendant(child,key)) return true;
        } else if(strcmp(key,"_") && !strcmp(key,mp[child].name)) return true;
    }
    return false;
}
static unsigned preferred_column;
static bool recursive_matrix;
static unsigned recursion_column(void) {
    recursive_matrix=false;
    if(columns<2 || matrix_operator>=0) return MATRIX_COLUMNS;
    uint32_t possible=UINT32_MAX;
    for(unsigned i=0;i<num_rows;i++) {
        strcpy(buf,bodies+mr[i].offset);
        pos=buf;
        next();
        while(tok[0]) {
            if(!is(matrix_function)) { next(); continue; }
            recursive_matrix=true;
            char *saved=pos;
            next();
            for(unsigned j=0;j<columns;j++) {
                uint32_t bit=UINT32_C(1)<<j;
                if(implicit_pi(matrix_binder[j])) {
                    possible&=~bit;
                    if(!omitted_pattern(matrix_binder[j])) {
                        unsigned braces=1;
                        next();
                        while(braces && tok[0]) {
                            if(is("{")) ++braces;
                            if(is("}")) --braces;
                            next();
                        }
                    }
                    continue;
                }
                if(!(possible&bit) || !named_descendant(mr[i].patterns[j],tok))
                    possible&=~bit;
                if(take("(")) {
                    unsigned depth=1;
                    while(depth && tok[0]) {
                        if(is("(")) ++depth;
                        else if(is(")")) --depth;
                        next();
                    }
                } else if(tok[0]) next();
            }
            pos=saved;
            next();
        }
    }
    if(recursive_matrix) for(unsigned i=0;i<columns;i++)
        if(possible&(UINT32_C(1)<<i)) return i;
    return MATRIX_COLUMNS;
}
static unsigned choose_column(const MatchState *st) {
    /* An earlier variable pattern can be specialized into multiple
       branches. This lets the actual decreasing argument be split
       before a changing one, even when the former has a catch-all. */
    if(st==branches && preferred_column<columns) return preferred_column;
    unsigned first=MATRIX_COLUMNS,exact=MATRIX_COLUMNS,tuple=MATRIX_COLUMNS;
    for(unsigned col=0;col<st->nc;col++) {
        if(st->col[col].split) continue;
        unsigned r=0;
        while(r<st->nr && mp[column_pattern(st,st->rows[r],col)].ctor) ++r;
        if(r==st->nr) {
            if(mp[column_pattern(st,st->rows[0],col)].tuple) {
                if(tuple==MATRIX_COLUMNS) tuple=col;
                continue;
            }
            if(exact==MATRIX_COLUMNS) exact=col;
            /* Split a nested recursive parameter before an independent
               sibling so its hypothesis can accept the sibling intact. */
            if(col<columns) {
                MutualGroup *g=pattern_group(surface_domain[st->col[col].slot]);
                if(g && g->nsorts==1 && is_plain_group(g)) {
                    for(unsigned i=0;i<r;i++) {
                        unsigned p=column_pattern(st,st->rows[i],col);
                        unsigned ci=0;
                        while(ci<g->nctors && strcmp(mp[p].name,names[g->ctors[ci]])) ++ci;
                        if(ci==g->nctors) continue;
                        Data *ctor=&data[g->ctors[ci]];
                        unsigned child=mp[p].child;
                        for(unsigned j=0;j<ctor->fields && child;j++,child=mp[child].next)
                            if(mp[child].ctor && recursive_field_group(ctor,g,j)) return col;
                    }
                }
            }
        }
        if(r && first==MATRIX_COLUMNS) first=col;
    }
    return exact!=MATRIX_COLUMNS ? exact : tuple!=MATRIX_COLUMNS ? tuple : first;
}

/* Reconstruct a refined pattern when it is passed back as a kept
   argument. A descent replaces exactly one occurrence with its field. */
static Id column_term(const MatchState *st,unsigned col,unsigned env,
                      unsigned replace,Id replacement,const Id *assigned) {
    if(assigned && assigned[col]) return assigned[col];
    if(col==replace) return replacement;
    MatchColumn c=st->col[col];
    if(c.refined) {
        if(env<c.scope) fail("index refinement outside its branch");
        return walk(c.refined,0,false,env-c.scope,0);
    }
    if(!c.split) return var(env-1-c.slot);
    if(c.tuple) {
        Id term=node(REC,0,0);
        for(unsigned i=c.tuple;i;i--) {
            char label[16];
            snprintf(label,sizeof label,"%u",i-1);
            Id value=column_term(st,c.first+i-1,env,replace,replacement,assigned);
            term=node(REC,node(FIELD,value,intern_label(label)),term);
        }
        return term;
    }
    Id term=globals[c.ctor];
    Data *ctor=&data[c.ctor];
    if(ctor->ndim && (data[t[ctor->owner].b].nparam || data[t[ctor->owner].b].nlevel)) {
        Id sort=walk(surface_domain[c.slot],0,false,env-c.slot,0);
        Id args[FIELDS],root,chain;
        unsigned arity=appl_args(head(sort,0),args,FIELDS,&root,&chain);
        if(chain) term=node(LAPPLY,term,chain);
        for(unsigned i=0;i<arity;i++) term=app(term,args[i]);
    }
    for(unsigned j=0;j<ctor->fields;j++)
        term=app(term,column_term(st,c.first+j,env,replace,replacement,assigned));
    return term;
}
static Id column_value(const MatchState *st,unsigned col,unsigned env,
                       unsigned replace,Id replacement) {
    return column_term(st,col,env,replace,replacement,NULL);
}

static Id matrix_refinement(unsigned slot,unsigned env) {
    for(unsigned j=0;j<leaf->nc;j++) {
        MatchColumn c=leaf->col[j];
        if(c.slot==slot && c.refined)
            return column_value(leaf,j,env,MATRIX_COLUMNS,0);
    }
    return 0;
}

/* A signature component starts over [fixed prefix, earlier arguments].
   Shift only its prefix into the new scope, then substitute the earlier
   arguments with the current branch's reconstructed patterns. An
   assigned slot overrides the pattern under the current motive. */
static Id matrix_instance(const MatchState *st,Id type,unsigned width,unsigned env,
                          const Id *assigned) {
    if(env<matrix_start || width>MATRIX_ARGS) fail("invalid pattern scope");
    if(!matrix_start && !t[type].bound) return type;
    if(env>=matrix_start+width && matrix_independent(type,width))
        return walk(type,0,false,env-matrix_start-width,0);
    Id term=walk(type,width,false,env-matrix_start,0);
    for(unsigned i=0;i<width;i++) {
        Id argument=column_term(st,i,env,MATRIX_COLUMNS,0,assigned);
        term=walk(term,width-1-i,true,argument,0);
    }
    return term;
}
static bool same_pattern_term(Id x,Id y,unsigned d) {
    step(d);
    if(x==y) return true;
    if(t[x].k!=t[y].k) return false;
    if(t[x].k==VAR || t[x].k==POINT) return t[x].a==t[y].a;
    if(t[x].k==REC) {
        while(t[x].a && t[y].a) {
            Term a=t[t[x].a],b=t[t[y].a];
            if(a.b!=b.b || !same_pattern_term(a.a,b.a,d+1)) return false;
            x=t[x].b;
            y=t[y].b;
        }
        return !t[x].a && !t[y].a;
    }
    return t[x].k==APP && same_pattern_term(t[x].a,t[y].a,d+1) &&
           same_pattern_term(t[x].b,t[y].b,d+1);
}
/* Extract the subterm at a pattern position of a kept argument.
   The entire application is compared again after replacement. */
static Id at_column(const MatchState *st,const Id *args,unsigned col) {
    unsigned path[MATRIX_DEPTH],n=0;
    while(col>=columns) {
        if(n>=MATRIX_DEPTH) return 0;
        path[n++]=col;
        col=st->col[col].parent;
    }
    Id term=args[col];
    while(n) {
        MatchColumn parent=st->col[col];
        col=path[--n];
        unsigned field=col-parent.first;
        if(parent.tuple) {
            if(t[term].k!=REC || field>=parent.tuple) return 0;
            for(unsigned i=0;i<field;i++) {
                if(!t[term].a) return 0;
                term=t[term].b;
            }
            if(!t[term].a) return 0;
            term=t[t[term].a].a;
        } else {
            Data *c=&data[parent.ctor];
            if(field>=c->fields) return 0;
            for(unsigned i=field+1;i<c->fields;i++) {
                if(t[term].k!=APP) return 0;
                term=t[term].a;
            }
            if(t[term].k!=APP) return 0;
            term=t[term].b;
        }
    }
    return term;
}

/* A constructor with independent ordinary fields can expose them as
   separate motive arguments. Otherwise an inner recursion could use
   an outer hypothesis still closed over the original field's value. */
static unsigned sibling_fields(MatchColumn c) {
    /* A single common recursion axis already binds all the other
       columns at its root. Extra binders would change the stuck
       eliminators on only one side of a higher constructor's face. */
    if(!recursive_matrix || preferred_column<columns || !c.split || c.tuple) return 0;
    Data *ctor=&data[c.ctor];
    MutualGroup *g=&groups[ctor->group_id-1];
    if(!is_plain_group(g) || data[t[ctor->owner].b].nindex) return 0;
    for(unsigned i=0;i<ctor->fields;i++)
        if(rec_field_group(ctor->domain[i],g,NULL,NULL) ||
           !matrix_independent(ctor->domain[i],i)) return 0;
    return ctor->fields;
}
static bool matches_kept(const MatchState *st,MatchHyp *h,unsigned col,
                         Id term,Id replacement,unsigned env) {
    for(unsigned i=0;i<h->ngen;i++) if(h->gen[i]==col) return true;
    MatchColumn c=st->col[col];
    unsigned fields=col==h->column ? 0 : sibling_fields(c);
    if(fields) {
        for(unsigned i=fields;i;i--) {
            if(t[term].k!=APP || !matches_kept(st,h,c.first+i-1,t[term].b,replacement,env))
                return false;
            term=t[term].a;
        }
        return term==globals[c.ctor];
    }
    if(!c.tuple)
        return same_pattern_term(column_value(st,col,env,h->column,replacement),term,0);
    if(t[term].k!=REC || !numeric_tuple(term)) return false;
    for(unsigned i=0;i<c.tuple;i++) {
        if(!t[term].a || !matches_kept(st,h,c.first+i,t[t[term].a].a,replacement,env)) return false;
        term=t[term].b;
    }
    return !t[term].a;
}
static Id matrix_recursive(const Id *args,unsigned arity,unsigned env,const bool *arg_blocked) {
    if(arity!=columns || arity>MATRIX_ARGS) fail("recursive call arity");
    for(unsigned i=0;i<leaf->nh;i++) {
        MatchHyp *h=&leaf->ih[i];
        for(unsigned m=0;m<h->plan->size;m++) {
            unsigned child=memo_descendant(leaf,h,m);
            if(child==MATRIX_COLUMNS) continue;
            Id replacement=column_value(leaf,child,env,MATRIX_COLUMNS,0);
            unsigned width=function_width(surface_domain[leaf->col[child].slot]);
            Id inputs[FIELDS];
            if(width) {
                if(width>FIELDS) fail("recursive field arity");
                Id actual=at_column(leaf,args,h->column),fn=actual;
                unsigned p=width;
                while(p && t[fn].k==APP) {
                    inputs[--p]=t[fn].b;
                    fn=t[fn].a;
                }
                if(p || !same_pattern_term(fn,replacement,0)) continue;
                replacement=actual;
            }
            bool ok=true;
            Id indices[2*FIELDS],root;
            unsigned nindices=0;
            for(unsigned j=0;j<arity;j++) {
                if(h->moving[j]) {
                    /* A child of Vec A (s n) has index n. An
                       explicitly supplied index must name that n,
                       even though the IH takes no index argument. */
                    if(!nindices) {
                        unsigned slot=leaf->col[h->child].slot;
                        Id child_ty=walk(surface_domain[slot],0,false,env-slot,0);
                        for(unsigned k=0;k<width;k++) child_ty=instantiate(t[child_ty].b,inputs[k]);
                        nindices=appl_args(child_ty,indices,2*FIELDS,&root,NULL);
                    }
                    if(h->moving[j]>nindices ||
                       !same_pattern_term(indices[h->moving[j]-1],args[j],0)) ok=false;
                } else if(!matches_kept(leaf,h,j,args[j],replacement,env)) ok=false;
                if(!ok) break;
            }
            if(!ok) continue;
            if(matrix_start) for(unsigned j=0;j<h->ngen;j++) {
                unsigned col=h->gen[j];
                if(col>=columns || !args[col]) continue;
                Id exp_ty=head(matrix_instance(leaf,matrix_domain[col],col,env,args),0);
                Id act_ty=operand_type(args[col],env);
                if(!act_ty) continue;
                act_ty=head(act_ty,0);
                Id eargs[2*FIELDS],aargs[2*FIELDS],eroot,aroot;
                unsigned en=appl_args(exp_ty,eargs,2*FIELDS,&eroot,NULL);
                unsigned an=appl_args(act_ty,aargs,2*FIELDS,&aroot,NULL);
                if(en && en==an && eroot==aroot && t[eroot].k==SORT) {
                    unsigned np=data[t[eroot].b].nparam;
                    for(unsigned k=0;k<np && k<en;k++) {
                        if(t[eargs[k]].k==VAR && t[aargs[k]].k==VAR &&
                           t[eargs[k]].a!=t[aargs[k]].a &&
                           t[eargs[k]].a<env && t[aargs[k]].a<env &&
                           env-1-t[eargs[k]].a<matrix_start &&
                           env-1-t[aargs[k]].a<matrix_start) {
                            ok=false;
                            break;
                        }
                    }
                    if(!ok) break;
                }
            }
            if(!ok) continue;
            if(case_reentered[leaf->col[h->child].slot])
                fail_at("ScrutineeInCase",__func__,line,checking,"recursive field is a re-entered scrutinee");
            if(arg_blocked) for(unsigned j=0;j<arity;j++) {
                if(!arg_blocked[j]) continue;
                /* A blocked scrutinee may appear only as a bare variable
                   directly at the hypothesis's decreasing column, where it
                   is replaced by the IH instead of surviving into the term. */
                if(j!=h->column || t[args[j]].k!=VAR ||
                   env-1-t[args[j]].a!=leaf->col[h->child].slot)
                    fail_at("ScrutineeInCase",__func__,line,checking,"scrutinee used in case");
            }
            Id call=var(env-1-h->slot);
            /* A direct function field consumes its arguments before
               its tuple projection. A deeper function is projected
               out of an ordinary child's tuple, then applied. */
            if(!m) for(unsigned j=0;j<width;j++) call=app(call,inputs[j]);
            if(h->plan->size>1) call=node(PROJ,call,h->plan->label[m]);
            if(m) for(unsigned j=0;j<width;j++) call=app(call,inputs[j]);
            for(unsigned j=0;j<h->ngen;j++) {
                Id actual=at_column(leaf,args,h->gen[j]);
                if(!actual) fail("missing generalized argument");
                call=app(call,actual);
            }
            return call;
        }
    }
    reject_as("NotStructural","no matching structural hypothesis");
}
static Id matrix_call(unsigned env,unsigned d) {
    unsigned arity=columns;
    if(arity>MATRIX_ARGS) fail("recursive call arity");
    Id args[MATRIX_ARGS]={0};
    bool arg_blocked[MATRIX_ARGS]={false};
    unsigned outer_blocked=blocked_ref_count;
    for(unsigned j=0;j<arity;j++) {
        Id binder=matrix_binder[j];
        if(omitted_pattern(binder)) continue;
        bool hidden=implicit_pi(binder);
        if(hidden) {
            need("{");
            Name key;
            if(argument_name(key) && !binder_named(binder,0,key))
                fail("implicit argument name mismatch");
        }
        unsigned before=blocked_ref_count;
        if(!take("_")) {
            /* Only a bare identifier directly in a call argument may refer
               to a blocked scrutinee; compound expressions such as `mk m n`
               or `elim n [...]` must fail immediately as ScrutineeInCase. */
            bool bare=!hidden && !is("(") && identifier() && !is("elim");
            if(bare) ++allow_blocked_call;
            args[j]=hidden ? expr(env,d+1) : atom(env,d+1);
            if(bare) --allow_blocked_call;
        }
        arg_blocked[j]=blocked_ref_count!=before;
        if(hidden) need("}");
    }
    /* Fill a missing argument only from a rigid occurrence in a
       later operand's type. The actual instantiated domains are used
       to complete constructor spines before comparing kept arguments. */
    for(unsigned j=arity;j;j--) {
        unsigned i=j-1;
        for(unsigned k=j;k<arity && !args[i];k++) {
            Id actual=operand_type(args[k],env);
            args[i]=rigid_candidate(matrix_domain[k],actual,k-1-i,0);
        }
        if(!args[i]) reject_as("Unsolved","recursive argument needs a constraint");
    }
    for(unsigned j=0;j<arity;j++) {
        Id dom=matrix_instance(leaf,matrix_domain[j],j,env,args);
        args[j]=specialize_point(args[j],dom,env);
    }
    Id call=matrix_recursive(args,arity,env,arg_blocked);
    blocked_ref_count=outer_blocked;
    if(matrix_line_orig)
        call=unpack_line_term(matrix_instance(leaf,matrix_line_orig,columns,env,args),call,0);
    return call;
}
static Id matrix_infix(Id a,Id b,unsigned env) {
    if(columns!=2) fail("binary recursive call expected");
    Id args[]={a,b};
    return matrix_recursive(args,2,env,NULL);
}

static Id matrix_leaf(MatchState *st,unsigned env) {
    unsigned row=st->rows[0];
    mr[row].used=true;
    line=mr[row].line;
    for(unsigned i=matrix_start;i<env;i++) local[i][0]=0;
    Id bindings[MATRIX_COLUMNS];
    unsigned n=env;
    for(unsigned j=0;j<st->nc;j++) {
        unsigned p=column_pattern(st,row,j);
        if(!p || mp[p].ctor || !strcmp(mp[p].name,"_")) continue;
        for(unsigned k=0;k<n;k++) if(!strcmp(local[k],mp[p].name))
            fail("duplicate pattern variable");
        unsigned slot=st->col[j].slot;
        if(st->col[j].split) {
            /* A copied catch-all binds the whole constructor value. */
            if(n>=DEPTH) fail("catch-all binder limit");
            Id ty=walk(surface_domain[slot],0,false,n-slot,0);
            Id value=column_value(st,j,n,MATRIX_COLUMNS,0);
            bindings[n-env]=node(ASC,ty,value);
            surface_domain[n]=ty;
            slot=n++;
        }
        strcpy(local[slot],mp[p].name);
    }
    strcpy(buf,bodies+mr[row].offset);
    pos=buf;
    next();
    leaf=st;
    matrix_active=true;
    Id goal=matrix_instance(st,matrix_line_orig ? matrix_line_orig : matrix_result,columns,n,NULL);
    Id body=surface_rhs(n,goal,0);
    matrix_active=false;
    leaf=NULL;
    if(tok[0]) parse_error("extra clause input");
    body=extension_lambda(specialize_result(body,goal,n),goal,0);
    if(matrix_line_orig) body=pack_line_term(goal,body,0);
    while(n>env) {
        surface_domain[--n]=0;
        body=node(LET,bindings[n-env],body);
    }
    return body;
}

static void select_rows(const MatchState *st,MatchState *branch,unsigned col,unsigned ctor) {
    branch->nr=0;
    for(unsigned i=0;i<st->nr;i++) {
        unsigned row=st->rows[i];
        unsigned p=column_pattern(st,row,col);
        if(mp[p].ctor) {
            if(strcmp(mp[p].name,names[ctor])) continue;
            unsigned arity=0;
            for(unsigned k=mp[p].child;k;k=mp[k].next) ++arity;
            if(arity!=data[ctor].fields) reject_as("ConstructorArity","wrong pattern arity");
        }
        branch->rows[branch->nr++]=row;
    }
    if(!branch->nr) reject_as("MissingCases","missing constructor clause");
}

static Id matrix_tree(unsigned depth,unsigned env);

/* A tuple has a single shape. Open it by binding projections in
   telescope order. A later component may depend on earlier ones,
   so each let is checked inside all preceding lets. */
static Id tuple_tree(unsigned depth,unsigned env,unsigned col,Id row) {
    MatchState *st=&branches[depth],*branch=&branches[depth+1];
    if(!numeric_tuple(row)) fail("expected a tuple");
    *branch=*st;
    unsigned first=st->nc,slot=st->col[col].slot;
    Id values[MATRIX_COLUMNS];
    bool dependent=false;
    unsigned n=0;
    for(Id r=row;t[r].a;r=t[r].b) {
        if(branch->nc>=MATRIX_COLUMNS || env+n>=DEPTH) fail("tuple pattern limit");
        Term f=t[t[r].a];
        if(n>=MATRIX_ARGS || !matrix_independent(f.a,n)) dependent=true;
        surface_domain[env+n]=f.a;
        values[n]=node(ASC,f.a,node(PROJ,var(env+n-1-slot),f.b));
        branch->col[branch->nc++]=(MatchColumn){.slot=env+n,.parent=col};
        ++n;
    }
    for(unsigned i=0;i<st->nr;i++) {
        unsigned p=column_pattern(st,st->rows[i],col);
        if(!mp[p].ctor) continue;
        if(!mp[p].tuple) fail("tuple pattern expected");
        unsigned width=0;
        for(unsigned j=mp[p].child;j;j=mp[j].next) ++width;
        if(width!=n) fail("tuple pattern arity");
    }
    if(dependent) for(unsigned j=first;j<branch->nc;j++) branch->col[j].fixed=true;
    branch->col[col].split=true;
    branch->col[col].first=first;
    branch->col[col].tuple=n;
    Id term=matrix_tree(depth+1,env+n);
    while(n) {
        --n;
        surface_domain[env+n]=0;
        term=node(LET,values[n],term);
    }
    return term;
}

/* An unsplit, independent component can vary in an induction
   hypothesis just like a separate argument. Keep dependent tuples
   intact, and never generalize the subject or an ancestor of it. */
static void generalize_columns(MatchState *st,unsigned col,unsigned subject,
                               unsigned *gen,unsigned *n) {
    MatchColumn c=st->col[col];
    if(col==subject || c.fixed || c.refined) return;
    unsigned fields=c.tuple ? c.tuple : sibling_fields(c);
    if(fields) {
        for(unsigned i=0;i<fields;i++)
            generalize_columns(st,c.first+i,subject,gen,n);
    } else if(!c.split) {
        if(*n==MATRIX_ARGS) fail("generalization limit");
        gen[(*n)++]=col;
    }
}

/* Abstract only distinct variable indices outside the parameters.
   The map records one-based positions in the family's full spine.
   A repeated variable would need an equation, not two abstractions. */
static void matrix_indices(const MatchState *st,Data *s,const Id *args,unsigned env,
                           unsigned *moving) {
    for(unsigned k=s->nparam;k<s->nparam+s->nindex;k++) {
        Id x=args[k],db=t[x].a;
        if(t[x].k!=VAR || db>=env) fail("index requires an equation");
        unsigned col=0;
        while(col<columns && st->col[col].slot!=env-1-db) ++col;
        if(col==columns || st->col[col].split || st->col[col].refined)
            fail("fixed index requires an equation");
        if(moving[col]) reject_as("IndexEquationNotSolved","repeated index variable");
        for(unsigned j=0;j<s->nparam;j++)
            if(scan_vars_set(args[j],0,&db,1,0))
                reject_as("IndexEquationNotSolved","index occurs in a parameter");
        moving[col]=k+1;
    }
}

/* Recover the result indices from the declared constructor, with
   its parameters and fields in the scope of this particular method. */
static void refine_columns(MatchState *branch,unsigned col,Data *s,Data *c,
                           const Id *args,unsigned *levels,unsigned env,
                           unsigned n,const unsigned *moving) {
    Id params[FIELDS],fields[FIELDS],target[2*FIELDS],root;
    for(unsigned j=0;j<s->nparam;j++) params[j]=walk(args[j],0,false,n-env,0);
    for(unsigned j=0;j<c->fields;j++) fields[j]=var(n-1-branch->col[branch->col[col].first+j].slot);
    Id ty=c->result;
    if(s->nlevel) ty=subst_levels(ty,s->levelatom,levels,s->nlevel,0);
    ty=subst_params_fields(ty,c->fields,params,s->nparam,fields);
    unsigned arity=appl_args(ty,target,2*FIELDS,&root,NULL);
    if(arity!=s->nparam+s->nindex || root!=c->owner) fail("wrong constructor result");
    for(unsigned j=0;j<columns;j++) if(moving[j]) {
        MatchColumn *x=&branch->col[j];
        x->refined=target[moving[j]-1];
        x->scope=n;
    }
}
typedef struct { unsigned end,ih[FIELDS]; } MethodBindings;

/* Compile one row group inside its field and IH telescope. The caller
   closes that telescope after assembling all components of the result. */
static Id matrix_method(unsigned depth,unsigned env,unsigned col,unsigned ctor,
                        Id method_type,const unsigned *gen,unsigned ngen,MemoPlan *plan,
                        const Id *args,unsigned *levels,const unsigned *moving,
                        MethodBindings *bindings) {
    MatchState *st=&branches[depth],*branch=&branches[depth+1];
    *branch=*st;
    Data *c=&data[ctor],*sd=&data[t[c->owner].b];
    MutualGroup *g=&groups[c->group_id-1];
    select_rows(st,branch,col,ctor);
    branch->col[col].split=true;
    branch->col[col].first=st->nc;
    branch->col[col].ctor=ctor;
    if(c->fields>MATRIX_COLUMNS-st->nc) fail("pattern column limit");
    unsigned n=env;
    for(unsigned j=0;j<c->fields;j++) {
        if(n+2>=DEPTH) fail("branch binder limit");
        unsigned field=branch->nc++;
        branch->col[field]=(MatchColumn){.slot=n,.parent=col};
        if(j>=c->fields-c->ndim) {
            surface_domain[n++]=node(INTERVAL,0,0);
            continue;
        }
        if(t[method_type].k!=PI) fail("missing field type");
        surface_domain[n++]=t[method_type].a;
        method_type=t[method_type].b;
        unsigned rec=rec_field_group(c->domain[j],g,NULL,NULL);
        if(rec) {
            if(t[method_type].k!=PI) fail("missing hypothesis type");
            {
                if(branch->nh>=MATRIX_COLUMNS) fail("hypothesis limit");
                MatchHyp *h=&branch->ih[branch->nh++];
                bindings->ih[j]=n+1;
                h->plan=plan;
                h->column=col;
                h->child=field;
                h->slot=n;
                h->ngen=ngen;
                memcpy(h->gen,gen,ngen*sizeof *gen);
                memcpy(h->moving,moving,sizeof h->moving);
            }
            surface_domain[n++]=t[method_type].a;
            method_type=t[method_type].b;
        }
    }
    if(sd->nindex) refine_columns(branch,col,sd,c,args,levels,env,n,moving);
    unsigned after_fields=n;
    if(n+ngen>=DEPTH) fail("generalized binder limit");
    for(unsigned i=0;i<ngen;i++) {
        unsigned j=gen[i];
        unsigned from=st->col[j].slot;
        surface_domain[n]=j<columns ?
            matrix_instance(branch,matrix_domain[j],j,n,NULL) :
            walk(surface_domain[from],0,false,n-from,0);
        branch->col[j].slot=n++;
    }
    Id method=matrix_tree(depth+1,n);
    for(unsigned j=env;j<n;j++) surface_domain[j]=0;
    while(n>after_fields) { --n; method=node(LAM,0,method); }
    bindings->end=n;
    return method;
}
static Id close_method(Id method,MemoPlan *plan,MethodBindings *bindings,
                       unsigned env,unsigned ctor) {
    unsigned n=bindings->end;
    Data *c=&data[ctor];
    method=memo_value(plan,method,bindings->ih,n,ctor);
    if(c->ndim) {
        n-=c->ndim;
        method=node(PLAM,c->ndim-1,method);
    }
    while(n>env) { --n; method=node(LAM,0,method); }
    return method;
}
static Id matrix_tree(unsigned depth,unsigned env) {
    step(depth);
    MatchState *st=&branches[depth];
    unsigned col=choose_column(st);
    if(col==MATRIX_COLUMNS) return matrix_leaf(st,env);
    if(depth>=MATRIX_DEPTH) fail("match depth limit");
    unsigned slot=st->col[col].slot;
    Id sort=head(walk(surface_domain[slot],0,false,env-slot,0),0);
    if(t[sort].k==ROW) return tuple_tree(depth,env,col,sort);
    MutualGroup *g=pattern_group(sort);
    if(!g) reject_as("ExpectedDataType","expected data type");
    if(g->nsorts!=1 || !g->nctors) fail("unsupported pattern family");
    Id args[2*FIELDS],root,chain;
    unsigned arity=appl_args(sort,args,2*FIELDS,&root,&chain);
    Data *sd=&data[t[root].b];
    if(arity!=sd->nparam+sd->nindex || st->col[col].refined)
        fail("unsupported indexed split");
    unsigned moving[MATRIX_ARGS]={0};
    matrix_indices(st,sd,args,env,moving);
    unsigned levels[FIELDS];
    unsigned nl=chain ? collect_levels(chain,levels,FIELDS) : 0;
    if(nl!=sd->nlevel) fail("pattern level arity");

    /* Freeze all arguments needed by the subject or an earlier
       refinement. The others re-enter the motive in telescope order. */
    unsigned root_col=col;
    while(root_col>=columns) root_col=st->col[root_col].parent;
    uint32_t frozen=matrix_dependencies[root_col];
    for(unsigned j=0;j<columns;j++)
        if(st->col[j].split) frozen|=matrix_dependencies[j];
    unsigned gen[MATRIX_ARGS],ngen=0;
    for(unsigned j=0;j<columns;j++)
        if(!(frozen&(UINT32_C(1)<<j))) generalize_columns(st,j,col,gen,&ngen);
    if(env+1+ngen>=DEPTH) fail("motive binder limit");
    Id assigned[MATRIX_COLUMNS]={0},domains[MATRIX_ARGS];
    assigned[col]=var(0);
    for(unsigned i=0;i<ngen;i++) {
        unsigned j=gen[i],from=st->col[j].slot;
        domains[i]=j<columns ?
            matrix_instance(st,matrix_domain[j],j,env+i+1,assigned) :
            walk(surface_domain[from],0,false,env+i+1-from,0);
        assigned[col]=var(i+1);
        for(unsigned k=0;k<=i;k++) assigned[gen[k]]=var(i-k);
    }
    Id codomain=matrix_instance(st,matrix_result,columns,env+ngen+1,assigned);
    for(unsigned i=ngen;i;i--) codomain=pi(domains[i-1],codomain);
    Id instantiated=instantiate(codomain,var(env-1-slot));
    Id result=eliminator(root,goal_universe(instantiated,env));
    if(nl) result=node(ELIM,subst_levels(t[result].a,sd->levelatom,levels,nl,0),t[result].b);
    Id ty=t[result].a;
    for(unsigned j=0;j<sd->nparam;j++) {
        result=app(result,args[j]);
        ty=instantiate(t[ty].b,args[j]);
    }
    MemoPlan *plan=&memo_plans[depth];
    /* Sharing a tuple of descendant results requires the same type
       at every path. Retain plain induction for dependent motives. */
    Id db=0;
    if(sd->nindex || scan_vars_set(codomain,0,&db,1,0)) plan->size=1;
    else plan_paths(plan,st,col,g);
    Id motive=node(LAM,0,memo_type(plan,codomain));
    for(unsigned j=arity;j>sd->nparam;j--)
        motive=abstract_slot(motive,t[args[j-1]].a);
    result=app(result,motive);
    ty=instantiate(t[ty].b,motive);

    for(unsigned ci=0;ci<g->nctors;ci++) {
        unsigned ctor=g->ctors[ci];
        if(t[ty].k!=PI) fail("missing branch type");
        MethodBindings bindings={0};
        Id method=matrix_method(depth,env,col,ctor,t[ty].a,gen,ngen,plan,args,levels,moving,&bindings);
        method=close_method(method,plan,&bindings,env,ctor);
        result=app(result,method);
        ty=instantiate(t[ty].b,method);
    }
    for(unsigned j=sd->nparam;j<arity;j++) result=app(result,args[j]);
    result=app(result,var(env-1-slot));
    if(plan->size>1) result=node(PROJ,result,plan->label[0]);
    for(unsigned i=0;i<ngen;i++) result=app(result,var(env-1-st->col[gen[i]].slot));
    return result;
}

static Id matrix_clause(Id signature,unsigned base,const char *function,size_t indent) {
    if(pending_depth!=module_depth) return 0;
    strcpy(matrix_function,function);
    matrix_indent=indent;
    matrix_operator=!indent && surface_infix_lhs ? surface_fixity_for_name(function) : -1;
    matrix_hidden=false;
    int first=matrix_line(buf),second=matrix_line(pending);
    if(first<0 || (first<2 && second<1)) return 0;
    if(!matrix_signature(signature,base) || (matrix_operator>=0 && columns!=2)) return 0;
    if(first<2 && second<2) {
        /* A deeper pattern can arrive after two flat clauses. Also
           a flat split after another argument can recurse with a
           changed prefix, so it needs the generalizing compiler. */
        bool general=false;
        for(unsigned i=0;i<columns;i++) {
            MutualGroup *g=pattern_group(matrix_domain[i]);
            if(g && g->nsorts==1 && is_plain_group(g) && (i || g->nctors>2)) general=true;
        }
        if(!general || !first) return 0;
    }
    start_patterns();
    read_matrix(true);
    preferred_column=recursion_column();
    MatchState *st=&branches[0];
    memset(st,0,sizeof *st);
    for(unsigned i=base;i<matrix_start+columns;i++) {
        surface_domain[i]=t[signature].a;
        signature=t[signature].b;
        if(i<module_arity) strcpy(local[i],module_names[i]);
        else if(i<matrix_start) local[i][0]=0;
        else st->col[i-matrix_start].slot=i;
    }
    st->nc=columns;
    st->nr=num_rows;
    for(unsigned j=0;j<num_rows;j++) st->rows[j]=j;
    Id saved_line_orig=matrix_line_orig;
    matrix_line_orig=0;
    if(surface) {
        bool lifted=false;
        Id fib=lift_line_type(matrix_result,matrix_start+columns,&lifted);
        if(lifted && goal_universe_opt(fib,matrix_start+columns)!=LARGE) {
            matrix_line_orig=matrix_result;
            matrix_result=fib;
        }
    }
    Id result=matrix_tree(0,matrix_start+columns);
    Id done_line_orig=matrix_line_orig;
    matrix_line_orig=saved_line_orig;
    if(done_line_orig) result=unpack_line_term(done_line_orig,result,0);
    matrix_function[0]=0;
    for(unsigned j=0;j<num_rows;j++) {
        if(mr[j].used) continue;
        line=mr[j].line;
        fail("unreachable clause");
    }
    for(unsigned j=matrix_start+columns;j>base;j--) {
        surface_domain[j-1]=0;
        result=node(LAM,0,result);
    }
    return result;
}
