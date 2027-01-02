/* A mutual block is one elimination per sort. Its motive returns a
   record of the members for that sort, each abstracted over its other
   inputs. Projections of smaller fields' hypotheses implement calls.
   A failed member prevents publication of the entire block. */
enum { BLOCK_MEMBERS=32 };
typedef struct {
    Name name;
    Id type,sort,label,body;
    unsigned first,end,subject,arity,ngen,gen[MATRIX_ARGS];
    unsigned fixed[MATRIX_ARGS],index[MATRIX_ARGS],prefix,middle;
    uint64_t implicit_mask;
    bool leading;
} BlockMember;
static BlockMember members[BLOCK_MEMBERS];
static unsigned member_count;

static void member_signature(BlockMember *m) {
    fresh_name();
    strcpy(m->name,names[count]);
    checking=m->name;
    need(":");
    reading_signature=true;
    m->type=expr(0,0);
    reading_signature=false;
    if(tok[0]) parse_error("extra signature input");
    Id mark=used;
    formation(m->type,0,0);
    used=mark;
    matrix_hidden=true;
    matrix_operator=-1;
    if(!matrix_signature(m->type,0)) fail("unsupported mutual telescope");
    m->arity=columns;
    _Static_assert(MATRIX_ARGS<=64,"implicit_mask width");
    for(unsigned j=0;j<columns && j<MATRIX_ARGS;j++)
        if(implicit_pi(matrix_binder[j])) m->implicit_mask|=1ULL<<j;
    while(m->prefix<columns && implicit_pi(matrix_binder[m->prefix])) ++m->prefix;
    if(!m->prefix) {
        for(unsigned j=1;j<columns;j++) if(implicit_pi(matrix_binder[j])) {
            m->middle=j;
            break;
        }
    } else if(m->prefix==1 && columns>1) {
        Id x=matrix_domain[1];
        m->leading=t[matrix_domain[0]].k==U && t[x].k==VAR && !t[x].a;
    }
    if(!read_line() || strspn(buf," ")!=matrix_indent) parse_error("missing member equation");
    strcpy(matrix_function,m->name);
    need(matrix_function);
    m->first=num_rows;
    read_matrix(false);
    m->end=num_rows;
}

/* Choose the first common constructor column for this member. The
   callee's column can differ from the caller's. Only data parameters
   that are distinct variables may be shared across the block. */
static MutualGroup *member_subject(BlockMember *m,MutualGroup *group) {
    for(unsigned j=0;j<m->arity;j++) {
        unsigned i=m->first;
        while(i<m->end) {
            unsigned p=mr[i].patterns[j];
            if(!mp[p].ctor || mp[p].tuple) break;
            ++i;
        }
        if(i!=m->end) continue;
        Id root,args[2*FIELDS],chain;
        unsigned arity=appl_args(head(matrix_domain[j],0),args,2*FIELDS,&root,&chain);
        if(t[root].k!=SORT || chain) continue;
        Data *s=&data[t[root].b];
        MutualGroup *g=pattern_group(root);
        if(!g || (group && group!=g) || s->nlevel || arity!=s->nparam+s->nindex)
            continue;
        bool bad=false;
        for(unsigned k=0;k<arity;k++) {
            if(t[args[k]].k!=VAR || t[args[k]].a>=j) {
                if(k<s->nparam) fail("expected variable data parameter");
                bad=true;
                break;
            }
            unsigned pos=j-1-t[args[k]].a;
            if(m->fixed[pos] || m->index[pos]) {
                if(k<s->nparam) fail("repeated data parameter");
                bad=true;
                break;
            }
            if(k<s->nparam) m->fixed[pos]=k+1;
            else {
                Id db=t[args[k]].a;
                for(unsigned p=0;p<s->nparam;p++)
                    if(scan_vars_set(args[p],0,&db,1,0)) { bad=true; break; }
                if(bad) break;
                m->index[pos]=k-s->nparam+1;
            }
        }
        if(bad) {
            memset(m->fixed,0,sizeof m->fixed);
            memset(m->index,0,sizeof m->index);
            continue;
        }
        m->subject=j;
        m->sort=root;
        for(unsigned k=0;k<columns;k++)
            if(k!=j && !m->fixed[k] && !m->index[k]) m->gen[m->ngen++]=k;
        return g;
    }
    reject_as("NotStructural","no shared recursion argument");
}

/* Return to this member's own argument order. There are no untyped
   global placeholders for any sibling during elaboration. */
static MatchState *enter_member(BlockMember *m) {
    checking=m->name;
    strcpy(matrix_function,m->name);
    matrix_hidden=true;
    if(!matrix_signature(m->type,0) || columns!=m->arity) fail("mutual telescope changed");
    preferred_column=m->subject;
    recursive_matrix=true;
    MatchState *st=&branches[0];
    memset(st,0,sizeof *st);
    st->nc=columns;
    for(unsigned i=m->first;i<m->end;i++) st->rows[st->nr++]=i;
    unsigned np=data[t[m->sort].b].nparam;
    for(unsigned j=0;j<columns;j++) {
        if(m->fixed[j]) {
            st->col[j].slot=m->fixed[j]-1;
            st->col[j].fixed=true;
        } else if(m->index[j]) {
            st->col[j].slot=np+m->index[j]-1;
            st->col[j].fixed=true;
        }
    }
    return st;
}

static Id member_component(BlockMember *m,unsigned np,unsigned ni) {
    MatchState *st=enter_member(m);
    st->col[m->subject].slot=np+ni;
    Id domains[MATRIX_ARGS];
    unsigned env=np+ni+1;
    for(unsigned i=0;i<m->ngen;i++) {
        unsigned k=m->gen[i];
        domains[i]=matrix_instance(st,matrix_domain[k],k,env,NULL);
        st->col[k].slot=env++;
    }
    Id result=matrix_instance(st,matrix_result,columns,env,NULL);
    for(unsigned i=m->ngen;i;i--) result=pi(domains[i-1],result);
    return result;
}

static void block_plan(MemoPlan *plan,MutualGroup *g) {
    plan->size=1;
    if(g->nsorts!=1 || !is_plain_group(g)) return;
    unsigned path[MATRIX_DEPTH];
    for(unsigned i=0;i<member_count;i++) {
        BlockMember *m=&members[i];
        for(unsigned row=m->first;row<m->end;row++)
            collect_paths(plan,g,mr[row].patterns[m->subject],path,0);
    }
    if(plan->size>1) for(unsigned i=0;i<plan->size;i++) {
        char label_text[16];
        snprintf(label_text,sizeof label_text,"%u",i);
        plan->label[i]=intern_label(label_text);
    }
}

/* A block call selects a component of a real recursive field's IH.
   For a function-valued field the IH is first applied to exactly
   the same arguments. A deeper descendant needs a recorded path. */
static Id block_call(const char *key,unsigned env,unsigned d) {
    unsigned member=0;
    while(member<member_count && strcmp(key,members[member].name)) ++member;
    if(member==member_count) return 0;
    BlockMember *m=&members[member];
    Id args[MATRIX_ARGS]={0};
    for(unsigned j=0;j<m->arity;j++) {
        Id binder=binder_at(m->type,j);
        bool hidden=j<MATRIX_ARGS ? ((m->implicit_mask>>j)&1ULL) : implicit_pi(binder);
        if(!omitted_pattern(binder)) {
            if(hidden) {
                need("{");
                Name label;
                if(argument_name(label) && !binder_named(binder,0,label))
                    fail("implicit argument name mismatch");
            }
            if(!take("_")) args[j]=hidden ? expr(env,d+1) : atom(env,d+1);
            if(hidden) need("}");
        }
        if(m->fixed[j] && args[j] && !same_pattern_term(args[j],var(env-m->fixed[j]),0))
            reject_as("NotStructural","shared parameter changed");
    }
    /* Infer omitted non-fixed, non-index arguments (such as `{B}` in
       `mapF f fr`) rigidly from later explicit operand types, matching
       `matrix_call`. The kernel checks the resulting projection spine. */
    for(unsigned j=m->arity;j;j--) {
        unsigned i=j-1;
        if(m->fixed[i] || m->index[i] || args[i]) continue;
        Id sig=m->type;
        for(unsigned k=0;k<m->arity;k++,sig=t[sig].b) {
            if(k<=i || !args[k]) continue;
            Id actual=operand_type(args[k],env);
            args[i]=rigid_candidate(t[sig].a,actual,k-1-i,0);
            if(args[i]) break;
        }
        if(!args[i]) reject_as("Unsolved","missing mutual argument");
    }
    for(unsigned i=0;i<leaf->nh;i++) {
        MatchHyp *h=&leaf->ih[i];
        if(h->plan!=&memo_plans[0]) continue;
        for(unsigned k=0;k<h->plan->size;k++) {
            unsigned col=memo_descendant(leaf,h,k);
            if(col==MATRIX_COLUMNS) continue;
            Id child=column_value(leaf,col,env,MATRIX_COLUMNS,0);
            Id ty=surface_domain[leaf->col[col].slot],inputs[FIELDS];
            unsigned width=function_width(ty);
            if(width>FIELDS) fail("recursive field arity");
            Id actual=args[m->subject];
            unsigned n=width;
            while(n && t[actual].k==APP) {
                inputs[--n]=t[actual].b;
                actual=t[actual].a;
            }
            if(n || !same_pattern_term(child,actual,0)) continue;
            while(t[ty].k==PI) ty=t[ty].b;
            while(t[ty].k==APP) ty=t[ty].a;
            if(ty!=m->sort) continue;
            Id indices[2*FIELDS],croot;
            unsigned nindices=0,np_m=data[t[m->sort].b].nparam;
            bool idx_ok=true;
            for(unsigned j=0;j<m->arity;j++) {
                if(!m->index[j] || !args[j]) continue;
                if(!nindices) {
                    unsigned slot=leaf->col[h->child].slot;
                    Id child_ty=walk(surface_domain[slot],0,false,env-slot,0);
                    for(unsigned p=0;p<width;p++) child_ty=instantiate(t[child_ty].b,inputs[p]);
                    nindices=appl_args(child_ty,indices,2*FIELDS,&croot,NULL);
                }
                unsigned ip=np_m+m->index[j]-1;
                if(ip>=nindices || !same_pattern_term(indices[ip],args[j],0)) {
                    idx_ok=false;
                    break;
                }
            }
            if(!idx_ok) continue;
            Id ih=var(env-1-h->slot);
            if(!k) for(unsigned j=0;j<width;j++) ih=app(ih,inputs[j]);
            if(h->plan->size>1) ih=node(PROJ,ih,h->plan->label[k]);
            if(k) for(unsigned j=0;j<width;j++) ih=app(ih,inputs[j]);
            ih=node(PROJ,ih,m->label);
            for(unsigned j=0;j<m->ngen;j++) ih=app(ih,args[m->gen[j]]);
            return ih;
        }
    }
    reject_as("NotStructural","mutual call needs a smaller argument");
}

static Id block_eliminator(Id sort,unsigned level,Id *motives,MutualGroup *g,Id *ty) {
    Data *s=&data[t[sort].b];
    Id elim=eliminator(sort,level);
    *ty=t[elim].a;
    for(unsigned i=0;i<s->nparam+g->nsorts;i++) {
        Id arg=i<s->nparam ? var(s->nparam-1-i) : motives[i-s->nparam];
        elim=app(elim,arg);
        *ty=instantiate(t[*ty].b,arg);
    }
    return elim;
}

static Id member_body(BlockMember *m,Id elim,MemoPlan *plan) {
    Data *s=&data[t[m->sort].b];
    unsigned np=s->nparam,ni=s->nindex;
    for(unsigned k=0;k<np;k++) {
        unsigned pos=0;
        while(pos<m->arity && m->fixed[pos]!=k+1) ++pos;
        if(pos==m->arity) fail("missing shared parameter");
        elim=walk(elim,np-1-k,true,var(m->arity-1-pos),0);
    }
    Id body=elim;
    for(unsigned k=0;k<ni;k++) {
        unsigned pos=0;
        while(pos<m->arity && m->index[pos]!=k+1) ++pos;
        if(pos==m->arity) fail("missing index argument");
        body=app(body,var(m->arity-1-pos));
    }
    body=app(body,var(m->arity-1-m->subject));
    if(plan->size>1) body=node(PROJ,body,plan->label[0]);
    body=node(PROJ,body,m->label);
    for(unsigned i=0;i<m->ngen;i++) body=app(body,var(m->arity-1-m->gen[i]));
    for(unsigned i=0;i<m->arity;i++) body=node(LAM,0,body);
    return body;
}

static void compile_block(MutualGroup *g) {
    Data *s=&data[g->sorts[0]];
    unsigned np=s->nparam;
    if(np+1>=DEPTH) fail("mutual parameter limit");
    for(unsigned j=0;j<np;j++) surface_domain[j]=s->paramtype[j];
    MemoPlan *plan=&memo_plans[0];
    block_plan(plan,g);
    Id motives[MAX_GROUP_SORTS],elims[MAX_GROUP_SORTS],ty=0;
    unsigned member_level[BLOCK_MEMBERS]={0};
    for(unsigned sp=0;sp<g->nsorts;sp++) {
        Data *sd=&data[g->sorts[sp]];
        unsigned ni=sd->nindex;
        Id sort=globals[g->sorts[sp]],row=node(ROW,0,0);
        if(sd->nlevel) fail("unsupported mutual family");
        if(np+ni+1>=DEPTH) fail("mutual parameter limit");
        for(unsigned k=0;k<ni;k++) surface_domain[np+k]=sd->indextype[k];
        Id subject=sort;
        for(unsigned j=0;j<np;j++) subject=app(subject,var(np+ni-1-j));
        for(unsigned k=0;k<ni;k++) subject=app(subject,var(ni-1-k));
        surface_domain[np+ni]=subject;
        unsigned before=0;
        for(unsigned i=0;i<member_count;i++) if(members[i].sort==sort) ++before;
        for(unsigned i=member_count;i;i--) {
            BlockMember *m=&members[i-1];
            if(m->sort!=sort) continue;
            Id component=member_component(m,np,ni);
            member_level[i-1]=goal_universe(component,np+ni+1);
            Id db=0;
            if(plan->size>1 && scan_vars_set(component,0,&db,1,0)) plan->size=1;
            component=walk(component,0,false,--before,0);
            row=node(ROW,node(FIELD,component,m->label),row);
        }
        Id bundle=memo_type(plan,row);
        for(unsigned k=0;k<=ni;k++) bundle=node(LAM,0,bundle);
        motives[sp]=bundle;
        for(unsigned k=0;k<=ni;k++) surface_domain[np+k]=0;
    }
    /* One recursion serves the whole mutual block, so every member's
       result type must inhabit the same universe (matches §11.9.3, 2). */
    unsigned level=member_level[0];
    for(unsigned i=1;i<member_count;i++) {
        if(member_level[i]!=level) {
            checking=members[i].name;
            reject_as("TypeMismatch","mutual block functions must share a universe");
        }
    }
    for(unsigned sp=0;sp<g->nsorts;sp++)
        elims[sp]=block_eliminator(globals[g->sorts[sp]],level,motives,g,&ty);
    Id p_args[FIELDS];
    for(unsigned k=0;k<np;k++) p_args[k]=var(np-1-k);
    for(unsigned ci=0;ci<g->nctors;ci++) {
        unsigned ctor=g->ctors[ci];
        if(t[ty].k!=PI) fail("missing mutual branch type");
        Id rec=node(REC,0,0);
        MethodBindings bindings={0};
        bool method=false;
        for(unsigned j=member_count;j;j--) {
            BlockMember *m=&members[j-1];
            if(m->sort!=data[ctor].owner) continue;
            unsigned moving[MATRIX_ARGS]={0};
            for(unsigned k=0;k<m->arity;k++)
                if(m->index[k]) moving[k]=np+m->index[k];
            enter_member(m);
            Id body=matrix_method(0,np,m->subject,ctor,t[ty].a,m->gen,m->ngen,
                                  plan,p_args,NULL,moving,&bindings);
            rec=node(REC,node(FIELD,body,m->label),rec);
            method=true;
        }
        rec=method ? close_method(rec,plan,&bindings,np,ctor) : unit_method(&data[ctor],g);
        for(unsigned sp=0;sp<g->nsorts;sp++) elims[sp]=app(elims[sp],rec);
        ty=instantiate(t[ty].b,rec);
    }
    for(unsigned j=0;j<np;j++) surface_domain[j]=0;
    matrix_function[0]=0;
    for(unsigned i=0;i<member_count;i++) {
        BlockMember *m=&members[i];
        checking=m->name;
        for(unsigned j=m->first;j<m->end;j++) {
            if(mr[j].used) continue;
            line=mr[j].line;
            fail("unreachable clause");
        }
        m->body=member_body(m,elims[data[t[m->sort].b].sort_pos],plan);
        Id mark=used;
        check(m->body,m->type,0,0);
        used=mark;
    }
}

static void function_block(bool transparent) {
    if(tok[0] || module_depth) parse_error("unsupported mutual header");
    Id guard=surface_guard(transparent);
    member_count=implicit_count=0;
    matrix_indent=strspn(pending," ");
    if(!matrix_indent) parse_error("empty function block");
    start_patterns();
    MutualGroup *g=NULL;
    while(pending[0]==' ') {
        if(member_count>=BLOCK_MEMBERS || count+member_count>=DEFINITIONS)
            fail("mutual member limit");
        if(strspn(pending," ")!=matrix_indent || !read_line())
            parse_error("inconsistent member indentation");
        BlockMember *m=&members[member_count];
        *m=(BlockMember){0};
        member_signature(m);
        for(unsigned i=0;i<member_count;i++)
            if(!strcmp(members[i].name,m->name)) fail("duplicate definition");
        g=member_subject(m,g);
        char label[16];
        snprintf(label,sizeof label,"%u",member_count);
        m->label=intern_label(label);
        ++member_count;
    }
    if(!g) fail("missing recursion argument");
    compile_block(g);
    for(unsigned i=0;i<member_count;i++) {
        BlockMember *m=&members[i];
        strcpy(names[count],m->name);
        global_body[count]=m->body;
        sealed_phi[count]=guard;
        implicit_prefix[count]=m->prefix;
        middle_implicit[count]=m->middle;
        implicit_mask[count]=m->implicit_mask;
        leading_type[count]=m->leading;
        globals[count]=node(guard ? SEALED : GLOBAL,m->type,count);
        ++count;
    }
    member_count=0;
}
