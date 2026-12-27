static void fresh_name(void) {
    if(count==DEFINITIONS) fail("definition limit");
    name(names[count]);
    for(unsigned i=0;i<count;i++)
        if(!strcmp(names[i],names[count])) fail("duplicate definition");
}
static bool is_param(Id term,unsigned k) {
    return t[term].k==VAR && t[term].a==k;
}
static bool is_self(Id type,Id sort,unsigned depth) {
    if(!data[t[sort].b].parameter) return type==sort;
    return t[type].k==APP && t[type].a==sort && is_param(t[type].b,depth);
}
static bool datatype(void) {
    fresh_name();
    Data *s=&data[count];
    Name param;
    if(take("(")) {
        name(param);
        need(":");
        need("Type");
        s->parameter=node(U,number(),0);
        need(")");
    }
    need(":");
    need("Type");
    unsigned level=number();
    need("where");
    if(tok[0]) fail("unexpected data header");
    Id kind=node(U,level,0);
    if(s->parameter) kind=pi(s->parameter,kind);
    Id sort=node(SORT,kind,count);
    globals[count++]=sort;
    s->first=count;
    size_t indent=0;
    while(read_line()) {
        if(buf[0]!=' ') return true;
        size_t spaces=strspn(buf," ");
        if(indent && spaces!=indent) fail("inconsistent constructor indentation");
        indent=spaces;
        if(s->cases>=CASES) fail("constructor limit");
        fresh_name();
        need(":");
        Data *c=&data[count];
        c->owner=sort;
        if(s->parameter) strcpy(local[0],param);
        Id type=expr(s->parameter!=0,0);
        if(tok[0]) fail("unexpected constructor input");
        Id result=type;
        while(t[result].k==PI) {
            Id field=t[result].a;
            if(is_self(field,sort,c->fields)) field=sort;
            else if(s->parameter && is_param(field,c->fields)) {
                if(t[s->parameter].a>level) fail("parameter exceeds field universe");
                field=0;
            } else {
                if(t[field].k!=SORT || data[t[field].b].parameter) fail("unsupported constructor domain");
                if(t[t[field].a].a>level) fail("field universe too large");
            }
            if(c->fields==FIELDS) fail("field limit");
            c->domain[c->fields++]=field;
            result=t[result].b;
        }
        if(!is_self(result,sort,c->fields)) fail("wrong constructor result");
        globals[count]=node(CTOR,type,count);
        ++count;
        ++s->cases;
    }
    return false;
}

/* Nominal record: fields are checked over the uniform parameters and
   earlier fields before the record name exists, so a record cannot
   mention itself. Each field universe must be absorbed by the
   declared one: l_A <= l. No parameter or field name repeats, and a
   field may not reuse a parameter name. Level parameters and
   anonymous parameters are refused rather than guessed at. */
static bool record_decl(void) {
    fresh_name();
    Data *s=&data[count];
    s->first=0; s->cases=0; s->fields=0; s->parameter=0; s->owner=0;
    s->nparam=0;
    while(is("(")) {
        next();
        Name group[DEPTH];
        unsigned m=0;
        for(;;) {
            if(m>=DEPTH) fail("parameter limit");
            if(is("_")) fail("anonymous record parameter");
            name(group[m]);
            ++m;
            if(is(":")) break;
        }
        need(":");
        unsigned before=s->nparam;
        Id type=expr(before,0);
        need(")");
        for(unsigned j=0;j<before;j++)
            for(unsigned k=0;k<m;k++)
                if(!strcmp(local[j],group[k])) fail("duplicate parameter name");
        for(unsigned j=0;j<m;j++)
            for(unsigned k=j;k;k--)
                if(!strcmp(group[k-1],group[j])) fail("duplicate parameter name");
        if(before+m>FIELDS) fail("parameter limit");
        if(formation(type,before,0)==LARGE) fail("dimension parameter type");
        for(unsigned j=0;j<m;j++) {
            strcpy(local[s->nparam],group[j]);
            s->paramtype[s->nparam]=type;
            ctx[s->nparam]=type;
            ++s->nparam;
        }
    }
    need(":");
    need("Type");
    unsigned level=number();
    need("where");
    if(tok[0]) fail("unexpected record header");
    size_t indent=0;
    bool more=false;
    while(read_line()) {
        if(buf[0]!=' ') { more=true; break; }
        size_t spaces=strspn(buf," ");
        if(indent && spaces!=indent) fail("inconsistent field indentation");
        indent=spaces;
        if(s->fields==FIELDS) fail("field limit");
        Name field;
        name(field);
        unsigned env=s->nparam+s->fields;
        for(unsigned j=0;j<env;j++)
            if(!strcmp(local[j],field)) fail("duplicate record name");
        need(":");
        Id type=expr(env,0);
        if(tok[0]) fail("unexpected field input");
        unsigned field_level=formation(type,env,0);
        if(field_level==LARGE || field_level>level) fail("field universe too large");
        strcpy(local[env],field);
        ctx[env]=type;
        s->reclabel[s->fields]=intern_label(field);
        s->domain[s->fields++]=type;
    }
    Id kind=node(U,level,0);
    for(unsigned k=s->nparam;k;k--) kind=pi(s->paramtype[k-1],kind);
    globals[count]=node(RSORT,kind,count);
    ++count;
    return more;
}
