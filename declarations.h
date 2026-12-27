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
