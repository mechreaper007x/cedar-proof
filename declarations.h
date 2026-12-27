static void fresh_name(void) {
    if(count==DEFINITIONS) fail("definition limit");
    name(names[count]);
    for(unsigned i=0;i<count;i++)
        if(!strcmp(names[i],names[count])) fail("duplicate definition");
}
/* A constructor field must be exactly a prior sort or this sort.
   Reject function spaces, nested recursion and universe lifting here. */
static bool datatype(void) {
    fresh_name();
    need(":");
    need("Type");
    unsigned level=number();
    need("where");
    if(tok[0]) fail("unexpected data header");
    Id sort=node(SORT,node(U,level,0),count);
    Data *s=&data[count];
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
        Id type=expr(0,0);
        if(tok[0]) fail("unexpected constructor input");
        Id result=type;
        while(t[result].k==PI) {
            Id field=t[result].a;
            if(t[field].k!=SORT) fail("unsupported constructor domain");
            if(t[t[field].a].a>level) fail("field universe too large");
            if(c->fields==FIELDS) fail("field limit");
            c->domain[c->fields++]=field;
            result=t[result].b;
        }
        if(result!=sort) fail("wrong constructor result");
        globals[count]=node(CTOR,type,count);
        ++count;
        ++s->cases;
    }
    return false;
}
