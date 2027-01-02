/* Constructor-headed index selection.
   For X (s n) with a result G n independent of the subject, the
   motive may compute on the index: F zero = Unit, F (s k) = G k.
   The empty record fills only a method whose actual target reduces
   to Unit. The ordinary kernel checks that reduction, the remaining
   methods, and F (s n) = G n. This rule needs disjoint constructors,
   so it is restricted to plain index types and rigid targets. */
typedef struct {
    Id ctor;
    bool excluded[CASES];
} IndexView;
static bool plain_index(Id index) {
    while(t[index].k==APP) index=t[index].a;
    if(t[index].k!=CTOR) return false;
    Data *owner=&data[t[data[t[index].b].owner].b];
    MutualGroup *g=&groups[owner->group_id-1];
    return !owner->nparam && !owner->nlevel && g->nsorts==1 && is_plain_group(g);
}

static Id constructor_motive(IndexView *view,Data *s,Id *params,Id goal,
                             unsigned level,unsigned env,unsigned base,bool clause) {
    Id index=params[s->nparam],fields[MEMBER_LIMIT],ctor;
    unsigned nf=appl_args(index,fields,MEMBER_LIMIT,&ctor,NULL);
    if(!plain_index(index) || nf!=data[t[ctor].b].fields)
        fail("index requires an equation");
    view->ctor=ctor;
    Data *shape=&data[t[ctor].b];
    MutualGroup *ig=&groups[shape->group_id-1],*g=&groups[s->group_id-1];
    if(clause) for(unsigned i=0;i<env;i++) moving_index[i]=0;
    for(unsigned i=0;i<nf;i++) {
        Id db=t[fields[i]].a;
        if(t[fields[i]].k!=VAR || db>=env-base) fail("nested index equation");
        for(unsigned j=0;j<i;j++)
            if(t[fields[j]].a==db) reject_as("IndexEquationNotSolved","repeated index field");
        for(unsigned j=0;j<s->nparam;j++)
            if(scan_vars_set(params[j],0,&db,1,0))
                reject_as("IndexEquationNotSolved","index field occurs in a parameter");
        if(clause) moving_index[env-1-db]=i+1;
    }
    /* No case is removed on a neutral or computed target. */
    for(unsigned i=0;i<g->nctors;i++) {
        if(g->ctor_owner[i]!=s->sort_pos) continue;
        Data *c=&data[g->ctors[i]];
        if(c->ndim || t[c->result].k!=APP) fail("unsupported indexed boundary");
        Id target=t[c->result].b;
        while(t[target].k==APP) target=t[target].a;
        if(t[target].k!=CTOR || data[t[target].b].owner!=shape->owner)
            fail("index target needs an equation");
        view->excluded[i]=target!=ctor;
    }
    for(unsigned i=nf;i;i--) goal=abstract_slot(goal,t[fields[i-1]].a);
    Id family=eliminator(shape->owner,level_shift(level,1));
    family=app(family,node(LAM,0,node(U,level,0)));
    for(unsigned i=0;i<ig->nctors;i++) {
        Data *c=&data[ig->ctors[i]];
        unsigned slots=c->fields+rec_before_group(c,ig,c->fields);
        Id method;
        if(c==shape) {
            method=walk(goal,0,false,slots,0);
            for(unsigned j=0;j<nf;j++) {
                unsigned slot=j+rec_before_group(c,ig,j);
                method=instantiate(t[method].b,var(slots-1-slot));
            }
        } else method=prim_unit(level);
        while(slots) { --slots; method=node(LAM,0,method); }
        family=app(family,method);
    }
    Id answer=app(walk(family,0,false,2,0),var(1));
    return node(LAM,0,node(LAM,0,answer));
}
