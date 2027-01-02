set -eux
bash -n corpus.sh
group=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
test "$(cat "$group/memory.max")" = 3984588800
test "$(cat "$group/memory.swap.max")" = 0
cat > scope_test.c <<'C'
#define main cedar_main
#include "cedar.c"
#undef main
int main(int argc,char **argv) {
    if(argc==2) {
        unsigned start;
        if(!strcmp(argv[1],"constant")) start=level_const(0);
        else if(!strcmp(argv[1],"variable")) start=level_var(fresh_level_atom());
        else return 10;
        unsigned top=level_shift(start,UINT64_MAX);
        if(level_leq(top,start) || !level_leq(start,top)) return 11;
        /* Must fail before wrapping to zero. */
        (void)level_shift(top,1);
        return 12;
    }
    fuel=STEP_LIMIT;
    /* Exercise both the constant and variable arms of max, including
       substitution after a shift larger than one 32-bit word. */
    Offset wide=UINT64_C(1)<<32;
    unsigned atom=fresh_level_atom(), value=level_const(7);
    unsigned low=level_var(atom), high=level_shift(low,wide);
    if(level_leq(high,low) || !level_leq(low,high)) return 5;
    if(level_subst(high,&atom,&value,1)!=level_const(wide+7)) return 6;
    if(level_join(high,level_const(wide))!=high) return 7;
    if(level_shift(level_const(wide),1)!=level_const(wide+1)) return 8;
    /* Only the free variable moves. A recycled id must forget the
       previous term's bound, and a large index must never wrap. */
    Id closed=node(LAM,0,var(0));
    Id open=node(LAM,0,var(1));
    Id pair=app(closed,open);
    Id moved=walk(pair,0,false,1,0);
    if(t[moved].a!=closed || t[t[t[moved].b].b].a!=2) return 13;
    if(walk(pair,1,true,closed,0)!=pair) return 14;
    Id filled=instantiate(open,closed);
    if(t[filled].b!=closed) return 15;
    Id mark=used;
    (void)node(U,0,0);
    used=mark;
    Id large=var(300);
    if(t[large].hint || t[large].bound!=UINT8_MAX) return 20;
    t[large].hint=UINT16_MAX;
    used=large;
    Id reused=node(POINT,UINT32_MAX,UINT32_MAX);
    if(reused!=large || t[reused].hint || t[reused].bound ||
       t[reused].a!=UINT32_MAX || t[reused].b!=UINT32_MAX) return 21;
    used=reused;
    large=var(300);
    if(t[walk(large,260,false,1,0)].a!=301) return 16;
    /* Independent oracle for the variable in a lambda chain. The right
       child is always closed and should remain shared. */
    for(unsigned depth=0;depth<=12;depth++) {
        for(unsigned index=0;index<=300;index++) {
            Id checkpoint=used;
            Id tree=app(var(index),closed);
            for(unsigned j=0;j<depth;j++) tree=node(LAM,0,tree);
            for(unsigned cutoff=0;cutoff<=3;cutoff++) {
                unsigned boundary=depth+cutoff;
                for(unsigned sub=0;sub<=1;sub++) {
                    fuel=STEP_LIMIT;
                    Id result=walk(tree,cutoff,sub!=0,sub ? var(2) : 3,0);
                    for(unsigned j=0;j<depth;j++) {
                        if(t[result].k!=LAM) return 17;
                        result=t[result].b;
                    }
                    if(t[result].k!=APP || t[result].b!=closed) return 18;
                    unsigned want=index;
                    if(index>=boundary) {
                        if(!sub) want=index+3;
                        else want=index==boundary ? boundary+2 : index-1;
                    }
                    Term got=t[t[result].a];
                    if(got.k!=VAR || got.a!=want) return 19;
                }
            }
            used=checkpoint;
        }
    }
    fuel=STEP_LIMIT;
    /* Binder widths subtract only from the body. Projection labels
       may be larger than the entire term arena. */
    Id proj=node(PROJ,var(2),UINT32_MAX);
    Id pi_closed=node(PI,closed,var(0));
    if(walk(pi_closed,0,false,1,0)!=pi_closed) return 22;
    Id dep=node(PI,proj,var(1));
    Id out=walk(dep,0,false,2,0);
    if(t[t[t[out].a].a].a!=4 || t[t[out].a].b!=UINT32_MAX || t[t[out].b].a!=3) return 23;
    for(unsigned width=1;width<=12;width++) {
        Id bound=node(PLAM,width-1,var(width-1));
        Id loose=node(PLAM,width-1,var(width));
        if(walk(bound,0,false,1,0)!=bound) return 24;
        Id changed=walk(loose,0,false,1,0);
        if(t[t[changed].b].a!=width+1) return 25;
    }
    /* Deep syntax does not consume a fresh binder at every node. */
    Id term=var(0);
    enum { SPINE_LENGTH=TRAVERSAL_LIMIT-2 };
    for(unsigned i=0;i<SPINE_LENGTH;i++) term=app(term,var(0));
    Id shifted=walk(term,0,false,1,0);
    for(unsigned i=0;i<SPINE_LENGTH;i++) {
        if(t[shifted].k!=APP || t[t[shifted].b].a!=1) return 4;
        shifted=t[shifted].a;
    }
    if(t[shifted].k!=VAR || t[shifted].a!=1) return 5;
    BoundaryScope scope={{0}};
    for(unsigned i=0;i<DEPTH;i++) {
        scope=boundary_push(scope,i%7==0);
        for(unsigned j=0;j<=i;j++)
            if(boundary_term_at(scope,j)!=((i-j)%7==0)) return 1;
    }
    fuel=STEP_LIMIT;
    CofCtx base;
    cof_init(&base,2);
    Id a=node(VAR,0,0), b=node(VAR,1,0);
    Id either=node(COF_OR,a,b);
    for(unsigned i=0;i<100;i++) {
        CofCtx *out=cof_alloc(MAX_DNF);
        if(cof_dnf(&base,either,2,out,MAX_DNF,0)!=2 || cof_used!=2*(i+1)) return 2;
    }
    for(unsigned i=0;i<200;i++)
        if(!cof_is_assumed(&cof_pool[i],1-i%2) || cof_is_assumed(&cof_pool[i],i%2)) return 3;
    return 0;
}
C
check_scope() {
  local kind message rc
  ./scope_test
  for kind in constant variable; do
    rc=0
    message=$(./scope_test "$kind" 2>&1) || rc=$?
    [[ $rc == 1 && $message == 'line 0: level limit []' ]]
  done
}
for cc in gcc clang; do
  "$cc" -std=c17 -Wall -Wextra -Werror -pedantic -O2 scope_test.c -o scope_test
  check_scope
  "$cc" -std=c17 -Wall -Wextra -Werror -pedantic -O2 cedar.c -o cedar
  bash tests.sh
done
clang -std=c17 -g -O1 -fsanitize=address,undefined -fno-sanitize-recover=all cedar.c -o cedar
export ASAN_OPTIONS=exitcode=97 UBSAN_OPTIONS=exitcode=98
clang -std=c17 -g -O1 -fsanitize=address,undefined -fno-sanitize-recover=all scope_test.c -o scope_test
check_scope
bash tests.sh
clang -std=c17 -O2 -fstack-usage cedar.c -o cedar
echo "Largest static stack frames in bytes"
sort -t $'\t' -k2,2nr cedar.su | sed -n '1,12p'
echo "Runner stack limit in KiB"
ulimit -s
set +x
./cedar < upstream/antt/fixtures/accept/core/RussellTwin.core.antt
bash finite.sh
clang -std=c17 -O2 finite.c -o finite
bash upstream.sh
bash programs.sh
bash corpus.sh
bash normal.sh
bash surface.sh
awk -F '\t' '
  NR==FNR {
    if (NF!=2 || $2 in expected) {
      print "Malformed or duplicate baseline entry", FNR
      failed=1
    }
    expected[$2]=$1
    next
  }
  $1 in expected {
    if ($2!=expected[$1]) {
      print "Regression", $1, expected[$1], "became", $2
      failed=1
    }
    delete expected[$1]
  }
  END {
    for (p in expected) {print "Missing fixture",p; failed=1}
    if (failed) exit 1
    print "All baseline outcomes preserved"
  }
' baseline.txt compatibility.tsv
echo "Peak bytes including compilation"
cat "$group/memory.peak"
cat "$group/memory.events"
test "$(awk '$1=="oom_kill"{print $2}' "$group/memory.events")" = 0
if [[ -n "${CEDAR_SUMMARY:-}" ]]; then
    {
        echo '## Cedar validation'
        echo
        echo 'Kernel fixture outcomes'
        awk -F '\t' 'NR>1 {n++; if($2 ~ /^(positive-verdict-only|conditional-positive|matched-)/) confirmed++}
          END {printf "\n%d of %d core outcomes confirmed.\n\n", confirmed,n}' compatibility.tsv
        echo
        awk -F '\t' 'NR>1 {n[$2]++} END{for(k in n) print "- " k " " n[k]}' compatibility.tsv | sort
        echo
        echo 'Unlinked program files'
        echo
        awk -F '\t' 'NR>1 {n[$2]++} END{for(k in n) print "- " k " " n[k]}' programs.tsv | sort
        echo
        echo "Normal forms matched $(($(wc -l < normal.tsv)-1))"
        echo
        echo "Peak bytes $(cat "$group/memory.peak") under $(cat "$group/memory.max") with swap disabled."
    } >> "$CEDAR_SUMMARY"
fi
