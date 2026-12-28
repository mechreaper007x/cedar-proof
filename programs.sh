set -euo pipefail
ulimit -c 0
printf 'source\toutcome\tdiagnostic\n' > programs.tsv
find upstream/rattle/tests -type f -name '*.rt' -print0 > inputs.list
test -s inputs.list
while IFS= read -r -d '' path; do
    code=0
    message=$(timeout 3 ./finite < "$path" 2>&1) || code=$?
    case "$code" in
        0) result=verified-fragment
           if [[ "$message" == *"safety only:"* ]]; then result=safety-only; fi ;;
        1) case "$message" in
               unsupported:*) result=unsupported ;;
               limit:*) result=resource-limit ;;
               invalid-fragment:*) result=invalid-fragment ;;
               unclassified:*) result=unclassified ;;
               *) result=execution-failure ;;
           esac ;;
        2) result=counterexample ;;
        *) result=execution-failure ;;
    esac
    message=${message//$'\n'/ }
    printf '%s\t%s\t%.180s\n' "$path" "$result" "$message" >> programs.tsv
done < inputs.list
# Keep each original source and its claim category stable even if another
# file starts passing in the same change.
awk -F '\t' '
BEGIN {
    root="upstream/rattle/tests/prover/"
    want[root "claims/total/src/main.rt"]="verified-fragment"
    want[root "claims/partial_spec/src/main.rt"]="verified-fragment"
    want[root "claims/total_spec/src/main.rt"]="verified-fragment"
    want[root "claims/never_panics/src/main.rt"]="safety-only"
    want[root "dev/src/lib.rt"]="verified-fragment"
    want[root "linked/helps/src/lib.rt"]="verified-fragment"
}
$1 in want { seen[$1]++; got[$1]=$2 }
END {
    for(path in want) if(seen[path]!=1 || got[path]!=want[path]) {
        print "Program regression",path,"expected",want[path],"got",got[path] > "/dev/stderr"
        failed=1
    }
    if(failed) exit 1
    print "Program baselines preserved"
}' programs.tsv
# Group refusals by the first diagnostic. Each file may have more blockers.
awk -F '\t' '$2=="unsupported" || $2=="unclassified" {
    sub(/ near .*/, "", $3); print $3
}' programs.tsv | LC_ALL=C sort | uniq -c | LC_ALL=C sort -rn | sed -n '1,15p'
awk -F '\t' 'NR>1{n[$2]++}END{for(k in n)print "Program",k,n[k]; if(n["execution-failure"]||NR<2)exit 1}' programs.tsv
grep -E 'verified-fragment|execution-failure|counterexample' programs.tsv | head -12 || true
grep -rhE '^[[:space:]]*(pub )?fn [a-zA-Z0-9_]+\([^)]*\) -> (u8|bool)$' upstream/rattle/tests --include='*.rt' | sort | uniq -c | sort -rn | head -12 || true
