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
awk -F '\t' 'NR>1{n[$2]++}END{for(k in n)print "Program",k,n[k]; if(n["execution-failure"]||NR<2)exit 1}' programs.tsv
grep -E 'verified-fragment|execution-failure|counterexample' programs.tsv | head -12 || true
grep -rhE '^[[:space:]]*(pub )?fn [a-zA-Z0-9_]+\([^)]*\) -> (u8|bool)$' upstream/rattle/tests --include='*.rt' | sort | uniq -c | sort -rn | head -12 || true
