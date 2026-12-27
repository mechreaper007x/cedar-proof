set -euo pipefail
ulimit -c 0
printf 'path\tobservation\tdiagnostic\n' > compatibility.tsv
while IFS= read -r -d '' path; do
    rc=0
    output=$(timeout 3 ./cedar --allow-axioms < "$path" 2>&1) || rc=$?
    message=${output##*
    case "$rc:$path" in
        0:*/reject/*) result=unexpected-accept ;;
        0:*/accept/*) result=positive-verdict-only
            if [[ $message == 'Conditional on '* ]]; then result=conditional-positive; fi ;;
        1:*/accept/*) result=positive-failed ;;
        1:*/reject/*) result=rejection-unconfirmed
            header=$(head -n1 "$path")
            if [[ $header == '-- expect: reject [TypeMismatch] '* ]]; then
                target=${header#*] }
                if [[ $message == *": type mismatch [$target]" ]]; then result=matched-type-error; fi
            fi ;;
        *) result=execution-error ;;
    esac
    printf '%s\t%s\t%s\n' "$path" "$result" "$message" >> compatibility.tsv
done < <(find upstream/antt/fixtures/{accept,reject} -name '*.core.antt' -type f -print0)
awk -F '\t' '$2=="positive-failed"{split($3,a,": ");print a[2]}' compatibility.tsv | cut -d'[' -f1 | sort | uniq -c | sort -rn | head -15 || true
awk -F '\t' '$2=="positive-failed"{split($3,a,": ");print $1,a[1]}' compatibility.tsv |
while read -r file label line; do sed -n "${line}p" "$file"; done | awk '{print $1}' | sort | uniq -c | sort -rn | head -20 || true
grep -E 'unexpected-accept|execution-error' compatibility.tsv || true
awk -F '\t' 'NR>1{n[$2]++} END{for(k in n)print k,n[k]; if(NR!=2292 || n["positive-verdict-only"]<15 || n["unexpected-accept"] || n["execution-error"])exit 1}' compatibility.tsv
\n'}
    case "$rc:$path" in
        0:*/reject/*) result=unexpected-accept ;;
        0:*/accept/*) result=positive-verdict-only ;;
        1:*/accept/*) result=positive-failed ;;
        1:*/reject/*) result=rejection-unconfirmed
            header=$(head -n1 "$path")
            if [[ $header == '-- expect: reject [TypeMismatch] '* && $message == *': type mismatch' ]]; then
                result=kind-matched-only
            fi ;;
        *) result=execution-error ;;
    esac
    printf '%s\t%s\t%s\n' "$path" "$result" "$message" >> compatibility.tsv
done < <(find upstream/antt/fixtures/{accept,reject} -name '*.core.antt' -type f -print0)
awk -F '\t' '$2=="positive-failed"{split($3,a,": ");print $1,a[1]}' compatibility.tsv |
while read -r file label line; do sed -n "${line}p" "$file"; done | awk '{print $1}' | sort | uniq -c | sort -rn | head -20 || true
grep -E 'unexpected-accept|execution-error' compatibility.tsv || true
awk -F '\t' 'NR>1{n[$2]++} END{for(k in n)print k,n[k]; if(NR<3 || n["unexpected-accept"] || n["execution-error"])exit 1}' compatibility.tsv
