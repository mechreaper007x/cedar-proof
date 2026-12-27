set -euo pipefail
ulimit -c 0
printf 'path\tobservation\tdiagnostic\n' > compatibility.tsv
while IFS= read -r -d '' path; do
    rc=0
    message=$(timeout 3 ./cedar < "$path" 2>&1) || rc=$?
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
grep -E 'unexpected-accept|positive-verdict-only|kind-matched-only' compatibility.tsv || true
awk -F '\t' 'NR>1{n[$2]++} END{for(k in n)print k,n[k]; if(NR<3 || n["unexpected-accept"] || n["execution-error"])exit 1}' compatibility.tsv
