set -euo pipefail
printf 'source\tdefinition\tresult\n' > normal.tsv
failures=0
matches=0
while IFS=$'\t' read -r path outcome diagnostic; do
    [[ "$outcome" == positive-verdict-only ]] || continue
    expected=${path%.antt}.nf
    [[ -f "$expected" ]] || continue
    key=$(sed -n '2s/^-- nf: //p' "$path")
    if [[ -z "$key" ]] || ! timeout 10 ./cedar --nf "$key" < "$path" > actual.nf; then
        status=error
    else
        sed 's/[[:space:]]*$//' "$expected" > expected.nf
        if diff -u expected.nf actual.nf; then status=match; else status=mismatch; fi
    fi
    printf '%s\t%s\t%s\n' "$path" "$key" "$status" >> normal.tsv
    if [[ $status == match ]]; then
        matches=$((matches+1))
    else
        echo "Normal form $status $path ($key)"
        failures=$((failures+1))
    fi
done < compatibility.tsv
echo "Normal forms matched $matches, failed $failures"
test "$matches" -ge 91
test "$failures" -eq 0
