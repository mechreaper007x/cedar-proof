set -euo pipefail
printf 'source\tdefinition\tresult\n' > normal.tsv
while IFS=$'\t' read -r path outcome diagnostic; do
    [[ "$outcome" == positive-verdict-only ]] || continue
    expected=${path%.antt}.nf
    [[ -f "$expected" ]] || continue
    key=$(sed -n '2s/^-- nf: //p' "$path")
    test -n "$key"
    ./cedar --nf "$key" < "$path" > actual.nf
    diff -u <(sed 's/[[:space:]]*$//' "$expected") actual.nf
    printf '%s\t%s\tmatch\n' "$path" "$key" >> normal.tsv
    echo "Normalized $key"
done < compatibility.tsv
test "$(wc -l < normal.tsv)" -ge 4
