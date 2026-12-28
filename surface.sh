# Inventory only. A direct kernel check cannot establish surface semantics.
set -euo pipefail
ulimit -c 0
root=upstream/antt/fixtures/surface
printf 'path\tsuite\texpectation\tnormal_form\tprobe\n' > surface.tsv
while IFS= read -r -d '' path; do
    rel=${path#"$root/"}
    suite=${rel%%/*}
    expectation=unspecified
    header=
    IFS= read -r header < "$path" || :
    if [[ $header == '-- expect: '* ]]; then
        expectation=${header#'-- expect: '}
        expectation=${expectation%%[[:space:]]*}
    fi
    nf=no
    if [[ -f ${path%.antt}.nf ]]; then nf=yes; fi
    probe=unprobed
    if [[ $suite == accept && ( $expectation == accept || $expectation == accept-with-axioms ) ]]; then
        opts=()
        if [[ $expectation == accept-with-axioms ]]; then opts+=(--allow-axioms); fi
        rc=0
        output=$(timeout 3 ./cedar "${opts[@]}" < "$path" 2>&1) || rc=$?
        case $rc in
            0) if [[ $output == *'Conditional on '* ]]; then probe=conditional-core
               else probe=closed-core; fi ;;
            1) if [[ $output == *' limit'* || $output == *'arena exhausted'* ]]; then probe=resource-limit
               else probe=core-refusal; fi ;;
            124) probe=timeout ;;
            *) echo "Abnormal exit $rc in surface probe $path" >&2; exit 1 ;;
        esac
    fi
    printf '%s\t%s\t%s\t%s\t%s\n' "$path" "$suite" "$expectation" "$nf" "$probe" >> surface.tsv
done < <(find "$root" -type f -name '*.antt' -print0 | LC_ALL=C sort -z)
awk -F '\t' '
    NR==1 {next}
    NF!=5 || seen[$1]++ {exit 1}
    {suite[$2]++; result[$5]++}
    END {
        for(k in result) print "Surface probe",k,result[k]
        if(NR!=2075 || suite["accept"]!=957 || suite["reject"]!=708 ||
           suite["libraries"]!=355 || suite["report"]!=54) exit 1
    }
' surface.tsv
