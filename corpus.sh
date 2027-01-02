set -euo pipefail
ulimit -c 0
printf 'path\tkind\tline\trule\tdeclaration\n' > diagnostics.tsv
printf 'path\tretained_slots\tpeak_slots\tallocations\tpeak_cof_slots\tmax_depth\tsteps\n' > metrics.tsv
printf 'path\tobservation\tdiagnostic\n' > compatibility.tsv
printf 'path\texpected\tactual\n' > unresolved.tsv
while IFS= read -r -d '' path; do
    rc=0
    output=$(timeout 3 ./cedar --diagnostic-tsv --stats --allow-axioms < "$path" 2>&1) || rc=$?
    message=${output##*$'\n'}
    case "$rc:$path" in
        0:*/reject/*) result=unexpected-accept ;;
        0:*/accept/*) result=positive-verdict-only
            while IFS= read -r row; do
                if [[ $row == $'@stats\t'* ]]; then
                    printf '%s\t%s\n' "$path" "${row#*$'\t'}" >> metrics.tsv
                fi
            done <<< "$output"
            if [[ $message == 'Conditional on '* ]]; then result=conditional-positive; fi ;;
        1:*/accept/*) result=positive-failed ;;
        1:*/reject/*) result=rejection-unconfirmed
            header=$(head -n1 "$path")
            target=${header#*] }
            record=
            while IFS= read -r row; do
                if [[ $row == $'@cedar\t'* ]]; then record=${row#*$'\t'}; break; fi
            done <<< "$output"
            if [[ -z $record ]]; then echo "Missing diagnostic for $path" >&2; exit 1; fi
            printf '%s\t%s\n' "$path" "$record" >> diagnostics.tsv
            IFS=$'\t' read -r kind at rule decl <<< "$record"
            # A typed diagnostic is authoritative. Only legacy messages use the fallback below.
            if [[ $kind != Unclassified && $kind != Parse ]]; then
                if [[ $header == "-- expect: reject [$kind]" || ( -n $decl && $header == "-- expect: reject [$kind] $decl" ) ]]; then
                    case "$kind" in
                        DuplicateDefinition) result=matched-duplicate-error ;;
                        InvalidSignature) result=matched-signature-error ;;
                        UnboundName) result=matched-name-error ;;
                        ExpectedCofibration) result=matched-cofibration-error ;;
                        ConstructorArity) result=matched-constructor-arity-error ;;
                        NotKan) result=matched-kan-error ;;
                        CannotInfer) result=matched-inference-error ;;
                        BoundaryMismatch) result=matched-boundary-error ;;
                        NotStrictlyPositive) result=matched-positivity-error ;;
                        IllSorted) result=matched-sort-error ;;
                        TypeMismatch) result=matched-type-error ;;
                        IndexMismatch) result=matched-index-error ;;
                        ExpectedRecord) result=matched-record-error ;;
                        ExpectedFunction) result=matched-function-error ;;
                        ExpectedDataType) result=matched-data-error ;;
                    esac
                fi
            else
            case "$header" in
                '-- expect: reject [Parse]'|'-- expect: reject [Parse] '*)
                    if [[ $kind == Parse && ( $header == '-- expect: reject [Parse]' || $decl == "$target" ) ]]; then
                        result=matched-parse-error
                    fi ;;
                '-- expect: reject [LevelArity] '*)
                    case "$message" in
                        *": level argument arity [$target]"|*": eliminator level arity [$target]" )
                            result=matched-level-arity-error ;;
                    esac ;;
                '-- expect: reject [LevelTooLarge] '*)
                    case "$message" in
                        *": universe limit [$target]" )
                            result=matched-level-size-error ;;
                    esac ;;
                '-- expect: reject [MetaInKernel] '*)
                    case "$message" in
                        *": metavariable in core [$target]" )
                            result=matched-meta-error ;;
                    esac ;;
                '-- expect: reject [UnknownField] '*)
                    case "$message" in
                        *": unknown field [$target]" )
                            result=matched-unknown-field-error ;;
                    esac ;;
                '-- expect: reject [InvalidRecordType] '*)
                    case "$message" in
                        *": duplicate label [$target]" )
                            result=matched-record-type-error ;;
                    esac ;;
                '-- expect: reject [FieldMismatch] '*)
                    case "$message" in
                        *": wrong field [$target]"|*": incomplete record [$target]" )
                            result=matched-field-error ;;
                    esac ;;
                '-- expect: reject [AmbiguousName] '*)
                    case "$message" in
                        *": ambiguous name [$target]" )
                            result=matched-ambiguous-name-error ;;
                    esac ;;
                '-- expect: reject [ExpectedFunction] '*)
                    case "$message" in
                        *": expected function type [$target]"|*": wrong binder sort [$target]" )
                            result=matched-function-error ;;
                    esac ;;
                '-- expect: reject [ExpectedVType] '*)
                    if [[ $message == *": expected V type [$target]" ]]; then result=matched-vtype-error; fi ;;
                '-- expect: reject [ExpectedComposite] '*)
                    if [[ $message == *": expected composite type [$target]" ]]; then result=matched-composite-error; fi ;;
                '-- expect: reject [AnnotationMismatch] '*)
                    case "$message" in
                        *": box annotation mismatch [$target]"|*": vin annotation mismatch [$target]" )
                            result=matched-annotation-error ;;
                    esac ;;
                '-- expect: reject [ExpectedDimension] '*)
                    case "$message" in
                        *": expected dimension [$target]"|*": cofibration variable used as a term [$target]" )
                            result=matched-dimension-error ;;
                    esac ;;
                '-- expect: reject [ExpectedCofibration] '*)
                    case "$message" in
                        *": expected cofibration [$target]"|*": cofibration used as a term [$target]" )
                            result=matched-cofibration-error ;;
                    esac ;;
                '-- expect: reject [ExpectedRecord] '*)
                    case "$message" in
                        *": expected record [$target]"|*": expected record type [$target]" )
                            result=matched-record-error ;;
                    esac ;;
                '-- expect: reject [ConstructorArity] '*)
                    case "$message" in
                        *": boundary constructor arity [$target]" )
                            result=matched-constructor-arity-error ;;
                    esac ;;
                '-- expect: reject [NotStrictlyPositive] '*)
                    case "$message" in
                        *": field mentions its own sort [$target]"|*": external field mentions recursive field [$target]" )
                            result=matched-positivity-error ;;
                    esac ;;
                '-- expect: reject [IllSorted] '*)
                    case "$message" in
                        *": cofibration symbol used as a term [$target]"|\
                        *": pretype used as field type [$target]"|*": pretype used as index type [$target]"|\
                        *": dimension parameter type [$target]"|*": dimension index type [$target]"|\
                        *": pretype used as a term [$target]"|*": expected dimension [$target]"|*": expected term variable [$target]"|*": expected a type [$target]"|*": expected cofibration [$target]")
                            result=matched-sort-error ;;
                    esac ;;
                '-- expect: reject [CofibrationNotEntailed] '*)
                    case "$message" in
                        *": cofibration not entailed [$target]"|\
                        *": uncovered system [$target]") result=matched-entailment-error ;;
                    esac ;;
                '-- expect: reject [ExtBoundaryScope] '*)
                    case "$message" in
                        *": extension face mentions non-dimension [$target]"|*": extension face mentions ambient dimension [$target]"|\
                        *": unsatisfiable extension face [$target]") result=matched-extension-scope-error ;;
                    esac ;;
                '-- expect: reject [InvalidSignature] '*)
                    case "$message" in
                        *": duplicate parameter name [$target]"|\
                        *": duplicate record name [$target]"|\
                        *": duplicate boundary face [$target]"|\
                        *": boundary hcom parameter mismatch [$target]"|\
                        *": boundary fcoe parameter mismatch [$target]"|\
                        *": invalid boundary hcom sort [$target]"|\
                        *": invalid boundary tube face [$target]"|\
                        *": boundary constructor parameter mismatch [$target]"|\
                        *": boundary external term mentions recursive field [$target]"|\
                        *": external variable used as boundary term [$target]"|\
                        *": field universe too large [$target]"|\
                        *": index universe too large [$target]"|\
                        *": boundary external term mentions sort [$target]"|\
                        *": boundary term outside grammar [$target]"|\
                        *": recursive field arity in boundary [$target]"|\
                        *": invalid boundary hcom arity [$target]"|\
                        *": invalid boundary fcoe arity [$target]"|\
                        *": invalid boundary face [$target]"|\
                        *": unexpected lambda in boundary [$target]"|\
                        *": dimension used as external term in boundary [$target]"|\
                        *": expected function in boundary [$target]") result=matched-signature-error ;;
                    esac ;;
                '-- expect: reject [InvalidSeal] '*)
                    if [[ $message == *": invalid seal [$target]" ]]; then result=matched-seal-error; fi ;;
                '-- expect: reject [DuplicateDefinition] '*)
                    if [[ $message == *": duplicate definition [$target]" ]]; then result=matched-duplicate-error; fi ;;
                '-- expect: reject [CannotInfer] '*)
                    case "$message" in
                        *": box needs expected type [$target]"|*": vin needs expected type [$target]"|*": lambda needs expected type [$target]"|*": record needs expected type [$target]")
                            result=matched-inference-error ;;
                    esac ;;
                '-- expect: reject [IndexMismatch] '*)
                    if [[ $message == *": constructor index mismatch [$target]" || $message == *": tcoe index arity mismatch [$target]" ]]; then result=matched-index-error; fi ;;
                '-- expect: reject [TypeMismatch] '*)
                    # in_s checks against a subtype and out_s requires one as its argument.
                    if [[ $message == *": type mismatch [$target]" || $message == *": expected subtype [$target]" ]]; then result=matched-type-error; fi ;;
                '-- expect: reject [BoundaryMismatch] '*)
                    case "$message" in
                        *": path boundary mismatch [$target]"|*": hcom cap mismatch [$target]"|*": hcom tube mismatch [$target]"|*": system mismatch [$target]"|*": system type mismatch [$target]")
                            result=matched-boundary-error ;;
                    esac ;;
                '-- expect: reject [ExpectedDataType] '*)
                    if [[ $message == *": expected data type [$target]" || $message == *": expected indexed data type [$target]" ]]; then result=matched-data-error; fi ;;
                '-- expect: reject [ExpectedType] '*)
                    if [[ $message == *": expected a type or pretype [$target]" || $message == *": system sort mismatch [$target]" ]]; then result=matched-formation-error; fi ;;
                '-- expect: reject [ExpectedPath] '*)
                    if [[ $message == *": expected path [$target]" || $message == *": expected path type [$target]" || $message == *": wrong dimension count [$target]" ]]; then result=matched-path-error; fi ;;
                '-- expect: reject [UnboundName] '*)
                    if [[ $message == *": unknown name [$target]" || $message == *": unknown level [$target]" ]]; then result=matched-name-error; fi ;;
            esac
            fi ;;
        *) result=execution-error ;;
    esac
    if [[ $result == rejection-unconfirmed ]]; then
        printf '%s\t%s\t%s\n' "$path" "$header" "$message" >> unresolved.tsv
    fi
    printf '%s\t%s\t%s\n' "$path" "$result" "$message" >> compatibility.tsv
done < <(find upstream/antt/fixtures/{accept,reject} -name '*.core.antt' -type f -print0)
awk -F '\t' '
  NR==1 {next}
  NF!=7 || seen[$1]++ {exit 1}
  { for(i=2;i<=7;i++) if($i !~ /^[0-9]+$/) exit 1 }
  $2<2 || $3<$2 || $4+1<$3 {exit 1}
  $3>peak {peak=$3; input=$1}
  END {if(NR!=1115) exit 1; print "Peak term slots",peak,input}
' metrics.tsv
awk -F '\t' '$2=="positive-failed"{split($3,a,": ");print a[2]}' compatibility.tsv | cut -d'[' -f1 | sort | uniq -c | sort -rn | head -15 || true
awk -F '\t' '$2=="positive-failed"{split($3,a,": ");print $1,a[1]}' compatibility.tsv |
while read -r file label line; do sed -n "${line}p" "$file"; done > first-failures.txt
awk '$1=="data"{print $3,$4,$5,$6}' first-failures.txt | sort | uniq -c | sort -rn | head -12 || true
awk '$1!="data"{print $1,$2,$3}' first-failures.txt | sort | uniq -c | sort -rn | head -12 || true
grep -E 'unexpected-accept|execution-error' compatibility.tsv || true
awk -F '\t' 'NR>1{n[$2]++} END{for(k in n)print k,n[k]; if(NR!=2292 || n["positive-verdict-only"]!=1012 || n["conditional-positive"]!=102 || n["positive-failed"] || n["unexpected-accept"] || n["execution-error"])exit 1}' compatibility.tsv
awk -F '\t' '$2 ~ /^(positive-verdict-only|conditional-positive|matched-)/ {print "CASE " $2 " " $1}' compatibility.tsv | sort
awk -F '\t' '$2 ~ /^(positive-verdict-only|conditional-positive)$/ {print $1}' compatibility.tsv |
while read -r path; do
    if test -f "${path%.antt}.nf"; then
        echo "Sidecar $path"
        head -c 150 "${path%.antt}.nf"
        echo
    fi
done

# Keep the original diagnostic. A refusal alone does not establish the
# requested kernel judgment, including when the expected error is Parse.
awk -F '\t' '
  $2=="positive-failed" && $3 ~ / limit/ { print "LIMIT", $1, $3 }
  $2=="rejection-unconfirmed" {
    if ((getline header < $1) <= 0) exit 1
    close($1)
    split(header,parts," ")
    split($3,message,": ")
    sub(/ \[.*/, "", message[2])
    grouped[parts[4] " / " message[2]]++
  }
  END {for(k in grouped) print "DIAG", grouped[k], k}
' compatibility.tsv | sort -k2,2nr
