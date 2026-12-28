set -euo pipefail
base=upstream/rattle/tests/prover
for cc in gcc clang; do
    "$cc" -std=c17 -Wall -Wextra -Werror -pedantic -O2 finite.c -o finite
    for kind in total never_panics minimum dev; do
        src="$base/claims/$kind/src/main.rt"
        if [[ $kind == dev ]]; then src="$base/dev/src/lib.rt"; fi
        if [[ $kind == minimum ]]; then src="$base/linked/helps/src/lib.rt"; fi
        ./finite --emit-c < "$src" > "$kind.c"
        "$cc" -std=c17 -O2 -Wall -Wextra -Werror -pedantic "$kind.c" upstream_oracle.c -o compare
        ./compare "$kind"
    done
done
rc=0
printf '%s\n' '#![never_panics]' 'fn main() -> u8 { 255 + 1 }' | ./finite || rc=$?
test "$rc" = 2
