set -euo pipefail
base=upstream/rattle/tests/prover
# Link a real upstream helper through a private wrapper. Both files
# declare at_most, so an accidental flat namespace would fail here.
cat > bridge.rt <<'RT'
fn at_most(x: u8, y: u8) -> u8 ensures { result ≤ y } { helps::at_most(x,y) }
pub fn bound(x: u8, y: u8) -> u8 ensures { result ≤ y } { at_most(x,y) }
RT
cat > linked.rt <<'RT'
#![total]
use bridge::bound;
fn main(a: u8, b: u8) -> u8 ensures { result ≤ a × result ≤ b } { bound(a,b) }
RT
for cc in gcc clang; do
    "$cc" -std=c17 -Wall -Wextra -Werror -pedantic -O2 finite.c -o finite
    for kind in total never_panics total_spec partial_spec minimum dev; do
        src="$base/claims/$kind/src/main.rt"
        if [[ $kind == dev ]]; then src="$base/dev/src/lib.rt"; fi
        if [[ $kind == minimum ]]; then src="$base/linked/helps/src/lib.rt"; fi
        ./finite --emit-c < "$src" > "$kind.c"
        "$cc" -std=c17 -O2 -Wall -Wextra -Werror -pedantic "$kind.c" upstream_oracle.c -o compare
        ./compare "$kind"
        if [[ $kind == total_spec || $kind == partial_spec ]]; then
            # Keep the body intact, change only the promised value.
            rc=0
            message=$(sed 's/result ≡ 3/result ≡ 4/' "$src" |
                ./finite --emit-c 2>&1 > rejected.c) || rc=$?
            [[ $rc == 2 && ! -s rejected.c && $message == *'postcondition in main'* ]]
        fi
    done
    ./finite --link helps "$base/linked/helps/src/lib.rt" --link bridge bridge.rt --emit-c < linked.rt > linked.c
    "$cc" -std=c17 -O2 -Wall -Wextra -Werror -pedantic linked.c upstream_oracle.c -o compare
    ./compare minimum
done
rc=0
printf '%s\n' '#![never_panics]' 'fn main() -> u8 { 255 + 1 }' | ./finite || rc=$?
test "$rc" = 2
