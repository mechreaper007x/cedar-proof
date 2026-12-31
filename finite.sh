set -euo pipefail
expect_refusal() {
    local kind=$1 input=$2 rc=0 message
    message=$(printf '%s\n' "$input" | ./finite --emit-c 2>&1 > refused.c) || rc=$?
    test "$rc" = 1
    test ! -s refused.c
    [[ $message == "$kind:"* ]]
}
# A linked helper's precondition is checked in every reachable caller.
cat > partial.rt <<'RT'
fn hidden() -> u8 ensures { result ≡ 1 } { 1 }
pub fn plus(x: u8) -> u8 requires { x < 255 } ensures { result ≡ x + 1 } { x + hidden() }
RT
link_failure() {
    local expected=$1 code=$2 source=$3 message rc=0
    shift 3
    message=$(printf '%s\n' "$source" | ./finite --emit-c "$@" 2>&1 > refused.c) || rc=$?
    if [[ $rc != "$code" || -s refused.c || $message != *"$expected"* ]]; then
        printf 'Expected %s (exit %s), got %s (exit %s)\n' "$expected" "$code" "$message" "$rc" >&2
        return 1
    fi
}
test_links() {
    local total='fn inc(x: u8) -> u8 spec { λ run. total (λ _ _. panics_only_if ⊥) (λ _ x. x < 255) run (λ _ x result. result ≡ x + 1) }'
    local partial='fn sample() -> u8 spec { λ run. partial (λ _. any_effects) (λ _. ⊤) run (λ _ result. result ≡ 3) }'
    printf '%s\n' "$total { x + 1 }" | ./finite
    local divide='fn divide(x: u8, y: u8) -> u8 spec { λ run. total (λ _ _ _. no_effects) (λ _ _ y. 0 < y) run (λ _ x y result. result ≡ x / y) }'
    printf '%s\n' "$divide { x / y }" | ./finite
    link_failure 'anonymous parameter' 1 "${divide/0 < y/x < y} { x / y }"
    link_failure 'anonymous result' 1 "${divide/y result./y _.} { x / y }"
    link_failure 'spec binder mismatch' 1 "${divide/x y result/y x result} { x / y }"
    link_failure 'beside safety mark' 1 "#[total] $divide { x / y }"
    link_failure 'postcondition' 2 "$total { x }"
    link_failure 'postcondition' 2 "$partial { 2 }"
    link_failure 'partial spec may panic' 1 "$partial { 255 + 1 }"
    link_failure 'overflow' 2 "$total { x + 1 + 1 - 1 }"
    link_failure 'total effect policy' 1 "${total/⊥/⊤} { x + 1 }"
    link_failure 'partial effect policy' 1 "${partial/any_effects/unknown} { 3 }"
    link_failure 'unsatisfiable precondition' 1 "${partial/⊤/⊥} { 3 }"
    link_failure 'unknown parameter' 1 "${partial/result ≡/other ≡} { 3 }"
    # The caller is shorter than its dependency. Any inherited suffix
    # would make the parser continue past the end of this function.
    printf '%s\n' '#[total] fn f() -> u8 { lib::plus(1) }' |
        ./finite --link lib partial.rt
    local caller='#[total] fn run(x: u8) -> u8 { lib::plus(x) }'
    link_failure 'module not linked' 1 "$caller"
    link_failure 'callee precondition' 2 "$caller" --link lib partial.rt
    link_failure 'private function' 1 '#[total] fn run() -> u8 { lib::hidden() }' --link lib partial.rt
    link_failure 'unknown module function' 1 'use lib::missing;' --link lib partial.rt
    link_failure 'duplicate module' 1 "$caller" --link lib partial.rt --link lib partial.rt
    link_failure 'duplicate import' 1 'use a::plus; use b::plus;' --link a partial.rt --link b partial.rt
    link_failure 'unknown parameter' 1 '#[total] fn run() -> u8 { plus(0) }' --link lib partial.rt
    link_failure 'no supported specification' 1 'fn run() -> u8 { 0 }' --link lib chain.rt
    link_failure 'postcondition' 2 '#[total] fn run() -> u8 { 0 }' --link bad broken.rt
}
printf '%s\n' 'pub fn bad() -> u8 ensures { result ≡ 1 } { 0 }' > broken.rt
# A helper swaps two independent slots. Reverse argument order at
# the call site to catch writeback indexed by parameter position.
cat > exchange.rt <<'RT'
pub fn swap(a: &mut u8, b: &mut u8) -> u8
    ensures { (a.new ≡ b.old) × (b.new ≡ a.old) × (result ≡ a.old) }
{
    let old = *a;
    *a = *b;
    *b = old;
    old
}
RT
cat > exchange_main.rt <<'RT'
use exchange::swap;
fn reverse(x: &mut u8, y: &mut u8) -> u8
    ensures { (x.new ≡ y.old) × (y.new ≡ x.old) × (result ≡ y.old) }
{ swap(&mut *y, x) }
RT
cat > exchange_oracle.c <<'C'
#include <assert.h>
#include <stdint.h>
#include <stddef.h>
int cedar_call(uint8_t *,size_t,uint8_t *);
int main(void) {
    for(unsigned x=0;x<256;x++) for(unsigned y=0;y<256;y++) {
        uint8_t s[]={(uint8_t)x,(uint8_t)y}, out=0;
        assert(!cedar_call(s,2,s+1) && s[0]==x && s[1]==y);
        assert(cedar_call(s,2,&out) && s[0]==y && s[1]==x && out==y);
        assert(cedar_call(s,2,&out) && s[0]==x && s[1]==y && out==x);
    }
}
C
cat > guarded.rt <<'RT'
#![total]
fn flip(x: &mut bool) -> bool
    ensures { ((x.old ≡ false) → (x.new ≡ true)) × ((x.old ≡ true) → (x.new ≡ false)) × (result ≡ x.new) }
{ *x = *x == false; *x }
fn guarded(x: &mut bool, gate: bool) -> bool
    ensures { ((gate ≡ false) → (x.new ≡ x.old)) ×
              ((gate ≡ true) → (((x.old ≡ false) → (x.new ≡ true)) × ((x.old ≡ true) → (x.new ≡ false)) × (result ≡ x.new))) × ((gate ≡ false) → (result ≡ false)) }
{ gate && flip(x) }
RT
cat > guarded_oracle.c <<'C'
#include <assert.h>
#include <stdint.h>
#include <stddef.h>
int cedar_call(uint8_t *,size_t,uint8_t *);
int main(void) {
    for(unsigned x=0;x<2;x++) for(unsigned gate=0;gate<2;gate++) {
        uint8_t s[]={(uint8_t)x,(uint8_t)gate}, out=2;
        assert(cedar_call(s,2,&out));
        assert(s[0]==(x^gate) && s[1]==gate && out==(gate && !x));
    }
}
C
cat > shared.rt <<'RT'
#![total]
pub fn same(a: &u8, b: &u8) -> bool { *a == *b }
pub fn read(x: &u8) -> u8 ensures { result ≡ x.now } { *x }
pub fn successor(x: &u8) -> u8
    requires { x.now < 255 }
    ensures { result ≡ x.now + 1 }
{ *x + 1 }
pub fn pass(a: &u8, b: u8) -> u8 { if *a == b { b } else { *a } }
pub fn clear(x: &mut u8) -> u8 { *x = 0; *x }
RT
cat > shared_main.rt <<'RT'
use lib::same;
use lib::read;
fn snapshot(x: &mut u8, y: &u8) -> u8
    ensures { (result ≡ x.old) × (x.new ≡ y.now) }
{
    let old = lib::pass(&*x, read(x));
    let ok = same(x, &*x) && same(y, y) && same(&old, x);
    let zero = lib::clear(x);
    *x = read(y);
    if ok && same(&zero, &0) { old } else { 0 }
}
RT
cat > shared_oracle.c <<'C'
#include <assert.h>
#include <stdint.h>
#include <stddef.h>
int cedar_call(uint8_t *,size_t,uint8_t *);
int main(void) {
    for(unsigned x=0;x<256;x++) for(unsigned y=0;y<256;y++) {
        uint8_t slots[]={(uint8_t)x,(uint8_t)y}, out=0;
        assert(cedar_call(slots,2,&out));
        assert(out==x && slots[0]==y && slots[1]==y);
    }
}
C
cat > shared_bound.rt <<'RT'
fn advance(x: &mut u8, allowed: &bool) -> u8
    requires { (allowed.now ≡ true) × (x.old < 255) }
    ensures { (result ≡ x.old + 1) × (x.new ≡ result) × (allowed.now ≡ true) }
{
    *x = lib::successor(&*x);
    *x
}
RT
cat > shared_bound_oracle.c <<'C'
#include <assert.h>
#include <stdint.h>
#include <stddef.h>
int cedar_call(uint8_t *,size_t,uint8_t *);
int main(void) {
    for(unsigned x=0;x<256;x++) for(unsigned flag=0;flag<=2;flag++) {
        uint8_t s[]={(uint8_t)x,(uint8_t)flag}, out=42;
        int accepted=cedar_call(s,2,&out);
        assert(accepted==(flag==1 && x<255));
        assert(s[1]==flag);
        if(accepted) assert(s[0]==x+1 && out==x+1);
        else assert(s[0]==x && out==42);
    }
}
C
test_shared() {
    ./finite --emit-c --link lib shared.rt < shared_bound.rt > shared_bound.c
    "$@" shared_bound.c shared_bound_oracle.c -o shared_bound_test
    ./shared_bound_test
    ./finite --emit-c --link lib shared.rt < shared_main.rt > shared.c
    "$@" shared.c shared_oracle.c -o shared_test
    ./shared_test
    printf '%s\n' 'pub use lib::{read, same,}; use lib::clear;' > exports.rt
    printf '%s\n' 'pub use relay::read;' > onward.rt
    local modules=(--link lib shared.rt --link relay exports.rt --link onward onward.rt)
    printf '%s\n' 'fn run(x: u8) -> u8 ensures { result ≡ x } { onward::read(&x) }' | ./finite "${modules[@]}"
    link_failure 'unknown module function' 1 'use relay::clear;' "${modules[@]}"
    link_failure 'unknown module function' 1 'use onward::same;' "${modules[@]}"
    link_failure 'duplicate import' 1 'use relay::{same, same};' "${modules[@]}"
    link_failure 'duplicate import' 1 'use lib::read; use onward::read;' "${modules[@]}"
    link_failure 'private function' 1 'pub use lib::{plus,hidden};' --link lib partial.rt
    local run='#[total] fn run(x: &mut u8) -> u8'
    local local_run='#[total] fn local_run() -> u8 { let mut a = 1;'
    link_failure 'conflicting shared borrow' 1 "$local_run lib::pass(&a, if true { a = 2; a } else { 0 }) }" --link lib shared.rt
    link_failure 'conflicting shared borrow' 1 "$local_run lib::pass(&a, lib::pass(&a, 0) + if true { a = 2; a } else { 0 }) }" --link lib shared.rt
    printf '%s\n' "$local_run let b = lib::pass(&a, if true { let mut a = 0; a = 2; a } else { 0 }); a = b; a }" | ./finite --link lib shared.rt
    link_failure 'conflicting shared borrow' 1 "$run { lib::pass(x, lib::clear(x)) }" --link lib shared.rt
    link_failure 'conflicting shared borrow' 1 "$run { lib::pass(x, if true { *x = 0; 0 } else { 0 }) }" --link lib shared.rt
    link_failure 'expected exclusive reference' 1 '#[total] fn bad(x: &u8) -> u8 { *x = 1; *x }'
    link_failure 'expected mutable reference' 1 '#[total] fn bad(x: &u8) -> u8 { lib::clear(x) }' --link lib shared.rt
    link_failure 'expected shared reference' 1 '#[total] fn bad(x: u8) -> u8 { lib::read(x) }' --link lib shared.rt
    link_failure 'type mismatch' 1 '#[total] fn bad(x: &bool) -> u8 { lib::read(x) }' --link lib shared.rt
    for term in x x.old x.new; do
        link_failure 'expected .now' 1 "fn bad(x: &u8) -> u8 ensures { result ≡ $term } { *x }"
    done
    link_failure 'invalid reference phase' 1 'fn bad(x: &mut u8) -> u8 ensures { result ≡ x.now } { *x }'
    link_failure 'postcondition' 2 'fn bad(x: &u8) -> u8 ensures { result ≡ x.now } { 0 }'
    link_failure 'callee precondition' 2 "$run { lib::successor(x) }" --link lib shared.rt
}
cat > quotient.rt <<'RT'
fn divide(x: &mut u8, y: u8) -> u8
    requires { 0 < y }
    ensures { (result ≡ x.old / y) × (x.new < y) × (x.old ≡ x.new + result * y) }
{
    let q = *x / y;
    *x = *x % y;
    let check = *x + q * y;
    if check == q * y + *x { q } else { 0 }
}
RT
cat > quotient_oracle.c <<'C'
#include <assert.h>
#include <stdint.h>
#include <stddef.h>
int cedar_call(uint8_t *,size_t,uint8_t *);
int main(void) {
    for(unsigned x=0;x<256;x++) for(unsigned y=0;y<256;y++) {
        uint8_t s[]={(uint8_t)x,(uint8_t)y}, out=123;
        assert(cedar_call(s,2,&out)==(y!=0));
        assert(s[1]==y);
        if(y) assert(out==x/y && s[0]==x%y);
        else assert(s[0]==x && out==123);
    }
}
C
cat > interface.rt <<'RT'
unsafe extern "Rattle" {
    pub safe fn inc(x: &mut u8) -> u8
        requires { x.old < 255 }
        ensures { (x.new ≡ x.old + 1) × (result ≡ x.new) };
}
RT
cat > concrete.rt <<'RT'
#![total]
pub fn extra() -> u8 { 1 }
pub fn inc(slot: &mut u8) -> u8 requires { slot.old < 255 } { *slot += extra(); *slot }
RT
test_binding() {
    local src='fn run(x: &mut u8) -> u8 requires { x.old < 255 } ensures { (result ≡ x.old + 1) × (result ≡ x.new) } { api::inc(x) }'
    printf '%s\n' "$src" | ./finite --bind api interface.rt concrete.rt --emit-c > bound.c
    "$@" -c bound.c -o bound.o
    link_failure 'unknown module function' 1 '#[total] fn run() -> u8 { api::extra() }' --bind api interface.rt concrete.rt
    sed 's/< 255/< 254/' concrete.rt > narrow.rt
    link_failure 'callee precondition' 2 "$src" --bind api interface.rt narrow.rt
    sed 's/slot += extra()/slot += 0/' concrete.rt > stale.rt
    link_failure 'postcondition in inc' 2 "$src" --bind api interface.rt stale.rt
    printf '%s\n' '#[total] pub fn inc(x: &u8) -> u8 { *x }' > signature.rt
    link_failure 'binding signature' 1 "$src" --bind api interface.rt signature.rt
    sed 's/pub fn inc/fn inc/' concrete.rt > private.rt
    link_failure 'missing public implementation' 1 "$src" --bind api interface.rt private.rt
}
test_exchange() {
    test_binding "$@"
    ./finite --emit-c < quotient.rt > quotient.c
    "$@" quotient.c quotient_oracle.c -o quotient_test
    ./quotient_test
    link_failure 'zero divisor' 2 '#[total] fn f(x: u8) -> u8 { 1 / x }'
    link_failure 'zero divisor' 2 '#[total] fn f(x: u8) -> u8 { 1 % x }'
    link_failure 'zero divisor in contract' 1 'fn f(x: u8) -> u8 ensures { result ≡ 1 / x } { 1 }'
    link_failure 'overflow' 2 '#[total] fn f(x: u8) -> u8 { x * 2 }'
    link_failure 'contract arithmetic range' 1 'fn f() -> u8 ensures { result < 255 * 255 * 255 * 255 } { 0 }'
    test_shared "$@"
    ./finite --emit-c < guarded.rt > guarded.c
    "$@" guarded.c guarded_oracle.c -o guarded_test
    ./guarded_test
    local usage
    usage=$(./finite --emit-c --link exchange exchange.rt < exchange_main.rt 2>&1 > exchange.c) ||
        { echo "$usage" >&2; exit 1; }
    [[ "$usage" == *'peak call table bytes: 262144'* ]]
    "$@" exchange.c exchange_oracle.c -o exchange_test
    ./exchange_test
    local prefix='#![total] fn set(x: &mut u8, v: u8) -> u8 { *x = v; v } fn run(y: &mut u8) -> u8'
    link_failure 'conflicting compound update' 1 "$prefix { *y += set(y,0); *y }"
    link_failure 'conflicting compound update' 1 "$prefix { *y -= if true { *y = 0; 0 } else { 0 }; *y }"
    printf '%s\n' "$prefix { *y -= *y; set(y,0) }" | ./finite
    link_failure 'conflicting mutable borrow' 1 "$prefix { set(y, *y) }"
    link_failure 'conflicting mutable borrow' 1 "$prefix { set(y, set(y,1)) }"
    link_failure 'conflicting mutable borrow' 1 "$prefix { set(y, if true { *y = 1; 1 } else { 0 }) }"
    link_failure 'conflicting mutable borrow' 1 '#[total] fn bad(x: &mut u8) -> u8 { exchange::swap(x,x) }' --link exchange exchange.rt
    link_failure 'expected mutable reference' 1 '#[total] fn bad(x: u8) -> u8 { exchange::swap(x,x) }' --link exchange exchange.rt
    link_failure 'postcondition' 2 'fn bad(x: &mut u8,y: &mut u8) -> u8 ensures { x.new ≡ x.old } { exchange::swap(x,y) }' --link exchange exchange.rt
    printf '%s\n' "$prefix { let a = set(y,1); set(y,a) }" | ./finite
}
# Mixed input radices, nested calls and a partial helper returning 255.
cp examples/calls.rt calls.rt
# Three consecutive tables, with two needed simultaneously. The first
# helper is unused but still checked. A later caller reuses the second.
cat > chain.rt <<'RT'
#![total]
fn unused(x: u8, y: u8) -> u8 { x }
fn first(x: u8, y: u8) -> u8 { y }
fn second(x: u8, y: u8) -> u8 { first(x,y) }
fn third(x: u8, y: u8) -> u8 { second(x,y) }
fn fourth(x: u8, y: u8) -> bool ensures { result ≡ true } { second(x,y) == third(x,y) }
RT
cat > calls_oracle.c <<'C'
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
int cedar_fn_0(uint8_t *,size_t,uint8_t *);
int cedar_call(uint8_t *,size_t,uint8_t *);
int main(void) {
    for(unsigned x=0;x<256;x++) for(unsigned flag=0;flag<2;flag++) {
        uint8_t args[]={(uint8_t)x,(uint8_t)flag}, result=17;
        assert(cedar_call(args,2,&result));
        assert(result==((flag && x<255) ? x+1 : 0));
        assert(args[0]==x && args[1]==flag);
    }
    uint8_t arg=255,result=19;
    assert(!cedar_fn_0(&arg,1,&result) && arg==255 && result==19);
}
C
cat > snapshot.rt <<'RT'
fn read_then_clear(slot: &mut u8) -> u8
    ensures { (result ≡ slot.old) × (slot.new ≡ 0) }
{
    let mut saved = *slot;
    let before = saved;
    *slot = 0;
    let mut flag = false;
    flag = saved == 255;
    let check = if flag { saved -= 1; saved + 1 } else { saved += 1; saved - 1 };
    let saved = if flag { saved + 1 } else { saved - 1 };
    if saved == check && check == before { saved } else { 255 + 1 }
}
RT
cat > snapshot_oracle.c <<'C'
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
int cedar_call(uint8_t *,size_t,uint8_t *);
int main(void) {
    for(unsigned i=0;i<256;i++) {
        uint8_t slot=(uint8_t)i, value=42;
        assert(cedar_call(&slot,1,&value));
        assert(slot==0 && value==i);
    }
}
C
for cc in gcc clang; do
    "$cc" -std=c17 -O2 -Wall -Wextra -Werror -pedantic finite.c -o finite
    test_links
    test_exchange "$cc" -std=c17 -O2 -Wall -Wextra -Werror -pedantic
    usage=$(./finite < chain.rt 2>&1) || { echo "$usage" >&2; exit 1; }
    [[ "$usage" == *'peak call table bytes: 262144'* ]]
    ./finite --emit-c < calls.rt > calls.c
    "$cc" -std=c17 -O2 -Wall -Wextra -Werror -pedantic calls.c calls_oracle.c -o calls_test
    ./calls_test
    ./finite --emit-c < snapshot.rt > snapshot.c
    "$cc" -std=c17 -O2 -Wall -Wextra -Werror -pedantic snapshot.c snapshot_oracle.c -o snapshot_test
    ./snapshot_test
    expect_refusal invalid-fragment '#![total] fn f() -> u8 { 0 } fn f() -> u8 { 1 }'
    expect_refusal invalid-fragment '#![total] fn f(x: u8) -> u8 { x } fn g() -> u8 { f(false) }'
    expect_refusal invalid-fragment '#![total] fn f(x: &mut u8) -> u8 { *x } fn g() -> u8 { f(1) }'
    expect_refusal unclassified '#![total] fn f() -> u8 { f() }'
    expect_refusal invalid-fragment '#[total] fn f() -> u8 { let x: bool = 1; x }'
    expect_refusal invalid-fragment '#[total] fn f(x: &mut u8) -> u8 { let x = *x; *x = 0; x }'
    expect_refusal unclassified '#[total] fn f(flag: bool) -> u8 { if flag { let x = 1; x } else { x } }'
    expect_refusal invalid-fragment '#[total] fn f() -> u8 { let mut x = 1; let x = x; x = 2; x }'
    expect_refusal invalid-fragment '#[total] fn f() -> u8 { let mut x = 1; x = false; x }'
    expect_refusal unsupported '#[total] fn f() -> u8 { let mut x = 1; x += if true { x = 3; x } else { 0 }; x }'
    link_failure overflow 2 '#[total] fn f(a: u8) -> u8 { let mut x = a; x += 1; x }'
    link_failure underflow 2 '#[total] fn f(a: u8) -> u8 { let mut x = a; x -= 1; x }'
    expect_refusal unsupported 'use other::claim;'
    expect_refusal unsupported 'fn id<T>(a: T) -> T { a }'
    expect_refusal invalid-fragment '#[total] fn f(x: bool, x: u8) -> u8 { x }'
    expect_refusal limit '#[total] fn f(a: u8, b: u8, c: u8) -> u8 { a }'
    expect_refusal unclassified 'fn ('
    ./finite --emit-c < examples/dispatch.rt > generated.c
    wc -c generated.c
    test "$(wc -c < generated.c)" -lt 8192
    "$cc" -std=c17 -O1 -Wall -Wextra -Werror -pedantic generated.c dispatch_oracle.c -o dispatch_oracle
    ./dispatch_oracle
done
rc=0
message=$(sed 's/if x < 255/if x <= 255/' calls.rt | ./finite --emit-c 2>&1 > invalid.c) || rc=$?
test "$rc" = 2
test ! -s invalid.c
[[ "$message" == *'callee precondition'*'x=255'* ]]
for mutation in 's/>=/>/' 's/+= 1/+= 2/' 's/if \*assigned/if false/' 's/if \*assigned/if true/'; do
    rc=0
    sed "$mutation" examples/dispatch.rt | ./finite --emit-c > invalid.c || rc=$?
    test "$rc" = 2
    test ! -s invalid.c
done
rc=0
printf '%s\n' 'fn inc(x: u8) -> u8 ensures { result ≡ x + 1 } { x + 1 }' | ./finite || rc=$?
test "$rc" = 2
printf '%s\n' 'fn inc(x: u8) -> u8 requires { x < 255 } ensures { result ≡ x + 1 } { x + 1 }' | ./finite
clang -std=c17 -fsanitize=address,undefined -fno-sanitize-recover=all finite.c -o finite
test_links
test_exchange clang -std=c17 -fsanitize=address,undefined -fno-sanitize-recover=all
./finite < chain.rt
for sample in calls snapshot; do
    ./finite --emit-c < "$sample.rt" > "$sample.c"
    clang -std=c17 -fsanitize=address,undefined -fno-sanitize-recover=all "$sample.c" "${sample}_oracle.c" -o sample_test
    ./sample_test
done
./finite --emit-c < examples/dispatch.rt > generated.c
clang -std=c17 -fsanitize=address,undefined -fno-sanitize-recover=all generated.c dispatch_oracle.c -o dispatch_oracle
./dispatch_oracle
