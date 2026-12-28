set -euo pipefail
expect_refusal() {
    local kind=$1 input=$2 rc=0 message
    message=$(printf '%s\n' "$input" | ./finite --emit-c 2>&1 > refused.c) || rc=$?
    test "$rc" = 1
    test ! -s refused.c
    [[ $message == "$kind:"* ]]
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
    let before = *slot;
    *slot = 0;
    before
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
    usage=$(./finite < chain.rt 2>&1)
    [[ "$usage" == *'peak call table bytes: 262144'* ]]
    ./finite --emit-c < calls.rt > calls.c
    "$cc" -std=c17 -O2 -Wall -Wextra -Werror -pedantic calls.c calls_oracle.c -o calls_test
    ./calls_test
    ./finite --emit-c < snapshot.rt > snapshot.c
    "$cc" -std=c17 -O2 -Wall -Wextra -Werror -pedantic snapshot.c snapshot_oracle.c -o snapshot_test
    ./snapshot_test
    expect_refusal invalid-fragment '#![total] fn f() -> u8 { 0 } fn f() -> u8 { 1 }'
    expect_refusal invalid-fragment '#![total] fn f(x: u8) -> u8 { x } fn g() -> u8 { f(false) }'
    expect_refusal unsupported '#![total] fn f(x: &mut u8) -> u8 { *x } fn g() -> u8 { f(1) }'
    expect_refusal unclassified '#![total] fn f() -> u8 { f() }'
    expect_refusal invalid-fragment '#[total] fn f() -> u8 { let x: bool = 1; x }'
    expect_refusal invalid-fragment '#[total] fn f(x: &mut u8) -> u8 { let x = *x; *x = 0; x }'
    expect_refusal unclassified '#[total] fn f(flag: bool) -> u8 { if flag { let x = 1; x } else { x } }'
    expect_refusal unsupported '#[total] fn f() -> u8 { let mut x = 1; x }'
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
./finite < chain.rt
for sample in calls snapshot; do
    ./finite --emit-c < "$sample.rt" > "$sample.c"
    clang -std=c17 -fsanitize=address,undefined -fno-sanitize-recover=all "$sample.c" "${sample}_oracle.c" -o sample_test
    ./sample_test
done
./finite --emit-c < examples/dispatch.rt > generated.c
clang -std=c17 -fsanitize=address,undefined -fno-sanitize-recover=all generated.c dispatch_oracle.c -o dispatch_oracle
./dispatch_oracle
