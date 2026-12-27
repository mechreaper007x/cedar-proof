set -euo pipefail
for cc in gcc clang; do
    "$cc" -std=c17 -O2 -Wall -Wextra -Werror -pedantic finite.c -o finite
    ./finite --emit-c < examples/dispatch.rt > generated.c
    wc -c generated.c
    test "$(wc -c < generated.c)" -lt 8192
    "$cc" -std=c17 -O1 -Wall -Wextra -Werror -pedantic generated.c dispatch_oracle.c -o dispatch_oracle
    ./dispatch_oracle
done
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
./finite --emit-c < examples/dispatch.rt > generated.c
clang -std=c17 -fsanitize=address,undefined -fno-sanitize-recover=all generated.c dispatch_oracle.c -o dispatch_oracle
./dispatch_oracle
