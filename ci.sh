set -eux
bash -n corpus.sh
group=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
test "$(cat "$group/memory.max")" = 3984588800
test "$(cat "$group/memory.swap.max")" = 0
for cc in gcc clang; do
  "$cc" -std=c17 -Wall -Wextra -Werror -pedantic -O2 cedar.c -o cedar
  bash tests.sh
done
clang -std=c17 -g -O1 -fsanitize=address,undefined -fno-sanitize-recover=all cedar.c -o cedar
export ASAN_OPTIONS=exitcode=97 UBSAN_OPTIONS=exitcode=98
bash tests.sh
clang -std=c17 -O2 cedar.c -o cedar
set +x
./cedar < upstream/antt/fixtures/accept/core/RussellTwin.core.antt
bash corpus.sh
awk -F '\t' '$2=="positive-verdict-only" || $2=="conditional-positive" || $2=="matched-type-error"{print "BASE " $2 " " $1}' compatibility.tsv | sort
echo "Peak bytes including compilation"
cat "$group/memory.peak"
cat "$group/memory.events"
test "$(awk '$1=="oom_kill"{print $2}' "$group/memory.events")" = 0
