set -eux
bash -n corpus.sh
group=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
test "$(cat "$group/memory.max")" = 3984588800
test "$(cat "$group/memory.swap.max")" = 0
for cc in gcc clang; do
  "$cc" -std=c17 -Wall -Wextra -Werror -pedantic -O2 cedar.c -o cedar
  bash tests.sh
done
set +x
./cedar < upstream/antt/fixtures/accept/core/RussellTwin.core.antt
bash corpus.sh
echo "Peak bytes including compilation"
cat "$group/memory.peak"
cat "$group/memory.events"
test "$(awk '$1=="oom_kill"{print $2}' "$group/memory.events")" = 0
