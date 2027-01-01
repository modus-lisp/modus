#!/bin/bash
# test/run-hosted-threads.sh MODUS [RUNS] [WRAPPER...] -- the hosted threading tests, RUNS times
# each (default 4), every run a fresh process, eight at once: threads, their heaps, actors on two
# threads, handlers and multiple values under collection, the window a clone is born on.  The
# failures here are races: one run says little.  Then the negative control, which takes thread 2's
# own window away: a batch of it that comes back clean means hosted-mv-handler is not testing
# anything.
#   test/run-hosted-threads.sh ./modus
#   test/run-hosted-threads.sh ./modus-aarch64 2 qemu-aarch64-static
# Exit 0 when every run of every test passed and the control was caught.
BIN=$1; RUNS=${2:-4}; shift; shift
[ -x "$BIN" ] || { echo "run-hosted-threads: no executable $BIN"; exit 2; }
BIN=$(cd "$(dirname "$BIN")" && pwd)/$(basename "$BIN")
cd "$(dirname "$0")" || exit 2
# The long ones first (under qemu: a minute for the first, 20 s for the next two).
TESTS="hosted-thread-gc-stress sb-thread-handlers-gc hosted-sb-thread
hosted-thread-gc-concurrent hosted-threads hosted-thread-regions hosted-thread-gc
hosted-thread-lisp hosted-thread-actors hosted-blocking-receive hosted-mv-handler
hosted-many-threads stw-waking-sleeper stw-start-thread slice-overflow worker-compile clone-tls native-tier-threads thread-exits
sap-heap-check sap-in-region mv-extras-parked values-list-parked values-functions-thread
mutex-trylock-parked"
# thread-heap-space, once at each: --dynamic-space-size (an image that has no such option runs its
# own heap).  4100MB with 16 MB thread heaps is where a wrong clear hits a running thread.
SPACES="256MB 1500MB 4100MB"
OUT=$(mktemp -d) || exit 2
trap 'rm -rf "$OUT"' EXIT
export BIN OUT
one() { # NAME RUN WRAPPER...
  local t=$1 i=$2; shift; shift
  MODUS_FASL=0 timeout 300 "$@" "$BIN" --script "$t.lisp" < /dev/null 2>&1 | tr -d '\0' > "$OUT/$t.$i"
}
export -f one
space() { # SIZE WRAPPER...
  local z=$1; shift
  MODUS_THREAD_HEAP=16 MODUS_FASL=0 timeout 300 "$@" "$BIN" --dynamic-space-size "$z" \
    --script thread-heap-space.lisp < /dev/null 2>&1 | tr -d '\0' > "$OUT/thread-heap-space.$z"
}
for i in $(seq "$RUNS"); do for t in $TESTS hosted-mv-handler-unsync; do echo "$t $i"; done; done |
  xargs -P 8 -L 1 bash -c 'one "${@: -2}" "${@:1:$#-2}"' _ "$@"
bad=0 n=0
for t in $TESTS; do
  ok=$(grep -a -l -E '^ALL PASS$|: PASS( |$)' "$OUT/$t".* 2>/dev/null | wc -l); n=$((n + RUNS))
  if [ "$ok" != "$RUNS" ]; then
    bad=$((bad + RUNS - ok))
    f=$(grep -a -L -E '^ALL PASS$|: PASS( |$)' "$OUT/$t".* | head -1)
    echo "$t: $ok of $RUNS; one that failed ends: $(grep -a . "$f" | tail -1 | cut -c1-160)"
  fi
done
for z in $SPACES; do
  space "$z" "$@"; n=$((n + 1))
  grep -a -q ': PASS$' "$OUT/thread-heap-space.$z" ||
    { bad=$((bad + 1)); echo "thread-heap-space at $z ends: $(grep -a . "$OUT/thread-heap-space.$z" | tail -1 | cut -c1-160)"; }
done
# hosted-arena-room: what lies above region 0, then more live than fits, copied each way.  The heap
# full of live data is x86-64's alone: the other collectors compare on every copy.
room() { # FILL SIZE WRAPPER...
  local f=$1 z=$2; shift; shift
  ARENA_ROOM_FILL=$f MODUS_FASL=0 timeout 300 "$@" "$BIN" --dynamic-space-size "$z" \
    --script hosted-arena-room.lisp < /dev/null > "$OUT/hosted-arena-room.$f.$z" 2>&1
}
for z in 256MB 1792MB; do
  room "" "$z" "$@"; n=$((n + 1))
  grep -a -q ': PASS$' "$OUT/hosted-arena-room..$z" ||
    { bad=$((bad + 1)); echo "hosted-arena-room at $z ends: $(grep -a . "$OUT/hosted-arena-room..$z" | tail -1 | cut -c1-160)"; }
done
if [ $# = 0 ]; then
  for f in 0 1; do
    room "$f" 256MB; c=$?; n=$((n + 1))
    { [ "$c" = 137 ] && grep -a -q 'heap exhausted' "$OUT/hosted-arena-room.$f.256MB"; } ||
      { bad=$((bad + 1)); echo "hosted-arena-room, full, direction $f: exit $c, $(grep -a . "$OUT/hosted-arena-room.$f.256MB" | tail -1 | cut -c1-160)"; }
  done
fi
# A core saved after threads have run, and threads in the process it starts: a runner of its own
# (under qemu it takes minutes: run it by itself).
if [ $# = 0 ]; then
  n=$((n + 1)); ./run-save-after-threads.sh "$BIN" > "$OUT/save-after-threads" 2>&1 ||
    { bad=$((bad + 1)); cut -c1-200 "$OUT/save-after-threads"; }
fi
# gc-tenure-arena: a tenured heap whose young halves the lock arena can overfill (x86-64, AArch64).
tenured() { # SIZE MODE WRAPPER...
  local z=$1 m=$2; shift; shift
  TENURE_ARENA=$m MODUS_FASL=0 timeout 300 "$@" "$BIN" --dynamic-space-size "$z" \
    --script gc-tenure-arena.lisp < /dev/null > "$OUT/gc-tenure-arena.$m.$z" 2>&1
}
export -f tenured
if MODUS_FASL=0 "$@" "$BIN" --eval '(unless (or (member :x86-64 *features*) (member :arm64 *features*)) (sb-ext:exit :code 3 :abort t))' --quit > /dev/null 2>&1 < /dev/null; then
  for z in 256MB 1792MB; do for m in "" young:4 young:32 lock nopromote oldfull; do echo "$z '$m'"; done; done |
    xargs -P 4 -L 1 bash -c 'tenured "${@: -2}" "${@:1:$#-2}"' _ "$@"
  for z in 256MB 1792MB; do for m in "" young:4 young:32 lock nopromote oldfull; do
    n=$((n + 1))
    grep -a -q ': PASS$' "$OUT/gc-tenure-arena.$m.$z" ||
      { bad=$((bad + 1)); echo "gc-tenure-arena $m at $z ends: $(grep -a . "$OUT/gc-tenure-arena.$m.$z" | tail -1 | cut -c1-160)"; }
  done; done
  tenured 256MB full "$@"; c=$?; n=$((n + 1))
  { [ "$c" = 137 ] && grep -a -q -i 'heap exhausted' "$OUT/gc-tenure-arena.full.256MB"; } ||
    { bad=$((bad + 1)); echo "gc-tenure-arena, full: exit $c, $(grep -a . "$OUT/gc-tenure-arena.full.256MB" | tail -1 | cut -c1-160)"; }
fi
clean=$(grep -a -l 'THE CONTROL CAME BACK CLEAN' "$OUT"/hosted-mv-handler-unsync.* 2>/dev/null | wc -l)
if [ "$clean" = "$RUNS" ]; then echo "hosted-mv-handler-unsync: clean in all $RUNS runs; the control controls nothing"; bad=$((bad + 1)); fi
echo "hosted-threads: $((n - bad)) of $n, control caught $((RUNS - clean)) of $RUNS"
[ "$bad" = 0 ]
