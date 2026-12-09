#!/bin/bash
# ansi-sweep.sh — run the upstream ansi-test suite on a Modus CLI binary.
#
#   scripts/ansi-sweep.sh [-n NSHARDS] BINARY OUTDIR [NAMES-FILE]
#
# Runs the whole suite in NSHARDS parallel processes (default 32), or with
# NAMES-FILE only the tests it names (one process).  Each shard gets its own
# copy of the suite under OUTDIR/trees.  Results:
#   OUTDIR/sN.out      each shard's transcript
#   OUTDIR/pass        names of passing tests, sorted
#   OUTDIR/fail        names of failing tests, sorted
#   OUTDIR/summary     counts, and every shard that did not finish
#
# The suite is upstream ansi-test at a pinned commit, cloned once into
# $MODUS_ANSI_UPSTREAM (default ~/.cache/modus/ansi-test).  Point
# MODUS_ANSI_UPSTREAM at an existing clone to reuse it; the sweep copies the
# commit's tracked files only, so leftovers in a working copy do not leak in.
set -u
ANSI_COMMIT=ca06bd919661af162c67407c9d994e881870bdb3
ANSI_URL=https://gitlab.common-lisp.net/ansi-test/ansi-test.git
here=$(cd "$(dirname "$0")/.." && pwd)
n=32
while getopts "n:" o; do
  case $o in
    n) n=$OPTARG ;;
    *) echo "usage: $0 [-n NSHARDS] BINARY OUTDIR [NAMES-FILE]" >&2; exit 2 ;;
  esac
done
shift $((OPTIND - 1))
[ $# -ge 2 ] || { echo "usage: $0 [-n NSHARDS] BINARY OUTDIR [NAMES-FILE]" >&2; exit 2; }
bin=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
mkdir -p "$2"; out=$(cd "$2" && pwd)
names=
[ $# -ge 3 ] && names=$(cd "$(dirname "$3")" && pwd)/$(basename "$3")
[ -x "$bin" ] || { echo "not executable: $bin" >&2; exit 2; }

src=${MODUS_ANSI_UPSTREAM:-$HOME/.cache/modus/ansi-test}
mkdir -p "$(dirname "$src")"
# Two sweeps started together (the gate runs base and fix at once) must not
# both clone into an empty $src: hold a lock while making sure it is there.
(
  flock 9
  if [ ! -d "$src/.git" ]; then
    git clone -q "$ANSI_URL" "$src" || { echo "cannot clone $ANSI_URL" >&2; exit 2; }
  fi
  git -C "$src" cat-file -e "$ANSI_COMMIT^{commit}" 2>/dev/null \
    || git -C "$src" fetch -q origin || { echo "cannot fetch $ANSI_URL" >&2; exit 2; }
) 9> "$src.lock" || exit 2

rm -rf "$out/trees" "$out/fasl" "$out"/s*.out "$out/pass" "$out/fail" "$out/summary"
mkdir -p "$out/trees"
# A private fasl cache, removed at the end: the shared one in ~/.cache would
# otherwise collect entries keyed by these throwaway tree paths, and a sweep
# should not depend on what earlier runs left there.
export MODUS_FASL_DIR=${MODUS_FASL_DIR:-$out/fasl/}
mkdir -p "$MODUS_FASL_DIR"
pristine=$out/trees/pristine
mkdir -p "$pristine"
git -C "$src" archive "$ANSI_COMMIT" | tar -x -C "$pristine"
cp "$here/test/ansi-upstream/shard.lisp" "$pristine/zz-shard.lisp"

# A test that kills its process (a fault the handler cannot recover, a stack
# overflow) or hangs it must cost that test, not the rest of its shard.  So a
# shard runs as a series of processes: when one stops without ==SHARD-END, or
# prints nothing for $stall seconds, the test it was on is scored FAILX (with a
# CRASH line saying why) and a fresh process resumes after it.  The shard's
# Nth ">>" line is the test at index LO+N-1, which is how the resume point is
# found; in names mode the resume list is the names not yet reported.
stall=${MODUS_ANSI_STALL:-900}
run_shard() { # index lo hi
  local t=$out/trees/t$1 o=$out/s$1.out start=$2 run=$out/trees/run$1 left=$out/trees/left$1
  local pid rc size last now prev name k
  : > "$o"
  [ -n "$names" ] && cp "$names" "$left"
  while :; do
    rm -rf "$t"; cp -a "$pristine" "$t"
    ( cd "$t" && exec env SHARD_LO=$start SHARD_HI=$3 ${names:+SHARD_NAMES=$left} \
        timeout 7200 "$bin" --script zz-shard.lisp < /dev/null > "$run" 2>&1 ) &
    pid=$!
    prev=-1; last=$(date +%s)
    while kill -0 "$pid" 2>/dev/null; do
      sleep 5
      size=$(stat -c %s "$run" 2>/dev/null || echo 0); now=$(date +%s)
      if [ "$size" != "$prev" ]; then prev=$size; last=$now
      elif [ $((now - last)) -ge "$stall" ]; then
        echo "STALL ${stall}s" >> "$run"; pkill -KILL -P "$pid" 2>/dev/null; kill -KILL "$pid" 2>/dev/null
      fi
    done
    wait "$pid"; rc=$?
    cat "$run" >> "$o"
    if grep -qa "==SHARD-END" "$run"; then echo "rc=$rc" >> "$o"; break; fi
    name=$(grep -a '^>>' "$run" | tail -1 | cut -c3-)
    # died before its first test (the suite's LOAD failed): nothing to skip past
    if [ -z "$name" ]; then echo "rc=$rc" >> "$o"; break; fi
    # the test it died in finished if a PASS/FAILX for it follows its >> line
    if [ "$(grep -a '^>>\|^PASS \|^FAILX ' "$run" | tail -1)" = ">>$name" ]; then
      printf 'CRASH %s rc=%s\nFAILX %s\n' "$name" "$rc" "$name" >> "$o"
    fi
    if [ -n "$names" ]; then
      grep -a '^PASS \|^FAILX ' "$o" | awk '{print $2}' | sort -u > "$run.done"
      grep -v -x -F -f "$run.done" "$left" | grep -v -i -x -e "$name" -e "CL-TEST::$name" > "$left.n" || true
      mv "$left.n" "$left"
      [ -s "$left" ] || { echo "==SHARD-END"; echo "rc=0"; } >> "$o"
      [ -s "$left" ] || break
    else
      k=$(grep -ac '^>>' "$run"); start=$((start + k))
      [ "$start" -lt "$3" ] || { echo "==SHARD-END"; echo "rc=0"; } >> "$o"
      [ "$start" -lt "$3" ] || break
    fi
  done
}

# The suite's two tests that check *LOAD-PATHNAME* / *LOAD-TRUENAME* are NIL run
# at the REPL, outside any LOAD (test/ansi-upstream/outside-load.lisp); shard.lisp
# removes them, as upstream's doit.lsp does when it is itself being loaded.
run_outside_load() { # names...
  local t=$out/trees/outside o=$out/sload.out
  rm -rf "$t"; cp -a "$pristine" "$t"
  ( cd "$t" && ONLY="$*" timeout 7200 "$bin" < "$here/test/ansi-upstream/outside-load.lisp" ) > "$o" 2>&1
  echo "rc=$?" >> "$o"
}
outside="LOAD-PATHNAME.1 LOAD-TRUENAME.1"
if [ -n "$names" ]; then
  outside=$(for x in $outside; do grep -qix -e "$x" -e "CL-TEST::$x" "$names" && echo "$x"; done)
fi
[ -n "$outside" ] && run_outside_load $outside &

if [ -n "$names" ]; then
  run_shard 0 0 0
else
  # Split points only: the drivers' pending list.  ansi-test at $ANSI_COMMIT
  # defines 21944 tests (the same names on Modus and SBCL); these shards run
  # 21942, and run_outside_load the other 2.  The last shard runs to the end.
  total=21942
  per=$(( (total + n - 1) / n ))
  for i in $(seq 0 $((n - 1))); do
    hi=$(( (i + 1) * per )); [ "$i" -eq $((n - 1)) ] && hi=1000000
    run_shard "$i" $((i * per)) "$hi" &
  done
fi
wait

cat "$out"/s*.out | grep -a "^PASS "  | awk '{print $2}' | sort -u > "$out/pass"
cat "$out"/s*.out | grep -a "^FAILX " | awk '{print $2}' | sort -u > "$out/fail"
{
  echo "passed=$(wc -l < "$out/pass") failed=$(wc -l < "$out/fail")"
  # tests that killed or hung their process (each also counted in failed)
  crashed=$(cat "$out"/s*.out | grep -a "^CRASH " | sort -u)
  [ -z "$crashed" ] || { echo "crashed=$(echo "$crashed" | wc -l)"; echo "$crashed" | sed "s/^/  /"; }
  # A shard is complete only if it reached ==SHARD-END, exited 0, AND reported every test of
  # its range.  The END marker alone was not enough: a riscv64 shard whose suite LOAD faulted
  # part way (MEMORY-FAULT-ERROR at a DEFPARAMETER) registered no tests in its range, printed
  # ==SHARD 0 775 and ==SHARD-END around zero results, exited 1 -- and the sweep summed 775
  # fewer passes with failed=0 and no INCOMPLETE line, so allarch-ansi.sh said PASS.
  for f in "$out"/s*.out; do
    rc=$(grep -a '^rc=' "$f" | tail -1)
    range=$(grep -a '^==SHARD [0-9]' "$f" | head -1)
    lo=$(echo "$range" | awk '{print $2}'); hi=$(echo "$range" | awk '{print $3}')
    ran=$(grep -ac '^PASS \|^FAILX ' "$f")
    if ! grep -qa "==SHARD-END" "$f" || [ "$rc" != "rc=0" ]; then
      echo "INCOMPLETE $(basename "$f" .out) $rc last=$(grep -a '^>>' "$f" | tail -1)"
    elif [ -z "$names" ] && [ -n "$hi" ] && [ "$hi" -lt 1000000 ] && [ "$ran" -lt $((hi - lo)) ]; then
      echo "INCOMPLETE $(basename "$f" .out) $rc short: ran $ran of $((hi - lo))"
    elif [ "$ran" -eq 0 ]; then
      echo "INCOMPLETE $(basename "$f" .out) $rc short: ran no tests"
    fi
  done
} > "$out/summary"
rm -rf "$out/trees" "$out/fasl"
cat "$out/summary"
# exit 1 when nothing ran or a shard did not finish, so a caller cannot read an
# empty or partial result as a measurement
[ -s "$out/pass" ] || exit 1
! grep -q "^INCOMPLETE" "$out/summary"
