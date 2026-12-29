#!/bin/bash
# test/run-save-after-threads.sh MODUS [WRAPPER...] -- a core saved by a process that has run threads
# (lib/save-image.lisp, net/hosted-sync.lisp "a core carries no thread runtime").
#
# The core used to say that the process was set up for threads, and the restored process was not:
# its first MAKE-THREAD ran the new thread on the main thread's heap, with no lock.  Each case of
# test/save-after-threads.lisp saves a core, and the process started from it checks what was kept
# and runs threads of its own.  Then a core of a restored process, and cores restored with another
# heap size (x86-64: the option is its boot code's).
#   test/run-save-after-threads.sh ./modus
#   test/run-save-after-threads.sh ./modus-aarch64 qemu-aarch64-static
# Exit 0 when every check passed.
BIN=$1; shift
[ -x "$BIN" ] || { echo "run-save-after-threads: no executable $BIN"; exit 2; }
BIN=$(cd "$(dirname "$BIN")" && pwd)/$(basename "$BIN")
cd "$(dirname "$0")" || exit 2
OUT=$(mktemp -d) || exit 2
trap 'rm -rf "$OUT"' EXIT
export MODUS_FASL=0
RUN=("$@" "$BIN"); n=0 bad=0
check() { # NAME LOG
  n=$((n + 1))
  grep -a -q '^SAT: PASS$' "$2" && return 0
  bad=$((bad + 1)); echo "$1: $(grep -a 'FAIL' "$2" | head -3 | tr '\n' ';') ends: $(grep -a . "$2" | tail -1 | cut -c1-160)"; return 1
}
save() { # CASE CORE OPTION...
  local c=$1 f=$2; shift; shift
  SAT=$c SAT_CORE=$f timeout 300 "${RUN[@]}" "$@" --script save-after-threads.lisp < /dev/null > "$f.save" 2>&1
  check "$c, saving${*:+ with $*}" "$f.save"
}
restore() { # CASE CORE NEXT OPTION...
  local c=$1 f=$2 next=$3; shift; shift; shift
  SAT=$c SAT_NEXT=$next timeout 300 "${RUN[@]}" --core "$f" "$@" --script save-after-threads.lisp \
    < /dev/null > "$f.restore" 2>&1
  check "$c, restored${*:+ with $*}" "$f.restore"
}
for c in none one several unjoined gc twice running actors coroutines; do
  save "$c" "$OUT/$c" && restore "$c" "$OUT/$c" ""
  [ "$c" = several ] || rm -f "$OUT/$c"
done
# The core of a core.
restore several "$OUT/several" "$OUT/second" && restore several "$OUT/second" ""
if [ "$(head -c 20 "$BIN" | od -An -tx1 -j18 -N1 | tr -d ' ')" = 3e ]; then
  restore several "$OUT/several" "" --dynamic-space-size 4GB
  restore several "$OUT/several" "" --dynamic-space-size 512MB
  export SAT_THREADS=1    # 256 MB has room for one thread's heap
  restore several "$OUT/several" "" --dynamic-space-size 256MB
  save one "$OUT/small" --dynamic-space-size 256MB && {
    restore one "$OUT/small" "" --dynamic-space-size 256MB
    restore one "$OUT/small" ""; }
fi
echo "save-after-threads: $((n - bad)) of $n"
[ "$bad" = 0 ]
