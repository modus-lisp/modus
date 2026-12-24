#!/bin/bash
# test/run-thread-start.sh MODUS [RUNS] [WRAPPER...] -- starting a thread works every time.
# Each run is a fresh process that makes one thread and joins it: a child that runs any Lisp on its
# parent's per-thread window (argument counts, handler frames) breaks the PARENT, about two runs in
# three on AArch64 before its clone stub set the child's window first.
#   test/run-thread-start.sh ./modus-aarch64 20 qemu-aarch64-static
BIN=$1; RUNS=${2:-20}; shift; shift
[ -x "$BIN" ] || { echo "run-thread-start: no executable $BIN"; exit 2; }
OUT=$(mktemp -d) || exit 2
trap 'rm -rf "$OUT"' EXIT
export BIN OUT
one() { # RUN WRAPPER...
  local i=$1 out rc; shift
  out=$(MODUS_FASL=0 timeout 120 "$@" "$BIN" --eval '(progn (print (sb-thread:join-thread (sb-thread:make-thread (lambda () (* 6 7))))) (terpri))' --quit </dev/null 2>&1); rc=$?
  if [ $rc = 0 ] && echo "$out" | grep -q '^42 *$'; then : > "$OUT/ok.$i"; else echo "run $i: status $rc: $(echo "$out" | grep -a . | tail -1 | cut -c1-200)"; fi
}
export -f one
# eight at once: under qemu a run is 16 s
seq "$RUNS" | xargs -P 8 -I{} bash -c 'one "$@"' _ {} "$@"
ok=$(find "$OUT" -name 'ok.*' | wc -l)
echo "thread-start: $ok of $RUNS"
[ "$ok" = "$RUNS" ]
