#!/bin/bash
# test/run-thread-start.sh MODUS [RUNS] [WRAPPER...] -- starting a thread works every time.
# Each run is a fresh process that makes one thread and joins it: a child that runs any Lisp on its
# parent's per-thread window (argument counts, handler frames) breaks the PARENT, about two runs in
# three on AArch64 before its clone stub set the child's window first.
#   test/run-thread-start.sh ./modus-aarch64 20 qemu-aarch64-static
BIN=$1; RUNS=${2:-20}; shift; shift
[ -x "$BIN" ] || { echo "run-thread-start: no executable $BIN"; exit 2; }
ok=0
for i in $(seq "$RUNS"); do
  out=$(MODUS_FASL=0 timeout 120 "$@" "$BIN" --eval '(progn (print (sb-thread:join-thread (sb-thread:make-thread (lambda () (* 6 7))))) (terpri))' --quit </dev/null 2>&1); rc=$?
  if [ $rc = 0 ] && echo "$out" | grep -q '^42 *$'; then ok=$((ok+1)); else echo "run $i: status $rc: $(echo "$out" | grep -a . | tail -1 | cut -c1-200)"; fi
done
echo "thread-start: $ok of $RUNS"
[ "$ok" = "$RUNS" ]
