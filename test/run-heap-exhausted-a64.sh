#!/bin/bash
# run-heap-exhausted-a64.sh COMMAND... -- the hosted AArch64 CLI (natively, or under
# qemu-aarch64).  PASS only if the process says "HEAP EXHAUSTED" and exits 137 BEFORE the
# allocation that does not fit (no "got" line).
cd "$(dirname "$0")/.."
out=$(timeout 300 "$@" --script test/heap-exhausted-a64.lisp </dev/null 2>&1); rc=$?
echo "$out" | tail -3
if [ $rc -eq 137 ] && echo "$out" | grep -q "HEAP EXHAUSTED" && echo "$out" | grep -q "^live" && ! echo "$out" | grep -q "^got"; then
  echo "HEAP-EXHAUSTED-A64: PASS"; exit 0
fi
echo "HEAP-EXHAUSTED-A64: FAIL (rc=$rc)"; exit 1
