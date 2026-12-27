#!/bin/bash
# test/heap-exhausted.sh -- a heap that is too small is said, whether the live data outgrows it or
# one object does not fit; never a bare trap (arm32's BKPT and 68k's ILLEGAL were).
#   test/heap-exhausted.sh "IMAGE-COMMAND"
r=0
for f in '(let ((l nil)) (loop (push (make-string 1000) l)))' \
         '(progn (defun big (n) (make-array n :element-type (quote (unsigned-byte 8)))) (let ((l nil)) (loop (push (big 16000000) l))))' \
         '(progn (defun big (n) (make-array n)) (let ((l nil)) (loop (push (big 700000) l))))'; do
  o=$(timeout 100 $1 --dynamic-space-size 32 --non-interactive --eval "$f" --eval '(print :survived)' < /dev/null 2>&1); c=$?
  if grep -qi "heap exhausted" <<< "$o"; then echo "  ok   exit $c: $f"
  else echo "  FAIL exit $c: $f"; tail -2 <<< "$o"; r=1; fi
done
[ $r = 0 ] && echo "heap-exhausted: PASS"; exit $r
