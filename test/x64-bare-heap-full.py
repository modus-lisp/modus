#!/usr/bin/env python3
"""test/x64-bare-heap-full.py IMAGE -- a bare x64 REPL image (built with MODUS_X64_JIT=1) whose heap
is full: an allocation too big is an error, as often as it is made; and when there is no room for
the error either, the machine says so and starts again (*HEAP-FULL-RESTART*) instead of standing still.  KVM."""
import os, sys, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "x64-spaces"))
import bare
from bare import *
prompt(120)
ev("(in-package :modus-int)")
ev("(defun big () (handler-case (length (make-array 400000000)) (error (e) (if (search \"heap exhausted\" (princ-to-string e)) :caught e))))")
check("an array that does not fit is an error", ev("(big)", 60), ":CAUGHT")
check("thirty times over", ev("(let ((n 0)) (dotimes (i 30 n) (when (eq (big) :caught) (setq n (+ n 1)))))", 300), "30")
check("nothing is left counted", ev("*heap-full-depth*"), "0")
ev("(setq *heap-full-restart* t)")
ev("(defvar *kept* nil)")
# keep all there is, in smaller and smaller pieces, each with no handler that lets go of it
q.stdin.write(b"(progn (dolist (s '(1000000 10000 100 2)) (handler-case (loop (setq *kept* (cons (make-array s) *kept*))) (error () nil))) (loop (setq *kept* (cons (make-array 2) *kept*))))\r"); q.stdin.flush()
out, end = b"", time.time() + 60
while time.time() < end and q.poll() is None:
    b = q.stdout.read()
    if b: out += b
    else: time.sleep(0.01)
out += q.stdout.read() or b""
t = out.decode("latin1")
check("with no room for the error it says so", str("modus: heap full" in t), "True")
check("and starts the machine again", str(q.poll()), "0")
if bare.bad: print(t[-800:])
q.kill()
print("FAILED" if bare.bad else "PASS"); sys.exit(bool(bare.bad))
