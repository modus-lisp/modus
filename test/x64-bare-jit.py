#!/usr/bin/env python3
"""test/x64-bare-jit.py IMAGE -- the native tier of a bare x64 REPL runs: IMAGE (mvm/build-x64-cl-repl.lisp
built with MODUS_X64_JIT=1) starts without errors, builds native pages and falls back for none, before
and after a collection, and a jump into data is still a condition.  Needs qemu-system-x86_64; seconds."""
import os, subprocess, sys, time
q = subprocess.Popen(["qemu-system-x86_64", "-m", "1024", "-kernel", sys.argv[1], "-display", "none",
                      "-serial", "stdio", "-no-reboot", "-monitor", "none"]
                     + (["-enable-kvm", "-cpu", "host"] if os.access("/dev/kvm", os.W_OK) else []),
                     stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
os.set_blocking(q.stdout.fileno(), False)
def prompt(t):
    out, end = b"", time.time() + t
    while time.time() < end and q.poll() is None:
        b = q.stdout.read()
        if b: out += b
        elif out.endswith(b"\n> ") or out.endswith(b"\r> "): break
        else: time.sleep(0.02)
    return out.decode("latin1").replace("\r", "")
bad = 0
def check(what, ok, got=""):
    global bad
    print(f"  {'ok  ' if ok else 'FAIL'} {what}{'' if ok else ': ' + got[-300:].strip()}"); bad += not ok
def ev(form):
    q.stdin.write(form.encode() + b"\r"); q.stdin.flush()
    return prompt(60).split("\n", 1)[-1].rsplit(">", 1)[0].strip()
try:
    o = prompt(120)
    check("starts without a form error", "MODUS" in o and "form eval error" not in o, o)
    for form, want in [("(funcall (lambda (a) (list a a)) 1)", "(1 1)"),
                       ("(defmacro sw (a b) `(list ,b ,a))", "SW"), ("(sw 1 2)", "(2 1)"),
                       ("(progn (defclass th () ((a :initform 5 :reader th-a))) (th-a (make-instance 'th)))", "5"),
                       ("(handler-case (funcall 'progn 1) (error () :caught))", ":CAUGHT"),
                       ("(progn (gc) (sw 3 4))", "(4 3)"),
                       # port I/O of a function's first, interpreted call: the UART's scratch register, the host bridge's id
                       ("(let ((modus-int::*jit-hot-only* t)) (defun io-b () (modus-int::io-out-byte #x3FF 90) (modus-int::io-in-byte #x3FF)) (io-b))", "90"),
                       ("(let ((modus-int::*jit-hot-only* t)) (defun io-d () (modus-int::io-out-dword #xCF8 #x80000000) (modus-int::io-in-dword #xCFC)) (io-d))", "305627270"),
                       ("(list (io-b) (io-d))", "(90 305627270)"),
                       ("(list (> modus-int::*jit-native-count* 0) modus-int::*jit-fallback-count*)", "(T 0)")]:
        r = ev(form); check(form, r.endswith(want), r)
    q.stdin.write(b"(let ((modus-int::*jit-hot-only* t)) (defun re () (modus-int::io-out-byte #xCF9 2) (modus-int::io-out-byte #xCF9 6)) (re))\r"); q.stdin.flush()
    try: q.wait(20)
    except subprocess.TimeoutExpired: pass
    check("a first call resets the machine", q.poll() is not None)
finally:
    q.kill()
print("FAILED" if bad else "PASS"); sys.exit(bool(bad))
