#!/usr/bin/env python3
"""test/x64-spaces/android.py IMAGE [ROOT] -- what Android's programs need besides Linux (net/x64-linux-android.lisp) under
a bare x64 REPL image (space.py says which): binder (c/binder.c), properties, the log.  With ROOT, a directory that holds
the files of an x86-64 Android's shell (/system, /apex/com.android.runtime), its own programs too: they are not here."""
import os, subprocess, sys, tempfile
import archive
tmp = tempfile.TemporaryDirectory(); T = tmp.name; here = os.path.dirname(os.path.abspath(__file__))
android = sys.argv[2] if len(sys.argv) > 2 else None
subprocess.check_call(["gcc", "-static", "-O1", "-w", "-o", T + "/binder", here + "/c/binder.c"])
files = [(T + "/binder", "/test/binder")]
if android:
    for d, dirs, names in os.walk(android):
        for p in (os.path.join(d, n) for n in dirs + names):
            if os.path.islink(p) or os.path.isfile(p): files.append((p, p[len(android.rstrip("/")):] + "@" * os.path.islink(p)))
archive.build(T + "/files", files)
os.environ["BARE_MB"] = "3072"; os.environ["BARE_ARGS"] = "-device loader,file=%s/files,addr=0x80000000,force-raw=on" % T
from bare import *
import bare
try:
    prompt(60)
    for name in "x64-spaces", "x64-linux", "x64-linux-android":
        for f in forms(open(os.path.join(root, "net", name + ".lisp")).read()):
            r = ev(f)
            if re.search(r"error:|unbound", r, re.I): print("load", f[:60], "->", r[-150:].replace("\n", " "))
    ev("(in-package :modus-int)"); pool(0x60000000); ev("(defvar *files* (linux-archive #x80000000))")
    ev("(defun run (p &rest a) (setq *lx-mistakes* nil) (linux-run p a :files (append (android-files) *files*) :seconds 30))")
    r = ev('(run "/test/binder")', 60)
    for w in ("manager fine, twice Device or resource busy", "version fine 8, another manager Device or resource busy", "backwards: hello", "an object of mine: called back: ping at home, object 1111 2222, pid 1",
              "it comes home as it went: 1 1111 2222", "a file sent: 1", "written over there, and closed there 0", "one way, in order: abcdefghi", "a status 1 -13", "no such object: failed", "offsets past the end: failed",
              "one inside another: failed", "no such kind: failed", "a handle that is not mine: failed", "a file that is not open: failed", "more than fits: failed", "from nowhere: failed",
              "no such command Invalid argument, from nowhere Bad address, no such ioctl Invalid argument", "not written by hand Permission denied, nor mapped so Operation not permitted", "still there: yes",
              "it ends: dead", "told of a death: cafe", "nobody there: dead", "binder done"):
        check(w, r, lambda g, w=w: w in g)
    check("no mistakes, and nobody is left", ev("(list *lx-mistakes* (length *bn-managers*))"), "(NIL 0)")
    if android:
        ev("""(defvar *top* (linux-session (linux-tree (append (android-files) *files*))))"""); ev("""(progn (setq *an-properties* '(("ro.product.name" . "a space") ("ro.property_service.version" . "2"))) (android-begin *top*) t)""")
        ev("""(defun sh (line) (let* ((o nil) (p (linux-add *top* "/system/bin/sh" (list "-c" line) :env '("PATH=/system/bin" "ANDROID_ROOT=/system" "ANDROID_DATA=/data") :out (lambda (b) (push (map 'string #'code-char b) o)))))
  (multiple-value-bind (q how) (linux-go-on (list *top*) :seconds 10) (list (eq p q) how (apply #'concatenate 'string (reverse o))))))""")
        for what, line, want in (("a shell", "echo $((6*7)); cd /system/bin && pwd", "42\n/system/bin\n"), ("pipes", "seq 1 2000 | sort -rn | head -2", "2000\n1999\n"), ("a property", "getprop ro.product.name", "a space\n"),
                                 ("one that is set", "setprop debug.x hello; getprop debug.x", "hello\n"), ("one that is not set twice", "setprop ro.product.name other; getprop ro.product.name", "a space\n")):
            check("Android's own programs: " + what, ev('(sh "%s")' % line), lambda g, w=want: w in g)
        ev("(setq *an-log* nil)"); ev('(sh "log -t test said")'); check("the log", ev("(mapcar #'fifth *an-log*)"), lambda g: "said" in g)
finally:
    q.kill()
print("FAILED" if bare.bad else "PASS"); sys.exit(bool(bare.bad))
