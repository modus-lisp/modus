#!/usr/bin/env python3
"""test/x64-spaces/linux.py IMAGE [MODUS] -- Linux programs in spaces under a bare x64 REPL image (space.py
says which).  They are this machine's own: a C program, static and not, busybox, and MODUS, a
modus-linux-x64.  Their files go into RAM at 2 GB (archive.py), all the programs can see."""
import os, re, subprocess, sys, tempfile, time
import archive
tmp = tempfile.TemporaryDirectory(); T = tmp.name
C = r'''
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <signal.h>
#include <setjmp.h>
#include <math.h>
#include <sys/mman.h>
static jmp_buf j; static void *at;
static void h(int s, siginfo_t *i, void *u) { at = i->si_addr; siglongjmp(j, s); }
int main(int c, char **v) {
  printf("hello from %s, %d args, sqrt(2)=%.4f, HOME=%s\n", v[0], c, sqrt(atof(c > 1 ? v[1] : "2")), getenv("HOME"));
  char *p = malloc(3000000); memset(p, 7, 3000000); long s = 0; for (int i = 0; i < 3000000; i++) s += p[i]; free(p);
  struct sigaction a = {0}; a.sa_sigaction = h; a.sa_flags = SA_SIGINFO; sigaction(SIGSEGV, &a, 0);
  int r = sigsetjmp(j, 1); if (!r) *(volatile int *)0x1234 = 1;
  FILE *f = fopen("/etc/motd", "r"); char b[80] = ""; if (f) fgets(b, 80, f);
  printf("sum %ld, signal %d at %p, motd %s", s, r, at, b); return 3; }
'''
open(T + "/a.c", "w").write(C)
for out, flags in ("s", ["-static"]), ("d", []): subprocess.check_call(["gcc", "-O1", "-o", T + "/" + out, T + "/a.c", *flags, "-lm"])
files = [(T + "/s", "/bin/static"), (T + "/d", "/bin/dynamic"), (b"a space\n", "/etc/motd"), (b"3 three\n1 one\n2 two\n", "/etc/list"), ("/usr/bin/busybox", "/bin/busybox")]
libs = set(re.findall(r"(/\S+) \(0x", subprocess.run(["ldd", T + "/d", "/usr/bin/busybox"], capture_output=True, text=True).stdout))
files += [(l, "/lib64/" + os.path.basename(l) if "ld-linux" in l else l) for l in sorted(libs)]
if len(sys.argv) > 2: files.append((sys.argv[2], "/bin/modus"))
archive.build(T + "/files", files)
os.environ["BARE_MB"] = "3072"; os.environ["BARE_ARGS"] = "-device loader,file=%s/files,addr=0x80000000,force-raw=on" % T
import bare
from bare import *
only = os.environ.get("ONLY", "")
def run(what, form, want, t=60):
    if only not in what: return
    t0 = time.time(); r = ev(form, t); check(what, r, want); print("       %.0f ms  %s" % ((time.time() - t0) * 1e3, r[-200:].replace("\n", "\\n") if only else re.sub(r'(?s).*(:MISSED)', r'\1', r)[:120]), flush=True)
try:
    prompt(120)
    for name in "x64-spaces", "x64-linux":
        for f in forms(open(os.path.join(root, "net", name + ".lisp")).read()):
            r = ev(f)
            if re.search(r"error|undefined|unbound", r, re.I) : print("load", f[:60], "->", r[-150:].replace("\n", " "))
    ev("(in-package :modus-int)"); ev("(setq *sp-pool-hi* #x60000000)"); ev("(defvar *files* (linux-archive #x80000000))")
    ev("(defun go-linux (p &rest a) (linux-run p a :files *files* :input (format nil \"line one~%line two~%\")))")
    ev("(defun lisp-in-linux (&rest forms) (linux-run \"/bin/modus\" (append '(\"--no-userinit\" \"--no-sysinit\") (loop for f in forms collect \"--eval\" collect (prin1-to-string f)) '(\"--quit\")) :files *files* :limit 500))")
    hello = lambda r: all(w in r for w in ("(:EXIT 3)", "2 args, sqrt(2)=3.0000, HOME=/", "sum 21000000, signal 11 at 0x1234, motd a space"))
    run("a static C program", '(go-linux "/bin/static" "9")', hello)
    run("a dynamic one", '(go-linux "/bin/dynamic" "9")', hello)
    run("busybox echo", '(go-linux "/bin/busybox" "echo" "hi" "there")', lambda r: '((:EXIT 0) "hi there\n"' in r)
    run("busybox ls", '(go-linux "/bin/busybox" "ls" "/etc")', lambda r: '((:EXIT 0) "list\nmotd\n"' in r)
    run("busybox sort", '(go-linux "/bin/busybox" "sort" "/etc/list")', lambda r: '"1 one\n2 two\n3 three\n"' in r)
    run("busybox sh", '(go-linux "/bin/busybox" "sh" "-c" "for i in 1 2 3; do echo $((i*i)); done; read x; echo got $x")', lambda r: '"1\n4\n9\ngot line one\n"' in r)
    run("no such file", '(go-linux "/bin/busybox" "cat" "/etc/shadow")', lambda r: "(:EXIT 1)" in r and "No such file" in r)
    if len(sys.argv) > 2:
        run("modus: (+ 40 2)", "(lisp-in-linux '(print (+ 40 2)))", lambda r: "(:EXIT 0)" in r and "42" in r, 90)
        run("modus: an error, a bignum, a collection", "(lisp-in-linux '(print (list (handler-case (car 5) (error () :caught)) (expt 2 100) (progn (gc) :gc))))", lambda r: ":CAUGHT 1267650600228229401496703205376 :GC" in r, 90)
    check("a program that never ends is ended", ev("(multiple-value-bind (c lx) (linux-start \"/bin/busybox\" '(\"sh\" \"-c\" \"while :; do :; done\") :files *files*) (let* ((*linux* lx) (r (space-run c :ticks 20))) (space-kill (lx-space lx)) r))", 60), "(:TICKS)")
    check("one that wants too much memory too", ev("(first (linux-run \"/bin/static\" '(\"9\") :files *files* :limit 1))", 60), "(:EXIT :OUT-OF-MEMORY)")
    check("nothing is left", ev("(let ((n (+ (* 512 (length *sp-chunks*)) (length *sp-free*)))) (go-linux \"/bin/busybox\" \"true\") (- n (* 512 (length *sp-chunks*)) (length *sp-free*)))"), "0")
finally:
    q.kill()
print("FAILED" if bare.bad else "PASS"); sys.exit(bool(bare.bad))
