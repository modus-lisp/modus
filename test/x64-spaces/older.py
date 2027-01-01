#!/usr/bin/env python3
"""test/x64-spaces/older.py IMAGE -- Linux programs on a processor older than they are made for (c/older.c), under a bare x64 REPL
image (space.py says which): what LX-STAND-IN does for it.  QEMU is the processor, without KVM: that runs all this machine's knows."""
import os, re, subprocess, sys, tempfile
import archive
tmp = tempfile.TemporaryDirectory(); T = tmp.name; here = os.path.dirname(os.path.abspath(__file__))
subprocess.check_call(["gcc", "-O1", "-w", "-mmovbe", "-static", "-o", T + "/older", here + "/c/older.c"])
archive.build(T + "/files", [(T + "/older", "/bin/older")])
os.environ["BARE_CPU"] = os.environ.get("BARE_CPU", "IvyBridge-v1"); os.environ["BARE_MB"] = "3072"; os.environ["BARE_ARGS"] = "-device loader,file=%s/files,addr=0x80000000,force-raw=on" % T
from bare import *
import bare
if " movbe " in open("/proc/cpuinfo").read(): check("here", subprocess.run([T + "/older"], capture_output=True, text=True).stdout.strip(), " 0 wrong")
try:
    prompt(200)
    for name in "x64-spaces", "x64-linux":
        for f in forms(open(os.path.join(root, "net", name + ".lisp")).read()):
            r = ev(f, 120)
            if re.search(r"error:|unbound", r, re.I): print("load", f[:60], "->", r[-150:].replace("\n", " "))
    ev("(in-package :modus-int)"); pool(0x60000000)
    ev("(defvar *tree* (linux-tree (linux-archive #x80000000)))")
    r = ev('(linux-run "/bin/older" nil :files *tree* :seconds 60)', 90); print(r[-700:])
    check("all its forms", r, lambda g: re.search(r"\d\d done, 0 wrong", g))
    n = ev("*lx-stood-in*"); check("done for it", n, lambda g: int(re.search(r"\d+", g).group()) >= 39); print(n)
    r = ev('(let ((t0 (get-internal-real-time))) (linux-run "/bin/older" (list "20000") :files *tree* :seconds 60) (floor (- (get-internal-real-time) t0) 20))', 90); print("ns each, here:", r[-60:])
finally: q.kill()
print("FAILED" if bare.bad else "PASS"); sys.exit(bool(bare.bad))
