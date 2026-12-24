#!/usr/bin/env python3
"""builder-snp-fault-test.py -- under SEV-SNP, an exception taken for real ends the guest.

  builder-snp-fault-test.py BUILDER_DIR WORKDIR

Two archives of our own, each the HOST_DATA of its guest, whose build script takes an exception
inside a HANDLER-CASE: `pf' reads an unmapped address (#PF), `cpuid' executes CPUID, a genuine #VC
with exit code #x72, one of those the old handler emulated.  Each guest must say it stopped at that
vector and ask the hypervisor to end it, and neither run the handler nor write a manifest or a result.
"""
import os
import re
import sys

from abguest import Guest, archive

B, W = sys.argv[1:3]
os.makedirs(W, exist_ok=True)
fails = 0
for name, form, want in [("pf", "(mem-ref #x7000000000 :u32)", rb"exception 0e stack 0+ "),
                         ("cpuid", "(%kernel 0 0 0 0 5)", rb"exception 1d stack 0+72 ")]:
    tar = W + "/" + name + ".tar"
    script = "(handler-case (print %s) (t () (print :recovered)))\n" % form
    h = archive(tar, '("t" :script "x.lisp" :root "/modus/" :env () :outputs ("/out/x"))',
                {"modus/x.lisp": script.encode()})
    g = Guest(B, W + "/" + name, tar, "t", host_data=h)
    try:
        g.wait(rb"zeroed\r\n|AB-STOP", 600)
        g.wait(rb"never", 3)                  # and whatever it might do after that
        o = g.out()
        q = open(g.work + "/qemu.log", "rb").read().decode("latin1").strip()
        ended = g.q.poll() is not None or "terminat" in q.lower()
        ok = (re.search(rb"GUEST-STOPPED: " + want, o) and b"AB: building" in o and b"RECOVERED" not in o
              and b"AB-MANIFEST" not in o and b"AB-STOP" not in o and ended)
        print("ok   " if ok else "FAIL ", name, o.decode("latin1").strip().splitlines()[-1])
        print("      QEMU: %s; exit %s" % (q[-200:] or "-", g.q.poll()))
        fails += not ok
    finally:
        g.kill()
        os.unlink(tar)
print("FAIL" if fails else "PASS")
sys.exit(1 if fails else 0)
