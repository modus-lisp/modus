#!/usr/bin/env python3
"""test/x64-spaces/attack.py IMAGE -- a program in a space does its worst (c/attack.c, one attack a run): it may
fail or be ended, but Modus must answer afterwards, have all its memory, and its entry code untouched."""
import os, re, subprocess, sys, tempfile, time
import archive
image = sys.argv[1]; here = os.path.dirname(os.path.abspath(__file__)); N = len(re.findall(r"^  case \d+:", open(here + "/c/attack.c").read(), re.M))
if len(sys.argv) > 2:                                    # one machine: the archive, attacks
    A, todo = sys.argv[2], sys.argv[3].split(","); sys.argv = sys.argv[:2]
    os.environ["BARE_MB"] = "3072"; os.environ["BARE_ARGS"] = "-device loader,file=%s,addr=0x80000000,force-raw=on" % A
    from bare import *
    def answer(form, t):
        try: return ev(form, t).strip()
        except Exception as e: return "NO ANSWER"
    try:
        prompt(100)
        for name in "x64-spaces", "x64-linux":
            for f in forms(open(os.path.join(root, "net", name + ".lisp")).read()):
                r = ev(f)
                if re.search(r"error:|unbound", r, re.I): print("load", f[:60], "->", r[-150:].replace("\n", " "))
        ev("(in-package :modus-int)"); ev("(setq *sp-pool-hi* #x60000000)"); ev("(defvar *files* (linux-archive #x80000000))")
        ev("(setq *lx-check* 16)"); ev("(defun state () (list (remove :tables *lx-mistakes* :key #'car :test-not #'eq) (+ (* 512 (length *sp-chunks*)) (length *sp-free*)) (let ((h 0)) (dotimes (i 5120 h) (unless (<= 2048 i 2560) (setq h (logand #xFFFFFFFF (+ (* h 31) (mem-ref (+ *sp-area* (* 4 i)) :u32)))))))))")
        go = "(linux-run \"/bin/attack\" (list \"%s\") :files *files* :seconds 25 :limit 256)"
        ev(go % "99", 40); before = answer("(state)", 30)
        while todo:
            k = todo[0]; t0 = time.time(); r = answer(go % k, 45); s = answer("(state)", 20)
            print("DONE", k, "ok" if s == before else "BAD", "%.1fs" % (time.time() - t0), r[-150:].replace("\n", " ") + ("" if s == before else " STATE " + s[-150:].replace("\n", " ")), flush=True)
            todo = todo[1:]
            if s != before: break
    finally: q.kill()
    sys.exit()
from concurrent.futures import ThreadPoolExecutor
with tempfile.TemporaryDirectory() as T:
    subprocess.check_call(["gcc", "-static", "-O1", "-w", "-o", T + "/attack", here + "/c/attack.c"])
    archive.build(T + "/files", [(T + "/attack", "/bin/attack"), (b"a space\n", "/etc/motd"), (b"THE NEXT FILE" * 3000, "/etc/next"), (b"", "/tmp/.k")])
    def some(ks):                                        # a machine that was hurt is replaced
        out = []
        while ks:
            r = subprocess.run([sys.executable, __file__, image, T + "/files", ",".join(map(str, ks))], capture_output=True, text=True).stdout
            d = [l for l in r.split("\n") if l.startswith(("DONE", "load"))]; out += d; n = sum(l.startswith("DONE") for l in d)
            if n == 0: out.append("DONE %d BAD (nothing said) %s" % (ks[0], r[-300:])); n = 1
            ks = ks[n:]
        return out
    ks = [int(k) for k in os.environ["ONLY"].split(",")] if os.environ.get("ONLY") else list(range(N)); J = int(os.environ.get("JOBS", "7")); bad = 0
    with ThreadPoolExecutor(J) as x:
        for l in sorted((l for o in x.map(some, [ks[i::J] for i in range(J)]) for l in o), key=lambda l: int((re.findall(r"DONE (\d+)", l) or [0])[0])): bad += "BAD" in l or l.startswith("load"); print("  " + l, flush=True)
print("FAILED %d" % bad if bad else "PASS"); sys.exit(bool(bad))
