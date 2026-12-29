#!/usr/bin/env python3
"""test/x64-spaces/fuzz.py IMAGE [RUNS [FIRST]] -- programs that make random system calls with random arguments, or
run random code (c/fuzz.c SEED), SECS (10) a run: Modus must answer afterwards and have all its memory, no
table may ever give a program what is not its own (SP-CHECK, every 64th call), and no Lisp error may come of it but for a heap that is full."""
import os, re, subprocess, sys, tempfile, time
import archive
image = sys.argv[1]; here = os.path.dirname(os.path.abspath(__file__)); SECS = int(os.environ.get("SECS", "10"))
if os.environ.get('FUZZ_FILES'):                                    # one machine: the archive, attacks
    A, todo = os.environ["FUZZ_FILES"], sys.argv[2].split(","); sys.argv = sys.argv[:2]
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
        ev("(setq *lx-check* 64)"); ev("(defun state () (list (remove :tables *lx-mistakes* :key #'car :test-not #'eq) (+ (* 512 (length *sp-chunks*)) (length *sp-free*)) (let ((h 0)) (dotimes (i 5120 h) (unless (<= 2048 i 2560) (setq h (logand #xFFFFFFFF (+ (* h 31) (mem-ref (+ *sp-area* (* 4 i)) :u32)))))))))")
        go = "(linux-run \"/bin/fuzz\" (list \"%s\") :files *files* :seconds %d :limit 128)"
        ev("(linux-run \"/bin/none\" nil :files *files*)", 40); before = answer("(state)", 30)
        for k in todo:
            t0 = time.time(); r = answer("(progn (setq *files* (linux-archive #x80000000)) %s)" % (go % (k, SECS)), SECS + 60); s = answer("(state)", 40); m = answer("(remove-if (lambda (m) (and (stringp (second m)) (or (search \"heap\" (second m)) (search \"a program with\" (second m))))) (remove-duplicates *lx-mistakes* :test #'equal))", 20)
            good = s == before and m == "NIL" and "ERROR" not in r and "NO ANSWER" not in r
            print("DONE", k, "ok" if good else "BAD", "%.1fs" % (time.time() - t0), " ".join(r[-170:].split()), "" if good else "STATE %s, was %s; %s" % (s, before, " ".join(m.split())), flush=True)
            ev("(setq *lx-mistakes* nil)")
            if s != before: before = s
            if "NO ANSWER" in s: break
    finally: q.kill()
    sys.exit()
from concurrent.futures import ThreadPoolExecutor
runs = int(sys.argv[2]) if len(sys.argv) > 2 else 28; first = int(sys.argv[3]) if len(sys.argv) > 3 else 1; J = int(os.environ.get("JOBS", "7"))
with tempfile.TemporaryDirectory() as T:
    subprocess.check_call(["gcc", "-static", "-O1", "-w", "-o", T + "/fuzz", here + "/c/fuzz.c"])
    archive.build(T + "/files", [(T + "/fuzz", "/bin/fuzz"), (b"", "/tmp/.k"), (b"", "/dev/shm/.k")])
    ks = [str(k) for k in range(first, first + runs)]
    def some(ks): return subprocess.run([sys.executable, __file__, image, ",".join(ks)], capture_output=True, text=True, env=dict(os.environ, FUZZ_FILES=T + "/files")).stdout
    with ThreadPoolExecutor(J) as x: out = list(x.map(some, [ks[i::J] for i in range(J) if ks[i::J]]))
lines = [l for o in out for l in o.split("\n") if l.startswith(("DONE", "load"))]
for l in sorted(lines, key=lambda l: int((re.findall(r"DONE (\d+)", l) or [0])[0])): print("  " + l)
good = sum(" ok " in l for l in lines); print("%d of %d runs did no harm" % (good, runs)); print("PASS" if good == runs else "FAILED"); sys.exit(good != runs)
