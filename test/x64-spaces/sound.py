#!/usr/bin/env python3
"""test/x64-spaces/sound.py IMAGE -- sound for Linux programs (net/x64-linux-sound.lisp) under a bare x64 REPL image
(space.py says which): a client (c/sound.c) that uses this machine's own PulseAudio library, and writes wrong bytes
itself.  The host is a few lines of Lisp that take 20 ms of sound every 20 ms and keep it.  ONLY=play|tell|bad|noise."""
import os, re, subprocess, sys, tempfile
import archive
tmp = tempfile.TemporaryDirectory(); T = tmp.name; here = os.path.dirname(os.path.abspath(__file__))
subprocess.check_call(["gcc", "-O1", "-w", "-o", T + "/snd", here + "/c/sound.c", "-lpulse-simple", "-lpulse", "-lm"])
files = {"/bin/snd": T + "/snd"}
for lib in re.findall(r"(?:=> )?(/\S+) \(0x", subprocess.check_output(["ldd", T + "/snd"], text=True)): files[lib] = os.path.realpath(lib)
archive.build(T + "/files", [(h, p) for p, h in files.items()])
os.environ["BARE_MB"] = "3072"; os.environ["BARE_ARGS"] = "-device loader,file=%s/files,addr=0x80000000,force-raw=on" % T
from bare import *
import bare
only = os.environ.get("ONLY", "play tell bad noise").split()
try:
    prompt(60)
    for name in "x64-spaces", "x64-linux", "x64-linux-sound":
        for f in forms(open(os.path.join(root, "net", name + ".lisp")).read()):
            r = ev(f)
            if re.search(r"error:|unbound", r, re.I): print("load", f[:60], "->", r[-150:].replace("\n", " "))
    ev("(in-package :modus-int)"); pool(0x60000000)
    for f in forms("""
(defvar *tree* (linux-tree (linux-archive #x80000000)))
(linux-directory *tree* "/run/modus" #o700) (linux-directory *tree* "/tmp" #o1777) (linux-directory *tree* "/root" #o700)
(defvar *heard* nil) (defvar *seen* nil) (defvar *streams* nil) (defvar *at* 0)
(defun host (what s) (push (list what (snds-name s)) *seen*) (if (eq what :open) (push s *streams*) (setq *streams* (remove s *streams*))))
(setq *snd-host* 'host *snd-delay* 30000)
(defun tick ()
  (let ((now (get-internal-real-time)))
    (when (>= (- now *at*) (floor internal-time-units-per-second 50))
      (setq *at* (if (> (- now *at*) internal-time-units-per-second) now (+ *at* (floor internal-time-units-per-second 50))))
      (dolist (s *streams*) (let* ((v (make-array 960 :element-type '(signed-byte 16) :initial-element 7)) (n (snd-take s v 960))) (when (> n 0) (push (subseq v 0 n) *heard*)))))))
(defun door (lx x) (let ((fn (snd-door lx x))) (and fn (lambda (f what m) (when (eq what :poll) (tick)) (funcall fn f what m)))))
(setq *lx-doors* (cons (cons *snd-path* 'door) (remove *snd-path* *lx-doors* :key #'car :test #'equal)))
(defun run (&rest a) (setq *snd-log* nil *heard* nil *seen* nil *at* 0) (linux-run "/bin/snd" a :files *tree* :seconds 25 :env '("PULSE_SERVER=unix:/run/modus/pulse" "HOME=/root" "PATH=/bin")))
(defun left () (list :left (length *snd-clients*) (length *streams*) *lx-mistakes* (remove-if-not #'consp *snd-log*)))
(defun wave ()
  (let ((n 0) (ups 0) (peak 0) (jump 0) (was 0))
    (dolist (v (reverse *heard*) (list :wave n ups peak jump))
      (dotimes (i (length v)) (let ((x (aref v i))) (setq n (+ n 1) peak (max peak (abs x)) jump (max jump (abs (- x was)))) (when (and (< was 0) (>= x 0)) (setq ups (+ ups 1))) (setq was x))))))
"""):
        r = ev(f)
        if re.search(r"error:|unbound", r, re.I): print("set up", f[:60], "->", r[-150:])
    if "play" in only:
        for kind, rate, ch, hz in ("s16le", 48000, 2, 1000), ("s16le", 44100, 2, 1000), ("float32le", 48000, 2, 440), ("s24le", 96000, 1, 1000), ("s32le", 48000, 6, 500), ("u8", 8000, 1, 400), ("s16le", 22050, 1, 3000):
            r = ev('(run "play" "%s" "%d" "%d" "%d" "1000")' % (kind, rate, ch, hz), 40) + ev("(wave)") + ev("(left)")
            def good(g):
                m = re.search(r"\(:WAVE (\d+) (\d+) (\d+) (\d+)\)", g)
                if not m or "heard: OK" not in g or not g.endswith("(:LEFT 0 0 NIL NIL)"): return False
                n, ups, peak, jump = map(int, m.groups()); step = 16384 * 2 * 3.1416 * hz / 48000
                return abs(n - 48000) < 60 and abs(ups - hz) < 4 and 15300 < peak < 16900 and jump < step * 1.25 + 200
            check("a second of %d Hz as %s, %d a second, %d channels: all of it, as loud, without a crack" % (hz, kind, rate, ch), r, good)
    if "tell" in only:
        r = ev('(run "tell")', 40); w = ev("(wave)")
        want = ("server pulseaudio, plays to desk, would record from desk.monitor", "sink desk: The desk, 48000 Hz, 2 channels", "sources: none more", "the end of the server: refused", "recording: No such entity", "ready 1: 19200 9600 1920, writable 19200", "stream a tone at 100%, stopped",
                "asked 0, events 0", "on\n", "asked for more: 1, events 2", "events 3", "lengths\n", "half as loud\n", "emptied\n", "stream a tone at 50%", "heard\n", "times\n", "all read 1, clocks 1, latency", "over")
        missing = [x for x in want if x not in r.replace("\\n", "\n")] + ([] if re.search(r"latency (2[5-9]|3[01]) ms", r) else ["about 30 ms"])
        check("what it is; stopped, gone on, dry, emptied, quieter, heard; the times", "MISSING %s: " % missing + r[-900:] if missing else "", lambda g: not g)
        check("nothing is left", w + ev("(left)"), "(:LEFT 0 0 NIL NIL)")
        r = ev('(run "eager")', 40) + ev("(wave)"); check("one that writes too much at first is asked again in time", r, lambda g: "written 96000" in g and re.search(r"\(:WAVE 48000 (999|1000) ", g))
    if "bad" in only:
        want = {0: "who it is", 1: "another type", 2: "too long", 3: "too short", 4: "without an end", 5: "no such message", 6: "too many", 7: "too far", 8: "number of channels"}
        for k, x in want.items():
            r = ev('(run "bad" "%d")' % k, 40); check("refused, and only the connection ends: " + x, r + ev("*snd-log*") + ev("(left)"), lambda g: x in g and "STILL THERE" not in g and "(:EXIT 0)" in g and ":BUG" not in g and g.endswith("(:LEFT 0 0 NIL NIL)"))
        r = ev('(run "bad" "9")', 40); check("what cannot be done is said, and the connection goes on", r + ev("(left)"), lambda g: "0 19, 0 3, 0 18, 0 2" in g and g.endswith("(:LEFT 0 0 NIL NIL)"))
    if "noise" in only:
        for seed in range(int(os.environ.get("NOISE", "3"))):
            r = ev('(run "noise" "%d")' % seed, 60); check("noise %d" % seed, r + ev("(left)"), lambda g: "noise over" in g and g.endswith("(:LEFT 0 0 NIL NIL)"))
finally: q.kill()
print("FAILED" if bare.bad else "PASS"); sys.exit(bool(bare.bad))
