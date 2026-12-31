#!/usr/bin/env python3
"""test/x64-spaces/wayland.py IMAGE -- the server for Linux programs' windows (net/x64-linux-wayland.lisp) under a
bare x64 REPL image (space.py says which), without a desk: a host in Lisp that keeps what is drawn, and a client
(c/wayland.c) that writes the protocol's bytes itself, and wrong ones.  Real programs are tried on a desk."""
import os, re, subprocess, sys, tempfile
import archive
tmp = tempfile.TemporaryDirectory(); T = tmp.name; here = os.path.dirname(os.path.abspath(__file__))
subprocess.check_call(["gcc", "-static", "-O1", "-w", "-o", T + "/wl", here + "/c/wayland.c"])
archive.build(T + "/files", [(T + "/wl", "/bin/wl")])
os.environ["BARE_MB"] = "3072"; os.environ["BARE_ARGS"] = "-device loader,file=%s/files,addr=0x80000000,force-raw=on" % T
from bare import *
import bare
try:
    prompt(60)
    for name in "x64-spaces", "x64-linux", "x64-linux-wayland":
        for f in forms(open(os.path.join(root, "net", name + ".lisp")).read()):
            r = ev(f)
            if re.search(r"error:|unbound", r, re.I): print("load", f[:60], "->", r[-150:].replace("\n", " "))
    ev("(in-package :modus-int)"); pool(0x60000000)
    for f in forms("""
(defvar *tree* (linux-tree (linux-archive #x80000000)))
(linux-directory *tree* "/run/modus" #o700)
(defvar *seen* nil) (defvar *pic* nil)
(defun picture (w) (let ((v (make-array 4096 :element-type '(unsigned-byte 32) :initial-element 1))) (wl-relayer-later w) (wl-draw w v 64 64) v))
(defun host (what w) (push (list what (wlwin-title w) (wlwin-w w) (wlwin-h w)) *seen*) (when (eq what :open) (wl-tell w :size 64 48) (wl-tell w :pointer 0 5 6) (wl-tell w :key t 97) (wl-tell w :key nil 97) (wl-tell w :pointer 1 5 6) (wl-tell w :key t 66)) (when (eq what :close) (setq *pic* (picture w))))
(setq *wl-host* 'host)
(defun run (&rest a) (setq *wl-log* nil *seen* nil) (linux-run "/bin/wl" a :files *tree* :seconds 25))
"""): ev(f)
    r = ev('(run "draw")', 40)
    check("a window: configured, drawn, its buffer given back; the pointer, keys and a button come", r, lambda g: all(x in g for x in ("released", "at 5 6", "key 30", "button 110", "key 48", "drawn again", "(:EXIT 0)")) and re.search(r"key 42\\?\s*n?key 48", g))   # a capital B: shift is pressed for it
    check("the host heard of it once, and of its end", ev("(list :seen (reverse *seen*))"), lambda g: re.search(r'\(:OPEN "" 64 48\) \(:CLOSE "" 64 48\)\)\)', g))
    check("the pixels; and the second time only what was said to have changed", ev("(list :pic (aref *pic* 5) (aref *pic* 63) (logand #xFFFFFF (aref *pic* 64)) (aref *pic* 128) (aref *pic* (+ 63 (* 47 64))))"), "(:PIC 5 63 11259375 512 12095)")
    r = ev('(run "view")', 40); check("a part of a buffer, enlarged by a viewport", r + ev("(list :pic (aref *pic* 0) (aref *pic* 3) (aref *pic* 4) (aref *pic* (* 3 64)) (aref *pic* (* 4 64)) (aref *pic* (+ 63 (* 47 64))))"), lambda g: "shown" in g and "(:EXIT 0)" in g and "(:PIC 2064 2064 2065 2064 2320 4895)" in g)
    ev('(progn (defvar *taken* nil) (setq *wl-clip-host* (lambda (top b) (push (map (quote string) (function code-char) b) *taken*))) (wl-clip (map (quote vector) (function char-code) "from the desk")))')
    r = ev('(run "frame")', 40); check("the frame is the desk's, in KDE's words too, whatever the program would like", r, lambda g: re.sub(r"\s", "", g).count("54says2") == 2 and "53 says 2" in g and "framed" in g)
    r = ev('(run "clip")', 40); check("a text of the desk's is pasted, one of the program's copied, and its own kind goes to itself", r + ev("(list *taken* (length *wl-pulls*) *wl-pick* (map 'string #'code-char *wl-clip*))"),
                                      lambda g: "TURN" not in g and "pasted: from the desk." in g and "its own kind: own bytes." in g and g.endswith('(("from the program") 0 NIL "from the program")'))
    r = ev('(run "clip" "late")', 40); check("nothing is pasted by a program that no key or button went to for a while", r, lambda g: "pasted: ." in g)
    ev("""(defun host (what w) (push what *seen*) (case what (:move (wl-tell w :size 100 50)) (:full (wl-tell w :size 200 90 t)) (:unfull (wl-tell w :size 64 48))))""")
    r = ev('(run "size")', 40); check("a program's wish to be moved, pulled at an edge, maximized and not; a size is said with the state that Wine wants to hear, and what the program made of it is the last word", r + ev("(remove :size (reverse *seen*))"),
      lambda g: "0 0 as 4; 100 50 as 3 4; 64 48 as 4; 200 90 as 1 3 4; 64 48 as 1 4; 64 48 as 4;" in re.sub(r"\\n|\s+", " ", g) and "(:OPEN :MOVE (:PULL 9) :FULL :UNFULL :CLOSE)" in g)
    r = ev('(run "slow")', 40); check("a program that takes its time is waited for", r + ev("(remove :title (reverse *seen*))"),
      lambda g: "0 0 as 4; 100 50 as 3 4; 100 50 as 4; quiet" in re.sub(r"\\n|\s+", " ", g) and "(:OPEN :MOVE :CLOSE)" in g)
    ev("""(defun host (what w) (push (list what (wlwin-held w)) *seen*)
 (case what (:open (wl-tell w :size 64 48) (wl-tell w :pointer 1 5 6))
  (:title (wl-tell w :pointer 1 8 8))
  (:hold (cond ((null (wlwin-held w)))
     ((< (count :hold *seen* :key 'car) 2) (wl-tell w :pointer 1 105 -94 t) (wl-tell w :pointer 0 95 -94 t) (wl-tell w :let-go) (wl-tell w :pointer 0 99 99 t) (wl-tell w :pointer 0 7 8) (wl-tell w :key t 97) (wl-tell w :pointer 0 8 8))))))""")
    r = ev('(run "hold")', 40); check("the pointer locked by a press, how far it went, taken back by the host, and given again only by a press", r + ev("(remove :size (reverse *seen*) :key 'car)"),
      lambda g: re.sub(r"\\n|\s+", " ", g).find("a screen of 1280 800 button 1 locked by 100 -100 by -10 0 button 0 unlocked to 7 8 by 1 0 to 8 8 button 1 locked") >= 0 and "((:OPEN NIL) (:HOLD :LOCK) (:HOLD NIL) (:TITLE NIL) (:HOLD :LOCK) (:HOLD NIL) (:CLOSE NIL))" in g)
    want = {17: "has the pointer", 18: "no pointer", 0: "no such object", 1: "no such request", 2: "bad size", 3: "bad id", 4: "outside its pool", 5: "outside its pool", 6: "outside its pool", 7: "without its file", 8: "no file", 9: "no buffer", 10: "string", 11: "too many objects", 12: "too many pixels", 13: "outside the buffer", 14: "no whole size", 15: "it has a viewport", 16: "no such size"}
    for k, w in want.items():
        r = ev('(run "bad" "%d")' % k, 40); check("refused, and only the connection ends: " + w, r + ev("*wl-log*"), lambda g: w in g and "STILL THERE" not in g and "(:EXIT 0)" in g and ":BUG" not in g)
    for seed in range(int(os.environ.get("NOISE", "3"))):
        r = ev('(run "noise" "%d")' % seed, 60); check("noise %d" % seed, r + ev("(list :bugs (remove-if-not #'consp *wl-log*) *lx-mistakes* (length *wl-clients*))"), lambda g: "noise over" in g and g.endswith("(:BUGS NIL NIL 0)"))
    check("no file is left on its way, no frame lost", ev("(progn (run \"noise\" \"9\") (let ((a (length *sp-free*))) (run \"noise\" \"9\") (list :same (<= (abs (- a (length *sp-free*))) 512) (length *wl-clients*))))", 90), "(:SAME T 0)")
finally: q.kill()
print("FAILED" if bare.bad else "PASS"); sys.exit(bool(bare.bad))
