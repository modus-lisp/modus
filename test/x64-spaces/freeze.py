#!/usr/bin/env python3
"""test/x64-spaces/freeze.py IMAGE -- an environment that is frozen while its programs run (net/x64-linux-freeze.lisp): it goes
on, and so does what is thawed of it, once and again, two at a time, and frozen again: all say the same in the end."""
import os, re, subprocess, sys, tempfile
import archive
here = os.path.dirname(os.path.abspath(__file__)); tmp = tempfile.TemporaryDirectory(); T = tmp.name
subprocess.check_call(["gcc", "-static", "-O1", "-w", "-pthread", "-o", T + "/freeze", here + "/c/freeze.c"])
want = subprocess.run([T + "/freeze", "400"], capture_output=True, text=True, cwd=T).stdout.split("\n")[1] if not os.path.exists("/tmp/log") else sys.exit("there is a /tmp/log")
os.unlink("/tmp/log")
archive.build(T + "/files", [(T + "/freeze", "/bin/freeze")])
os.environ["BARE_MB"] = "3072"; os.environ["BARE_ARGS"] = "-device loader,file=%s/files,addr=0x80000000,force-raw=on" % T
from bare import *
import bare
try:
    prompt(60)
    for name in "x64-spaces", "x64-linux", "x64-linux-disk", "x64-linux-freeze":
        for f in forms(open(os.path.join(root, "net", name + ".lisp")).read()):
            r = ev(f)
            if re.search(r"error:|unbound", r, re.I): print("load", f[:60], "->", r[-150:].replace("\n", " "))
    ev("(in-package :modus-int)"); pool(0x60000000); ev("(defvar *files* (linux-archive #x80000000))"); ev("(defvar *said* nil)"); ev("(defun said (b tag) (push (cons tag (map 'string #'code-char b)) *said*))")
    ev("(defvar *home* (linux-session (linux-tree nil)))"); ev("(defvar *n* 0)")
    ev("(defun file () (let ((n (lx-new-node :data (vector)))) (setf (gethash (format nil \"f~D\" (incf *n*)) (lxn-kids (lx-root *home*))) n) n))"); ev("(defvar *free* (+ (length *sp-free*) (* 512 (length *sp-chunks*))))")
    ev("(defun on (tops s) (multiple-value-list (linux-go-on tops :seconds s)))")
    ev("(defun a-start () (let ((top (linux-session (linux-tree *files*)))) (linux-add top \"/bin/freeze\" (list \"400\") :out (list 'said nil)) top))")
    ev("(defun all-said () (apply #'concatenate 'string (mapcar #'cdr (reverse *said*))))")
    ev("(defun ends (tops) (setq *said* nil) (dolist (x tops) (on tops 60)) (list (length tops) (all-said) *lx-mistakes*))")
    ev("(setq *lx-check* 50)"); print("     ", want)
    check("unfrozen", ev("(ends (list (a-start)))", 90), lambda g: want in g and "has 1" in g and g.rstrip(")").endswith("NIL"))
    ev("(defvar *a* nil)"); ev("(defvar *b* nil)"); ev("(defvar *c* nil)"); ev("(defvar *p* nil)"); ev("(defvar *s* nil)")
    ev("(defun freeze (top) (let ((p (file)) (s (file)) (t0 (get-internal-real-time)) (r nil)) (setq r (loop (handler-case (return (linux-freeze top p s :by *home* :id \"x\")) (lx-not-now (e) (princ e) (on (list top) 1/100))))) (setq *p* p *s* s) (list r (- (get-internal-real-time) t0))))")
    ev("(defun thaw () (let ((t0 (get-internal-real-time)) (r (linux-thaw *p* *s* :id \"x\"))) (print (- (get-internal-real-time) t0)) r))")
    for k, wait in enumerate(("1/10", "1/4", "2/5")):
        ev("(setq *a* (a-start))"); ev("(on (list *a*) %s)" % wait); r = ev("(freeze *a*)", 60); print("     ", r.replace("\n", " ")); check("frozen", r, lambda g: ":PAGES" in g)
        check("  it goes on", ev("(ends (list *a*))", 60), lambda g: want in g and "has 1" in g)
        check("  thawed", ev("(ends (list (thaw)))", 60), lambda g: want in g and "has 0" in g); 
        if k == 1:
            check("  two at a time", ev("(ends (list (thaw) (thaw)))", 90), lambda g: g.count(want) == 2)
            r = ev("(progn (setq *b* (thaw)) (on (list *b*) 1/20) (linux-watch *b*) (on (list *b*) 1/20) (freeze *b*))", 60); print("     ", r); check("  what it used comes first", r, lambda g: ":USED" in g and 0 < int(re.search(r":USED (\d+)", g).group(1)) < int(re.search(r":PAGES (\d+)", g).group(1)))
            check("  frozen again, and thawed", ev("(ends (list *b* (thaw)))", 90), lambda g: g.count(want) == 2)
    check("another image's", ev("(linux-frozen-p *s* \"y\")"), "NIL"); check("this one's", ev("(linux-frozen-p *s* \"x\")"), "T")
    check("what is kept, in a directory that is not", ev("(let ((a (lx-new-dir)) (b (lx-new-dir)) (c (lx-new-dir))) (setf (gethash \"b\" (lxn-kids a)) b (gethash \"c\" (lxn-kids b)) c (lxn-keep c) 5) (let ((h (fz-tree a \"/a\" (constantly t)))) (list (gethash c h) (hash-table-count h))))"), '("/a/b/c" 1)')
    check("a timer that goes off as one falls asleep", ev("(let* ((l (linux-session (linux-tree nil))) (th (make-lxthread :process l)) (f (make-lxfile :kind :timer :data (list 1 0)))) (setq *lx-look* nil) (lx-park th (lambda () nil) nil 0 (list f)) (prog1 (list (length *lx-look*) (lxt-check th)) (setq *lx-look* nil) (linux-stop l)))"), "(1 NIL)")
    check("no mistakes, and all memory is back", ev("(progn (setq *p* nil *s* nil) (linux-stop *home*) (list *lx-mistakes* *lx-tops* *fz-bases* (- *free* (+ (length *sp-free*) (* 512 (length *sp-chunks*)))) (length *lxk-chunks*)))"), lambda g: "(NIL NIL NIL" in g)
    print("     ", ev("(list *free* (+ (length *sp-free*) (* 512 (length *sp-chunks*))) (length *lxk-chunks*))"))
finally:
    q.kill()
print("FAILED" if bare.bad else "PASS"); sys.exit(bool(bare.bad))
