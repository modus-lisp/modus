#!/usr/bin/env python3
"""test/x64-spaces/programs.py IMAGE -- several programs in one LINUX-SESSION under a bare x64 REPL image (space.py says
which): each with a terminal or none, together in one system, each to its own end."""
import os, re, subprocess, sys, tempfile
import archive
tmp = tempfile.TemporaryDirectory(); T = tmp.name
libs = sorted(set(re.findall(r"(/\S+) \(0x", subprocess.run(["ldd", "/bin/bash", "/usr/bin/busybox"], capture_output=True, text=True).stdout)))
archive.build(T + "/files", [("/bin/bash", "/bin/bash"), ("/usr/bin/busybox", "/bin/busybox")] + [(l, "/lib64/" + os.path.basename(l) if "ld-linux" in l else l) for l in libs])
os.environ["BARE_MB"] = "3072"; os.environ["BARE_ARGS"] = "-device loader,file=%s/files,addr=0x80000000,force-raw=on" % T
from bare import *
import bare
try:
    prompt(60)
    for name in "x64-spaces", "x64-linux":
        for f in forms(open(os.path.join(root, "net", name + ".lisp")).read()):
            r = ev(f)
            if re.search(r"error:|unbound", r, re.I): print("load", f[:60], "->", r[-150:].replace("\n", " "))
    ev("(in-package :modus-int)"); pool(0x60000000)
    for f in forms("""
(defvar *tree* (linux-tree (linux-archive #x80000000)))
(linux-directory *tree* "/tmp" #o1777)
(defvar *top* (linux-session *tree*))
(defvar *free* (progn (sp-init) (length *sp-chunks*)))
(defvar *say* nil)
(defvar *keys* nil)
(defun text (who) (let ((s "")) (dolist (x (reverse *say*)) (when (eq who (car x)) (setq s (concatenate 'string s (map 'string #'code-char (cdr x)))))) (remove (code-char 13) s)))
(defun typed (who) (let ((x (assoc who *keys*))) (when x (setq *keys* (remove x *keys*)) (lx-ascii (cdr x)))))
(defun type (who s) (setq *keys* (append *keys* (list (cons who (concatenate 'string s (string (code-char 10))))))) t)
(defun add (who s &optional tty) (linux-add *top* "/bin/bash" (if s (list "-c" (concatenate 'string "PATH=/bin; b=/bin/busybox; " s)) (list "--norc" "--noprofile")) :env '("PATH=/bin" "PS1=" "TERM=dumb") :cwd "/tmp" :tty (and tty (list 80 24 (lambda () (typed who)) (lambda (v) (push (cons who v) *say*) (length v)))) :out (lambda (v) (push (cons who v) *say*))))
(defun go-on (n &optional names) (multiple-value-bind (p how) (linux-go-on (list *top*) :seconds n) (list (if p (or (car (rassoc p names)) (lx-pid p)) nil) how)))
"""):
        r = ev(f)
        if re.search(r"error:|unbound", r, re.I): print(f[:60], "->", r[-200:])
    check("a session with nobody in it waits", ev("(go-on 1)"), "(NIL (:TIME))")
    ev('(defvar *a* (add :a "echo from a > x; while [ ! -e y ]; do $b sleep 0.1; done; cat() { while read l; do echo $l; done; }; cat < y; exit 3"))')
    ev('(defvar *b* (add :b "while [ ! -e x ]; do $b sleep 0.1; done; read l < x; echo $l; echo from b > y; $b sleep 2; echo late; read z || echo no more to read"))')
    check("two that wait for each other's files; the first to end is told of", ev("(list (go-on 10 (list (cons :a *a*) (cons :b *b*))) (text :a) (text :b))"), '((:A (:EXIT 3)) "from b\n" "from a\n")')
    check("the other goes on, to its own end", ev("(list (go-on 10 (list (cons :b *b*))) (text :b))"), '((:B (:EXIT 0)) "from a\nlate\nno more to read\n")')
    ev("(setq *say* nil *a* (add :a nil t) *b* (add :b nil t))"); ev('(type :a "tty() { /bin/busybox tty; }; tty; /bin/busybox sleep 100")'); ev('(type :b "/bin/busybox tty; trap \\"echo hit\\" 2; echo $((6*7))")'); ev("(go-on 2)")
    check("two terminals", ev("(list (text :a) (text :b))"), lambda g: "/dev/pts/0" in g.split('" "')[0] and "/dev/pts/1" in g.split('" "')[1] and "\n42\n" in g.split('" "')[1])
    ev("(push (cons :a (string (code-char 3))) *keys*)"); ev("(go-on 1)"); ev('(type :a "echo back $?")'); ev("(go-on 1)")
    check("^C is for the programs of one", ev("(list (text :a) (text :b))"), lambda g: "back 130" in g and "\nhit" not in g)
    ev('(type :b "/bin/busybox ps -o pid,ppid,comm; kill -0 1 || echo no first process; kill -0 $PPID || echo nor a parent")'); ev("(go-on 2)")
    check("neither sees the session, both each other", ev("(text :b)"), lambda g: len(re.findall(r"^ *\d+ +1 bash$", g, re.M)) == 2 and "no first process\n" in g and "nor a parent\n" in g)
    ev('(type :a "/bin/busybox sleep 77 & (trap \'\' 1; exec /bin/busybox sleep 78) & exec /bin/busybox sleep 1")'); 
    check("a terminal's program ends", ev("(go-on 8 (list (cons :a *a*)))"), "(:A (:EXIT 0))"); ev("(go-on 1)")
    ev("(setq *say* nil)"); ev('(type :b "/bin/busybox ps -o pid,args")'); ev("(go-on 1)")
    check("  so does what it left there, but not what will not hear of it", ev("(text :b)"), lambda g: "sleep 78" in g and "sleep 77" not in g)
    check("  and its terminal", ev("(length (lx-ttys *top*))"), "1")
    ev("(linux-resize *b* 100 30)"); ev('(type :b "/bin/busybox stty size")'); ev("(go-on 1)"); check("a terminal's new size", ev("(text :b)"), lambda g: "30 100" in g)
    check("a program that is not there", ev('(list (handler-case (linux-add *top* "/bin/none" nil) (error (e) :sorry)) (handler-case (linux-add *top* "/tmp/x" nil :tty (list 1 1 nil nil)) (error (e) :sorry)) (length (lx-ttys *top*)))'), "(:SORRY :SORRY 1)")
    ev('(setq *a* (add :a "$b sleep 50 & $b sleep 60"))'); ev("(go-on 1)"); ev("(linux-end *a*)")
    check("one is ended, with what it started, and nobody else", ev("(list (go-on 1) (length (lx-all *top*)) (lx-dead *b*))"), "((NIL (:TIME)) 2 NIL)")
    ev('(setq *a* (add :a "kill -9 -1; echo alone"))')
    check("one that kills all", ev("(list (go-on 2 (list (cons :b *b*) (cons :a *a*))) (go-on 2 (list (cons :a *a*))) (go-on 1) (text :a))"), '((:B (:EXIT (:SIGNAL 9 0 0))) (:A (:EXIT 0)) (NIL (:TIME)) "alone\n")')
    ev('(setq *a* (add :a "echo again"))'); check("  the session has room for more", ev("(list (go-on 2 (list (cons :a *a*))) (text :a))"), '((:A (:EXIT 0)) "alone\nagain\n")')
    # two that answer each other, a line there and back 400 times, alone and then beside three that compute
    ev("""(defun talk () (setq *a* (add :a "coproc { while read l; do echo $l; done; }; for ((i=0;i<400;i++)); do echo $i >&${COPROC[1]}; read l <&${COPROC[0]}; done; echo said $l"))
  (let ((t0 (lx-ns *top*))) (go-on 30 (list (cons :a *a*))) (floor (- (lx-ns *top*) t0) 1000000)))""")
    alone = int(ev("(talk)")); ev('(defvar *hogs* (list (add :h1 "while :; do for ((i=0;i<1000;i++)); do :; done; echo .; done") (add :h2 "while :; do :; done") (add :h3 "while :; do :; done")))'); ev("(go-on 1)"); ev("(setq *say* (remove :h1 *say* :key #'car))")
    beside = int(ev("(talk)")); dots = int(ev("(length (text :h1))")); print("  talking: %d ms alone, %d beside three that compute, which did %d thousand rounds" % (alone, beside, dots))
    check("who answers need not wait for who computes", "ok" if beside < 2.2 * alone + 30 else "%d ms, not %d" % (beside, alone), "ok")
    check("  who does all the same", "ok" if dots > 0 else "nothing", "ok"); check("  both said all", ev("(text :a)"), lambda g: g.count("said 399") == 2)
    ev("(mapc #'linux-end *hogs*)")
    ev('(add :c "while :; do $b sleep 1; done")'); ev('(add :c nil t)'); ev("(go-on 1)"); ev("(linux-stop *top*)")
    check("the end of all, and their memory is back", ev("(progn (sp-init) (list (length (lx-all *top*)) *lx-tops* *lx-mistakes* (<= (- *free* (length *sp-chunks*)) 1)))"), "(0 NIL NIL T)")
finally: q.kill()
print("FAILED" if bare.bad else "PASS"); sys.exit(bool(bare.bad))
