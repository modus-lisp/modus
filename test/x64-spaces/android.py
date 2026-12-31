#!/usr/bin/env python3
"""test/x64-spaces/android.py IMAGE [ROOT] -- what Android's programs need besides Linux (net/x64-linux-android.lisp) under
a bare x64 REPL image (space.py says which): binder (c/binder.c), properties, the log, pages that a program fills itself, its
start as files say it, on a small Android of our own, a display that is touched and keys.  With ROOT, a directory that holds
the files of an x86-64 Android's shell (/system, /apex/com.android.runtime), its own programs too: they are not here."""
import os, subprocess, sys, tempfile
import archive
tmp = tempfile.TemporaryDirectory(); T = tmp.name; here = os.path.dirname(os.path.abspath(__file__))
android = sys.argv[2] if len(sys.argv) > 2 else None
subprocess.check_call(["gcc", "-static", "-O1", "-w", "-o", T + "/binder", here + "/c/binder.c"])
for n in "hands", "rc": subprocess.check_call(["gcc", "-static", "-O1", "-w", "-o", T + "/" + n, here + "/c/" + n + ".c"])
open(T + "/init.rc", "w").write("""
service one /test/rc one
    class core
    user shell
    oneshot
service two /test/rc two
    user system
    group system
    disabled
    oneshot
on late-init
    trigger post-fs-data
    trigger boot
on post-fs-data
    mkdir /data/mine 0770 system shell
    load_persist_props
on boot
    class_start core
on property:test.go=1 && property:sys.stage=two
    start two
""")
uffd = subprocess.run([T + "/hands"], capture_output=True, text=True).stdout      # what this machine's Linux says
files = [(T + "/binder", "/test/binder"), (T + "/hands", "/test/hands"), (T + "/rc", "/test/rc"), (T + "/init.rc", "/system/etc/init/hw/init.rc")]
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
    for name in "x64-spaces", "x64-linux", "x64-linux-disk", "x64-linux-wayland", "x64-linux-android", "x64-linux-android-net", "x64-linux-android-init", "x64-linux-android-screen":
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
    r = ev('(run "/test/hands")', 60); check("pages that a program fills itself", r, lambda g: "watched no more 0, 3 times" in uffd and uffd in g)
    ev("(defvar *old* nil)")
    ev("""(defun small (go &optional from) (let* ((tree (linux-tree (append (android-files) *files*))) (top (progn (when from (setf (gethash "data" (lxn-kids tree)) (gethash "data" (lxn-kids (lx-root from))))) (linux-session tree))))
  (setq *an-properties* nil) (android-begin top) (android-start top) (linux-go-on (list top) :seconds 1)
  (dolist (x go) (android-set top (car x) (cdr x))) (linux-go-on (list top) :seconds 1) top))""")
    ev("""(setq *old* (small '(("test.go" . "1") ("sys.stage" . "two") ("persist.test.kept" . "a word"))))""")
    r = ev('(in-text (car *in-all*) "/data/mine/said")')
    check("services as the files say", r, lambda g: "one: 2000 2000, directory 770 of 1000 2000" in g and "two: 1000 1000, directory 770 of 1000 2000" in g)
    r = ev("(let ((x (small nil *old*))) (prog1 (list (android-get x \"persist.test.kept\") (android-get x \"test.go\") (count #\\Newline (in-text (car *in-all*) \"/data/mine/said\"))) (linux-stop *old*) (setq *old* x)))", 40); check("some properties outlive a start", r, '("a word" NIL 3)')
    ev("(defvar *d* (android-screen *old* 336 688))"); ev("(defvar *v* (android-view *d*))"); ev("(setf (dr-on *d*) t)")
    ev("""(defun hands (&rest news) (let* ((o nil) (p (linux-add *old* "/test/hands" (list "x") :out (lambda (b) (push (map 'string #'code-char b) o)))))
  (linux-go-on (list *old*) :seconds 1/5) (dolist (n news) (apply #'android-tell *v* n) (linux-go-on (list *old*) :seconds 1/50)) (linux-go-on (list *old*) :seconds 5) (list (lx-dead p) (apply #'concatenate 'string (reverse o)))))""")
    r = ev("(hands '(:pointer 1 50 60) '(:pointer 1 51 700) '(:pointer 0 51 70))")
    check("a finger on the display", r, lambda g: "Modus glass, 336 by 688" in g and "3:2f:0 3:39:1 1:14a:1 3:35:50 3:36:60 3:35:51 3:36:687 3:2f:0 3:39:-1 1:14a:0 done" in g)
    r = ev("(hands '(:key t 97) '(:key nil 97) '(:key t 65) '(:key nil 65) '(:key t #xFF1B) '(:key nil #xFF1B) '(:pointer 4 9 9) '(:pointer 0 9 9))")
    check("keys, one that wants shift, and Back", r, lambda g: "1:1e:1 1:1e:0 1:2a:1 1:1e:1 1:2a:0 1:1e:0 1:9e:1 1:9e:0 1:9e:1 1:9e:0 done" in g)
    r = ev("(progn (setf (dr-on *d*) nil) (hands '(:pointer 1 50 60) '(:pointer 0 50 60)))"); check("a display that sleeps is only woken", r, lambda g: " 1:74:1 1:74:0 done" in g.replace("\n", " "))
    r = ev("(progn (setf (dr-on *d*) t) (hands '(:pointer 8 50 300)))"); check("a wheel pulls", r, lambda g: "3:35:50 3:36:300" in g and "3:36:391 3:2f:0 3:39:-1 1:14a:0 done" in g)
    ev("(defvar *s* (android-plug *d* 400 600))"); ev("(defvar *w* (android-view *s*))")
    r = ev("(let ((*v* *w*)) (setf (gethash \"event0\" (lxn-kids (linux-directory (lx-root *old*) \"/dev/input\" #o755))) (gethash \"event2\" (lxn-kids (linux-directory (lx-root *old*) \"/dev/input\" #o755)))) (hands '(:pointer 1 200 300) '(:pointer 0 200 300)))")
    check("a second screen's own glass, whose numbers do not follow its size", r, lambda g: "Modus glass 1, 32768 by 32768" in g and "3:35:%d 3:36:%d" % (401 * 16384 // 400, 601 * 16384 // 600) in g)
    check("one that is drawn twice as large", ev("(let ((b (android-plug *d* 100 200 :dpi 120 :fine 2))) (android-size b 110 200) (prog1 (list (dr-wide b) (dr-high b) (dr-dpi b) (android-size-p b 110 200)) (android-unplug b)))"), "(220 400 240 T)")
    check("and halved, blue first", ev("(let ((a (make-array 8 :element-type '(unsigned-byte 32) :initial-contents '(#x102030 #x102030 0 4 #x122030 #x122030 0 4))) (b (make-array 2 :element-type '(unsigned-byte 32) :initial-element 0))) (dv-half a b 4 2) (coerce b 'list))"), "(%d %d)" % (0x302011, 0x020000))
    check("other ones, another size, and unplugged", ev("(let ((b (android-plug *d* 10 20))) (android-size *s* 500 300) (list (dr-port b) (dr-mode *s*) (android-unplug *s*) (length (dr-more *d*)) (dr-port (android-plug *d* 9 9)) (if (gethash \"event4\" (lxn-kids (linux-directory (lx-root *old*) \"/dev/input\" #o755))) 1 0) (length *dr-views*) (logand 255 (reduce #'+ (dr-edid b))) (dr-id (dr-screen *s* 99)) (eq *d* (dr-main (dr-screen b 99)))))"),
          lambda g: re.match(r"\(2 2 NIL 1 1 1 1 0 99 T\)$", g.strip()))
    check("no mistakes in all that", ev("(progn (linux-stop *old*) *lx-mistakes*)"), "NIL")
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
