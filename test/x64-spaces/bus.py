#!/usr/bin/env python3
"""test/x64-spaces/bus.py IMAGE -- D-Bus for Linux programs (net/x64-linux-bus.lisp) under a bare x64 REPL image
(space.py says which): a client (c/bus.c) that writes the protocol's bytes itself, and wrong ones; and this machine's
own gdbus, dbus-send and busctl, where it has them.  The host is a few lines of Lisp that answer at once."""
import os, re, shutil, subprocess, sys, tempfile
import archive
tmp = tempfile.TemporaryDirectory(); T = tmp.name; here = os.path.dirname(os.path.abspath(__file__))
subprocess.check_call(["gcc", "-static", "-O1", "-w", "-o", T + "/bus", here + "/c/bus.c"])
files, real = {"/bin/bus": T + "/bus"}, []
for t in "gdbus", "dbus-send", "busctl":
    at = shutil.which(t)
    if not at: print("  --   no %s here to try" % t); continue
    real.append(t); files["/bin/" + t] = os.path.realpath(at)
    for lib in re.findall(r"(?:=> )?(/\S+) \(0x", subprocess.check_output(["ldd", at], text=True)): files[lib] = os.path.realpath(lib)
archive.build(T + "/files", [(h, p) for p, h in files.items()])
os.environ["BARE_MB"] = "3072"; os.environ["BARE_ARGS"] = "-device loader,file=%s/files,addr=0x80000000,force-raw=on" % T
from bare import *
import bare
only = os.environ.get("ONLY", "")
try:
    prompt(60)
    for name in "x64-spaces", "x64-linux", "x64-linux-bus":
        for f in forms(open(os.path.join(root, "net", name + ".lisp")).read()):
            r = ev(f)
            if re.search(r"error:|unbound", r, re.I): print("load", f[:60], "->", r[-150:].replace("\n", " "))
    ev("(in-package :modus-int)"); pool(0x60000000)
    for f in forms("""
(defvar *tree* (linux-tree (linux-archive #x80000000)))
(linux-directory *tree* "/run/modus" #o700)
(linux-directory *tree* "/run/dbus" #o700)
(linux-directory *tree* "/tmp" #o1777)
(defvar *seen* nil)
(defvar *slow* nil)
(defun host (what x) (push (if (dbnote-p x) (list what (dbnote-app x) (dbnote-title x) (dbnote-body x) (dbnote-actions x) (dbnote-urgent x) (dbnote-seconds x)) (list what (dbask-kind x) (dbask-title x) (dbask-uri x))) *seen*)
  (case what (:note (if (dbnote-actions x) (db-tell x :pressed "yes"))) (:ask (if *slow* t (if (eq :link (dbask-kind x)) (db-tell x :yes) (db-tell x :yes "/home/a file.txt" (format nil "/home/~C" (code-char 233))))))) t)
(setq *db-host* 'host)
(defun run (p &rest a) (setq *db-log* nil *seen* nil) (linux-run p a :files *tree* :seconds 25 :env '("DBUS_SESSION_BUS_ADDRESS=unix:path=/run/modus/bus" "PATH=/bin" "LANG=C.UTF-8")))
(defun left () (list :left (length *db-buses*) (length *db-asks*) *lx-mistakes* (remove-if-not #'consp *db-log*)))
"""): ev(f)
    r = ev('(run "/bin/bus" "talk")', 40)
    want = ("name: 1", "the other's name: 3", "call: say this, in a file", "answer: said from the right one: 1", "signal: two", "Error.NameHasNoOwner", "Error.ServiceUnknown", "it went: org.freedesktop.DBus.Error.NoReply", "changed:", "talk over", "(:EXIT 0)")
    check("two programs: names, a call with a file, its answer, a signal by a rule; one goes away", r, lambda g: all(w in g for w in want) and "NOTHING" not in g and "NOT HEARD" not in g)
    check("nothing is left of them", ev("(left)"), "(:LEFT 0 0 NIL NIL)")
    want = {0: "begin with a zero", 1: "say who it is", 2: "too long", 3: "say Hello", 4: "big-endian", 5: "too long", 6: "without what it needs", 7: "too short", 8: "not UTF-8", 9: "without its files"}
    for k, w in want.items():
        r = ev('(run "/bin/bus" "bad" "%d")' % k, 40); check("refused, and only the connection ends: " + w, r + ev("*db-log*"), lambda g: w in g and "STILL THERE" not in g and "(:EXIT 0)" in g and ":BUG" not in g)
    for seed in range(int(os.environ.get("NOISE", "3"))):
        r = ev('(run "/bin/bus" "noise" "%d")' % seed, 60); check("noise %d" % seed, r + ev("(left)"), lambda g: "noise over" in g and g.endswith("(:LEFT 0 0 NIL NIL)"))
    N, P = "org.freedesktop.Notifications", "org.freedesktop.portal.Desktop"
    def tool(what, line, want, seen=None):
        import shlex
        a = shlex.split(line)
        if a[0] not in real: return
        r = ev('(run "/bin/%s" %s)' % (a[0], " ".join('"%s"' % x.replace("\\", "\\\\").replace('"', '\\"') for x in a[1:])), 40); s = ev("(reverse *seen*)")
        check(a[0] + ": " + what, r + " SEEN " + s, lambda g: want in g and (seen is None or seen in s))
    tool("who is there", "dbus-send --session --print-reply --dest=org.freedesktop.DBus / org.freedesktop.DBus.ListNames", P)
    tool("a service that is not there", "dbus-send --session --print-reply --dest=org.a11y.Bus / a.b.C", "ServiceUnknown")
    tool("a note", "gdbus call --session --dest %s --object-path /org/freedesktop/Notifications --method %s.Notify app 0 icon 'The title' 'And more' '[]' '{\"urgency\": <byte 2>}' 5000" % (N, N), "(uint32 ", '((:NOTE "app" "The title" "And more" NIL T 5))')
    tool("the dark setting", "gdbus call --session --dest %s --object-path /org/freedesktop/portal/desktop --method org.freedesktop.portal.Settings.Read org.freedesktop.appearance color-scheme" % P, "(<<uint32 0>>,)")
    tool("all settings", "gdbus call --session --dest %s --object-path /org/freedesktop/portal/desktop --method org.freedesktop.portal.Settings.ReadAll \"['org.freedesktop.*']\"" % P, "({'org.freedesktop.appearance': {'color-scheme': <uint32 0>}},)")
    tool("a link", "gdbus call --session --dest %s --object-path /org/freedesktop/portal/desktop --method org.freedesktop.portal.OpenURI.OpenURI '' https://example.com/x '{}'" % P, "portal/desktop/request/1_", '(:ASK :LINK "" "https://example.com/x")')
    ev("(setq *slow* t)")
    tool("a link, asked for by one that does not wait", "gdbus call --session --dest %s --object-path /org/freedesktop/portal/desktop --method org.freedesktop.portal.OpenURI.OpenURI '' https://example.com/x '{}'" % P, "portal/desktop/request/1_", '(:ASK :LINK "" "https://example.com/x")')
    check("its question stays, a question for a file does not", ev("(length *db-asks*)"), "1")
    tool("a file, asked for by one that goes", "gdbus call --session --dest %s --object-path /org/freedesktop/portal/desktop --method org.freedesktop.portal.FileChooser.OpenFile '' 'Open what?' '{}'" % P, "request/1_", "(:ASK-GONE :OPEN")
    ev("(progn (db-tell (first *db-asks*) :yes) (db-hear-host) (setq *slow* nil))")
    tool("no link to a file", "gdbus call --session --dest %s --object-path /org/freedesktop/portal/desktop --method org.freedesktop.portal.OpenURI.OpenURI '' file:///etc/passwd '{}'" % P, "InvalidArgument", "NIL")
    tool("a file", "gdbus call --session --dest %s --object-path /org/freedesktop/portal/desktop --method org.freedesktop.portal.FileChooser.OpenFile '' 'Open what?' '{\"multiple\": <true>, \"handle_token\": <\"tok\">}'" % P, "/tok'", '(:ASK :OPEN "Open what?" NIL)')
    tool("introspection", "gdbus introspect --session --dest %s --object-path /org/freedesktop/Notifications" % N, "GetServerInformation(out s arg_0")
    tool("the names", "busctl --user --address=unix:path=/run/modus/bus --no-pager list", "org.freedesktop.DBus")
    tool("a property", "busctl --address=unix:path=/run/modus/bus --no-pager get-property %s /org/freedesktop/portal/desktop org.freedesktop.portal.FileChooser version" % P, "u 3")
    check("a file's address", ev('(db-file-uri (format nil "/home/a ~C~C.txt" (code-char 195) (code-char 169)))'), '"file:///home/a%20%C3%A9.txt"')
    check("nothing is left of all that", ev("(left)"), "(:LEFT 0 0 NIL NIL)")
finally: q.kill()
print("FAILED" if bare.bad else "PASS"); sys.exit(bool(bare.bad))
