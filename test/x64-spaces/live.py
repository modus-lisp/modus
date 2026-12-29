#!/usr/bin/env python3
"""test/x64-spaces/live.py IMAGE [CLAUDE] -- Claude Code on bare Modus at this terminal: QEMU's serial line
is its screen and keyboard.  It reaches api.anthropic.com and platform.claude.com and nobody else, and
its login lives in the guest's memory: it is gone when this ends.  Leave Claude as usual (^C twice);
then Enter starts it again with the same files, q ends the machine."""
import os, re, select, shutil, subprocess, sys, tempfile, termios, tty
import archive
claude = os.path.realpath(sys.argv[2] if len(sys.argv) > 2 else os.path.expanduser("~/.local/bin/claude"))
tmp = tempfile.TemporaryDirectory(dir=os.environ.get("BIG_TMP")); T = tmp.name
programs = [claude, "/bin/bash", "/usr/bin/busybox"]
libs = sorted(set(re.findall(r"(/\S+) \(0x", subprocess.run(["ldd"] + programs, capture_output=True, text=True).stdout)))
archive.build(T + "/files", [(p, "/bin/" + n) for p, n in zip(programs, ("claude", "bash", "busybox"))] + [(l, "/lib64/" + os.path.basename(l) if "ld-linux" in l else l) for l in libs]
              + [(b"root:x:0:0:root:/home:/bin/bash\n", "/etc/passwd"), (b"passwd: files\nhosts: files dns\n", "/etc/nsswitch.conf"), (b"nameserver 10.0.0.1\n", "/etc/resolv.conf"),
                 (b"A project, on bare Modus: no Linux here, each syscall is answered by a Lisp function.\n", "/work/README.md"), (b"", "/home/.keep")])
os.environ["BARE_MB"] = "3072"; os.environ["BARE_ARGS"] = "-netdev user,id=n0 -device e1000,netdev=n0 -device loader,file=%s/files,addr=0x80000000,force-raw=on" % T
print("starting Modus ...", flush=True)
from bare import *
from claude_applets import APPLETS
def relay():
    """This terminal and the guest's, until the REPL's prompt after the mark."""
    old = termios.tcgetattr(0); tty.setraw(0); tail = b""
    try:
        while b"\nCLAUDE-ENDED" not in tail:
            for f in select.select([0, q.stdout], [], [], 1)[0]:
                if f == 0: q.stdin.write(os.read(0, 256)); q.stdin.flush()
                else:
                    b = q.stdout.read() or b""
                    if not b and q.poll() is not None: return b"the machine stopped"
                    os.write(1, b); tail = (tail + b)[-400:]
    finally: termios.tcsetattr(0, termios.TCSADRAIN, old)
    return tail
try:
    prompt(120)
    for name in "x64-spaces", "x64-linux", "x64-linux-net":
        for f in forms(open(os.path.join(root, "net", name + ".lisp")).read()):
            r = ev(f)
            if re.search(r"error:|unbound", r, re.I): print("load", f[:60], "->", r[-150:].replace("\n", " "))
    ev("(in-package :modus-int)"); ev("(setq *sp-pool-hi* #x7FE00000)"); ev("(linux-set-clock)")
    r = ev("(defvar *net* (linux-outside '(\"api.anthropic.com\" \"platform.claude.com\")))", 60)
    if "ERROR" in r: raise SystemExit(r)
    ev('(defvar *files* (linux-tree (append (linux-archive #x80000000) (mapcar (lambda (w) (cons (concatenate \'string "/bin/" (string-downcase (symbol-name w))) (lx-new-node :kind :link :mode #o120777 :target "busybox"))) \'(%s)))))' % APPLETS)
    ev("""(defun live (cols rows) (let ((r (linux-run "/bin/claude" nil :files *files* :cwd "/work" :limit 1000 :net *net* :tty (linux-console cols rows) :env '("PATH=/bin" "HOME=/home" "SHELL=/bin/bash" "TERM=xterm-256color" "COLORTERM=truecolor" "LANG=C.UTF-8" "DISABLE_AUTOUPDATER=1" "CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC=1")))) (terpri) (princ "CLAUDE-ENDED ") (prin1 (cons (first r) (cddr r))) nil))""")
    while True:
        s = shutil.get_terminal_size(); q.stdin.write(b"(live %d %d)\r" % (s.columns, s.lines)); q.stdin.flush(); relay()
        if q.poll() is not None: break
        prompt(20); print("\n  who was asked for:", ev("(remove-duplicates (mapcar (lambda (x) (if (integerp (second x)) (list (first x) (third x)) (list (first x) (second x)))) *lx-log*) :test #'equal)")[-600:])
        if input("Enter: again, q: end  ").strip() == "q": break
finally:
    q.kill()
