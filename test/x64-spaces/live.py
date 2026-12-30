#!/usr/bin/env python3
"""test/x64-spaces/live.py IMAGE DIR [CLAUDE] -- Claude Code on bare Modus at this terminal: QEMU's serial
line is its screen and keyboard.  It reaches api.anthropic.com and platform.claude.com and nobody else.
/home and /work are on DIR/disk.img and stay: the login, the settings, the conversations.  WHOEVER CAN READ
THAT FILE HAS THE LOGIN; it is made for its owner alone.
A machine that dies is started again, and Claude goes on with the last conversation.  Leave Claude as usual
(^C twice); then Enter starts it again, n with a new conversation, q ends the machine.  ^] is the reset button."""
import fcntl, os, re, select, shutil, signal, subprocess, sys, termios, time, tty
import archive
PRETEND = "LIVE_PRETEND" in os.environ        # for live-test.py: the model of model.lisp, no network
os.umask(0o077); image, D = sys.argv[1], os.path.abspath(sys.argv[2]); os.makedirs(D, exist_ok=True)
claude = os.path.realpath(sys.argv[3] if len(sys.argv) > 3 else os.path.expanduser("~/.local/bin/claude"))
disk = os.open(D + "/disk.img", os.O_RDWR | os.O_CREAT, 0o600)
lock = open(D + "/lock", "w")
try: fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
except OSError: sys.exit("a machine already runs with " + D)
if os.fstat(disk).st_size == 0: os.ftruncate(disk, 1 << 30)
os.close(disk)
programs = [claude, "/bin/bash", "/usr/bin/busybox"]
libs = sorted(set(re.findall(r"(/\S+) \(0x", subprocess.run(["ldd"] + programs, capture_output=True, text=True).stdout)))
stamp = "\n".join("%s %d %d" % (p, os.stat(p).st_size, os.stat(p).st_mtime) for p in programs + libs + [os.path.abspath(__file__)])
if not (os.path.exists(D + "/files") and os.path.exists(D + "/files.of") and open(D + "/files.of").read() == stamp):
    archive.build(D + "/files.new", [(p, "/bin/" + n) for p, n in zip(programs, ("claude", "bash", "busybox"))] + [(l, "/lib64/" + os.path.basename(l) if "ld-linux" in l else l) for l in libs]
                  + [(b"root:x:0:0:root:/root:/bin/bash\nuser:x:1000:1000:user:/home:/bin/bash\n", "/etc/passwd"), (b"passwd: files\nhosts: files dns\n", "/etc/nsswitch.conf"), (b"nameserver 10.0.0.1\n", "/etc/resolv.conf"),
                     (b"A project, on bare Modus: no Linux here, each syscall is answered by a Lisp function.\n", "/work/README.md"), (b"", "/home/.keep")] + [(os.environ.get("LIVE_PRETEND", "").encode(), "/home/.claude.json")] * PRETEND)
    os.replace(D + "/files.new", D + "/files"); open(D + "/files.of", "w").write(stamp)
os.environ["BARE_MB"] = "3072"
os.environ["BARE_ARGS"] = "-netdev user,id=n0 -device e1000,netdev=n0 -drive file=%s/disk.img,format=raw,if=ide -device loader,file=%s/files,addr=0x80000000,force-raw=on" % (D, D)
print("starting Modus ...", flush=True); began = time.time()
from bare import *
from claude_applets import APPLETS
def again(why):
    """This program from the start; three machines that died young in a row are enough."""
    young = int(os.environ.get("LIVE_YOUNG", "0")) + 1 if time.time() - began < 60 else 0
    q.kill(); q.wait(); print("\r\n  %s" % why, flush=True)
    if young >= 3 and input("Enter: once more, q: end  ").strip() == "q": sys.exit(1)
    os.environ["LIVE_YOUNG"] = str(young % 3); os.execv(sys.executable, [sys.executable] + sys.argv)
resized = False
def winch(*_): global resized; resized = True
signal.signal(signal.SIGWINCH, winch)
def relay():
    """This terminal and the guest's, until the REPL's prompt after the mark: what the program's end was."""
    global resized
    old = termios.tcgetattr(0); tty.setraw(0); tail = b""
    try:
        while not re.search(rb"\nCLAUDE-ENDED [^\n]*\n", tail):
            if resized: resized = False; s = os.get_terminal_size(0); q.stdin.write(b"\xff" + s.columns.to_bytes(2, "little") + s.lines.to_bytes(2, "little")); q.stdin.flush()
            for f in select.select([0, q.stdout], [], [], 0.3)[0]:
                if f == 0:
                    b = os.read(0, 256)
                    if not b: raise SystemExit
                    if b == b"\x1d": return "reset"
                    q.stdin.write(b); q.stdin.flush()
                else:
                    b = q.stdout.read() or b""
                    if not b and q.poll() is not None: return "dead"
                    os.write(1, b); tail = (tail + b.replace(b"\r", b""))[-600:]
    finally: termios.tcsetattr(0, termios.TCSADRAIN, old); os.write(1, b"\x1b[?1049l\x1b[?25h\x1b[?1000l\x1b[?1002l\x1b[?1003l\x1b[?1006l\x1b[?2004l\x1b[0m\r\n")
    return tail.decode("latin1").split("CLAUDE-ENDED ")[-1]
try:
    prompt(120)
    for name in ["net/x64-spaces", "net/x64-linux", "net/x64-linux-net", "net/x64-linux-disk"] + ["test/x64-spaces/model"] * PRETEND:
        for f in forms(open(os.path.join(root, name + ".lisp")).read()):
            r = ev(f)
            if re.search(r"error:|unbound", r, re.I): print("load", f[:60], "->", r[-150:].replace("\n", " "))
    ev("(in-package :modus-int)"); pool(0x7FE00000); ev("(linux-set-clock)")
    r = ev("(progn (defvar *whom* nil) (defvar *net* nil) (multiple-value-setq (*net* *whom*) (linux-outside '(\"api.anthropic.com\" \"platform.claude.com\"))))", 60)
    if "ERROR" in r: raise SystemExit(r)
    if PRETEND: ev("(setq *net* 'model-net)")
    ev('(defvar *files* (linux-tree (append (linux-archive #x80000000) (mapcar (lambda (w) (cons (concatenate \'string "/bin/" (string-downcase (symbol-name w))) (lx-new-node :kind :link :mode #o120777 :target "busybox"))) \'(%s)))))' % APPLETS)
    r = ev("(linux-keep *files* '(\"/home\" \"/work\"))", 120)
    if not re.search(r"\(\d+ \d+\)", r): raise SystemExit("the disk: " + r[-300:])           # never go on without it
    print("  from the disk: %s files and directories, %s KB" % re.search(r"\((\d+) (\d+)\)", r).groups(), flush=True)
    ev("""(defun live-past () "Is there a conversation to go on with?" (let ((n (lx-walk *files* (lx-parts "/home/.claude/projects/-work") nil))) (and n (lxn-kids n) (loop for k being the hash-keys of (lxn-kids n) thereis (and (> (length k) 6) (string= ".jsonl" (subseq k (- (length k) 6)))))))))""")
    ev("""(defun live (cols rows past) (let ((r (linux-run "/bin/claude" (if (and past (live-past)) (list "--continue") nil) :files *files* :cwd "/work" :limit 1000 :net *net* :tty (linux-console cols rows) :env '("PATH=/bin" "HOME=/home" "SHELL=/bin/bash" "TERM=xterm-256color" "COLORTERM=truecolor" "FORCE_COLOR=3" "LANG=C.UTF-8" "DISABLE_AUTOUPDATER=1" "CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC=1"%s)))) (terpri) (princ "CLAUDE-ENDED ") (prin1 (cons (first r) (cddr r))) (terpri) nil))""" % (' "ANTHROPIC_BASE_URL=http://127.0.0.1:8971" "ANTHROPIC_API_KEY=not-a-key"' * PRETEND))
    past = True
    while True:
        t = time.time(); s = shutil.get_terminal_size(); q.stdin.write(b"(live %d %d %s)\r" % (s.columns, s.lines, b"t" if past else b"nil")); q.stdin.flush(); r = relay()
        if r in ("dead", "reset"): again("the machine stopped; starting it again" if r == "dead" else "reset")
        prompt(20)
        if past and "(:EXIT 0)" not in r and time.time() - t < 5: past = False; continue           # nothing to go on with after all
        print("\n  it ended:", r.strip()[:200]); print("  who was asked for:", ev("(remove-duplicates (mapcar (lambda (x) (if (integerp (second x)) (list (first x) (third x)) (list (first x) (second x)))) (and *whom* (lxw-log *whom*))) :test #'equal)")[-600:])
        a = input("Enter: go on, n: a new conversation, q: end  ").strip()
        if a == "q": break
        past = a != "n"
finally:
    q.kill()
