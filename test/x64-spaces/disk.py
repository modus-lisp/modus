#!/usr/bin/env python3
"""test/x64-spaces/disk.py IMAGE -- files of a Linux program that outlive the machine: written, the machine
killed, read back by the next one; and killed at any moment while a program writes,
in CHAINS rows of machines side by side."""
import hashlib, os, random, re, subprocess, sys, tempfile, time
import archive
image = sys.argv[1]; tmp = tempfile.TemporaryDirectory(); T = tmp.name; here = os.path.dirname(os.path.abspath(__file__))
if len(sys.argv) > 2:                                    # one machine: its forms, or its seconds to live
    T, disk, what = sys.argv[2:5]; sys.argv = [sys.argv[0], image]
    os.environ["BARE_MB"] = "3072"; os.environ["BARE_ARGS"] = "-drive file=%s,format=raw,if=ide -device loader,file=%s/files,addr=0x80000000,force-raw=on" % (disk, T)
    from bare import *
    try:
        prompt(60)
        for name in "x64-spaces", "x64-linux", "x64-linux-disk":
            for f in forms(open(os.path.join(root, "net", name + ".lisp")).read()):
                r = ev(f)
                if re.search(r"error:|unbound", r, re.I): print("load", f[:60], "->", r[-150:].replace("\n", " "))
        ev("(in-package :modus-int)"); pool(0x60000000); ev("(defvar *tree* (linux-tree (linux-archive #x80000000)))")
        t0 = time.time(); print("KEPT", ev("(linux-keep *tree* '(\"/home\" \"/work\"))", 60)[-200:], "%.0f ms" % ((time.time() - t0) * 1e3), flush=True)
        ev("(defun sh (s) (linux-run \"/bin/bash\" (list \"-c\" s) :files *tree* :env '(\"PATH=/bin\") :seconds 40))")
        for line in what.split("\n"):
            if line == "NEXT": print("KEPT", ev("(progn (setq *tree* (linux-tree (linux-archive #x80000000))) (linux-keep *tree* '(\"/home\" \"/work\")))", 60)[-200:], flush=True); continue
            if line[0] == "(": print(ev(line, 60)[-200:], flush=True); continue
            m = re.match(r"DIE ([\d.]+) (.*)", line)
            if m:
                q.stdin.write(('(sh "%s")\r' % m.group(2).replace('"', '\\"')).encode()); q.stdin.flush(); time.sleep(float(m.group(1))); break
            print(ev('(sh "%s")' % line.replace('"', '\\"'), 50), flush=True)
    finally: (q.kill(), q.wait())
    sys.exit()
libs = sorted(set(re.findall(r"(/\S+) \(0x", subprocess.run(["ldd", "/bin/bash", "/usr/bin/busybox"], capture_output=True, text=True).stdout)))
subprocess.check_call(["gcc", "-static", "-O1", "-w", "-o", T + "/mapped", here + "/c/mapped.c"])
archive.build(T + "/files", [(T + "/mapped", "/bin/mapped"), ("/bin/bash", "/bin/bash"), ("/usr/bin/busybox", "/bin/busybox"), (b"first\n", "/work/README"), (b"", "/home/.keep")] + [(l, "/lib64/" + os.path.basename(l) if "ld-linux" in l else l) for l in libs])
def blank(d, mb):
    with open(d, "wb") as f: f.truncate(mb << 20)
def machine(disk, *lines):
    r = subprocess.run([sys.executable, __file__, image, T, disk, "\n".join(lines)], capture_output=True, text=True, timeout=110)
    return r.stdout + (r.stderr[-1500:] if r.returncode else "")
bad = 0
def check(what, ok, got):
    global bad
    bad += not ok; print("  %s %s%s" % ("ok  " if ok else "FAIL", what, "" if ok else ": " + got[-700:]), flush=True)
B = "b=/bin/busybox; cd /work; "
LIST = B + "$b find /work /home | $b sort; $b cat a/n README l; $b stat -c '%a %s' s; $b md5sum < big; $b tail -c 9 big"
g = lambda r: r.split('((:EXIT 0) "')[-1].split('" :MISSED')[0]
def files():
    blank(T + "/a", 64)
    r = machine(T + "/a", B + "$b mkdir -p a/b; echo one > a/n; echo two >> a/n; echo x > gone; $b rm gone; $b mv a/b /home/moved; $b ln -s a/n l; $b seq 1 300000 > big; echo sec > s; $b chmod 600 s; echo t > /tmp/t; echo edited >> README; echo in > /tmp/in; $b mv /tmp/in a/in", LIST, "NEXT", LIST)
    p = r.split("KEPT"); one, two = p[1], p[2]; three = machine(T + "/a", LIST)
    check("files, directories, links, modes are there when read again", g(one) == g(two) and "one\ntwo\nfirst\nedited\none\ntwo\n600 4\n" in g(two) and "9\n300000" in g(two) and "/work/gone" not in g(two) and "/home/moved" in g(two) and "/work/a/in" in g(two), r)
    check("and by the next machine", g(three) == g(two), three)
def shared():
    """two trees, each with a /home of its own in one kept tree, and a /work that is the same"""
    blank(T + "/two", 64)
    trees = "(progn (defvar *t2* nil) (defvar *kept* nil) (setq *kept* (linux-tree nil) *tree* (linux-tree (linux-archive #x80000000)) *t2* (linux-tree (linux-archive #x80000000))) (linux-keep *kept* '(\"/home\" \"/work\" \"/spaces\")) (linux-share *tree* \"/home\" *kept* \"/home\") (linux-share *tree* \"/work\" *kept* \"/work\") (linux-share *t2* \"/home\" *kept* \"/spaces/two/home\") (linux-share *t2* \"/work\" *kept* \"/work\") :trees)"
    two = lambda s: "(let ((*tree* *t2*)) (sh \"%s\"))" % s
    say = "echo $1 $(/bin/busybox cat /home/n /work/README /work/both; /bin/busybox ls / | /bin/busybox grep spaces; cd /work; cd ..; pwd)"
    r = machine(T + "/two", trees, "echo one > /home/n; echo both > /work/both", two("echo two > /home/n; echo too >> /work/both"), trees, say, two(say), '(linux-forget *t2* (list "/home/n"))', two("/bin/busybox ls -A /home; echo gone"), "/bin/busybox cat /home/n")
    check("two trees: what is one's own, and what is shared", '"one first both too /' in r and '"two first both too /' in r, r)
    check("what one forgets the other still has", '".keep\ngone' in r and '"one\n"' in r, r)
def lent():
    """files in memory that two trees show: the same frames, till one of them writes; and what is put beside them is kept"""
    blank(T + "/lent", 64)
    trees = "(progn (defvar *t2* nil) (defvar *lent* nil) (setq *t2* (linux-tree (linux-archive #x80000000)) *lent* (let ((n (lx-walk *t2* (lx-parts \"/bin/busybox\") t))) (list (list \"one\" (lxn-addr n) (lxn-size n)) (list \"small\" (lxn-addr n) 5)))) (list :shared (linux-lend *tree* \"/work/lent/modus\" *lent*) (linux-lend *t2* \"/work/lent/modus\" *lent*)) t)"
    two = lambda s: "(let ((*tree* *t2*)) (sh \"%s\"))" % s
    say = "b=/bin/busybox; cd /work/lent; echo $($b ls -l modus/one modus/small | $b cut -c1-10) $($b wc -c < modus/small); $b cmp modus/one /bin/busybox && echo same"
    r = machine(T + "/lent", trees, say, "echo more >> /work/lent/modus/small; echo mine > /work/lent/beside; /bin/busybox wc -c < /work/lent/modus/small", two(say), "NEXT", "/bin/busybox ls /work/lent; /bin/busybox cat /work/lent/beside")
    check("lent files are read and compared, in either tree, whatever the other wrote", r.count("-r--r--r-- -r--r--r-- 5\nsame") == 2 and '"10\n"' in r, r)
    check("they are not kept, a file beside their directory is", '"beside\nmine\n"' in r, r)
def dated():
    """a directory's time is that of the last change to what it has, here and for the next machine"""
    blank(T + "/dated", 64)
    B = "b=/bin/busybox; cd /work; old() { $b touch -d '2001-01-01 00:00:00' d e; }; new() { [ $($b stat -c %Y d) != 978307200 ] && echo -n \"$1 \"; }; "
    r = machine(T + "/dated", (B + "$b mkdir d e; old; new never; echo x > d/f; new made; old; echo y >> d/f; new never; $b mv d/f d/g; new moved; old; $b mv d/g e/g; new left; old; $b mv e/g d/g; new came; old; $b ln -s x d/l; new linked; old; $b rm d/l; new gone; old; $b mkdir d/s; new sub; echo"))
    n = machine(T + "/dated", (B + "new kept; echo"))
    check("a directory's time changes with what is in it", '"made moved left came linked gone sub \n"' in r, r); check("and is kept", '"kept \n"' in n, n)
def mapped():
    """written through mappings; the second machine is killed while the program sleeps"""
    sums = "cd /work; for f in unmapped synced protected child both; do /bin/busybox md5sum < $f; /bin/busybox strings $f; done"
    def pad(n, *at):
        b = bytearray(n)
        for p, w in at: b[p:p+len(w)] = w
        return bytes(b)
    want = [pad(200000, (100000, b"one"), (199999, b"z")), pad(5000, (0, b"two"), (4096, b"again")), pad(4096, (0, b"three")), pad(4096, (0, b"four")), b"A FILE, longer"]
    blank(T + "/m", 64); one = machine(T + "/m", "/bin/mapped", sums); two = machine(T + "/m", sums, "/bin/busybox rm -r /work/unmapped /work/synced /work/protected /work/child /work/both", "DIE 3 /bin/mapped x"); three = machine(T + "/m", sums)
    for what, r in ("at once", one), ("by the next machine", two), ("after a machine killed", three):
        check("written through mappings, read " + what, [l[:32] for l in g(r.split("((:EXIT 0) \"")[-1] if what != "by the next machine" else r.split("KEPT")[1].split('" :MISSED')[0]).split("\n") if re.search("^[0-9a-f]{32}  -", l)] == [hashlib.md5(w).hexdigest() for w in want], r)
def owned():
    """whose a file is and its notes, as Android's files have them: by the log, and after it moved to the other half; an older desk reads over them"""
    blank(T + "/owned", 8)
    mark = "(progn (dolist (x '((\"/work/a\" (10001 . 20001) (\"user.x\" 1 2 3)) (\"/work/d\" (1000 . 2000)) (\"/work/gone\" (7 . 7)))) (let ((n (lx-walk *tree* (lx-parts (first x)) t))) (setf (lxn-who n) (second x) (lxn-notes n) (mapcar (lambda (y) (cons (car y) (coerce (cdr y) 'vector))) (cddr x))) (lx-kept :owner n))) :marked)"
    say = "(list :who (mapcar (lambda (p) (let ((n (lx-walk *tree* (lx-parts p) t))) (and n (list (lxn-who n) (mapcar (lambda (x) (cons (car x) (coerce (cdr x) 'list))) (lxn-notes n)))))) '(\"/work/a\" \"/work/d\" \"/work/gone\")))"
    want = '(:WHO (((10001 . 20001) (("user.x" 1 2 3))) ((1000 . 2000) NIL) NIL))'
    r = machine(T + "/owned", "cd /work; mkdir=/bin/busybox; echo a > a; $mkdir mkdir d; echo g > gone", mark, "cd /work; /bin/busybox rm gone; echo b >> a", say, "NEXT", say, B + "for i in 1 2 3 4 5 6 7 8 9 10 11 12; do $b seq $i 200000 > big; done", say)
    n = machine(T + "/owned", say, "/bin/busybox cat /work/a")
    check("whose a file is, and its notes, are kept", r.count(want) == 3, r); check("and in the other half", want in n and '"a\nb\n"' in n, n)
def full():
    blank(T + "/f", 8)                                   # halves of 4 MB, filled several times over
    r = machine(T + "/f", B + "for i in 1 2 3 4 5 6 7 8 9 10 11 12; do $b seq $i 200000 > big; done; $b md5sum < big", "NEXT", B + "$b md5sum < big").split("KEPT")
    check("a full log moves to the other half", g(r[1]) == g(r[2]) and len(g(r[1])) > 30, str(r))
    with open(T + "/f", "r+b") as f: f.write(b"somebody's data" * 100)
    check("a disk with something else on it is left alone", "something else" in machine(T + "/f", "echo hi") and open(T + "/f", "rb").read(15) == b"somebody's data", "")
def crowded():
    """a disk that is too small: the program hears of it, and goes on"""
    blank(T + "/c", 8)
    r = machine(T + "/c", B + "echo keep > k; $b dd if=/dev/zero of=big bs=64k count=100 || echo no; $b dd if=/dev/zero of=/tmp/t bs=1M count=5 2>/dev/null; $b mv /tmp/t /work/t || echo nor that; $b cat k; $b rm big; $b seq 1 200000 > small && $b tail -n 1 small; for i in 1 2 3 4 5 6; do $b seq $i 200000 > small; done; $b md5sum < small", "NEXT", B + "$b ls; $b cat k; $b md5sum < small").split("KEPT")
    w = r[1]; check("a disk that is full: an error for the program, which goes on, and has room when it deletes", w.lower().count("no space left") >= 2 and "no\n" in w and "nor that\nkeep\n200000\n" in w, w)
    check("and what was kept is whole", "keep\n" in r[2] and g(r[2]).split()[-2] == g(w).split()[-2] and "big" not in g(r[2]), r[2])
def killed(n):
    """a program that numbers its lines and replaces a file, killed whenever; the next machine looks, and goes on"""
    d = T + "/k%d" % n; blank(d, 64); last = 0; ok = True; seen = []; T0 = [random.uniform(2, 5) for _ in range(2)]
    W = B + "i=$($b tail -n 1 log 2>/dev/null); i=${i:-0}; while :; do i=$((i+1)); echo $i >> log; echo $i $i > new; $b mv new cur; done"
    for k in range(3):
        r = machine(d, *([B + "$b tail -n 1 log; $b wc -l < log; $b cat cur"] if k else []), *(["DIE %.2f %s" % (T0[k], W)] if k < 2 else []))
        if k == 0: continue
        w = g(r).split(); good = len(w) == 4 and w[0] == w[1] and w[2] == w[3] and int(w[0]) - 1 <= int(w[2]) <= int(w[0]) and int(w[0]) > last
        seen.append((round(T0[k-1], 2), w[:12])); ok &= good; last = int(w[0]) if good else last
    check("killed while it writes, twice: whole, and further each time", ok, str(seen)); print("      ", seen, flush=True)
def steady():
    """a program that does nothing but write, never waiting: what is older than a second or so is on the disk"""
    d = T + "/s"; blank(d, 64); machine(d, "DIE 2.5 cd /work; i=0; while :; do i=$((i+1)); echo $i >> log; done")
    r = machine(d, "/bin/busybox wc -l /work/log"); check("written on and on by one thread, killed after 2.5 s: most is there", re.search(r'"(\d+) /work/log', r) and int(re.search(r'"(\d+) /work/log', r).group(1)) > 100, r)
def forgotten():
    """a file taken out by LINUX-FORGET: no byte of it is on the disk, in either half, and the rest is as it was"""
    d = T + "/g"; blank(d, 64); secret = "heron-%d-token" % random.randrange(10**9)
    r = machine(d, B + "echo %s > /home/.login; echo %s > /home/.login; echo keep > /work/k" % (secret, secret), "NEXT", "echo more >> /work/k")
    had = secret.encode() in open(d, "rb").read()
    r = machine(d, "(linux-forget *tree* '(\"/home/.login\" \"/home/none\"))", B + "$b ls -a /home; $b cat /work/k", "echo new >> /work/k", "NEXT", B + "$b ls -a /home; $b cat /work/k")
    check("a file that was forgotten is not on the disk", had and secret.encode() not in open(d, "rb").read() and re.search(r"\b1\b", r.split("KEPT")[1].split("((:EXIT")[0].split(")")[-1]), str(had) + r)
    check("and the others are", "login" not in r and "keep\nmore\nnew" in r, r)
def stopped():
    """LINUX-GO ends a program when it is told to, waiting or busy; the next one runs"""
    d = T + "/h"; blank(d, 64)
    S = "(let* ((t0 (get-internal-real-time)) (k *lx-keeper*) (*lx-keeper* (lambda (&rest a) (when (> (- (get-internal-real-time) t0) internal-time-units-per-second) (setq *lx-stop* t)) (apply k a)))) (list :r (car (sh %s)) :s (floor (- (get-internal-real-time) t0) internal-time-units-per-second)))"
    for what, c in ("that sleeps", '"/bin/busybox sleep 30"'), ("that is busy", '"while :; do :; done"'), ("with children", '"/bin/busybox sleep 30 & /bin/busybox sleep 31 & wait"'):
        r = machine(d, S % c, "echo on"); check("a program %s is stopped" % what, re.search(r":R \(:EXIT :STOPPED\) :S [123]\b", r) and '((:EXIT 0) "on' in r, r)
from concurrent.futures import ThreadPoolExecutor
with ThreadPoolExecutor(6) as x:
    only = os.environ.get("ONLY", "").split()             # names of these, for a part of it
    parts = [(f, ()) for f in (files, mapped, full, crowded, steady, forgotten, stopped, shared, lent, dated, owned)] + [(killed, (n,)) for n in range(int(os.environ.get("CHAINS", "2")))]
    for f in [x.submit(f, *a) for f, a in parts if not only or f.__name__ in only]: f.result()
print("FAILED" if bad else "PASS"); sys.exit(bool(bad))
