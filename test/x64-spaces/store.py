#!/usr/bin/env python3
"""test/x64-spaces/store.py IMAGE [PART ...] -- a whole file system that stays: its programs in an archive that is
read a page at a time, what is written in a store, more of both than there is memory; and killed while it writes."""
import hashlib, os, random, re, subprocess, sys, tempfile, time
import archive
image = sys.argv[1]; here = os.path.dirname(os.path.abspath(__file__)); LOG, STORE, BASE = 16, 256, 160         # MB
if len(sys.argv) > 4 and sys.argv[2] == "--one":         # one machine: its forms, or its seconds to live
    disk, mb, what = sys.argv[3:6]; sys.argv = [sys.argv[0], image]
    os.environ["BARE_MB"] = "3072"; os.environ["BARE_ARGS"] = "-drive file=%s,format=raw,if=ide" % disk
    from bare import *
    try:
        prompt(100)
        for name in "x64-spaces", "x64-linux", "x64-linux-disk", "x64-linux-freeze":
            for f in forms(open(os.path.join(root, "net", name + ".lisp")).read()):
                r = ev(f)
                if re.search(r"error:|unbound", r, re.I): print("load", f[:60], "->", r[-150:].replace("\n", " "))
        ev("(in-package :modus-int)"); pool(0x38000000 + (int(mb) << 20))
        ev("(defun part (at mb) (lambda (what &optional lba n a) (let ((*lxd-other* nil)) (case what (:size (* 2048 mb)) (:flush (lxd-flush)) (:wait (lxd-wait nil)) (t (unless (<= 0 lba (+ lba n) (* 2048 mb)) (error \"outside\")) (lxd-transfer (+ lba (* 2048 at)) n a (eq what :write)))))))")
        ev("(sp-init)"); ev("(setq *lxd-buffer* (sp-mark-chunk (sp-chunk) 2))"); ev("(lxd-open)")
        ev("(setq *lxd-other* (part 0 %d) *lxs-disk* (part %d %d) *lxs-bases* (list (cons 1 (linux-unpacked (part %d %d)))))" % (LOG, LOG, STORE, LOG + STORE, BASE))
        ev("(defvar *kept* nil)"); ev("(defvar *tree* nil)")
        KEEP = "(progn (setq *kept* (linux-tree nil)) (list (linux-keep *kept* '(\"/home\" \"/spaces\")) (multiple-value-bind (root new) (linux-root *kept* \"/spaces/one\" (lambda () (linux-base 1))) (setq *tree* root) (linux-share root \"/home\" *kept* \"/home\") (list :new new)) :free *lxs-free*))"
        if what.startswith("OLD\n"):                              # as before there was a store
            what = what[4:]; ev("(setq *lxs-disk* nil)")
            KEEP = "(progn (setq *kept* (linux-tree nil)) (list (linux-keep *kept* '(\"/home\" \"/spaces\")) (progn (setq *tree* (linux-tree (linux-base 1))) (linux-share *tree* \"/home\" *kept* \"/home\") *lxs-size*)))"
        t0 = time.time(); print("KEPT", ev(KEEP, 60)[-300:], "%.0f ms" % ((time.time() - t0) * 1e3), flush=True)
        ev("(defun sh (s) (linux-run \"/bin/bash\" (list \"-c\" s) :files *tree* :env '(\"PATH=/bin\") :seconds 80))")
        for line in what.split("\n"):
            if line == "NEXT": print("KEPT", ev(KEEP, 60)[-300:], flush=True); continue
            if line[0] == "(": print(ev(line, 60)[-300:], flush=True); continue
            m = re.match(r"DIE ([\d.]+) (.*)", line)
            if m:
                q.stdin.write(('(sh "%s")\r' % m.group(2).replace('"', '\\"')).encode()); q.stdin.flush(); time.sleep(float(m.group(1))); break
            t0 = time.time(); print(ev('(sh "%s")' % line.replace('"', '\\"'), 90), "%.1f s" % (time.time() - t0), flush=True)
    finally: q.kill()
    sys.exit()
tmp = tempfile.TemporaryDirectory(); T = tmp.name; big = random.Random(4).randbytes(120 << 20)
libs = sorted(set(re.findall(r"(/\S+) \(0x", subprocess.run(["ldd", "/bin/bash", "/usr/bin/busybox"], capture_output=True, text=True).stdout)))
subprocess.check_call(["gcc", "-static", "-O1", "-w", "-o", T + "/mapped", here + "/c/mapped.c"])
archive.build(T + "/files", [(T + "/mapped", "/bin/mapped"), ("/bin/bash", "/bin/bash"), ("/usr/bin/busybox", "/bin/busybox"), (b"first\n", "/etc/motd"), (b"", "/work/.keep"), (big, "/lib/big")]
              + [(b"file %d\n" % i, "/etc/many/%d" % i) for i in range(500)] + [(l, "/lib64/" + os.path.basename(l) if "ld-linux" in l else l) for l in libs])
def blank(d):
    with open(d, "wb") as f: f.truncate(LOG + STORE << 20); f.seek(0, 2); f.write(open(T + "/files", "rb").read()); f.truncate(LOG + STORE + BASE << 20)
def packed():
    """programs and files from a packed archive; and one that is damaged: an error, not another's memory"""
    d = T + "/p"; mixed = (b"".join(b"line %d of some\n" % (i * i) for i in range(400000)) + big[:3 << 20] + b"\0" * (2 << 20) + big[:70000] * 9)
    archive.build(T + "/plain", [("/bin/bash", "/bin/bash"), ("/usr/bin/busybox", "/bin/busybox"), (T + "/mapped", "/bin/mapped"), (mixed, "/lib/mixed"), (b"", "/work/.keep"), (b"last\n", "/z")] + [(l, "/lib64/" + os.path.basename(l) if "ld-linux" in l else l) for l in libs])
    archive.pack(T + "/plain", T + "/packed"); z = open(T + "/packed", "rb").read(); m = hashlib.md5(mixed).hexdigest()
    def disk(b):
        with open(d, "wb") as f: f.truncate(LOG + STORE << 20); f.seek(0, 2); f.write(b); f.truncate(LOG + STORE + BASE << 20)
    LOOK = B + "$b md5sum < /lib/mixed; $b tail -c 700001 /lib/mixed | $b md5sum; cat() { $b cat; }; cat < /z; $b dd if=/lib/mixed bs=7777 skip=600 count=3 2>/dev/null | $b md5sum"
    disk(z); r = machine(d, 256, LOOK, LOOK); want = "%s  -\n%s  -\nlast\n%s  -\n" % (m, hashlib.md5(mixed[-700001:]).hexdigest(), hashlib.md5(mixed[7777 * 600:7777 * 603]).hexdigest())
    check("a packed archive, %d KB for %d" % (len(z) >> 10, os.path.getsize(T + "/plain") >> 10), r.count(want.replace("\n", "\n")) == 2, r)
    # a file whose pages do not follow one another, as what was thawed has them, read when few frames in a row are left
    PIECES = """(let* ((all (linux-base 1)) (b (cdr (assoc "/lib/mixed" all :test #'string=))) (s (car (lxn-slots b))) (bad 0) (n 0))
      (flet ((new () (let ((v (make-array 60))) (dotimes (i 60) (setf (aref v i) (+ s i (if (< 21 i 24) 200 0)))) (lx-new-node :size 245760 :pages (vector) :slots v))))
        (dolist (left '(1 2 4 7 12 17))
          (dolist (at '(20 21 23 25))
            (loop repeat 4 until (= *lxk-used* (- 512 left)) do (lxk-take (cond ((= *lxk-used* 512) 1) ((< *lxk-used* (- 512 left)) (- 512 left *lxk-used*)) (t 512))))
            (let ((x (new))) (lxs-fetch x at)
              (dotimes (i (length (lxn-pages x))) (let ((f (aref (lxn-pages x) i))) (when f (incf n) (unless (sp-page-same-p f (lxn-page b (if (< 21 i 24) (+ i 200) i))) (incf bad)))))))))
      (list :pieces (> n 60) bad))""".replace("\n", " ")
    disk(z); r = machine(d, 512, PIECES); check("a file in pieces, when few frames in a row are left", ":PIECES T 0)" in r, r)
    rnd = random.Random(7); disk(z)
    FUZZ = """(let* ((c (sp-mark-chunk (sp-chunk) 2)) (to (+ c #x40000)) (seed %d) (bad 0) (good 0) (over 0) (r (cdr (assoc 1 *lxs-bases*))) (k 0))
      (flet ((rnd (n) (setq seed (logand (+ (* seed 1103515245) 12345) #x7FFFFFFF)) (mod (ash seed -8) n)))
        (funcall r :read 0 256 c)
        (dotimes (i 3000)
          (dotimes (j 4096) (setf (mem-ref (+ c #x20000 j) :u8) (if (zerop (rnd 3)) (rnd 256) (logand 255 (* j 7)))))
          (setf (mem-ref (+ c #x20000) :u8) (+ (* 8 (rnd 32)) (* 2 (rnd 3)) (rnd 2)))
          (sp-w64 (- to 8) 77) (sp-w64 (+ to 65536) 78)
          (handler-case (progn (sp-inflate (+ c #x20000) (+ 1 (rnd 4000)) to 65536) (incf good)) (error () (incf bad)))
          (unless (and (= 77 (sp-r64 (- to 8))) (= 78 (sp-r64 (+ to 65536)))) (incf over)))
        (list :over over :bad bad :sum (+ good bad))))""".replace("\n", " ")
    r = machine(d, 256, *[FUZZ % rnd.randrange(1 << 30) for _ in range(3)]); check("what is no DEFLATE writes nowhere else", r.count(":OVER 0 ") == 3 and r.count(":SUM 3000") == 3, r); print("     ", re.findall(r"\(:OVER.*?\)", r), flush=True)
    b = bytearray(z)
    for i in range(40): b[rnd.randrange(len(z) // 2, len(z))] ^= 1 << rnd.randrange(8)
    disk(bytes(b)); r = machine(d, 256, LOOK, "(+ 40 2)"); check("damaged: the machine goes on", r.strip().endswith("42"), r)
def machine(disk, mb, *lines):
    r = subprocess.run([sys.executable, __file__, image, "--one", disk, str(mb), "\n".join(lines)], capture_output=True, text=True, timeout=300)
    return r.stdout + (r.stderr[-1500:] if r.returncode else "")
bad = 0
def check(what, ok, got):
    global bad
    bad += not ok; print("  %s %s%s" % ("ok  " if ok else "FAIL", what, "" if ok else ": " + got[-900:]), flush=True)
g = lambda r: r.split('((:EXIT 0) "')[-1].split('" :MISSED')[0]
MD = hashlib.md5(big).hexdigest(); B = "b=/bin/busybox; cd /work; "
def stays():
    """a tree that is there when asked, with what was changed in it, at once and for the next machine"""
    d = T + "/a"; blank(d)
    LIST = B + "$b cat /etc/motd /etc/many/7 l n; $b md5sum < /usr/bin/two; $b md5sum < part; $b stat -c '%a %s' s; $b ls /etc/many | $b wc -l; $b ls /tmp /home; [ -e /bin/mapped ] || echo no mapped"
    W = B + "echo more >> /etc/motd; $b mkdir -p /usr/bin; $b dd if=/lib/big of=/usr/bin/two bs=1M count=20 2>/dev/null; $b cp /usr/bin/two part; $b truncate -s 5000001 part; echo mid | $b dd of=part bs=1 seek=4099 conv=notrunc 2>/dev/null; $b truncate -s 5000100 part; $b rm /bin/mapped /etc/many/3; echo t > /tmp/t; echo h > /home/h; $b ln -s n l; echo n > n; echo s > s; $b chmod 600 s; $b mv /tmp/t /home/t"
    part = bytearray(big[:5000001] + b"\0" * 99); part[4099:4103] = b"mid\n"
    r = machine(d, 512, W, LIST, "NEXT", LIST).split("KEPT"); three = machine(d, 512, LIST)
    want = "first\nmore\nfile 7\nn\nn\n%s  -\n%s  -\n600 2\n499\n/home:\nh\nt\n\n/tmp:\nno mapped\n" % (hashlib.md5(big[:20 << 20]).hexdigest(), hashlib.md5(bytes(part)).hexdigest())
    check("a tree that is made of an archive, and changed", g(r[1]) == want and "(:NEW T)" in r[1], str(r)); check("read again", len(r) > 2 and g(r[2]) == want and "(:NEW NIL)" in r[2], str(r)); check("by the next machine", g(three) == want and "(:NEW NIL)" in three, three)
    print("     ", re.findall(r"KEPT.*", three), flush=True)
def larger():
    """more read, written and kept in memory than there is: 96 MB of it"""
    d = T + "/l"; blank(d)
    r = machine(d, 96, B + "for i in 1 2; do $b md5sum < /lib/big; done; $b cp /lib/big two; $b md5sum < two; $b dd if=/dev/zero of=two bs=1M seek=60 count=1 conv=notrunc 2>/dev/null; $b sync; $b md5sum < two", "(list :chunks (length *sp-chunks*) :mine (length *lxk-chunks*) :mistakes *lx-mistakes*)", "NEXT", B + "$b md5sum < two; $b cat /etc/many/499")
    two = bytearray(big); two[60 << 20:61 << 20] = b"\0" * (1 << 20); m2 = hashlib.md5(bytes(two)).hexdigest()
    check("files larger than memory", r.count(MD) == 3 and r.count(m2) == 2 and "file 499" in r, r); print("     ", re.findall(r"\(:CHUNKS.*?\)|\d+\.\d s", r), flush=True)
def full():
    """a full store: the program hears of it, and has room when it deletes; again and again"""
    d = T + "/f"; blank(d)
    r = machine(d, 256, B + "echo keep > k; for i in 1 2 3; do $b dd if=/lib/big of=x$i bs=1M; done 2>&1 | $b grep -c 'o space'; $b rm x1 x2 x3; for i in 1 2 3 4 5; do $b cp /lib/big y || echo no; done; $b md5sum < y; $b cat k", "NEXT", B + "$b md5sum < y; $b cat k; $b ls")
    check("a full store, and room again", re.search(r'"1\n%s  -\nkeep' % MD, r) and re.search(r"%s  -\nkeep\nk\ny\n" % MD, r.split("KEPT")[-1]), r)
def mapped():
    """written through mappings, memory being short: read back"""
    sums = "cd /work; for f in unmapped synced protected child both; do /bin/busybox md5sum < $f; done"
    d = T + "/m"; blank(d); r = machine(d, 96, "/bin/mapped", sums, B + "$b md5sum < /lib/big", sums, "NEXT", sums).split("((:EXIT")
    check("written through mappings", MD in r[3] and len(set(re.findall("[0-9a-f]{32}", r[2]))) == 5 and re.findall("[0-9a-f]{32}", r[2]) == re.findall("[0-9a-f]{32}", r[4]) == re.findall("[0-9a-f]{32}", r[5]), str(r))
def frozen():
    """frozen by one machine, thawed by the next, and the next: what is live is as it is by then, all else as it was; and what
    only the freeze had stays when it gets a name in a directory that is kept"""
    d = T + "/z"; blank(d)
    ev = lambda s: s.replace("\n", " ")
    TOOLS = ["(defvar *said* nil)", "(defun on (top) (loop repeat 40 until (find-if (lambda (x) (search \"end\" x)) *said*) do (linux-go-on (list top) :seconds 1/2)))", "(defun said (b) (push (map 'string #'code-char b) *said*))", "(defun heard () (list :heard (prog1 (apply #'concatenate 'string (reverse *said*)) (setq *said* nil)) *lx-mistakes*))",
             "(defun live (p) (and (>= (length p) 5) (string= (subseq p 0 5) \"/home\")))", "(defun two (new) (let ((d (lxn-kids (lx-walk *kept* (lx-parts \"/spaces\") nil)))) (mapcar (lambda (k) (if new (let ((n (lx-new-node :data (vector)))) (setf (gethash k d) n) (lx-kept :name (lx-walk *kept* (lx-parts \"/spaces\") nil) k n) n) (gethash k d))) '(\"pages\" \"state\"))))"]
    P = ev("""cd /work; b=/bin/busybox; $b cp /lib/big blob; $b truncate -s 9000000 blob; echo old > state; echo ready; while [ ! -s /home/gate ]; do $b sleep 0.03; done; read x < /home/gate; $b rm /home/gate;
              i=0; while [ $i -lt 30 ]; do i=$((i+1)); echo $i >> log; $b sleep 0.02; done; echo $x; $b cat state /home/live; $b md5sum < blob; $b mv blob log /home; $b md5sum < /home/blob; $b sync; echo end""")
    START = "(progn (linux-run \"/bin/bash\" (list \"-c\" \"echo one > /home/live\") :files *tree* :env '(\"PATH=/bin\") :seconds 20) (defvar *a* (linux-session *tree*)) (linux-add *a* \"/bin/bash\" (list \"-c\" \"%s\") :env '(\"PATH=/bin\") :out 'said) (linux-go-on (list *a*) :seconds 4) (heard))" % P
    FREEZE = "(let ((n (two t))) (prog1 (loop (handler-case (return (linux-freeze *a* (first n) (second n) :by (linux-session *kept*) :id \"i\" :kept *tree* :live 'live)) (lx-not-now () (linux-go-on (list *a*) :seconds 1/50)))) (linux-stop *a*) (lxd-settle)))"
    THAW = "(let ((n (two nil))) (defvar *b* nil) (setq *b* (linux-thaw (first n) (second n) :id \"i\" :kept (lambda (p) (values (lx-walk *tree* (lx-parts p) nil))))) (linux-add *b* \"/bin/bash\" (list \"-c\" \"echo %s > /home/gate\") :env '(\"PATH=/bin\")) (on *b*) (linux-stop *b*) (heard))"
    r1 = machine(d, 512, *TOOLS, START, FREEZE, B + "echo two > /home/live; echo new > /work/state; $b sync")
    LOOK = B + "$b wc -l < /home/log; $b md5sum < /home/blob; $b cat /work/state"
    r2 = machine(d, 512, *TOOLS, THAW % "go"); r3 = machine(d, 96, LOOK, *TOOLS, THAW % "again", LOOK)
    m = hashlib.md5(big[:9000000]).hexdigest(); want = "%s\nold\ntwo\n" + "%s  -\n%s  -\nend\n" % (m, m)
    check("frozen", '"ready\n" NIL' in r1 and ":PAGES" in r1, r1); check("thawed by the next machine", want % "go" in r2, r2); check("and by one after it", want % "again" in r3, r3)
    check("what it left in a directory that is kept", r3.count("30\n%s  -\nnew" % m) == 2, r3); print("     ", re.findall(r"\(:PAGES.*?\)", r1), flush=True)
def forgotten():
    d = T + "/g"; blank(d); secret = "heron-%d-token" % random.randrange(10**9)
    machine(d, 256, B + "for i in 1 2 3; do $b seq 1 $i000 > /home/.login; echo %s >> /home/.login; $b sync; done; echo keep > k" % secret); had = open(d, "rb").read().count(secret.encode())
    r = machine(d, 256, "(linux-forget *kept* '(\"/home/.login\"))", B + "$b ls -A /home; $b cat k; $b md5sum < /lib/big")
    check("a file that was forgotten is not in the store either", had >= 1 and secret.encode() not in open(d, "rb").read() and "keep" in r and MD in r and ".login" not in r.split("((:EXIT")[-1], str(had) + r)
def older():
    """files of before there was a store, as programs wrote them: in the store, and the same"""
    d = T + "/o"; blank(d); LOOK = "cd /home; for f in *; do $b stat -c '%n %s %a %h' $f; $b md5sum < $f; done".replace("$b", "/bin/busybox")
    W = "b=/bin/busybox; cd /home; $b seq 1 300000 > grown; $b ln grown again; $b seq 1 90000 > anew; $b seq 5 70000 > anew; echo tiny > tiny; $b seq 1 900 > middle; $b chmod 600 middle; $b truncate -s 3000000 holes; echo x | $b dd of=holes bs=1 seek=2000000 conv=notrunc 2>/dev/null; $b truncate -s 200000 empty; $b seq 1 50000 > cut; $b truncate -s 1500 cut; $b seq 1 50000 > cut2; $b truncate -s 5000 cut2; echo end >> cut2; $b dd if=/lib/big of=large bs=1M count=6 2>/dev/null; $b sync"
    one = machine(d, 512, "OLD", W, LOOK); two = machine(d, 512, LOOK, "NEXT", LOOK); three = machine(d, 512, LOOK)
    want = g(one); seq = hashlib.md5("".join("%d\n" % i for i in range(1, 300001)).encode()).hexdigest()
    check("files of before the store, as they were written", want.count(seq) == 2 and want.count(" ") == 50 and " NIL)" in one, one)
    check("  the same in the store", g(two.split("KEPT")[1]) == want, two + want); check("  read again", g(two) == want, two); check("  by the next machine", g(three) == want, three)
    print("     ", re.findall(r"KEPT.*", one + two + three), flush=True)
def killed(n):
    """a program that replaces files of some hundred KB, killed whenever: each is whole, one that was written"""
    d = T + "/k%d" % n; blank(d); last = 0; ok = True; seen = []
    W = B + "i=$($b head -n 1 cur 2>/dev/null); i=${i:-0}; while :; do i=$((i+1)); $b seq $i $((i+40000)) > new; $b mv new cur; $b seq $i $((i+30000)) > f$((i%5)); echo $i | $b dd of=/lib/big bs=1 seek=$((i*5000)) conv=notrunc 2>/dev/null; done"
    LOOK = B + "$b head -n 1 cur; $b wc -l < cur; $b tail -n 1 cur; $b md5sum < cur"
    for k in range(3):
        life = random.uniform(3, 7); r = machine(d, 160, *([LOOK] if k else []), *(["DIE %.2f %s" % (life, W)] if k < 2 else [B + "for i in 1 2; do $b cp cur c$i; $b md5sum < c$i; done"]))
        if k:
            w = g(r.split("((:EXIT")[1] and '((:EXIT' + r.split("((:EXIT")[1]).split(); i = int(w[0]) if w and w[0].isdigit() else -1
            ok &= i > last and w[1:4] == ["40001", str(i + 40000), hashlib.md5("".join("%d\n" % j for j in range(i, i + 40001)).encode()).hexdigest()]; seen.append((round(life, 1), w[:4])); last = i
    check("killed while it writes, twice: whole, and further each time", ok and r.count(w[3]) == 3, str(seen) + r); print("      ", seen, flush=True)
P = {"stays": stays, "packed": packed, "larger": larger, "full": full, "mapped": mapped, "forgotten": forgotten, "frozen": frozen, "older": older, "killed": lambda: killed(0), "killed2": lambda: killed(1)}
from concurrent.futures import ThreadPoolExecutor
with ThreadPoolExecutor(8) as x:
    for f in [x.submit(P[n]) for n in (sys.argv[2:] or P)]: f.result()
print("FAILED" if bad else "PASS"); sys.exit(bool(bad))
