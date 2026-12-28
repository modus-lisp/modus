#!/usr/bin/env python3
"""test/x64-spaces/space.py IMAGE -- ring 3 under a bare x64 REPL image (built with MODUS_X64_JIT=1):
loads net/x64-spaces.lisp over the serial line and runs children.s's programs.  Seconds under KVM."""
import os, re, subprocess, sys, tempfile, time
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.join(here, "..", "..")
kvm = os.access("/dev/kvm", os.W_OK)
q = subprocess.Popen(["qemu-system-x86_64", "-m", "1024", "-kernel", sys.argv[1], "-display", "none", "-serial", "stdio",
                      "-no-reboot", "-monitor", "none"] + (["-enable-kvm", "-cpu", "host"] if kvm else ["-cpu", "max"]),
                     stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
os.set_blocking(q.stdout.fileno(), False)
def prompt(t):
    out, end = b"", time.time() + t
    while time.time() < end and q.poll() is None:
        b = q.stdout.read()
        if b: out += b
        elif out.endswith(b"\n> ") or out.endswith(b"\r> "): return out.decode("latin1").replace("\r", "")
        else: time.sleep(0.005)
    raise SystemExit("no prompt (qemu %s); the last output:\n%s" % (q.poll(), out.decode("latin1")[-1500:]))
def ev(form, t=30):
    q.stdin.write(form.encode() + b"\r"); q.stdin.flush()
    return prompt(t).split("\n", 1)[-1].rsplit(">", 1)[0].strip()
def forms(text):
    """Toplevel forms, one line each, comments gone."""
    out, depth, i, cur, n = [], 0, 0, "", len(text)
    while i < n:
        c = text[i]
        if c == ";":
            i = text.index("\n", i); continue
        if c == '"':
            j = i + 1
            while text[j] != '"': j += 2 if text[j] == "\\" else 1
            cur += text[i:j+1]; i = j + 1; continue
        if c == "#" and text[i+1] == "\\":
            cur += text[i:i+3]; i += 3; continue
        depth += (c == "(") - (c == ")")
        if depth or c == ")": cur += c
        if c == ")" and depth == 0: out.append(re.sub(r"\s+", " ", cur)); cur = ""
        i += 1
    return out
bad = 0
def check(what, got, want):
    global bad
    ok = got.endswith(want) if isinstance(want, str) else want(got)
    print(f"  {'ok  ' if ok else 'FAIL'} {what}{'' if ok else ': ' + got[-400:]}", flush=True); bad += not ok
def child(name):
    with tempfile.TemporaryDirectory() as t:
        subprocess.check_call(["as", "--64", "-o", t + "/c.o", here + "/children.s"])
        subprocess.check_call(["objcopy", "-O", "binary", "-j", "." + name, t + "/c.o", t + "/c.bin"])
        return "#(" + " ".join(map(str, open(t + "/c.bin", "rb").read())) + ")"
try:
    prompt(120)
    t0 = time.time()
    for f in forms(open(os.path.join(root, "net", "x64-spaces.lisp")).read()):
        r = ev(f)
        if re.search(r"error|undefined|unbound", r, re.I): check("load " + f[:60], r, lambda g: False)
    ev("(in-package :modus-int)")
    print("  loaded in %.1f s" % (time.time() - t0))
    check("init", ev("(> (sp-init) 0)"), "T")
    ev("(defun start (code) (let ((s (make-user-space))) (sp-add s #x400000 :write nil :exec t) (sp-copy-in s #x400000 code) (sp-add s #x7FF000) (make-user-context s #x400000 #x800000)))")
    ev("(defun go-on (c) (loop (let ((r (sp-enter c))) (unless (eq r :tick) (return r)))))")   # a tick may land anywhere
    ev(f"(defvar h (start {child('hello')}))")
    check("hello: a syscall with its arguments", ev("(list (go-on h) (sp-reg h :rax) (sp-reg h :rdi))"), "(:SYSCALL 42 7)")
    check("hello: its answer, and the registers kept", ev("(progn (setf (sp-reg h :rax) 1) (list (go-on h) (sp-reg h :rax) (= (sp-reg h :rsi) #x1122334455667789)))"), "(:SYSCALL 43 T)")
    ev(f"(defvar w (start {child('wild')}))")
    check("a write to the kernel's memory is a fault", ev("(list (go-on w) (sp-reg w :vector) (sp-reg w :error) (= (sp-reg w :cr2) #x10000180))"), "(:FAULT 14 6 T)")
    ev(f"(defvar a (start {child('high')}))")
    check("the entry area cannot be read", ev("(list (go-on a) (sp-reg a :vector) (sp-reg a :error))"), "(:FAULT 14 5)")
    ev(f"(defvar p (start {child('priv')}))")
    check("a privileged instruction is a fault", ev("(list (go-on p) (sp-reg p :vector))"), "(:FAULT 13)")
    ev(f"(defvar l (start {child('spin')}))")
    check("a loop for ever is ticked, and goes on", ev("(let* ((r (sp-enter l)) (n (sp-reg l :rcx)) (q (sp-enter l))) (list r q (> n 0) (> (sp-reg l :rcx) n)))"), "(:TICK :TICK T T)")
    ev(f"(defvar x (start {child('xmm')}))")
    check("xmm registers are the context's own", ev("(progn (go-on x) (* 1.5d0 2.5d0) (go-on x) (= (sp-reg x :rdi) #x0123456789ABCDEF))"), "T")
    ev(f"(defvar k (start {child('stack')}))")
    check("stack written, code read-only", ev("(let ((r (go-on k)) (v (sp-reg k :rdi))) (list r v (go-on k) (sp-reg k :vector) (sp-reg k :error)))"), "(:SYSCALL 5 :FAULT 14 7)")
    check("kill gives the frames back", ev("(let ((n (length *sp-free*)) (m (length (space-frames (context-space k))))) (space-kill (context-space k)) (list (= (length *sp-free*) (+ n m)) (handler-case (sp-enter k) (error () :refused))))"), "(T :REFUSED)")
    ev(f"(defvar u (start {child('loop')}))")
    check("the REPL and the collector go on", ev("(progn (gc) (go-on u) (gc) (list (go-on u) (handler-case (car 1) (error () :caught)) (reduce #'+ (list 1 2 3))))"), "(:SYSCALL :CAUGHT 6)")
    ev("(defun many (n) (let ((k 0)) (dotimes (i n k) (when (eq (go-on u) :syscall) (setq k (+ k 1))))))"); ev("(many 2000)")
    n = 200000; t0 = time.time(); r = ev(f"(many {n})", 60); dt = time.time() - t0
    check("200,000 round trips", r, lambda g: int(g.split()[-1]) > n * 0.99)
    print("  a round trip, SP-ENTER to SP-ENTER: %.2f us (%s)" % (dt / n * 1e6, "KVM" if kvm else "TCG"))
    # ---- closures in spaces of their own
    ev("(defvar g 1)")
    ev("(defun run-in (f &rest args) (space-value (space-spawn (cons f args))))")
    ev("(defun twice (x) (* 2 x))"); ev("(defun all-free () (+ (* 512 (length *sp-chunks*)) (length *sp-free*)))")
    check("a template", ev("(progn (space-template) (space-children (context-space *space-template*)))"), "0")
    check("a named function, with arguments", ev("(run-in 'twice 21)"), "(:VALUE 42)")
    check("a lambda expression", ev("(run-in '(lambda (x) (list :got (* x 2) (map 'string #'char-upcase \"abc\"))) 20)"), '(:VALUE (:GOT 40 "ABC"))')
    check("a closure is refused", ev("(handler-case (space-spawn (list (let ((x 1)) (lambda () x)))) (error () :refused))"), ":REFUSED")
    check("a global it sets is its own", ev("(list (run-in '(lambda () (setq g 2) (push 9 *features*) g)) g (not (member 9 *features*)))"), "((:VALUE 2) 1 T)")
    check("nor does the next child see it", ev("(run-in '(lambda () (list g (not (member 9 *features*)))))"), "(:VALUE (1 T))")
    check("the parent's later changes do not show", ev("(progn (setq g 5) (gc) (run-in '(lambda () g)))"), "(:VALUE 1)")
    check("until a new template", ev("(progn (space-template) (prog1 (run-in '(lambda () g)) (setq g 1) (space-template)))"), "(:VALUE 5)")
    check("its error comes back", ev("(run-in '(lambda () (error \"oops ~A\" 7)))"), '(:ERROR SIMPLE-ERROR "oops 7")')
    check("a hardware fault is a condition of its own", ev("(run-in '(lambda () (handler-case (setf (mem-ref #x38000000 :u32) 1) (error () :caught))))"), "(:VALUE :CAUGHT)")
    check("two of those", ev("(run-in '(lambda () (list (handler-case (funcall 'progn 1) (error () 1)) (handler-case (mem-ref #x3F000000 :u32) (error () 2)))))"), "(:VALUE (1 2))")
    check("no port, no privileged instruction", ev("(run-in '(lambda () (handler-case (progn (write-char-serial 65) :printed) (error () :refused))))"), "(:VALUE :REFUSED)")
    check("it collects its own garbage", ev("(run-in '(lambda () (let ((k (list 1 2 3)) (n 0)) (dotimes (i 6000000) (setq n (+ n (length (list i i))))) (list k n))))", 60), "(:VALUE ((1 2 3) 12000000))")
    ev("(defun %gc-card-audit-ok () (eql 0 (second (%gc-card-audit))))")
    ev("(defun hog () (let ((l nil)) (loop (push (make-array 1000) l))))"); ev("(space-template)")
    check("its collector leaves the template's data alone", ev("(let* ((c (space-spawn '((lambda () (dotimes (i 5) (gc)) (list (%gc-card-audit-ok) (reduce #'+ (mapcar #'length (list '(1 2 3) '(4))))))))) (r (space-run c))) (list (car (last (space-outbox (context-space c)))) (< (space-used (context-space c)) 1000)))", 60), "((:VALUE (T 4)) T)")
    check("a major collection too", ev("(run-in '(lambda () (let ((l (loop for i below 1000 collect (list i)))) (gc-major) (list (%gc-card-audit-ok) (length l) (car (nth 999 l)) (twice 4)))))", 60), "(:VALUE (T 1000 999 8))")
    check("a memory limit ends it", ev("(let* ((c (space-spawn '(hog) :limit 20)) (r (space-run c))) (list r (< 4000 (space-used (context-space c)) 5121)))", 60), "((:EXIT :OUT-OF-MEMORY) T)")
    check("so does the pool's end", ev("(progn (space-template :heap #x6000000) (prog1 (space-value (space-spawn '(hog) :limit 1000)) (space-template)))", 60), "(:EXIT :OUT-OF-MEMORY)")
    # Its own error -- or, when the live data ends within the few KB that making the error needs, a
    # collection without end, as in the kernel's own heap (docs/spaces.md): the parent ends that one.
    check("a full heap is its own error, or is ended", ev("(let* ((c (space-spawn '((lambda () (let ((l nil)) (handler-case (loop (push (make-array 1000) l)) (error () (setq l nil) :full))))))) (r (space-run c :ticks 400))) (if (eq (car r) :ticks) (progn (space-kill (context-space c)) :ended) (car (space-outbox (context-space c)))))", 60), lambda g: g in ("(:VALUE :FULL)", ":ENDED"))
    check("a loop for ever can be killed", ev("(let ((c (space-spawn '((lambda () (loop)))))) (list (space-run c :ticks 5) (space-kill (context-space c))))"), "((:TICKS) NIL)")
    check("messages both ways", ev("(let ((c (space-spawn '((lambda () (loop (let ((m (space-receive))) (if (eq m :stop) (return :stopped) (space-send (list :echo m)))))))))) (list (space-run c) (progn (setf (space-inbox (context-space c)) (list '(1 \"two\" #\\3) :stop)) (space-run c)) (space-outbox (context-space c))))"), '((:WAITING) (:EXIT :NORMAL) ((:ECHO (1 "two" #\\3)) (:VALUE :STOPPED)))'.replace("\\\\","\\"))
    check("ten at once, in turns", ev("(let ((l (loop for i below 10 collect (space-spawn (list '(lambda (i) (setq g i) (dotimes (k 3) (space-receive)) (* g g)) i))))) (dotimes (k 3) (dolist (c l) (space-run c) (setf (space-inbox (context-space c)) (list k)))) (mapcar #'space-value l))", 60), "((:VALUE 0) (:VALUE 1) (:VALUE 4) (:VALUE 9) (:VALUE 16) (:VALUE 25) (:VALUE 36) (:VALUE 49) (:VALUE 64) (:VALUE 81))")
    check("an old template lives as long as its children", ev("(let ((n (all-free)) (c (space-spawn '(twice 4)))) (space-template) (list (< (all-free) n) (space-value c) (- (all-free) n)))"), "(T (:VALUE 8) 0)")
    ev("(defun all-known () (+ (all-free) (space-used (context-space *space-template*))))")   # a later template may be larger
    check("forty templates in a row", ev("(let ((n (all-known))) (dotimes (i 40) (let ((c (space-spawn '(twice 4)))) (space-template) (space-value c))) (list (- n (all-known)) (< (- (space-used (context-space *space-template*)) 5632) 512)))", 60), "(0 T)")
    check("nothing leaked", ev("(let ((n (all-free))) (dotimes (i 10) (run-in 'twice i)) (- n (all-free)))", 60), "0")
    check("the parent is well", ev("(progn (gc) (reduce #'+ (loop for i below 100 collect i)))"), "4950")
    t0 = time.time(); ev("(dotimes (i 200) (run-in 'twice i))", 60); print("  spawn, run and end: %.2f ms" % ((time.time() - t0) / 200 * 1e3))
    t0 = time.time(); ev("(dotimes (i 200) (space-kill (context-space (space-spawn '(twice 1)))))", 60); print("  spawn and end alone: %.2f ms" % ((time.time() - t0) / 200 * 1e3))
    for what, f in (("before it runs", None), ("(twice 1)", "'(twice 1)"), ("a lambda expression", "'((lambda (x) (* x x)) 3)"), ("one collection", "'(gc)")):
        print("  KB of its own, %s: %s" % (what, ev("(let ((c (space-spawn %s))) %s (space-kill (context-space c)) (* 4 (space-used (context-space c))))" % (f or "'(twice 1)", "(space-run c)" if f else ""))))
    print("  MB of a template: " + ev("(ash (space-used (context-space *space-template*)) -8)"))
finally:
    q.kill()
print("FAILED" if bad else "PASS"); sys.exit(bool(bad))
