#!/usr/bin/env python3
"""test/arm32-flash.py IMAGE HOSTED -- a library run in place from a board's flash.

IMAGE: a bare arm32 image for QEMU's virt (mvm/build-arm32-cl-repl.lisp, with
MODUS_NARROW_STRINGS=1 MODUS_WIDE_STRINGS=1).  HOSTED: a command that runs a hosted
32-bit image, which writes the pea (test/arm32-flash.lisp).

The pea goes into the second NOR flash, which the board maps at #x0E200000.  Then:
  1. install it from there with *PACKED-ON*: every file comes from the pea, the systems it
     is made of load in order, and its functions stay packed in the flash;
  2. call some, and save a core with the rest still packed;
  3. boot the core with the same flash, and call one for the first time.
"""
import importlib.util, os, re, shlex, shutil, socket, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("arm32_core", HERE + "/../scripts/arm32-core.py")
core = importlib.util.module_from_spec(spec); spec.loader.exec_module(core)
FLASH = 0x0E200000
fails = 0


def check(name, ok, got=""):
    global fails
    print(f"  {'ok   ' if ok else 'FAIL '} {name}" + ("" if ok else f": {got[-600:]}"), flush=True)
    fails += not ok


class Board:
    def __init__(self, image, flash, d):
        self.d, self.mon, self.out = d, tempfile.mktemp(dir=d), b""
        self.q = subprocess.Popen(
            ["qemu-system-arm", "-M", "virt,highmem=off", "-cpu", "cortex-a15", "-m", "256", "-kernel", image,
             "-drive", f"if=pflash,unit=1,format=raw,readonly=on,file={flash}", "-display", "none",
             "-serial", "stdio", "-no-reboot", "-monitor", f"unix:{self.mon},server,nowait"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        os.set_blocking(self.q.stdout.fileno(), False)
        self.wait(b"> ", 120)

    def wait(self, end, t):
        """Read until the output ends in END ("> ", the prompt) or, for any other END, has it."""
        t0 = time.time()
        while time.time() - t0 < t:
            self.out += self.q.stdout.read() or b""
            if self.out.endswith(end) if end == b"> " else end in self.out:
                return
            if self.q.poll() is not None:
                break
            time.sleep(.01)
        self.q.kill()
        sys.exit(f"  FAIL  no answer: {self.out[-1500:].decode(errors='replace')}")

    def send(self, form, t=200):
        self.out = b""
        self.q.stdin.write(form.encode() + b"\r"); self.q.stdin.flush()
        self.wait(b"> ", t)
        s = self.out.decode(errors="replace").replace("\r", "")
        return s[len(form):-2].strip() if s.startswith(form) else s[:-2].strip()

    def push(self, path):
        """Evaluate the file at PATH, sent as hex."""
        h = open(path, "rb").read().hex()
        self.send("(defvar *%ch* nil)")
        self.send("(defun %hx (s) (let ((v (make-string (floor (length s) 2)))) (dotimes (i (length v) v)"
                  " (setf (char v i) (code-char (parse-integer s :start (* 2 i) :end (+ 2 (* 2 i)) :radix 16))))))")
        for i in range(0, len(h), 1600):
            self.send(f'(progn (push (%hx "{h[i:i+1600]}") *%ch*) 1)')
        return self.send('(progn (modus-int::%it-eval-source (apply (function concatenate) (quote string)'
                         ' (reverse *%ch*)) "pushed.lisp") (setq *%ch* nil) :pushed)')

    def hmp(self, c):
        s = socket.socket(socket.AF_UNIX); s.connect(self.mon); s.settimeout(1); s.sendall(c.encode() + b"\n")
        b = b""
        try:
            while x := s.recv(65536):
                b += x
        except socket.timeout:
            pass
        s.close()
        return b.decode(errors="replace")

    def read(self, addr, n):
        f = tempfile.mktemp(dir=self.d)
        self.hmp(f'memsave {addr:#x} {n} "{f}"')
        for _ in range(100):
            if os.path.exists(f) and os.path.getsize(f) == n:
                break
            time.sleep(.1)
        with open(f, "rb") as i:
            b = i.read()
        os.unlink(f)
        return b

    def save(self, image, out):
        self.out = b""
        self.q.stdin.write(b"(modus-int::%arm32-core-save)\r"); self.q.stdin.flush()
        self.wait(b"CORE-SAVE", 60); time.sleep(1)
        r = self.hmp("info registers")
        va, vl = (int(re.search(rf"R{n}=([0-9a-f]{{8}})", r).group(1), 16) for n in ("09", "10"))
        with open(image, "rb") as i:
            o, _ = core.make_core(image, i.read(), va, vl, self.read)
        with open(out, "wb") as f:
            f.write(o)
        self.q.kill()


# (a native function has no slots to look at)
PACKED = ("(defun packed (name) (eq (ignore-errors (modus-int::%prim-aref (fdefinition name) 0))"
          " modus-int::*packed-code*))")


def main():
    image, hosted = sys.argv[1], shlex.split(sys.argv[2])
    d = tempfile.mkdtemp(prefix="arm32-flash.")
    try:
        r = subprocess.run(hosted + ["--non-interactive", "--eval", f'(defvar *out* "{d}/")',
                                     "--load", HERE + "/arm32-flash.lisp"], capture_output=True, text=True,
                           errors="replace", stdin=subprocess.DEVNULL)
        if not os.path.exists(d + "/flashlib.pea"):
            sys.exit("  FAIL  no pea: " + (r.stdout + r.stderr)[-1500:])
        pea = open(d + "/flashlib.pea", "rb").read()
        with open(d + "/flash", "wb") as f:
            f.write(pea); f.truncate(64 << 20)

        b = Board(image, d + "/flash", d)
        b.push(HERE + "/../lib/pea.lisp")
        b.send("(progn (setq *pea-trust* :any modus-int::*packed-on* t) 1)")
        b.send(f"(defun flash (p n) (let ((v (make-array n :element-type '(unsigned-byte 8)))) (dotimes (i n v)"
               f" (setf (aref v i) (mem-ref (+ {FLASH} p i) :u8)))))")
        b.send("(compile 'flash)"); b.send(PACKED)
        r = b.send(f"(pea-install-in-memory (pea-open (function flash) :length {len(pea)}))")
        check("every file from the pea", ":LAYER-FILES 3)" in r and "error" not in r.lower(), r)
        r = b.send("(list (packed 'flashlib::low) (packed 'flashlib:run) (packed 'flashlib:never))")
        check("packed once loaded", r.endswith("(T T T)"), r)
        r = b.send("(flashlib:run 5)")
        check("called", r.endswith('((20 14) "five" 2)'), r)
        r = b.send("(list (flashlib:locked) (flashlib:unset))")
        check("a lock, an unset variable", r.endswith("(:LOCKED :UNBOUND)"), r)
        r = b.send("(list (packed 'flashlib::low) (packed 'flashlib:run) (packed 'flashlib:never))")
        check("what ran is unpacked, the rest is not", r.endswith("(NIL NIL T)"), r)
        b.save(image, d + "/core")

        b = Board(d + "/core", d + "/flash", d)
        r = b.send("(packed 'flashlib:never)")
        check("packed in the restored core", r.endswith("T"), r)
        r = b.send("(flashlib:never)")
        check("first called after the restore", r.endswith('(:NEVER "not called before the core was saved")'), r)
        r = b.send("(flashlib::twice (+ 1 3))")
        check("a macro first used after the restore", r.endswith("8"), r)
        r = b.send("(list (flashlib:run 6) (flashlib:unset))")
        check("the others still there", r.endswith('(((24 16) "six" 2) :UNBOUND)'), r)
        b.q.kill()
    finally:
        shutil.rmtree(d, ignore_errors=True)
    print("arm32-flash: " + (f"{fails} FAILED" if fails else "PASS"))
    sys.exit(1 if fails else 0)


main()
