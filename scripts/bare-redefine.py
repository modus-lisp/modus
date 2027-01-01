#!/usr/bin/env python3
"""bare-redefine.py -- does redefining an image function reach the image's own
callers on a BARE board?  Types a file of forms at the serial REPL under QEMU.

    scripts/bare-redefine.py i386 IMAGE            # a plain image
    scripts/bare-redefine.py arm32 IMAGE           # -M virt
    scripts/bare-redefine.py i386 IMAGE --core     # and through a saved, paged core

IMAGE comes from mvm/build-i386-cl-repl.lisp or mvm/build-arm32-cl-repl.lisp.
--core saves a core with scripts/dos386-core.py after a redefinition, starts it
with 512 KB for code pages, and reads through all the code between the checks, so
every page goes out and comes back.

The forms are test/bare-redefine/*.forms; the last one prints NAME PASS or FAIL.
mac68k.forms there is the same check for the Mac, typed at its REPL under an
emulator by hand.  Exit status 0 = PASS."""
import os, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
FORMS = os.path.join(HERE, "..", "test", "bare-redefine")
MACHINE = {"i386": ["qemu-system-i386", "-cpu", "qemu32"],
           "arm32": ["qemu-system-arm", "-M", "virt,highmem=off", "-cpu", "cortex-a15"]}


def run(board, image, mb, forms):
    q = subprocess.Popen(MACHINE[board] + ["-m", str(mb), "-kernel", image, "-display", "none",
                                           "-serial", "stdio", "-no-reboot"],
                         env=dict(os.environ, QEMU_AUDIO_DRV="none"),
                         stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    os.set_blocking(q.stdout.fileno(), False)

    def answer(limit):
        out, t0 = b"", time.time()
        while time.time() - t0 < limit:
            b = q.stdout.read()
            if b:
                out += b
                if out.endswith(b"> "):
                    return out.decode(errors="replace").replace("\r", ""), True
            elif q.poll() is not None:
                break
            else:
                time.sleep(0.05)
        return out.decode(errors="replace").replace("\r", ""), False

    ans = ""
    try:
        text, ok = answer(600)
        if not ok:
            print("no prompt:", text[-500:])
            return False
        for line in open(os.path.join(FORMS, forms)):
            line = line.strip()
            if not line:
                continue
            q.stdin.write(line.encode() + b"\n")
            q.stdin.flush()
            ans, ok = answer(300)
            ans = ans[:-2].strip() if ok else ans.strip()
            if ans.startswith(line):
                ans = ans[len(line):].strip()
            if "\n" in ans or not ok or "FAIL" in ans or "Unbound" in ans:
                print(ans if ok else f"{line}\n{ans}\nno answer", flush=True)
            if not ok:
                return False
    finally:
        q.kill()
        q.wait()
    return "-REDEFINE PASS" in ans


def main():
    args = [a for a in sys.argv[1:] if a != "--core"]
    if len(args) != 2 or args[0] not in MACHINE:
        sys.exit(__doc__)
    board, image = args
    good = run(board, image, 256, "image.forms")
    if "--core" in sys.argv:
        if board != "i386":
            sys.exit("--core is for i386; the Palm's cores are made by scripts/arm32-core.py")
        with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as d:
            core = os.path.join(d, "core")
            r = subprocess.run([sys.executable, os.path.join(HERE, "dos386-core.py"), image, core],
                               env=dict(os.environ, QEMU_CPU="qemu32", POOL_KB="512", QEMU_MEM="128",
                                        CORE_FORMS=os.path.join(FORMS, "core-before.forms")))
            good = r.returncode == 0 and run(board, core, 128, "core-after.forms") and good
    print("PASS" if good else "FAIL")
    sys.exit(0 if good else 1)


main()
