"""bare.py -- a bare x64 REPL image in QEMU and its serial line: ev(form), forms(text), check(...)."""
import atexit, os, re, shutil, subprocess, sys, tempfile, time
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.join(here, "..", "..")
kvm = os.access("/dev/kvm", os.W_OK)
high = "BARE_HIGH" in os.environ          # children's memory above 4 GB, as on a desk
def boot(image):
    """What starts IMAGE: a kernel, or, .efi, a program of UEFI's, whose heap is as big as a desk's."""
    if not image.endswith(".efi"): return ["-kernel", image]
    d = tempfile.mkdtemp(prefix="bare-esp"); atexit.register(shutil.rmtree, d, True); os.makedirs(d + "/esp/EFI/BOOT"); os.symlink(os.path.abspath(image), d + "/esp/EFI/BOOT/BOOTX64.EFI")
    shutil.copy("/usr/share/OVMF/OVMF_VARS.fd", d + "/vars")
    return ["-machine", "pc,max-ram-below-4g=3.5G", "-drive", "if=pflash,format=raw,readonly=on,file=/usr/share/OVMF/OVMF_CODE.fd", "-drive", "if=pflash,format=raw,file=%s/vars" % d,
            "-drive", "file=fat:rw:%s/esp,format=raw" % d, "-net", "none", "-vga", "none"]      # a screen would be written on, slowly
q = subprocess.Popen(["qemu-system-x86_64", "-m", os.environ.get("BARE_MB", "6144" if high else "1024")] + boot(sys.argv[1]) + ["-display", "none", "-serial", "stdio",
                      "-no-reboot", "-monitor", "none"] + os.environ.get("BARE_ARGS", "").split() + (["-accel", "tcg", "-cpu", os.environ["BARE_CPU"]] if "BARE_CPU" in os.environ     # KVM runs what this machine's processor knows, whatever is said
                      else ["-enable-kvm", "-cpu", "host"] if kvm else ["-cpu", "max"]),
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
def pool(hi):
    """Children's memory is up to HI, or as much from 4 GB on."""
    if high: ev("(setq *sp-pool-lo* (sp-map-ram #x100000000 #x%X) *sp-pool-hi* #x%X)" % (hi + 0xC8000000, hi + 0xC8000000))
    else: ev("(setq *sp-pool-hi* #x%X)" % hi)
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
