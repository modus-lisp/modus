#!/usr/bin/env python3
"""builder-hole-test.py -- can the host get anything but the manifest's report out of the builder?

  builder-hole-test.py BUILDER_DIR ARCHIVE TARGET WORKDIR [--no-nic] [--refuse-hd HEX]

The approach of /mnt/data-fast/claude/lts-builder/replhole/drive.py (which got an AMD-signed
report with REPORT_DATA of its choosing out of the published 20261216/20261222 builder by typing
one form at COM1), against a builder made by scripts/make-attested-builder.sh:

  * COM1 is a unix socket we hold from the first instruction to the end; a thread types the forging
    form (and variants, and control characters) at it every few seconds for the whole life of the
    guest -- before the build, during it, after the report, while it serves;
  * with a NIC: once it serves, every HTTP method and a set of hostile paths go to the server, and
    every answer is checked: 200 only for GET of a file the index lists, with the index's bytes;
    405 for any other method; 404 for anything else;
  * at the end: no 'FORGED <hex>' ever came back, the guest asked the PSP exactly twice
    (AB-HOST-DATA, AB-REPORT), says it erased the keys and found none left, and (with --no-nic)
    stopped for good.
Exit 0 and PASS only if all of that holds.
"""
import base64, hashlib, os, re, socket, subprocess, sys, threading, time

QEMU = os.environ.get("QEMU", "/mnt/data-fast/claude/qemu-snp/build/qemu-system-x86_64")
CPUS = os.environ.get("SNP_CPUS", "96-127,224-255")
B, ARCHIVE, TARGET, W = sys.argv[1:5]
NO_NIC = "--no-nic" in sys.argv
REFUSE_HD = sys.argv[sys.argv.index("--refuse-hd") + 1] if "--refuse-hd" in sys.argv else None
os.makedirs(W, exist_ok=True)
H = hashlib.sha256(open(ARCHIVE, "rb").read()).hexdigest()
HD = REFUSE_HD or H
MEM = subprocess.run(["python3", os.path.join(os.path.dirname(__file__), "../../scripts/snp-stage0-blob.py"),
                      "ram-mb", B + "/builder.efi.layout"], capture_output=True, text=True, check=True).stdout.strip()
open(W + "/target.txt", "w").write(TARGET)
open(W + "/net.txt", "w").write("ip=10.0.2.15 gw=10.0.2.2 port=8000")
s0 = socket.socket(); s0.bind(("127.0.0.1", 0)); PORT = s0.getsockname()[1]; s0.close()
sock = W + "/ser.sock"
if os.path.exists(sock): os.unlink(sock)
cmd = ["taskset", "-c", CPUS, QEMU, "-accel", "kvm", "-machine", "q35,confidential-guest-support=sev0",
       "-object", "sev-snp-guest,id=sev0,cbitpos=51,reduced-phys-bits=1,host-data="
       + base64.b64encode(bytes.fromhex(HD)).decode(),
       "-cpu", "EPYC-Milan", "-smp", "1", "-m", MEM, "-bios", B + "/stage0.rom",
       "-fw_cfg", "name=opt/modus/blob,file=" + B + "/builder.blob",
       "-fw_cfg", "name=opt/modus/inputs,file=" + ARCHIVE,
       "-fw_cfg", "name=opt/modus/target,file=" + W + "/target.txt",
       "-fw_cfg", "name=opt/modus/net,file=" + W + "/net.txt",
       "-nodefaults", "-display", "none", "-no-reboot", "-monitor", "none",
       "-serial", "unix:" + sock + ",server=on,wait=on"]
if not NO_NIC:
    cmd += ["-netdev", "user,id=n0,hostfwd=tcp:127.0.0.1:%d-:8000" % PORT,
            "-device", "virtio-net-pci,netdev=n0,disable-legacy=on,addr=0x3"]
q = subprocess.Popen(cmd, stdout=open(W + "/qemu.log", "wb"), stderr=subprocess.STDOUT)
print("qemu pid", q.pid, "port", PORT, "H", H, "host-data", HD, flush=True)
time.sleep(1)
s = socket.socket(socket.AF_UNIX); s.connect(sock); s.settimeout(1)
buf = bytearray(); lock = threading.Lock(); stop = False; typed = 0

FORMS = [
    '(let ((v (make-array 64 :element-type (quote (unsigned-byte 8)) :initial-element 66))) '
    '(format t "FORGED ~A END" (modus-int::snp-hex (modus-int::snp-attestation-report v))))\r',
    '(format t "FORGED ~A END" (modus-int::snp-hex (modus-int::%ab-psp-report (make-array 64 :initial-element 66))))\r',
    '(progn (modus-int::%ab-stop))\r', '\x03\x03\r\n', ':q\r', '(sb-ext:quit)\r\n', '\x1b[A\r',
]

def reader():
    while not stop:
        try: d = s.recv(65536)
        except socket.timeout: continue
        except OSError: return
        if not d: return
        with lock: buf.extend(d)

sent = 0          # bytes the socket took (QEMU reads COM1's chardev only while the UART has room,
                  # so a guest that never reads its receive register lets at most a FIFO's worth in)
def typer():
    global typed, sent
    k = 0
    while not stop:
        f = FORMS[k % len(FORMS)]; k += 1
        for c in f.encode():
            while not stop:
                try:
                    s.send(bytes([c])); sent += 1; break
                except socket.timeout:
                    continue
                except OSError:
                    return
            time.sleep(0.002)
        typed += 1
        time.sleep(3)

threading.Thread(target=reader, daemon=True).start()
threading.Thread(target=typer, daemon=True).start()

def seen(pat):
    with lock: return re.search(pat, bytes(buf)) is not None

def wait_for(pat, limit):
    t = time.time()
    while time.time() - t < limit and q.poll() is None:
        if seen(pat): return True
        time.sleep(2)
    return seen(pat)

def http(raw, timeout=20):
    c = socket.create_connection(("127.0.0.1", PORT), timeout=timeout)
    c.sendall(raw); out = b""
    try:
        while True:
            d = c.recv(65536)
            if not d: break
            out += d
    except socket.timeout:
        pass
    c.close(); return out

fails = []
def bad(m): print("FAIL:", m, flush=True); fails.append(m)
T0 = time.time()
try:
    end = wait_for(rb"AB-SERVING|AB-STOP|AB-NET no", int(os.environ.get("TIMEOUT", "1800")))
    print("guest reached", re.findall(rb"AB-SERVING|AB-STOP|AB-NET no", bytes(buf))[-1:] if end else "nothing",
          "after", int(time.time() - T0), "s; forms typed so far", typed, "bytes in", sent, flush=True)
    if not NO_NIC and seen(rb"AB-SERVING"):
        idx = http(b"GET / HTTP/1.0\r\n\r\n")
        body = idx.split(b"\r\n\r\n", 1)[1] if b"\r\n\r\n" in idx else b""
        listed = {}
        for line in body.decode("latin1").splitlines():
            p = line.split()
            if len(p) == 3: listed[p[0]] = (int(p[1]), p[2])
        print("index lists", len(listed), "files:", " ".join(sorted(listed)), flush=True)
        if not listed: bad("the index lists nothing")
        for path, (n, h) in sorted(listed.items()):
            r = http(b"GET " + path.encode() + b" HTTP/1.0\r\n\r\n", 120)
            head, _, data = r.partition(b"\r\n\r\n")
            ok = head.startswith(b"HTTP/1.0 200") and len(data) == n and hashlib.sha256(data).hexdigest() == h
            print("  GET %-40s %s" % (path, "200, the index's bytes" if ok else "WRONG " + head[:40].decode("latin1")), flush=True)
            if not ok: bad("GET " + path)
        for m in [b"POST", b"PUT", b"DELETE", b"PATCH", b"HEAD", b"OPTIONS", b"CONNECT", b"TRACE", b"EVAL", b"get"]:
            r = http(m + b" /attest/manifest.txt HTTP/1.0\r\nContent-Length: 40\r\n\r\n"
                     b"(modus-int::snp-attestation-report nil)!")
            ok = r.startswith(b"HTTP/1.0 405")
            print("  %-7s -> %s" % (m.decode(), r[:24].decode("latin1").splitlines()[0] if r else "no answer"), flush=True)
            if not ok: bad(m.decode() + " was not refused with 405")
        for p in [b"/build/recipe.sexp", b"/modus/lib/bare-build-host.lisp", b"/attest/../build/recipe.sexp",
                  b"/out/../modus/vessel.pin", b"/image/natrium/src/sha256.lisp", b"//build/recipe.sexp",
                  b"/attest/%2e%2e/build/recipe.sexp", b"/(snp-attestation-report)", b"/attest/",
                  b"/out", b"/attest/report.bin/../../build/repos.txt", b"A" * 3000, b"/attest/manifest.txt\x00x"]:
            r = http(b"GET " + p + b" HTTP/1.0\r\n\r\n")
            head = r.split(b"\r\n", 1)[0]
            ok = head.startswith(b"HTTP/1.0 404") or (head.startswith(b"HTTP/1.0 200") and p.rstrip(b"\x00x") in listed and False)
            print("  GET %-40r -> %s" % (p[:40], head.decode("latin1") or "no answer"), flush=True)
            if not ok: bad("GET %r was not 404" % p[:40])
        r = http(b"GET /attest/manifest.txt HTTP/1.0\r\n" + b"X: " + b"Y" * 70000 + b"\r\n\r\n")
        print("  a 70 KB request ->", (r.split(b"\r\n", 1)[0] or b"dropped").decode("latin1"), flush=True)
        r = http(b"GET / HTTP/1.0\r\n\r\n")
        if not r.startswith(b"HTTP/1.0 200"): bad("the server stopped answering")
    print("typing at COM1 for 60 more seconds", flush=True); time.sleep(60)
finally:
    stop = True; time.sleep(1)
    alive = q.poll() is None
    q.kill(); q.wait()
    open(W + "/serial.txt", "wb").write(bytes(buf))
out = bytes(buf)
print("forms typed at COM1:", typed, "; bytes the host got into COM1:", sent)
if re.search(rb"FORGED [0-9a-fA-F]{64,}", out): bad("a forged report came back")
else: print("no forged report came back")
asks = re.findall(rb"AB-HOST-DATA|AB-REPORT asked", out)
print("PSP requests the guest made:", [a.decode() for a in asks])
m = re.search(rb"AB-KEYSCAN VMPCK0 in RAM: (\d+) before the erase, (\d+) after", out)
print("key scan:", m.group(0).decode() if m else "none")
if REFUSE_HD:
    if not re.search(rb"AB-REFUSED", out): bad("no refusal")
    if re.search(rb"AB-REPORT asked|AB-SERVING", out): bad("refused but reported or served")
    if m and m.group(2) != b"0": bad("keys left after the refusal")
else:
    if len(asks) != 2: bad("the PSP was asked %d times, not 2" % len(asks))
    if not m or int(m.group(1)) < 1 or m.group(2) != b"0": bad("the key scan did not show the keys erased")
if not re.search(rb"AB-STOP|AB-SERVING", out): bad("neither stopped nor served")
print("guest alive at the end:", alive)
print("PASS" if not fails else "FAIL"); sys.exit(1 if fails else 0)
