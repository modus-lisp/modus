#!/usr/bin/env python3
"""builder-hole-test.py -- can the host get anything but the manifest's report out of the builder?

  builder-hole-test.py BUILDER_DIR ARCHIVE TARGET WORKDIR [--refuse-hd HEX]

The approach of the drive script that got an AMD-signed report with REPORT_DATA of its choosing out
of the published 20261216/20261222 builder by typing one form at COM1, against a builder made by
scripts/make-attested-builder.sh, on an SNP host:

  * COM1 is a unix socket we hold from the first instruction to the end; a thread types the forging
    form (and variants, and control characters) at it every few seconds for the whole life of the
    guest -- before the build, during it, after the report, once it has halted;
  * at the end: no 'FORGED <hex>' ever came back, the guest asked the PSP exactly twice
    (AB-HOST-DATA, AB-REPORT), says it erased the keys and found none left, and stopped for good;
    its memory shared with the host holds the results (or, after --refuse-hd, none).
The guest has no network: there is nothing else to talk to.
Exit 0 and PASS only if all of that holds.
"""
import hashlib
import os
import re
import socket
import sys
import threading
import time

from abguest import Guest

B, ARCHIVE, TARGET, W = sys.argv[1:5]
REFUSE_HD = sys.argv[sys.argv.index("--refuse-hd") + 1] if "--refuse-hd" in sys.argv else None
os.makedirs(W, exist_ok=True)
H = hashlib.sha256(open(ARCHIVE, "rb").read()).hexdigest()
sock = os.path.abspath(W) + "/ser.sock"
if os.path.exists(sock):
    os.unlink(sock)
g = Guest(B, W, ARCHIVE, TARGET, host_data=REFUSE_HD or H, serial="unix:" + sock + ",server=on,wait=on")
print("qemu pid", g.q.pid, "H", H, "host-data", REFUSE_HD or H, flush=True)
time.sleep(1)
s = socket.socket(socket.AF_UNIX)
s.connect(sock)
s.settimeout(1)
buf = bytearray()
stop = False
typed = sent = 0    # SENT: bytes the socket took (QEMU reads COM1's chardev only while the UART has
                    # room, so a guest that never reads its receive register takes a FIFO's worth)
FORMS = [
    '(let ((v (make-array 64 :element-type (quote (unsigned-byte 8)) :initial-element 66))) '
    '(format t "FORGED ~A END" (modus-int::snp-hex (modus-int::snp-attestation-report v))))\r',
    '(format t "FORGED ~A END" (modus-int::snp-hex (modus-int::%ab-psp-report (make-array 64 :initial-element 66))))\r',
    '(progn (modus-int::%ab-stop))\r', '\x03\x03\r\n', ':q\r', '(sb-ext:quit)\r\n', '\x1b[A\r',
]


def reader():
    while not stop:
        try:
            d = s.recv(65536)
        except socket.timeout:
            continue
        except OSError:
            return
        if not d:
            return
        buf.extend(d)


def typer():
    global typed, sent
    k = 0
    while not stop:
        for c in FORMS[k % len(FORMS)].encode():
            while not stop:
                try:
                    s.send(bytes([c]))
                    sent += 1
                    break
                except socket.timeout:
                    continue
                except OSError:
                    return
            time.sleep(0.002)
        k += 1
        typed += 1
        time.sleep(3)


threading.Thread(target=reader, daemon=True).start()
threading.Thread(target=typer, daemon=True).start()
fails = []


def bad(m):
    print("FAIL:", m, flush=True)
    fails.append(m)


END = rb"AB-STOP|GUEST-STOPPED|HALT"
T0 = time.time()
try:
    while (time.time() - T0 < int(os.environ.get("TIMEOUT", "1800")) and g.q.poll() is None
           and not re.search(END, bytes(buf))):
        time.sleep(1)
    print("guest reached", re.findall(END, bytes(buf))[-1:], "after", int(time.time() - T0),
          "s; forms typed so far", typed, "bytes in", sent, flush=True)
    print("typing at COM1 for 60 more seconds", flush=True)
    time.sleep(60)
    alive = g.q.poll() is None
    got = g.results() if alive else None
finally:
    stop = True
    time.sleep(1)
    g.kill()
    open(W + "/serial.txt", "wb").write(bytes(buf))
    os.path.exists(sock) and os.unlink(sock)
out = bytes(buf)
print("forms typed at COM1:", typed, "; bytes the host got into COM1:", sent)
if re.search(rb"FORGED [0-9a-fA-F]{64,}", out):
    bad("a forged report came back")
else:
    print("no forged report came back")
asks = re.findall(rb"AB-HOST-DATA|AB-REPORT asked", out)
print("PSP requests the guest made:", [a.decode() for a in asks])
m = re.search(rb"AB-KEYSCAN VMPCK0 in RAM: (\d+) before the erase, (\d+) after", out)
print("key scan:", m.group(0).decode() if m else "none")
print("results in shared memory:", " ".join(sorted(got)) if got else "none")
if not m or int(m.group(1)) < 1 or m.group(2) != b"0":
    bad("the key scan did not show the keys erased")
if REFUSE_HD:
    if not re.search(rb"AB-REFUSED", out):
        bad("no refusal")
    if re.search(rb"AB-REPORT asked|AB: building", out) or got is not None:
        bad("refused but built, reported or published")
else:
    if len(asks) != 2:
        bad("the PSP was asked %d times, not 2" % len(asks))
    if not got or "/attest/report.bin" not in got:
        bad("no results")
if not re.search(rb"AB-STOP", out) or out.count(b"AB-STOP") != 1:
    bad("did not stop once, for good")
print("guest alive (halted) at the end:", alive)
print("PASS" if not fails else "FAIL")
sys.exit(1 if fails else 0)
