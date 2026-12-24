#!/usr/bin/env python3
"""builder-plain-test.py -- the attested builder on a plain KVM machine, no SNP needed (minutes).

  builder-plain-test.py BUILDER_DIR WORKDIR [CASE ...]

Little "builds" (test/ab-fail-closed.lisp) out of an archive of our own, one guest each:
  none                    writes its output: the control, `result ok', and the bytes come out right
  no-output error exhaust go wrong: the manifest must never say `result ok'
  big                     60 MB through the results region, byte for byte
  wild                    a wild read inside a HANDLER-CASE: the guest stops, no handler runs
  too-big                 an output larger than the region: said so, no done marker
  unknown-target no-target no-inputs oversize   refused (AB-REFUSED, AB-STOP), nothing built
  changed-blob            one bit of the blob changed: stage 0 must not run it
Every guest but `wild' must end halted for good, having caused no CPU exception.
"""
import os
import sys

from abguest import END, Guest, TREE, archive

B, W = sys.argv[1:3]
WANT = sys.argv[3:]
os.makedirs(W, exist_ok=True)
MB = 1 << 20
SCRIPT = open(TREE + "/test/ab-fail-closed.lisp", "rb").read()


def pattern(n):
    """What ab-fail-closed.lisp writes: byte i is i mod 251."""
    return (bytes(range(251)) * (n // 251 + 1))[:n]


BUILDS = {  # case -> (output bytes, what the manifest's result line must start with)
    "none": (1000, "result ok"),
    "no-output": (1000, "result failed no output /out/x.bin"),
    "error": (1000, "result failed the build went wrong"),
    "exhaust": (1000, "result failed heap exhausted"),
    "big": (60 * MB, "result ok"),
    "too-big": (113 * MB, None),
    "wild": (1000, None),
}
targets = "\n".join('("%s" :script "x.lisp" :root "/modus/" :env (("MODUS_AB_FAIL" . "%s") '
                    '("MODUS_AB_BYTES" . "%d") ("MODUS_AB_FAIL_OUT" . "/out/x.bin")) :outputs ("/out/x.bin"))'
                    % (c, c, n) for c, (n, _) in BUILDS.items())
TAR = W + "/plain.tar"
archive(TAR, targets, {"modus/x.lisp": SCRIPT})
fails = []


def bad(case, m, g):
    fails.append(case)
    print("FAIL  %s: %s" % (case, m))
    print("      " + "\n      ".join(g.out().decode("latin1").splitlines()[-8:]))


def ended(case, g, limit=600):
    if not g.wait(END, limit):
        bad(case, "did not end", g)
    elif b"GUEST-STOPPED" in g.out() or b"DIED" in g.out():
        bad(case, "a CPU exception", g)
    elif b"AB-STOP" not in g.out():
        bad(case, "no AB-STOP", g)
    else:
        return True


for case, (n, want) in BUILDS.items():
    if WANT and case not in WANT:
        continue
    g = Guest(B, W + "/" + case, TAR, case)
    try:
        if case == "wild":
            if (g.wait(rb"zeroed", 600) and b"GUEST-STOPPED: exception 0e" in g.out() and b"RECOVERED" not in g.out()
                    and b"AB-MANIFEST" not in g.out() and not any(g.memory(0x100000, 4096))):
                print("ok    wild: " + g.out().decode("latin1").splitlines()[-1])
            else:
                bad(case, "did not stop at the fault", g)
            continue
        if not ended(case, g):
            continue
        r = g.results()
        if want is None:
            if r is not None or b"does not fit the results region" not in g.out():
                bad(case, "published, or did not say why not", g)
            else:
                print("ok    %s: %d bytes refused, no done marker" % (case, n))
            continue
        if r is None:
            bad(case, "no results", g)
            continue
        got = [x for x in r["/attest/manifest.txt"].decode().splitlines() if x.startswith("result ")][0]
        if not got.startswith(want):
            bad(case, "'%s', wanted '%s'" % (got, want), g)
        elif case != "no-output" and r.get("/out/x.bin") != pattern(n):
            bad(case, "the output is not what the build wrote", g)
        elif r["/attest/report-status.txt"] != b"no-snp\n" or "/attest/log.txt" not in r:
            bad(case, "report status or log", g)
        else:
            print("ok    %s: %s, %s" % (case, got, " ".join(sorted(r))))
    finally:
        g.kill()

big = W + "/oversize.tar"
with open(big, "wb") as f:
    f.truncate(128 * MB + 512)
for case, tar, target, why in [("unknown-target", TAR, "nonesuch", b"the recipe has no target"),
                               ("no-target", TAR, None, b"the host names no target"),
                               ("no-inputs", None, "none", b"offers no opt/modus/inputs"),
                               ("oversize", big, "none", b"the slot holds")]:
    if WANT and case not in WANT:
        continue
    g = Guest(B, W + "/" + case, tar, target)
    try:
        if not ended(case, g):
            continue
        if b"AB-REFUSED" not in g.out() or why not in g.out() or b"AB: building" in g.out() or g.results() is not None:
            bad(case, "not refused, or not for that", g)
        else:
            print("ok    %s: %s" % (case, [x for x in g.out().decode().splitlines() if "REFUSED" in x][0]))
    finally:
        g.kill()
os.unlink(big)

if not WANT or "changed-blob" in WANT:
    d = W + "/changed-blob"
    os.makedirs(d, exist_ok=True)
    blob = bytearray(open(B + "/builder.blob", "rb").read())
    blob[len(blob) // 2] ^= 1
    open(d + "/blob", "wb").write(blob)
    g = Guest(B, d, TAR, "none", blob=d + "/blob")
    try:
        g.wait(END, 60)
        if b"hash mismatch" in g.out() and b"AB-" not in g.out():
            print("ok    changed-blob: stage 0 did not run it")
        else:
            bad("changed-blob", "ran", g)
    finally:
        g.kill()
        os.unlink(d + "/blob")
os.unlink(TAR)
print("FAIL" if fails else "PASS")
sys.exit(1 if fails else 0)
