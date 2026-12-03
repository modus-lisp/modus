#!/usr/bin/env python3
"""make-builder-input.py -- the input archive of the attested builder (mvm/build-uefi-builder.lisp).

One ustar archive holding
  /modus/...      the modus tree a build reads (this checkout's tracked files, as they are on disk)
  /build/build.conf  what to build -- DATA, a plist the image READs with *READ-EVAL* NIL: the
                     build script, its environment, the outputs, the network to serve them on

  scripts/make-builder-input.py OUT.tar [--script mvm/build-generic-cli.lisp]
      [--output modus-linux-x64] [--out-var NAME] [--env NAME=VALUE ...]
      [--ip A.B.C.D --gw A.B.C.D | --dhcp | --no-net] [--port 80] [--test-vmpck HEX]
      [--repo NAME=PATH ...] [--also PATH ...]

--repo NAME=PATH adds another checkout of the workspace beside the modus tree, as /NAME/...
(its tracked files, less the same top-level directories: the sources a build reads, e.g.
natrium for build-macos-cli's code signature, kiln and cairn's closure for kiln's bundle).
--also PATH keeps a file of the modus tree that the exclusions would drop (a script that
a build loads from scripts/).

The image hashes it (SHA-256, into the manifest), mounts it at / and runs build.conf
(lib/bare-build-host.lisp).  Staged as \\modus\\inputs.tar on any FAT volume the firmware sees.
The archive is deterministic: sorted names, mtime 0, uid/gid 0, mode 0644.
"""
import argparse, io, os, re, subprocess, sys, tarfile

# The variable a build script takes its output path from.  Most read MODUS_CLI_OUT; a script
# that wraps another under a different name is listed here, else the script's own first
# (posix-getenv "MODUS_..._OUT") decides, else MODUS_CLI_OUT.
OUT_VARS = {"mvm/build-generic-cli.lisp": "MODUS_CLI_OUT",  # MODUS_WIN64_OUT only under win64
            "mvm/build-win64-cli.lisp": "MODUS_WIN64_OUT",
            "mvm/build-macos-cli.lisp": "MODUS_MACOS_OUT"}  # it reads it through MACOS-ENV

def out_var_for(tree, script):
    if script in OUT_VARS:
        return OUT_VARS[script]
    try:
        m = re.search(r'getenv\s+"(MODUS_[A-Z0-9_]*_OUT)"', open(os.path.join(tree, script)).read())
    except OSError:
        m = None
    return m.group(1) if m else "MODUS_CLI_OUT"

EXCLUDE_TOP = {"docs", "test", "tests", "web", "probes", "scripts", "systems", "tmp"}

def tracked_files(root, also=()):
    out = subprocess.run(["git", "-C", root, "ls-files", "-z", "--cached", "--others",
                          "--exclude-standard"], check=True, capture_output=True).stdout
    names = [n.decode() for n in out.split(b"\0") if n]
    keep = []
    for n in names:
        top = n.split("/", 1)[0]
        if "/" in n and top in EXCLUDE_TOP and n not in also:
            continue
        p = os.path.join(root, n)
        if os.path.isfile(p) and not os.path.islink(p):
            keep.append(n)
    return sorted(set(keep))

def add_bytes(tf, name, data):
    ti = tarfile.TarInfo(name)
    ti.size = len(data); ti.mtime = 0; ti.mode = 0o644; ti.uid = ti.gid = 0
    ti.uname = ti.gname = ""; ti.type = tarfile.REGTYPE
    tf.addfile(ti, io.BytesIO(data))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--tree", default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument("--script", default="mvm/build-generic-cli.lisp")
    ap.add_argument("--output", default="modus-linux-x64")
    ap.add_argument("--out-var", help="the variable the script reads its output path from "
                    "(default: by script, see OUT_VARS)")
    ap.add_argument("--print-out-var", action="store_true",
                    help="print the output variable for --script and exit (OUT is ignored)")
    ap.add_argument("--env", action="append", default=[])
    ap.add_argument("--repo", action="append", default=[],
                    help="NAME=PATH: another checkout, archived as /NAME/ beside /modus/")
    ap.add_argument("--also", action="append", default=[],
                    help="a modus-tree path to keep although its top directory is excluded")
    ap.add_argument("--ip", help="static IPv4 address (no DHCP); with --gw")
    ap.add_argument("--gw", help="the gateway every frame goes to")
    ap.add_argument("--dhcp", action="store_true", help="ask DHCP for the address instead")
    ap.add_argument("--port", type=int, default=80, help="the HTTP port the results are served on")
    ap.add_argument("--no-net", action="store_true", help="do not bring the network up")
    ap.add_argument("--census", action="store_true", help="print region 0's live set around the compile")
    ap.add_argument("--live", action="store_true",
                    help="bring the network up BEFORE the build and answer requests during it "
                         "(/attest/log.txt and /attest/console.txt as they grow)")
    ap.add_argument("--hold-s", type=int, default=0,
                    help="with --live: before building, serve for up to this many seconds or until GET /go")
    ap.add_argument("--test-vmpck", help="TESTS ONLY: 64 hex, the key a fake PSP (test/snp/fake-psp.py) answers with")
    a = ap.parse_args()
    a.out_var = a.out_var or out_var_for(a.tree, a.script)
    if a.print_out_var:
        print(a.out_var); return

    env = [e.split("=", 1) for e in a.env]
    env.append([a.out_var, "/out/" + a.output])
    conf = ["(:script %s" % lisp_str(a.script),
            " :root \"/modus/\"",
            " :env (" + "\n        ".join("(%s . %s)" % (lisp_str(k), lisp_str(v)) for k, v in env) + ")",
            " :outputs (%s)" % lisp_str("/out/" + a.output)]
    if not a.no_net:
        if a.ip:
            conf.append(" :net (:ip %s :gw %s :port %d)" % (lisp_str(a.ip), lisp_str(a.gw or "0.0.0.0"), a.port))
        else:
            conf.append(" :net (:dhcp t :port %d)" % a.port)
    if a.census:
        conf.append(" :census t")
    if a.live:
        conf.append(" :live t")
    if a.hold_s:
        conf.append(" :hold-s %d" % a.hold_s)
    if a.test_vmpck:
        conf.append(" :test-vmpck %s" % lisp_str(a.test_vmpck))
    conf_text = (";;; /build/build.conf -- written by scripts/make-builder-input.py; read as DATA\n"
                 + "\n".join(conf) + ")\n").encode()

    with tarfile.open(a.out, "w", format=tarfile.USTAR_FORMAT) as tf:
        add_bytes(tf, "build/build.conf", conf_text)
        for n in tracked_files(a.tree, a.also):
            add_bytes(tf, "modus/" + n, open(os.path.join(a.tree, n), "rb").read())
        for r in sorted(a.repo):
            name, path = r.split("=", 1)
            for n in tracked_files(path):
                add_bytes(tf, name + "/" + n, open(os.path.join(path, n), "rb").read())
    print("wrote", a.out, os.path.getsize(a.out), "bytes", file=sys.stderr)

def lisp_str(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


if __name__ == "__main__":
    main()
