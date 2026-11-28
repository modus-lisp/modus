#!/usr/bin/env python3
"""make-builder-input.py -- the input archive of the attested builder (mvm/build-uefi-builder.lisp).

One ustar archive holding
  /modus/...      the modus tree a build reads (this checkout's tracked files, as they are on disk)
  /natrium/src/   natrium's SHA-256 (the digest the builder prints)
  /build/main.lisp  what to build: the knobs, the build script, the output path

  scripts/make-builder-input.py OUT.tar [--script mvm/build-generic-cli.lisp]
      [--output modus-linux-x64] [--env NAME=VALUE ...] [--natrium DIR] [--expose-addr HEX]

The image mounts it at / (lib/bare-build-host.lisp) and LOADs /build/main.lisp.  The archive is
deterministic: sorted names, mtime 0, uid/gid 0, mode 0644.
"""
import argparse, io, os, subprocess, sys, tarfile

EXCLUDE_TOP = {"docs", "test", "tests", "web", "probes", "scripts", "systems", "tmp"}

def tracked_files(root):
    out = subprocess.run(["git", "-C", root, "ls-files", "-z", "--cached", "--others",
                          "--exclude-standard"], check=True, capture_output=True).stdout
    names = [n.decode() for n in out.split(b"\0") if n]
    keep = []
    for n in names:
        top = n.split("/", 1)[0]
        if "/" in n and top in EXCLUDE_TOP:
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
    ap.add_argument("--out-var", default="MODUS_CLI_OUT")
    ap.add_argument("--env", action="append", default=[])
    ap.add_argument("--natrium", default=os.path.expanduser("~/natrium"))
    ap.add_argument("--expose-addr", default="0xB4000000")
    ap.add_argument("--main", help="use this file as /build/main.lisp instead")
    a = ap.parse_args()

    env = [e.split("=", 1) for e in a.env]
    env.append([a.out_var, "/out/" + a.output])
    lines = [";;; /build/main.lisp -- written by scripts/make-builder-input.py",
             "(in-package :cl-user)",
             "(defvar *ab-t0* (get-internal-real-time))",
             # the build script, as a host records it in the image's configuration
             # (lib/image-config.lisp %IMAGE-BUILD-SCRIPT: no command line here)
             "(defvar *image-build-script* %s)" % lisp_str(a.script),
             # the build script's own functions native at definition: its text
             # scanners are single long calls, which the hot-function JIT never
             # promotes (9x faster natively; same bytes, measured)
             "(setq *jit-hot-only* nil)"]
    for k, v in env:
        lines.append("(sb-posix:setenv %s %s 1)" % (lisp_str(k), lisp_str(v)))
    lines += [
        '(format t "~&AB: building ~A~%%" %s)' % lisp_str(a.script),
        "(load %s)" % lisp_str("/modus/" + a.script),
        '(format t "~&AB: build done in ~D ms~%" (round (- (get-internal-real-time) *ab-t0*) 1000))',
        "(defvar *ab-out* (modus-int::ab-file-bytes %s))" % lisp_str("/out/" + a.output),
        "(format t \"~&AB-OUTPUT ~A ~D bytes~%%\" %s (length *ab-out*))" % lisp_str("/out/" + a.output),
        "(modus-int::ab-expose *ab-out* %s)" % hex_lisp(a.expose_addr),
        "(dolist (f '(\"gossamer\" \"packages\" \"util\" \"sha256\"))",
        "  (load (concatenate 'string \"/natrium/src/\" f \".lisp\")))",
        "(defun ab-hex (v) (with-output-to-string (o) (loop for b across v do (format o \"~(~2,'0x~)\" b))))",
        "(defvar *ab-t1* (get-internal-real-time))",
        "(format t \"~&AB-SHA256 ~A~%\" (ab-hex (funcall (find-symbol \"SHA256\" \"NATRIUM\") *ab-out*)))",
        "(format t \"~&AB: sha256 in ~D ms~%\" (round (- (get-internal-real-time) *ab-t1*) 1000))",
    ]
    main_text = (open(a.main).read() if a.main else "\n".join(lines) + "\n").encode()

    with tarfile.open(a.out, "w", format=tarfile.USTAR_FORMAT) as tf:
        add_bytes(tf, "build/main.lisp", main_text)
        for n in tracked_files(a.tree):
            add_bytes(tf, "modus/" + n, open(os.path.join(a.tree, n), "rb").read())
        for f in ("gossamer", "packages", "util", "sha256"):
            add_bytes(tf, "natrium/src/%s.lisp" % f,
                      open(os.path.join(a.natrium, "src", f + ".lisp"), "rb").read())
    print("wrote", a.out, os.path.getsize(a.out), "bytes", file=sys.stderr)

def lisp_str(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'

def hex_lisp(h):
    return "#x" + h[2:] if h.lower().startswith("0x") else h

if __name__ == "__main__":
    main()
