#!/usr/bin/env python3
"""make-release-archive.py -- ONE release's input archive for the attested builder.

The builder (mvm/build-uefi-builder.lisp, lib/bare-build-host.lisp) is one image and one
launch measurement for every release; a release is this archive.  Its SHA-256, H, is given to
QEMU as the SEV-SNP guest's HOST_DATA, and the builder builds nothing unless its private copy
of the archive hashes to H.  So H names exactly what was built, and a report says which.

  scripts/make-release-archive.py OUT.tar --repo NAME=GITDIR@COMMIT ... [--commit-env NAME]

    --repo modus=/path/to/modus@257d1314...   every checkout the targets read, at a COMMIT,
    --repo vessel=...@a5efc407...              taken from the git OBJECTS (ls-tree + cat-file),
    ...                                        never from a working tree, so the archive is a
                                               function of the commits and nothing else
    --targets linux-x64,web                    the recipe's targets (default: all of TARGETS)

What is in it:
  NAME/...             each repo's tracked regular files at COMMIT, less the top directories
                       no build reads (EXCLUDE_TOP;
                       KEEP_ALSO keeps the one file a build loads from scripts/)
  build/repos.txt      "NAME COMMIT" per repo
  build/recipe.sexp    DATA, read with *READ-EVAL* NIL:
      (:modus-release-recipe 1
       :repos (("modus" . "COMMIT") ...)
       :targets (("linux-x64" :script "mvm/build-generic-cli.lisp" :root "/modus/"
                  :env (("MODUS_SOURCE_COMMIT" . "...") ("MODUS_BUILD_ID" . "...") ...)
                  :outputs ("/out/modus-linux-x64")) ...))

Deterministic: sorted names, ustar, mtime 0, uid/gid 0, mode 0644, no symlinks or submodules.
Prints H on stdout.
"""
import argparse, hashlib, io, os, subprocess, sys, tarfile

# NAME | SCRIPT | OUTPUT | OUT_VAR | ENV   (scripts/release-round.sh's table)
TARGETS = [
    ("linux-x64", "mvm/build-generic-cli.lisp", "modus-linux-x64", "MODUS_CLI_OUT", ""),
    ("windows-x64", "mvm/build-win64-cli.lisp", "modus-windows-x64.exe", "MODUS_WIN64_OUT", ""),
    ("macos-arm64", "../vessel/host/build/build-macos-cli.lisp", "modus-macos-arm64", "MODUS_MACOS_OUT", ""),
    ("linux-arm64", "mvm/build-aarch64-cli.lisp", "modus-linux-arm64", "MODUS_CLI_OUT", ""),
    ("web", "mvm/build-web.lisp", "modus.mvmw", "MODUS_WEB_OUT", "MODUS_NO_JIT=1"),
    ("builder-linux-x64", "mvm/build-generic-cli.lisp", "modus-builder-linux-x64", "MODUS_CLI_OUT",
     "MODUS_BUILDER=1 MODUS_NARROW_STRINGS=1"),
    ("builder-windows-x64", "mvm/build-win64-cli.lisp", "modus-builder-windows-x64.exe", "MODUS_WIN64_OUT",
     "MODUS_BUILDER=1 MODUS_NARROW_STRINGS=1"),
    ("kiln-windows-x64", "mvm/build-kiln-windows.lisp", "modus-kiln-windows-x64.exe", "MODUS_KILN_OUT",
     "MODUS_BUILDER=1 MODUS_NARROW_STRINGS=1"),
]
EXCLUDE_TOP = {"docs", "test", "tests", "web", "probes", "scripts", "systems", "tmp"}
KEEP_ALSO = {("modus", "scripts/ape-segments.lisp")}   # mvm/build-kiln-windows.lisp loads it


def git(gitdir, *args, inp=None):
    return subprocess.run(["git", "-C", gitdir] + list(args), input=inp, check=True,
                          capture_output=True).stdout


def repo_files(name, gitdir, commit, left):
    """[(path, blob-sha)] of the tracked regular files at COMMIT that go in."""
    out = []
    for ent in git(gitdir, "ls-tree", "-r", "-z", "--full-tree", commit).split(b"\0"):
        if not ent:
            continue
        meta, path = ent.split(b"\t", 1)
        mode, typ, sha = meta.split()
        path = path.decode()
        top = path.split("/", 1)[0]
        if "/" in path and top in EXCLUDE_TOP and (name, path) not in KEEP_ALSO:
            left[(name, top)] = left.get((name, top), 0) + 1     # said at the end (main)
            continue
        if typ != b"blob" or mode not in (b"100644", b"100755"):
            raise SystemExit("%s@%s: %r is a symlink or a submodule, which an archive cannot hold" % (name, commit, path))
        out.append((path, sha.decode()))
    return sorted(out)


def blobs(gitdir, shas):
    """The contents of SHAS, in order, through one cat-file --batch."""
    p = subprocess.Popen(["git", "-C", gitdir, "cat-file", "--batch"], stdin=subprocess.PIPE,
                         stdout=subprocess.PIPE)
    p.stdin.write("".join(s + "\n" for s in shas).encode()); p.stdin.close()
    for s in shas:
        hdr = p.stdout.readline().split()
        if len(hdr) != 3 or hdr[0].decode() != s or hdr[1] != b"blob":
            raise SystemExit("cat-file: unexpected %r for %s" % (hdr, s))
        n = int(hdr[2]); data = p.stdout.read(n); p.stdout.read(1)
        yield data
    if p.wait() != 0:
        raise SystemExit("cat-file failed")


def add_bytes(tf, name, data):
    ti = tarfile.TarInfo(name)
    ti.size = len(data); ti.mtime = 0; ti.mode = 0o644; ti.uid = ti.gid = 0
    ti.uname = ti.gname = ""; ti.type = tarfile.REGTYPE
    tf.addfile(ti, io.BytesIO(data))


def lisp_str(s):
    if any(ord(c) < 32 or ord(c) > 126 for c in s):
        raise SystemExit("not printable ASCII: %r" % s)
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def recipe(repos, names):
    modus = dict(repos)["modus"]
    common = [("MODUS_SOURCE_COMMIT", modus), ("MODUS_BUILD_ID", str(int(modus[:7], 16)))]
    lines = [";;; /build/recipe.sexp -- written by scripts/make-release-archive.py; read as DATA",
             "(:modus-release-recipe 1",
             " :repos (" + "\n         ".join("(%s . %s)" % (lisp_str(n), lisp_str(c)) for n, c in repos) + ")",
             " :targets ("]
    for (t, script, output, var, env) in TARGETS:
        if t not in names:
            continue
        e = common + [tuple(x.split("=", 1)) for x in env.split()] + [(var, "/out/" + output)]
        lines.append("  (%s :script %s :root \"/modus/\"" % (lisp_str(t), lisp_str(script)))
        lines.append("   :env (" + "\n         ".join("(%s . %s)" % (lisp_str(k), lisp_str(v)) for k, v in e) + ")")
        lines.append("   :outputs (%s))" % lisp_str("/out/" + output))
    lines[-1] += "))"
    return ("\n".join(lines) + "\n").encode()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--repo", action="append", required=True, help="NAME=GITDIR@COMMIT")
    ap.add_argument("--targets", default=",".join(t[0] for t in TARGETS))
    a = ap.parse_args()
    names = a.targets.split(",")
    for n in names:
        if n not in [t[0] for t in TARGETS]:
            raise SystemExit("unknown target %s" % n)
    repos = []
    for r in a.repo:
        name, rest = r.split("=", 1)
        gitdir, commit = rest.rsplit("@", 1)
        full = git(gitdir, "rev-parse", "--verify", commit + "^{commit}").decode().strip()
        repos.append((name, gitdir, full))
    repos.sort()
    if "modus" not in [r[0] for r in repos]:
        raise SystemExit("--repo modus=... is required")
    pairs = [(n, c) for n, _, c in repos]
    left = {}
    with tarfile.open(a.out, "w", format=tarfile.USTAR_FORMAT) as tf:
        add_bytes(tf, "build/recipe.sexp", recipe(pairs, names))
        add_bytes(tf, "build/repos.txt", "".join("%s %s\n" % p for p in pairs).encode())
        for name, gitdir, commit in repos:
            files = repo_files(name, gitdir, commit, left)
            for (path, _), data in zip(files, blobs(gitdir, [s for _, s in files])):
                add_bytes(tf, name + "/" + path, data)
    h = hashlib.sha256(open(a.out, "rb").read()).hexdigest()
    print("left out, as no build reads them (files):", ", ".join("%s/%s %d" % (n, t, k) for (n, t), k in sorted(left.items())), file=sys.stderr)
    print("wrote", a.out, os.path.getsize(a.out), "bytes", file=sys.stderr)
    print(h)


if __name__ == "__main__":
    main()
