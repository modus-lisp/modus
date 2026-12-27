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
    --src glass=/path/to/glass@COMMIT ...      the release zip as one more target: these repositories'
                                               source goes in it beside the --repo ones'
    --release NAME                             the zip is modus-NAME.zip and unpacks to modus-NAME/
                                               (default: the first 8 digits of modus's commit)

What is in it:
  NAME/...             each repo's tracked regular files at COMMIT, less the top directories
                       no build reads (EXCLUDE_TOP;
                       KEEP_ALSO keeps the one file a build loads from scripts/)
  build/repos.txt      "NAME COMMIT" per repo
  build/src.tar.lzma      with --src: the source the zip carries, of every --repo and --src repository
                       (`git archive' of each; scripts/make-source-tar.lisp of modus's own COMMIT, which
                       needs sbcl; cram compresses it, so the bytes are the commits' too)
  build/src-repos.txt  with --src: "NAME COMMIT" for each repository in it
  build/recipe.sexp    DATA, read with *READ-EVAL* NIL:
      (:modus-release-recipe 1
       :repos (("modus" . "COMMIT") ...)
       :targets (("linux-x64" :script "mvm/build-generic-cli.lisp" :root "/modus/"
                  :env (("MODUS_SOURCE_COMMIT" . "...") ("MODUS_BUILD_ID" . "...") ...)
                  :outputs ("/out/modus-linux-x64")) ...))

Deterministic: sorted names, ustar, mtime 0, uid/gid 0, mode 0644, no symlinks or submodules.
Prints H on stdout.
"""
import argparse, hashlib, io, os, re, subprocess, sys, tarfile, tempfile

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
# with --src only; its ENV and OUTPUT name the release
ZIP = ("zip", "mvm/build-release-zip.lisp", "modus-%s.zip", "RELEASE_ZIP_OUT", "RELEASE_NAME=%s")
EXCLUDE_TOP = {"docs", "proof", "test", "tests", "web", "probes", "scripts", "systems", "tmp"}
EXCLUDE_DIRS = {("kiln", "media")}                      # a test video
LIMIT = 100000000    # bytes: GitHub, which serves the releases, refuses a file over 104,857,600, and the
                     # builder's slot is 134,217,728
KEEP_ALSO = {("modus", "scripts/ape-segments.lisp")}   # mvm/build-kiln-windows.lisp loads it
KEEP_DIRS = {("modus", "scripts/release/")}             # mvm/build-release-zip.lisp: the zip's launchers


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
        if "/" in path and (top in EXCLUDE_TOP or (name, top) in EXCLUDE_DIRS) and (name, path) not in KEEP_ALSO \
                and not any(name == n and path.startswith(d) for n, d in KEEP_DIRS):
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


def source_tar(repos):
    """The compressed source of REPOS, [(name, gitdir, commit)], as build/src.tar.lzma holds it."""
    with tempfile.TemporaryDirectory() as d:
        for name, gitdir, commit in repos:
            os.makedirs(os.path.join(d, "tree", name))
            a = subprocess.Popen(["git", "-C", gitdir, "archive", commit], stdout=subprocess.PIPE)
            subprocess.run(["tar", "-x", "-C", os.path.join(d, "tree", name)], stdin=a.stdout, check=True)
            if a.wait() != 0:
                raise SystemExit("git archive failed: %s@%s" % (name, commit))
        out = os.path.join(d, "src.tar.lzma")
        env = {k: v for k, v in os.environ.items() if not k.startswith("MODUS_")}
        env.update(MODUS_SRC_TREE=os.path.join(d, "tree") + "/", MODUS_SRC_REPOS="all", MODUS_SRC_PREFIX="",
                   MODUS_SRC_MODES="1", MODUS_SRC_OUT=out, XDG_CACHE_HOME=os.path.join(d, "cache"))
        subprocess.run(["sbcl", "--dynamic-space-size", "16384", "--script",
                        os.path.join(d, "tree", "modus", "scripts", "make-source-tar.lisp")],
                       env=env, check=True, stdout=sys.stderr)
        return open(out, "rb").read()


def recipe(repos, names, targets):
    modus = dict(repos)["modus"]
    common = [("MODUS_SOURCE_COMMIT", modus), ("MODUS_BUILD_ID", str(int(modus[:7], 16)))]
    lines = [";;; /build/recipe.sexp -- written by scripts/make-release-archive.py; read as DATA",
             "(:modus-release-recipe 1",
             " :repos (" + "\n         ".join("(%s . %s)" % (lisp_str(n), lisp_str(c)) for n, c in repos) + ")",
             " :targets ("]
    for (t, script, output, var, env) in targets:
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
    ap.add_argument("--src", action="append", default=[], help="NAME=GITDIR@COMMIT")
    ap.add_argument("--release", help="the release's name, for the zip")
    a = ap.parse_args()
    names = a.targets.split(",")
    for n in names:
        if n not in [t[0] for t in TARGETS]:
            raise SystemExit("unknown target %s" % n)
    def parse(specs):
        out = []
        for r in specs:
            name, rest = r.split("=", 1)
            gitdir, commit = rest.rsplit("@", 1)
            full = git(gitdir, "rev-parse", "--verify", commit + "^{commit}").decode().strip()
            out.append((name, gitdir, full))
        return sorted(out)
    repos, src = parse(a.repo), parse(a.src)
    if "modus" not in [r[0] for r in repos]:
        raise SystemExit("--repo modus=... is required")
    pairs = [(n, c) for n, _, c in repos]
    left = {}
    targets = list(TARGETS)
    if src:
        both = sorted(repos + src)
        if len({r[0] for r in both}) != len(both):
            raise SystemExit("a repository is named twice")
        release = a.release or dict(pairs)["modus"][:8]
        if not re.fullmatch("[A-Za-z0-9][A-Za-z0-9._-]*", release):
            raise SystemExit("--release %r is not a plain name" % release)
        targets.append((ZIP[0], ZIP[1], ZIP[2] % release, ZIP[3], ZIP[4] % release))
        names.append(ZIP[0])
        packed = source_tar(both)
    with tarfile.open(a.out, "w", format=tarfile.USTAR_FORMAT) as tf:
        add_bytes(tf, "build/recipe.sexp", recipe(pairs, names, targets))
        add_bytes(tf, "build/repos.txt", "".join("%s %s\n" % p for p in pairs).encode())
        if src:
            add_bytes(tf, "build/src-repos.txt", "".join("%s %s\n" % (n, c) for n, _, c in both).encode())
            add_bytes(tf, "build/src.tar.lzma", packed)
        for name, gitdir, commit in repos:
            files = repo_files(name, gitdir, commit, left)
            for (path, _), data in zip(files, blobs(gitdir, [s for _, s in files])):
                add_bytes(tf, name + "/" + path, data)
    size = os.path.getsize(a.out)
    if size > LIMIT:
        os.remove(a.out)
        raise SystemExit("the archive is %d bytes, over the limit of %d: GitHub refuses a file over 104,857,600, and a "
                         "release publishes its archive" % (size, LIMIT))
    h = hashlib.sha256(open(a.out, "rb").read()).hexdigest()
    print("left out, as no build reads them (files):", ", ".join("%s/%s %d" % (n, t, k) for (n, t), k in sorted(left.items())), file=sys.stderr)
    print("wrote", a.out, os.path.getsize(a.out), "bytes", file=sys.stderr)
    print(h)


if __name__ == "__main__":
    main()
