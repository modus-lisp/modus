#!/usr/bin/env python3
"""test/x64-spaces/claude.py IMAGE [CLAUDE] -- Claude Code in a space under a bare x64 REPL image, with a
pretend model written in Lisp (model.lisp) at the end of its socket: no network, no account.
CLAUDE is its x86-64 Linux program; by default the one that is installed here."""
import os, re, subprocess, sys, tempfile, time
import archive
claude = os.path.realpath(sys.argv[2] if len(sys.argv) > 2 else os.path.expanduser("~/.local/bin/claude"))
tmp = tempfile.TemporaryDirectory(dir=os.environ.get("BIG_TMP")); T = tmp.name
programs = [claude, "/bin/bash", "/usr/bin/busybox"]
libs = sorted(set(re.findall(r"(/\S+) \(0x", subprocess.run(["ldd"] + programs, capture_output=True, text=True).stdout)))
archive.build(T + "/files", [(p, "/bin/" + n) for p, n in zip(programs, ("claude", "bash", "busybox"))] + [(l, "/lib64/" + os.path.basename(l) if "ld-linux" in l else l) for l in libs]
              + [(b"root:x:0:0:root:/home:/bin/bash\n", "/etc/passwd"), (b"passwd: files\nhosts: files dns\n", "/etc/nsswitch.conf"), (b"A project.\n", "/work/README.md"), (b"", "/home/.keep")])
os.environ["BARE_MB"] = "3072"; os.environ["BARE_ARGS"] = "-device loader,file=%s/files,addr=0x80000000,force-raw=on" % T
import bare
from bare import *
APPLETS = "sh ls cat tee uname expr env mkdir rm grep sed head tail wc sort find which id ps sleep date cp mv touch chmod dirname basename tr cut pwd readlink mktemp"
try:
    prompt(120)
    for name in "net/x64-spaces", "net/x64-linux", "test/x64-spaces/model":
        for f in forms(open(os.path.join(root, name + ".lisp")).read()):
            r = ev(f)
            if re.search(r"error:|unbound", r, re.I): print("load", f[:60], "->", r[-150:].replace("\n", " "))
    ev("(in-package :modus-int)"); ev("(setq *sp-pool-hi* #x7FE00000)")
    ev('(defvar *files* (append (linux-archive #x80000000) (mapcar (lambda (w) (cons (concatenate \'string "/bin/" (string-downcase (symbol-name w))) (lx-new-node :kind :link :mode #o120777 :target "busybox"))) \'(%s))))' % APPLETS)
    ev("""(defvar *env* '("PATH=/bin" "HOME=/home" "SHELL=/bin/bash" "TERM=xterm-256color" "ANTHROPIC_BASE_URL=http://127.0.0.1:8971" "ANTHROPIC_API_KEY=not-a-key" "DISABLE_AUTOUPDATER=1" "CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC=1"))""")
    ev("""(defun claude (&rest args) (linux-run "/bin/claude" args :files *files* :cwd "/work" :limit 1000 :net 'model-net :seconds 40 :env *env*))""")
    def run(what, form, want):
        t0 = time.time(); r = ev(form, 60); check(what, r, want); print("       %.0f ms  %s" % ((time.time() - t0) * 1e3, re.sub(r"(?s).*(:MISSED)", r"\1", r)[:120]), flush=True)
    run("claude --version", '(claude "--version")', lambda r: re.search(r'\(\(:EXIT 0\) "\d+\.\d+\.\d+ \(Claude Code\)\n"', r))
    run("claude --help", '(claude "--help")', lambda r: '((:EXIT 0) "Usage: claude [options]' in r and "--print" in r)
    run("claude -p", '(claude "-p" "say hello")', lambda r: '((:EXIT 0) "Hello from a pretend model, in Lisp.\n"' in r)
    ev(r'''(setq *model-says* "Done." *model-heard* nil *model-asks* (list (cons "Write" "{\"file_path\":\"/work/hi.sh\",\"content\":\"echo hi from $(uname -s); expr 6 '*' 7\\n\"}") (cons "Bash" "{\"command\":\"sh hi.sh | tee out.txt; cat out.txt README.md\",\"description\":\"Run it\"}")))''')
    run("it writes a file and runs it", '(claude "-p" "write a script and run it" "--allowedTools" "Bash" "Write")', lambda r: '((:EXIT 0) "Done.\n"' in r)
    check("what its tools answered", ev('(princ (search "hi from Linux\\\\n42\\\\nhi from Linux\\\\n42\\\\nA project." (cdr (first *model-heard*))))'), lambda r: re.match(r"\d+", r))
    ev("(setq *model-says* \"Hello from Lisp.\" *model-heard* nil)")
    ev("""(defun file (p s) (cons p (lx-new-node :data (map 'vector #'char-code s) :size (length s))))""")
    ev("(push (file \"/home/.claude.json\" \"%s\") *files*)" % '{"hasCompletedOnboarding":true,"theme":"dark","projects":{"/work":{"hasTrustDialogAccepted":true}},"customApiKeyResponses":{"approved":["not-a-key"],"rejected":[]}}'.replace('"', '\\"'))
    run("its terminal interface: a question typed, its answer, ^C twice", """(linux-run "/bin/claude" nil :files *files* :cwd "/work" :limit 1000 :net 'model-net :seconds 40 :env *env* :tty (screen 100 30 (list (cons "effort" "say hello") (cons "hello" (code-char 13)) (cons "Lisp." (code-char 3)) (cons "again" (code-char 3)))))""", lambda r: "((:EXIT 0)" in r)
    check("what the model heard", ev("(length (remove-if-not (lambda (x) (search \"say hello\" (cdr x))) *model-heard*))"), lambda r: r.strip() not in ("0", ""))
    check("nothing is left", ev('(let ((n (+ (* 512 (length *sp-chunks*)) (length *sp-free*)))) (claude "--version") (- n (* 512 (length *sp-chunks*)) (length *sp-free*)))', 60), "0")
finally:
    q.kill()
print("FAILED" if bare.bad else "PASS"); sys.exit(bool(bare.bad))
