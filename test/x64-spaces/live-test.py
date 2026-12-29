#!/usr/bin/env python3
"""test/x64-spaces/live-test.py IMAGE [CLAUDE] -- live.py as someone at the terminal has it, the model of
model.lisp answering: a conversation, a new size of the terminal, the machine killed under it, and it comes
back by itself with the conversation; then ended, and started once more.  Needs tmux."""
import json, os, re, signal, subprocess, sys, tempfile, time
here = os.path.dirname(os.path.abspath(__file__)); tmp = tempfile.TemporaryDirectory(dir=os.environ.get("BIG_TMP")); D = tmp.name; S = "live-test-%d" % os.getpid()
conf = {"hasCompletedOnboarding": True, "theme": "dark", "projects": {"/work": {"hasTrustDialogAccepted": True, "hasCompletedProjectOnboarding": True}}, "customApiKeyResponses": {"approved": ["not-a-key"], "rejected": []}}
def tmux(*a): return subprocess.run(["tmux", "-L", S, "-f", "/dev/null", *a], capture_output=True, text=True).stdout
def screen(): return tmux("capture-pane", "-p", "-t", "0")
bad = 0
def wait(what, want, t=60):
    global bad
    end = time.time() + t
    while time.time() < end:
        s = screen()
        if want(s): print("  ok  ", what, "(%.0f s)" % (t - end + time.time()), flush=True); return s
        time.sleep(0.2)
    bad += 1; print("  FAIL", what, "\n" + screen(), flush=True); return ""
def qemu():
    for l in subprocess.run(["ps", "-C", "qemu-system-x86_64", "-o", "pid=,args="], capture_output=True, text=True).stdout.splitlines():
        if D + "/disk.img" in l: return int(l.split()[0])
def start():
    subprocess.run(["tmux", "-L", S, "-f", "/dev/null", "new-session", "-d", "-x", "100", "-y", "30", sys.executable, here + "/live.py", sys.argv[1], D, *sys.argv[2:]], env=dict(os.environ, LIVE_PRETEND=json.dumps(conf)))
def say(s): tmux("send-keys", "-t", "0", "-l", s); time.sleep(0.5); tmux("send-keys", "-t", "0", "Enter")
wide = lambda s: max((len(l) for l in s.splitlines()), default=0)
try:
    start()
    wait("Claude is there", lambda s: "effort" in s or "? for shortcuts" in s, 90)
    say("remember the word heron"); wait("it answers", lambda s: "Hello from a pretend model" in s)
    tmux("resize-window", "-t", "0", "-x", "76", "-y", "26"); wait("the new size reaches it", lambda s: 70 <= wide(s) <= 76 and "\u2500" * 70 in s, 10)
    time.sleep(2.5); one = qemu(); os.kill(one, signal.SIGKILL)
    wait("killed: a new machine, by itself", lambda s: qemu() not in (None, one), 30)
    wait("with the conversation", lambda s: "heron" in s and "Hello from a pretend model" in s and "\u2500" * 70 in s, 90)
    say("and the word otter"); wait("which goes on", lambda s: "otter" in s and s.count("Hello from a pretend model") == 2)
    tmux("send-keys", "-t", "0", "C-c"); time.sleep(0.4); tmux("send-keys", "-t", "0", "C-c")
    wait("^C twice ends it", lambda s: "Enter: go on" in s, 20); say("q"); time.sleep(1.5)
    print("  ok  " if not qemu() else "  FAIL", "q ends the machine", flush=True); bad += bool(qemu()); tmux("kill-server")
    start(); wait("started again, days later: still there", lambda s: "otter" in s and "heron" in s, 90)
finally:
    p = qemu(); tmux("kill-server"); time.sleep(0.5)
    if p and qemu() == p: os.kill(p, signal.SIGKILL)
print("FAILED" if bad else "PASS"); sys.exit(bool(bad))
