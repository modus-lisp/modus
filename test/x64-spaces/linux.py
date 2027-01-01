#!/usr/bin/env python3
"""test/x64-spaces/linux.py IMAGE [MODUS] -- Linux programs in spaces under a bare x64 REPL image (space.py
says which).  They are this machine's own: a C program, static and not, busybox, and MODUS, a
modus-linux-x64.  Their files go into RAM at 2 GB (archive.py), all the programs can see."""
import os, re, subprocess, sys, tempfile, time
import archive
tmp = tempfile.TemporaryDirectory(); T = tmp.name; here = os.path.dirname(os.path.abspath(__file__)); os.mkdir(T + "/tmp")
open(T + "/motd", "w").write("a space\n")
def on_linux(p):                 # what the program says on this machine's Linux, in a /tmp of its own
    return subprocess.run(["unshare", "-Urm", "sh", "-c", "cd %s; rm -rf tmp/*; mount --bind motd /etc/motd; mount --bind %s /usr/bin/true; mount --bind tmp /tmp; exec /usr/bin/true" % (T, p)], capture_output=True, text=True, timeout=60).stdout
C = r'''
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <signal.h>
#include <setjmp.h>
#include <math.h>
#include <sys/mman.h>
static jmp_buf j; static void *at;
static void h(int s, siginfo_t *i, void *u) { at = i->si_addr; siglongjmp(j, s); }
int main(int c, char **v) {
  printf("hello from %s, %d args, sqrt(2)=%.4f, HOME=%s\n", v[0], c, sqrt(atof(c > 1 ? v[1] : "2")), getenv("HOME"));
  char *p = malloc(3000000); memset(p, 7, 3000000); long s = 0; for (int i = 0; i < 3000000; i++) s += p[i]; free(p);
  struct sigaction a = {0}; a.sa_sigaction = h; a.sa_flags = SA_SIGINFO; sigaction(SIGSEGV, &a, 0);
  int r = sigsetjmp(j, 1); if (!r) *(volatile int *)0x1234 = 1;
  FILE *f = fopen("/etc/motd", "r"); char b[80] = ""; if (f) fgets(b, 80, f);
  printf("sum %ld, signal %d at %p, motd %s", s, r, at, b); return 3; }
'''
THREADS = r"""
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <signal.h>
#include <errno.h>
#include <time.h>
#include <unistd.h>
#include <fcntl.h>
#include <dirent.h>
#include <sys/stat.h>
#include <sys/epoll.h>
#include <sys/select.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <arpa/inet.h>
static pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER; static pthread_cond_t c = PTHREAD_COND_INITIALIZER;
static long n; static int turn; static __thread int mine; static volatile sig_atomic_t hit; static int P[2];
static void *add(void *a) { mine = (long)a; for (int i = 0; i < 20000; i++) { pthread_mutex_lock(&m); n += mine; pthread_mutex_unlock(&m); } return (void *)(long)(mine * 2); }
static void *pong(void *a) { for (int i = 0; i < 200; i++) { pthread_mutex_lock(&m); while (turn != 1) pthread_cond_wait(&c, &m); turn = 0; pthread_cond_broadcast(&c); pthread_mutex_unlock(&m); } return 0; }
static void *late(void *a) { usleep(30000); write(P[1], "late", 4); return 0; }
static volatile double spin; static volatile int stop;
static void *busy(void *a) { double x = 1; while (!stop) { x = x * 1.0000001 + 1e-9; } spin = x; return 0; }
static void h(int s) { hit += s; }
static void *wait_sig(void *a) { struct timespec t = {5, 0}; int r = nanosleep(&t, 0); return (void *)(long)(r == -1 && errno == EINTR); }
int main(void) {
  pthread_t t[8]; void *r; long sum = 0;
  for (long i = 0; i < 8; i++) pthread_create(&t[i], 0, add, (void *)(i + 1));
  for (int i = 0; i < 8; i++) { pthread_join(t[i], &r); sum += (long)r; }
  printf("threads %ld %ld\n", n, sum);
  pthread_create(t, 0, pong, 0);
  for (int i = 0; i < 200; i++) { pthread_mutex_lock(&m); while (turn != 0) pthread_cond_wait(&c, &m); turn = 1; pthread_cond_broadcast(&c); pthread_mutex_unlock(&m); }
  pthread_join(t[0], 0); printf("turns %d\n", turn);
  struct timespec a, b; clock_gettime(CLOCK_REALTIME, &a); b = a; b.tv_nsec += 50000000; if (b.tv_nsec >= 1000000000) { b.tv_sec++; b.tv_nsec -= 1000000000; }
  pthread_mutex_lock(&m); int e = pthread_cond_timedwait(&c, &m, &b); pthread_mutex_unlock(&m); clock_gettime(CLOCK_REALTIME, &b);
  long ms = (b.tv_sec - a.tv_sec) * 1000 + (b.tv_nsec - a.tv_nsec) / 1000000; printf("timed out %d %d\n", e == ETIMEDOUT, ms >= 49 && ms < 1000);
  struct sigaction s = {0}; s.sa_handler = h; sigaction(SIGUSR1, &s, 0);
  pthread_create(t, 0, wait_sig, 0); usleep(20000); pthread_kill(t[0], SIGUSR1); pthread_join(t[0], &r); printf("signal %d, interrupted %ld\n", hit, (long)r);
  sigset_t set; sigemptyset(&set); sigaddset(&set, SIGUSR1); pthread_sigmask(SIG_BLOCK, &set, 0); raise(SIGUSR1); int before = hit; pthread_sigmask(SIG_UNBLOCK, &set, 0); printf("masked %d then %d\n", before, hit);
  char buf[4096] = ""; int ep = epoll_create1(0); pipe(P); struct epoll_event v = {EPOLLIN, {.u64 = 77}}, w; epoll_ctl(ep, EPOLL_CTL_ADD, P[0], &v);
  int none = epoll_wait(ep, &w, 1, 0); pthread_create(t, 0, busy, 0); pthread_create(t + 1, 0, late, 0);
  int one = epoll_wait(ep, &w, 1, -1); int k = read(P[0], buf, 99); stop = 1; pthread_join(t[0], 0); pthread_join(t[1], 0); printf("epoll %d %d %d, %d bytes %s\n", none, one, (int)w.data.u64, k, buf);
  mkdir("/tmp/d", 0755); FILE *f = fopen("/tmp/d/x", "w"); for (int i = 0; i < 3000; i++) fprintf(f, "%d\n", i); fclose(f);
  rename("/tmp/d/x", "/tmp/d/y"); symlink("y", "/tmp/d/z"); struct stat st; stat("/tmp/d/z", &st); int l = readlink("/tmp/d/z", buf, 99);
  f = fopen("/tmp/d/z", "r"); long q = 0; int x; while (fscanf(f, "%d", &x) == 1) q += x; fclose(f); truncate("/tmp/d/y", 5); f = fopen("/tmp/d/y", "a+"); fputs("end", f); rewind(f); fgets(buf, 9, f); fgets(buf + 100, 9, f); fgets(buf + 200, 9, f); fclose(f);
  printf("files %ld %ld %d, tail %s, rmdir %d", q, (long)st.st_size, l, buf + 200, rmdir("/tmp/d") == -1 && errno == ENOTEMPTY);
  DIR *d = opendir("/tmp/d"); int names = 0; while (readdir(d)) names++; closedir(d); unlink("/tmp/d/y"); unlink("/tmp/d/z"); printf(", names %d, gone %d\n", names, rmdir("/tmp/d") == 0 && access("/tmp/d", F_OK) == -1);
  int so = socket(AF_INET, SOCK_STREAM, 0); struct sockaddr_in at = {AF_INET, htons(7), {htonl(INADDR_LOOPBACK)}}; memset(buf, 0, 99);
  int no = socket(AF_INET, SOCK_STREAM, 0); struct sockaddr_in nat = {AF_INET, htons(9), {htonl(INADDR_LOOPBACK)}};
  int refused = connect(no, (void *)&nat, sizeof nat) == -1 && errno == ECONNREFUSED;
  if (connect(so, (void *)&at, sizeof at)) printf("no server, refused %d\n", refused); else { send(so, "ping", 4, 0); int g = recv(so, buf, 99, 0), g2 = recv(so, buf + 50, 9, 0); printf("server says %s %d %d, refused %d\n", buf, g, g2, refused); }
  int pq[2]; pipe(pq); fd_set R, W; struct timeval tv = {0, 20000}; struct timespec ts = {0, 0}; 
  FD_ZERO(&R); FD_SET(pq[0], &R); int s0 = select(pq[1] + 1, &R, 0, 0, &tv), s1 = !!FD_ISSET(pq[0], &R);
  FD_SET(pq[0], &R); FD_ZERO(&W); FD_SET(pq[1], &W); int s2 = pselect(pq[1] + 1, &R, &W, 0, &ts, 0), s3 = FD_ISSET(pq[0], &R) * 2 + !!FD_ISSET(pq[1], &W);
  P[1] = dup(pq[1]); pthread_create(t, 0, late, 0); FD_ZERO(&R); FD_SET(pq[0], &R); int s4 = select(1000, &R, 0, 0, 0), s5 = !!FD_ISSET(pq[0], &R); pthread_join(t[0], 0); read(pq[0], buf, 99);
  close(P[1]); close(pq[1]); FD_ZERO(&R); FD_SET(pq[0], &R); int s6 = select(pq[0] + 1, &R, 0, 0, 0); FD_SET(200, &R); int s7 = select(201, &R, 0, 0, &tv), s8 = errno == EBADF, s9 = select(-1, 0, 0, 0, &tv);
  printf("select %d %d, %d %d, %d %d, %d, %d %d, %d %d\n", s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, errno == EINVAL);
  time_t t0 = 0x7f7f7f7f7f7f, t1 = syscall(201, &t0); struct timeval tn; gettimeofday(&tn, 0); printf("time stored %d, %d\n", t0 == t1, tn.tv_sec - t1 < 3 && tn.tv_sec >= t1);
  struct stat l1, l2; mkdir("/tmp/ln", 0755); fclose(fopen("/tmp/ln/a", "w")); fclose(fopen("/tmp/ln/z", "w")); link("/tmp/ln/a", "/tmp/ln/b"); link("/tmp/ln/a", "/tmp/ln/c"); symlink("a-name", "/tmp/ln/s");
  stat("/tmp/ln/b", &l1); lstat("/tmp/ln/s", &l2); printf("links %d, symlink %d %d", (int)l1.st_nlink, (int)l2.st_size, (int)l2.st_nlink);
  unlink("/tmp/ln/a"); stat("/tmp/ln/b", &l1); printf(", one gone %d", (int)l1.st_nlink); rename("/tmp/ln/z", "/tmp/ln/c"); stat("/tmp/ln/b", &l1); printf(", one renamed over %d", (int)l1.st_nlink);
  errno = 0; printf(", a directory %d", link("/tmp/ln", "/tmp/ln2")); printf(" %d\n", errno == EPERM); unlink("/tmp/ln/b"); unlink("/tmp/ln/c"); unlink("/tmp/ln/s"); rmdir("/tmp/ln");
  return 0; }
"""
open(T + "/t.c", "w").write(THREADS)
subprocess.check_call(["gcc", "-O1", "-w", "-o", T + "/t", T + "/t.c", "-lpthread"])
threads = on_linux("t").split("no server")[0]    # what this machine's Linux says
subprocess.check_call(["gcc", "-O1", "-w", "-o", T + "/shared", here + "/c/shared.c", "-lpthread"])
shared = on_linux("shared")
subprocess.check_call(["gcc", "-O1", "-w", "-static", "-o", T + "/jobs", here + "/c/jobs.c"]); jobs = on_linux("jobs")
subprocess.check_call(["gcc", "-O1", "-w", "-static", "-o", T + "/pty", here + "/c/pty.c"]); pty = on_linux("pty")
subprocess.check_call(["gcc", "-O1", "-w", "-o", T + "/sockets", here + "/c/sockets.c"]); sockets = on_linux("sockets")
subprocess.check_call(["gcc", "-O1", "-w", "-static", "-o", T + "/memory", here + "/c/memory.c"]); memory = on_linux("memory")
for n in "table", "waits": subprocess.check_call(["gcc", "-O1", "-w", "-static", "-o", T + "/" + n, here + "/c/" + n + ".c", "-lpthread"])
table, waits = on_linux("table"), on_linux("waits")
subprocess.check_call(["gcc", "-O1", "-w", "-static", "-o", T + "/rights", here + "/c/rights.c"])
for out, flags in ("clocks", []), ("clocks-static", ["-static"]): subprocess.check_call(["gcc", "-O1", "-w", "-o", T + "/" + out, here + "/c/clocks.c", *flags])
open(T + "/a.c", "w").write(C)
for out, flags in ("s", ["-static"]), ("d", []): subprocess.check_call(["gcc", "-O1", "-o", T + "/" + out, T + "/a.c", *flags, "-lm"])
files = [(T + "/t", "/bin/threads"), (T + "/clocks", "/bin/clocks"), (T + "/clocks-static", "/bin/clocks-static"), (T + "/shared", "/bin/shared"), (T + "/jobs", "/bin/jobs"), (T + "/pty", "/bin/pty"), (T + "/sockets", "/bin/sockets"), (T + "/rights", "/bin/rights"), (T + "/memory", "/bin/memory"), (T + "/table", "/bin/table"), (T + "/waits", "/bin/waits"), (T + "/s", "/bin/static"), (T + "/d", "/bin/dynamic"), (b"a space\n", "/etc/motd"), (b"3 three\n1 one\n2 two\n", "/etc/list"), ("/usr/bin/busybox", "/bin/busybox"), ("/bin/bash", "/bin/bash"), (b"#!/bin/bash\necho script $0 $1 $#\n", "/bin/script")]
libs = set(re.findall(r"(/\S+) \(0x", subprocess.run(["ldd", T + "/d", T + "/t", T + "/shared", "/usr/bin/busybox", "/bin/bash"], capture_output=True, text=True).stdout))
files += [(l, "/lib64/" + os.path.basename(l) if "ld-linux" in l else l) for l in sorted(libs)]
if len(sys.argv) > 2: files.append((sys.argv[2], "/bin/modus"))
archive.build(T + "/files", files)
os.environ["BARE_MB"] = "3072"; os.environ["BARE_ARGS"] = "-device loader,file=%s/files,addr=0x80000000,force-raw=on" % T
import bare
from bare import *
only = os.environ.get("ONLY", "")
def same(native, last, r):      # what the program says here is what it says on Linux
    bad = [l for l in native.splitlines() if l not in r]
    if bad or last not in native: print('       on Linux:', bad or native, flush=True)
    return last in native and native in r
def run(what, form, want, t=60):
    if only not in what: return
    t0 = time.time(); r = ev(form, t); check(what, r, want); print("       %.0f ms  %s" % ((time.time() - t0) * 1e3, r[-200:].replace("\n", "\\n") if only else re.sub(r'(?s).*(:MISSED)', r'\1', r)[:120]), flush=True)
try:
    prompt(120)
    for name in "x64-spaces", "x64-linux":
        for f in forms(open(os.path.join(root, "net", name + ".lisp")).read()):
            r = ev(f)
            if re.search(r"error:|unbound", r, re.I) : print("load", f[:60], "->", r[-150:].replace("\n", " "))
    ev("(in-package :modus-int)"); pool(0x60000000); ev("(defvar *files* (linux-archive #x80000000))")
    ev("(defun go-linux (p &rest a) (linux-run p a :files *files* :input (format nil \"line one~%line two~%\")))")
    ev("(defun lisp-in-linux (&rest forms) (linux-run \"/bin/modus\" (append '(\"--no-userinit\" \"--no-sysinit\") (loop for f in forms collect \"--eval\" collect (prin1-to-string f)) '(\"--quit\")) :files *files* :limit 500))")
    hello = lambda r: all(w in r for w in ("(:EXIT 3)", "2 args, sqrt(2)=3.0000, HOME=/", "sum 21000000, signal 11 at 0x1234, motd a space"))
    run("a static C program", '(go-linux "/bin/static" "9")', hello)
    run("a dynamic one", '(go-linux "/bin/dynamic" "9")', hello)
    run("busybox echo", '(go-linux "/bin/busybox" "echo" "hi" "there")', lambda r: '((:EXIT 0) "hi there\n"' in r)
    run("busybox ls", '(go-linux "/bin/busybox" "ls" "/etc")', lambda r: '((:EXIT 0) "list\nmotd\n"' in r)
    run("busybox sort", '(go-linux "/bin/busybox" "sort" "/etc/list")', lambda r: '"1 one\n2 two\n3 three\n"' in r)
    run("busybox sh", '(go-linux "/bin/busybox" "sh" "-c" "for i in 1 2 3; do echo $((i*i)); done; read x; echo got $x")', lambda r: '"1\n4\n9\ngot line one\n"' in r)
    run("what a process was started with", '(map (quote string) (lambda (c) (if (char= c (code-char 0)) #\\. c)) (second (go-linux "/bin/busybox" "sh" "-c" "/bin/busybox sleep 1 & /bin/busybox sleep 0.3; /bin/busybox cat /proc/self/cmdline /proc/$!/cmdline")))', lambda r: '"/bin/busybox.cat./proc/self/cmdline./proc/' in r and '/cmdline./bin/busybox.sleep.1."' in r)
    run("no such file", '(go-linux "/bin/busybox" "cat" "/etc/shadow")', lambda r: "(:EXIT 1)" in r and "No such file" in r)
    ev("""(defun ping-net (f ip port) (when (and (equal ip '(127 0 0 1)) (= port 7)) (lambda (f what b) (case what (:send (lx-give f (map 'vector #'char-upcase-code b)) (lx-hang-up f) (length b)) (t nil)))))""".replace("#'char-upcase-code", "(lambda (c) (- c 32))"))
    run("threads, signals, epoll, files, a server", '(linux-run "/bin/threads" nil :files *files* :net \'ping-net :seconds 40)', lambda r: threads + "server says PING 4 0, refused 1" in r, 60)
    ev("(progn (set-universal-time 4000000000) t)")                             # a time of day, which the clocks are told apart by
    run("locks, processes stopped, clocks, sessions", '(linux-run "/bin/jobs" nil :files *files* :seconds 20)', lambda r: same(jobs, "seen from outside", r), 60)
    run("terminals that a program has the other end of", '(linux-run "/bin/pty" nil :files *files* :seconds 20)', lambda r: same(pty, "ended 300", r), 60)
    run("memory shared by mappings and processes", '(linux-run "/bin/shared" nil :files *files* :seconds 50)', lambda r: same(shared, "fallocate 1", r), 60)
    run("a thousand pages mapped, protected and emptied at random", '(linux-run "/bin/table" nil :files *files* :seconds 50)', lambda r: same(table, "round 11", r), 60)
    run("hundreds of threads that wait, each for its own", '(linux-run "/bin/waits" nil :files *files* :seconds 50)', lambda r: same(waits, "room again 1 -1 1 1", r), 60)
    run("memory that moves and is emptied, named pipes, signals waited for", '(linux-run "/bin/memory" nil :files *files* :seconds 50)', lambda r: same(memory, "memory done", r), 60)
    run("sockets, and open files through them", '(linux-run "/bin/sockets" nil :files *files* :seconds 50)', lambda r: same(sockets, "sockets done", r), 60)
    rights = "capget 0 \nhas 0 0 0\ncapget of another version -1 Invalid argument\nwants 20080522\ncapset none 0 \ncapset one -1 Operation not permitted\nno new privileges 0 \n" + "".join(x + " -1 Operation not permitted\n" for x in ("clone with a user namespace", "clone with a pid namespace", "unshare the mounts")) + "unshare nothing 0 \ntold a, and then it ends: 0\nrights done"
    run("no rights, no namespaces, and the words for that which programs know", '(linux-run "/bin/rights" nil :files *files* :seconds 10)', lambda r: rights in r, 30)
    run("a program that was written here", '(linux-run "/bin/bash" (list "-c" "/bin/busybox cp /bin/dynamic /tmp/x; /bin/busybox chmod 755 /tmp/x; /tmp/x 9; /tmp/x 9 | /bin/busybox wc -l") :files *files* :seconds 30)', lambda r: "sum 21000000" in r and r.count("2 args") == 1 and "\n2\n" in r, 60)
    sh = "b=/bin/busybox; $b seq 1 2000 | $b sort -rn | $b head -3; $b cat /etc/motd > /tmp/m; x=$($b wc -c < /tmp/m); echo x=$x; (exit 7); echo $?; $b sleep 5 & kill $!; wait $!; echo killed $?; $b yes | $b head -2; trap 'echo got it' USR1; kill -USR1 $$; $b sh -c 'kill -9 $$'; echo $?; script a b; nothing; echo $?; for i in 1 2 3; do echo $i & done; wait; echo ${PIPESTATUS[@]} done"
    run("bash: pipes, jobs, signals, a script", '(linux-run "/bin/bash" (list "-c" "%s") :files *files* :seconds 40)' % sh.replace('"', '\\"'),
        lambda r: all(w in r for w in ("2000\n1999\n1998\nx=8\n7\n", "killed 143\ny\ny\ngot it\n", "137\nscript /bin/script a 2\n", "not found\n127\n", "0 done\n", "(:EXIT 0)")), 60)
    if len(sys.argv) > 2:
        run("modus: (+ 40 2)", "(lisp-in-linux '(print (+ 40 2)))", lambda r: "(:EXIT 0)" in r and "42" in r, 90)
        run("modus: an error, a bignum, a collection", "(lisp-in-linux '(print (list (handler-case (car 5) (error () :caught)) (expt 2 100) (progn (gc) :gc))))", lambda r: ":CAUGHT 1267650600228229401496703205376 :GC" in r, 90)
    for n in "clocks", "clocks-static":
        run(n + ": the time without a syscall, and no other than with one", '(linux-run "/bin/%s" nil :files *files* :seconds 40)' % n,
            lambda r: "page 1, wrong 0, in a child 0, " in r and "(:EXIT 0)" in r and int(re.search(r"(\d+) ns each", r)[1]) < 1000 and int(re.search(r":CALLS (\d+)", r)[1]) < 20000)
    check("a program that never ends is ended", ev("(first (linux-run \"/bin/busybox\" '(\"sh\" \"-c\" \"while :; do :; done\") :files *files* :seconds 1))", 60), "(:TIME)")
    check("one that waits for nobody too", ev("(let* ((lx (linux-start \"/bin/busybox\" '(\"sleep\" \"100\") :files *files*)) (r (linux-go lx :seconds 1))) (linux-stop lx) r)", 60), "(:TIME)")
    check("two that see nothing of each other run side by side, and the end of one is not the other's",
          ev("""(let* ((t1 (linux-tree *files*)) (t2 (linux-tree *files*)) (go (lambda (tree what) (linux-start "/bin/busybox" (list "sh" "-c" what) :files tree)))
  (a (funcall go t1 "echo one >/tmp/a; /bin/busybox sleep 8 & /bin/busybox sleep 0.3; /bin/busybox ls /tmp; while kill -0 $!; do :; done; echo lost"))
  (b (funcall go t2 "echo two >/tmp/b; /bin/busybox sleep 0.3; /bin/busybox ls /tmp; /bin/busybox ps | /bin/busybox grep -c busy; kill -9 -1; exit 5")))
  (multiple-value-bind (x r) (linux-go-on (list a b) :seconds 20)
    (let ((said (linux-output b)))
      (multiple-value-bind (y q) (linux-go-on (list a) :seconds 1) (prog1 (list :two (eq x b) r said y q (linux-output a) (and (lx-dead a) t)) (linux-stop a))))))""", 60),
          lambda g: re.search(r'\(:TWO T \(:EXIT 5\) "b\s+[123]\s[^"]*" NIL \(:TIME\) "a\s*" NIL\)', g))
    check("a terminal's program hears its alarm", ev("""(let* ((lx (linux-start "/bin/busybox" '("timeout" "1" "/bin/busybox" "sleep" "9") :files *files* :tty (list 80 24 (lambda () nil) (lambda (v) (length v)))))) (prog1 (first (list (linux-go lx :seconds 6))) (linux-stop lx)))""", 60), lambda g: "(:EXIT" in g and ":TIME" not in g)
    check("one that wants too much memory too", ev("(first (linux-run \"/bin/static\" '(\"9\") :files *files* :limit 1))", 60), "(:EXIT :OUT-OF-MEMORY)")
    for what, want in (("ls /dev", "null"), ("ls /proc", "meminfo"), ("cat /proc/meminfo", "MemTotal:"), ("cat /proc/mounts", "tmpfs"), ("cat /proc/stat", "btime"), ("cat /proc/uptime", "."), ("df /", "space"), ("free", "Mem:")):
        r = ev("(linux-run \"/bin/busybox\" '(\"sh\" \"-c\" \"/bin/busybox %s\") :files *files*)" % what); check(what, r, lambda g, want=want: want in g)
    check("no wait was over without a word of it", ev("(list *lx-missed* *lx-mistakes*)"), "(0 NIL)")
    check("nothing is left", ev("(let ((n (+ (* 512 (length *sp-chunks*)) (length *sp-free*)))) (go-linux \"/bin/busybox\" \"true\") (- n (* 512 (length *sp-chunks*)) (length *sp-free*)))"), "0")
finally:
    q.kill()
print("FAILED" if bare.bad else "PASS"); sys.exit(bool(bare.bad))
