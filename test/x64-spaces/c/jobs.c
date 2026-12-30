/* jobs.c -- locks between processes, processes stopped and going on, sessions: ../linux.py has the same program say the same here and on Linux. */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <pthread.h>
#include <time.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
static const char *said(int r) { return r >= 0 ? "ok" : strerror(errno); }
static int lk(int f, int cmd, int type, int from, int n) { struct flock l = {type, SEEK_SET, from, n}; return fcntl(f, cmd, &l); }
/* what a child can do, as its own process; it opens the file itself */
static void child(const char *what, int type, int from, int n) {
  fflush(stdout); pid_t p = fork();
  if (!p) {
    int f = open("/tmp/lock", O_RDWR); struct flock l = {type, SEEK_SET, from, n};
    printf("%s: %s", what, said(fcntl(f, F_SETLK, &l))); l = (struct flock){type, SEEK_SET, from, n}; fcntl(f, F_GETLK, &l);
    printf("; asked: %d %ld %ld %d\n", l.l_type, (long)l.l_start, (long)l.l_len, l.l_type == F_UNLCK ? 1 : l.l_pid == getppid()); fflush(stdout); _exit(0);
  }
  waitpid(p, 0, 0);
}
static void nap(int ms) { usleep(ms * 1000); }
static volatile int got; static void on(int s) { got = s; }
/* mutexes whose waiters lend their owner their priority: the kernel hands them on */
static pthread_mutex_t *lent; static int sum;
static void *adds(void *u) { for (int i = 0; i < 300; i++) { pthread_mutex_lock(lent); int x = sum; if (i % 50 == 0) nap(1); sum = x + 1; pthread_mutex_unlock(lent); } return 0; }
static void *tries(void *u) { struct timespec t; int a = pthread_mutex_trylock(lent); clock_gettime(CLOCK_REALTIME, &t); t.tv_nsec += 20000000; if (t.tv_nsec > 999999999) { t.tv_sec++; t.tv_nsec -= 1000000000; }
  printf("held by another: %s, for a while: %s\n", strerror(a), strerror(pthread_mutex_timedlock(lent, &t))); fflush(stdout); return 0; }
static void lending(void) {
  pthread_mutexattr_t a; pthread_t t[3]; lent = mmap(0, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0); pthread_mutexattr_init(&a);
  pthread_mutexattr_settype(&a, PTHREAD_MUTEX_ERRORCHECK); pthread_mutexattr_setpshared(&a, PTHREAD_PROCESS_SHARED); printf("lending: %d", pthread_mutexattr_setprotocol(&a, PTHREAD_PRIO_INHERIT)); printf(" %d\n", pthread_mutex_init(lent, &a));
  for (int i = 0; i < 3; i++) pthread_create(t + i, 0, adds, 0); for (int i = 0; i < 3; i++) pthread_join(t[i], 0); printf("all added: %d\n", sum);
  pthread_mutex_lock(lent); printf("again: %s\n", strerror(pthread_mutex_lock(lent))); pthread_create(t, 0, tries, 0); pthread_join(t[0], 0); fflush(stdout);
  pid_t p = fork(); if (!p) { printf("another process has it, %s\n", strerror(pthread_mutex_lock(lent))); fflush(stdout); pthread_mutex_unlock(lent); _exit(0); }
  nap(50); pthread_mutex_unlock(lent); waitpid(p, 0, 0); printf("and gave it back: %s\n", strerror(pthread_mutex_trylock(lent))); fflush(stdout);
}
int main(int c, char **v) {
  if (c > 1) { struct sigaction a, b; sigaction(SIGTERM, 0, &a); sigaction(SIGHUP, 0, &b); printf("a new program: ignores what was ignored: %d, not what no longer was: %d\n", b.sa_handler == SIG_IGN, a.sa_handler == SIG_DFL); fflush(stdout); return 0; }
  int f = open("/tmp/lock", O_RDWR | O_CREAT, 0600), g = open("/tmp/lock", O_RDWR), h = dup(f), s; pid_t p;
  write(f, "0123456789", 10);
  /* flock: an open file has it, whoever has the descriptor */
  printf("flock ex %s", said(flock(f, LOCK_EX | LOCK_NB))); printf(", another %s", said(flock(g, LOCK_EX | LOCK_NB))); printf(", a dup %s", said(flock(h, LOCK_EX | LOCK_NB)));
  printf(", shared %s", said(flock(f, LOCK_SH | LOCK_NB))); printf(", both %s", said(flock(g, LOCK_SH | LOCK_NB))); printf(", up %s", said(flock(f, LOCK_EX | LOCK_NB)));
  flock(g, LOCK_UN); printf(", alone %s\n", said(flock(f, LOCK_EX | LOCK_NB))); fflush(stdout);
  if (!(p = fork())) { close(f); close(h); printf("waiting"); flock(g, LOCK_EX); printf(", has it\n"); fflush(stdout); _exit(0); }
  nap(150); close(f); close(h); waitpid(p, 0, 0);
  /* ranges: a process has them */
  f = open("/tmp/lock", O_RDWR); printf("range %s, over it %s\n", said(lk(f, F_SETLK, F_WRLCK, 2, 6)), said(lk(f, F_SETLK, F_RDLCK, 4, 2)));
  child("before", F_WRLCK, 0, 2); child("on it", F_WRLCK, 2, 1); child("reading what is read", F_RDLCK, 4, 2); child("writing it", F_WRLCK, 4, 2); child("to the end", F_WRLCK, 7, 0);
  lk(f, F_SETLK, F_UNLCK, 0, 4); child("its head given back", F_WRLCK, 2, 2); fflush(stdout);
  if (!(p = fork())) { int k = open("/tmp/lock", O_RDWR); signal(SIGALRM, on); struct sigaction a = {0}; a.sa_handler = on; sigaction(SIGALRM, &a, 0); alarm(1);
    printf("waiting %s, signal %d\n", said(lk(k, F_SETLKW, F_WRLCK, 0, 0)), got); fflush(stdout); printf("again %s\n", said(lk(k, F_SETLKW, F_WRLCK, 0, 0))); fflush(stdout); _exit(0); }
  nap(1300); close(g); waitpid(p, 0, 0);                                /* any descriptor closed ends all of them */
  lk(f, F_SETLK, F_WRLCK, 0, 0); if (!(p = fork())) { int k = open("/tmp/lock", O_RDWR); printf("nothing inherited: %s\n", said(lk(k, F_SETLK, F_RDLCK, 0, 0))); fflush(stdout); _exit(0); } waitpid(p, 0, 0);
  g = open("/tmp/lock", O_RDONLY); printf("to write what is only read: %s\n", said(lk(g, F_SETLK, F_WRLCK, 0, 0))); fflush(stdout);
  /* stopped, and going on */
  if (!(p = fork())) { signal(SIGUSR1, on); for (;;) { pause(); printf("  child: signal %d\n", got); fflush(stdout); if (got == SIGUSR1) _exit(7); } }
  nap(50); kill(p, SIGSTOP); printf("stopped: %d", waitpid(p, &s, WUNTRACED) == p); printf(" %x, told once: %d\n", s, waitpid(p, &s, WUNTRACED | WNOHANG)); fflush(stdout);
  kill(p, SIGUSR1); nap(100); printf("a signal waits: %d\n", waitpid(p, &s, WNOHANG)); fflush(stdout);
  kill(p, SIGCONT); siginfo_t i; memset(&i, 0, sizeof i); waitpid(p, &s, 0); printf("ended %x\n", s);
  if (!(p = fork())) { raise(SIGTSTP); _exit(3); }
  waitid(P_PID, p, &i, WSTOPPED); printf("by itself: code %d status %d", i.si_code, i.si_status); kill(p, SIGCONT); waitid(P_PID, p, &i, WCONTINUED | WEXITED); printf(", then %s", i.si_code == CLD_CONTINUED ? "goes on" : "?");
  waitid(P_PID, p, &i, WEXITED); printf(", code %d status %d\n", i.si_code, i.si_status);
  if (!(p = fork())) for (;;) ; kill(p, SIGSTOP); waitpid(p, &s, WUNTRACED); kill(p, SIGKILL); waitpid(p, &s, 0); printf("killed while stopped: %x\n", s); fflush(stdout);
  /* clocks: which tell the time of day, which the time since the start */
  { int c[] = {0, 5, 8, 11, 1, 4, 6, 7}; struct timespec w, t; clock_gettime(CLOCK_REALTIME, &w); printf("time of day:");
    for (int k = 0; k < 8; k++) { int r = clock_gettime(c[k], &t); long d = t.tv_sec - w.tv_sec; printf(" %d", r ? -1 : d > -60 && d < 60); }
    w.tv_nsec += 20000000; if (w.tv_nsec > 999999999) { w.tv_sec++; w.tv_nsec -= 1000000000; } printf(", until then %d\n", clock_nanosleep(CLOCK_REALTIME, TIMER_ABSTIME, &w, 0)); fflush(stdout); }
  if (!(p = fork())) { signal(SIGTERM, SIG_IGN); signal(SIGTERM, SIG_DFL); signal(SIGHUP, SIG_IGN); execl("/proc/self/exe", "jobs", "x", NULL); _exit(9); } waitpid(p, 0, 0);
  lending();
  /* sessions */
  if (!(p = fork())) { int o = getpgid(0) == getppid() || getpgid(0) != getpid(); int r = setsid(); printf("session: %d %d %d %d, again %s\n", o, r == getpid(), getsid(0) == getpid(), getpgid(0) == getpid(), said(setsid())); fflush(stdout); nap(200); _exit(0); }
  nap(100); printf("seen from outside: %d %d, my own is another: %d\n", getsid(p) == p, getpgid(p) == p, getsid(0) != p); waitpid(p, 0, 0); return 0;
}
