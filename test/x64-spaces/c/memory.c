/* memory.c -- mappings that move, join and are emptied, named pipes, signals that are waited for (net/x64-linux.lisp;
   ../linux.py): every line is what Linux prints.  Android's runtime needs all of it. */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/signalfd.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#define P 4096
static char *map(void *at, size_t n, int prot, int flags) { return mmap(at, n, prot, flags | MAP_ANONYMOUS, -1, 0); }
static int is(char *p, size_t n, int c) { for (size_t i = 0; i < n; i++) if (p[i] != (char)c) return 0; return 1; }
static const char *e(long r) { return r == -1 ? strerror(errno) : "fine"; }
static void nothing(int s) {}
int main(void) {
  setvbuf(stdout, 0, _IOLBF, 0);
  /* mremap */
  char *a = map(0, 8 * P, 3, MAP_PRIVATE), *b, *c; for (int i = 0; i < 8; i++) memset(a + i * P, i + 1, P);
  munmap(a + 4 * P, P); b = mremap(a, 4 * P, 5 * P, 0); printf("grows into a hole %d %d %d\n", b == a, is(a, P, 1), is(a + 4 * P, P, 0));
  b = mremap(a, 5 * P, 6 * P, 0); printf("not over another %s\n", e((long)b));
  b = mremap(a, 5 * P, 64 * P, MREMAP_MAYMOVE); printf("moves %d %d %d %d\n", b != a && b != MAP_FAILED, is(b, P, 1), is(b + 3 * P, P, 4), is(b + 4 * P, 60 * P, 0)); printf("nothing is left there %s\n", e(msync(a, P, MS_ASYNC)));
  c = mremap(b, 64 * P, 2 * P, 0); printf("shrinks %d %d", c == b, is(b + P, P, 2)); printf(" %s\n", e(msync(b + 2 * P, P, MS_ASYNC)));
  c = map(0, 4 * P, 3, MAP_PRIVATE); memset(c, 9, 4 * P); a = mremap(b, 2 * P, 2 * P, MREMAP_MAYMOVE | MREMAP_FIXED, c + P); printf("over another %d %d %d %d\n", a == c + P, is(c, P, 9), is(c + P, P, 1) && is(c + 2 * P, P, 2), is(c + 3 * P, P, 9));
  b = mremap(c, P, P, MREMAP_MAYMOVE | 4 /* DONTUNMAP */, 0); printf("and leaves zeroes %d %d %d\n", b != c, is(b, P, 9), is(c, P, 0)); c[5] = 1;
  printf("wrong ones %s", e((long)mremap(c + 1, P, P, 1))); printf(", %s", e((long)mremap(c, P, 0, 1))); printf(", %s", e((long)mremap((void *)0x10000, P, P, 1))); printf(", %s\n", e((long)mremap(c, P, P, MREMAP_FIXED, b)));
  a = map(0, 6 * P, 0, MAP_PRIVATE); mprotect(a + P, P, 3); mprotect(a, P, 3); mprotect(a + 2 * P, 4 * P, 3); memset(a, 5, 6 * P);
  b = mremap(a, 6 * P, 9 * P, MREMAP_MAYMOVE); printf("parts that joined move as one %d %d\n", b != MAP_FAILED && is(b, 6 * P, 5), b != MAP_FAILED && is(b + 6 * P, 3 * P, 0));
  a = map(0, 2 * P, 3, MAP_SHARED); a[0] = 3; if (!fork()) { b = mremap(a, 2 * P, 2 * P, MREMAP_MAYMOVE | MREMAP_FIXED, map(0, 2 * P, 0, MAP_PRIVATE)); b[1] = b[0] + 1; _exit(0); } wait(0); printf("shared it stays shared %d\n", a[1]);
  a = map(0, P, 3, MAP_SHARED); a[0] = 3; b = mremap(a, P, P, MREMAP_MAYMOVE | 4, 0); if (b != MAP_FAILED) { b[1] = 4; printf("shared, it is in both places %d %d\n", a[0], a[1]); }
  /* where */
  int low = 1; for (int i = 0; i < 40; i++) { a = map(0, 5 * P, 3, MAP_PRIVATE | MAP_32BIT); low &= a != MAP_FAILED && (uintptr_t)a + 5 * P <= 0x80000000u; a[4 * P] = i; } printf("low ones %d, %s\n", low, e((long)map(0, 0x90000000ul, 0, MAP_PRIVATE | MAP_NORESERVE | MAP_32BIT)));
  a = map(0, 4 * P, 3, MAP_PRIVATE); memset(a, 7, 4 * P); b = map(a + P, P, 3, MAP_PRIVATE); printf("a hint where something is %d %d", b != a + P && (b < a || b >= a + 4 * P), is(a, 4 * P, 7)); munmap(a + P, 2 * P); b = map(a + P, 2 * P, 3, MAP_PRIVATE); printf(", and where nothing is %d\n", b == a + P);
  b = map(a, P, 3, MAP_PRIVATE | MAP_FIXED_NOREPLACE); printf("no replacing %s\n", e((long)b));
  char *last = 0; int apart = 1; for (int i = 0; i < 300; i++) { b = map(0, (1 + i % 7) * P, 3, MAP_PRIVATE); apart &= is(b, P, 0); memset(b, 1, P); if (i % 3 == 0 && last) munmap(last, P); last = b; } printf("always new %d\n", apart);
  /* madvise */
  a = map(0, 8 * P, 3, MAP_SHARED); memset(a, 6, 8 * P); printf("removed %s", e(madvise(a + P, 2 * P, MADV_REMOVE))); printf(" %d %d %d\n", is(a, P, 6), is(a + P, 2 * P, 0), is(a + 3 * P, 5 * P, 6));
  b = map(0, P, 3, MAP_PRIVATE); *b = 1; printf("not of a private one %s %d, dropped %s %d\n", e(madvise(b, P, MADV_REMOVE)), *b, e(madvise(b, P, MADV_DONTNEED)), *b); printf("no such advice %s\n", e(madvise(b, P, 77)));
  b = map(0, 4 * P, 3, MAP_PRIVATE); memset(b, 7, 4 * P); printf("not in a child %s", e(madvise(b + P, 2 * P, 18))); printf(", of a shared one %s", e(madvise(a, P, 18))); printf(", but the second %s", e(madvise(b + 2 * P, P, 19)));
  fflush(stdout); if (!fork()) { printf(": %d %d %d %d", *b, b[P], b[2 * P], b[3 * P]); b[P] = 5; fflush(stdout); if (!fork()) { printf(", nor in its child %d", b[P]); fflush(stdout); _exit(0); } wait(0); _exit(0); } wait(0); printf(", here %d %d\n", b[P], b[2 * P]);
  int f = open("/tmp/m", O_RDWR | O_CREAT | O_TRUNC, 0644); ftruncate(f, 3 * P); a = mmap(0, 3 * P, 3, MAP_SHARED, f, 0); memset(a, 8, 3 * P); madvise(a + P, P, MADV_REMOVE); char t[P]; pread(f, t, P, P); printf("a file's %d", is(t, P, 0)); pread(f, t, P, 2 * P); printf(" %d\n", is(t, P, 8)); close(f); f = open("/tmp/m", O_RDONLY); a = mmap(0, P, 1, MAP_SHARED, f, 0); printf("one that is only read stays so %s", e(mprotect(a, P, 3))); a = mmap(0, P, 1, MAP_PRIVATE, f, 0); printf(", a private one need not %s", e(mprotect(a, P, 3))); *a = 9; printf(" %d\n", *a); close(f); unlink("/tmp/m");
  /* a named pipe */
  struct stat s; struct statfs fs; char w[64] = ""; int n; unlink("/tmp/p"); printf("a pipe with a name %s", e(mkfifo("/tmp/p", 0640))); printf(", twice %s", e(mkfifo("/tmp/p", 0640))); stat("/tmp/p", &s); printf(", %d\n", S_ISFIFO(s.st_mode));
  printf("nobody reads %s\n", e(open("/tmp/p", O_WRONLY | O_NONBLOCK)));
  if (!fork()) { f = open("/tmp/p", O_WRONLY); write(f, "through it", 10); _exit(0); } f = open("/tmp/p", O_RDONLY); n = read(f, w, 64); printf("%d %s", n, w); wait(0); printf(", the end %d\n", (int)read(f, w, 64));
  int g = open("/tmp/p", O_WRONLY | O_NONBLOCK); write(g, "again", 5); n = read(f, w, 64); printf("again %d", n); close(f); signal(SIGPIPE, SIG_IGN); printf(", all gone %s\n", e(write(g, "x", 1))); close(g); unlink("/tmp/p");
  printf("no file system %s\n", e(statfs("/tmp/none", &fs)));
  /* signals that are waited for */
  sigset_t m; siginfo_t i; struct timespec z = {0, 20000000}; sigemptyset(&m); sigaddset(&m, SIGUSR1); sigaddset(&m, SIGTERM); sigprocmask(SIG_BLOCK, &m, 0);
  printf("none yet %s\n", e(sigtimedwait(&m, &i, &z))); raise(SIGTERM); n = sigwaitinfo(&m, &i); printf("blocked, it waits: %d %d\n", n == SIGTERM, i.si_pid == getpid());
  if (!fork()) { usleep(20000); kill(getppid(), SIGUSR1); _exit(0); } n = sigwaitinfo(&m, &i); printf("from another %d %d\n", n == SIGUSR1, i.si_pid > 0 && i.si_pid != getpid()); wait(0);
  int sf = signalfd(-1, &m, SFD_NONBLOCK); struct signalfd_siginfo q; struct pollfd p = {sf, POLLIN}; printf("a file of signals %s", e(read(sf, &q, sizeof q))); printf(", %d", poll(&p, 1, 0)); raise(SIGUSR1); printf(", %d", poll(&p, 1, -1)); n = read(sf, &q, sizeof q); printf(", %d %d", n == sizeof q, q.ssi_signo == SIGUSR1); printf(", %s\n", e(read(sf, &q, sizeof q)));
  struct sigaction sa = {0}; sa.sa_handler = nothing; sigaction(SIGUSR2, &sa, 0); int pp[2]; pipe(pp); if (!fork()) { usleep(20000); kill(getppid(), SIGUSR2); _exit(0); } printf("a wait is broken off %s\n", e(read(pp[0], w, 1))); while (wait(0) == -1 && errno == EINTR);
  printf("groups %d, barriers %d %d\n", getgroups(0, 0) >= 0, (int)(syscall(SYS_membarrier, 0, 0, 0) > 0), (int)syscall(SYS_membarrier, 999999, 0, 0));
  puts("memory done"); return 0; }
