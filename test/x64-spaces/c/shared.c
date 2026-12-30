// Memory that two processes or two mappings share: linux.py compares what this prints with Linux's own answer.
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <fcntl.h>
#include <errno.h>
#include <signal.h>
#include <setjmp.h>
#include <pthread.h>
#include <dirent.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <sys/epoll.h>
#include <sys/syscall.h>
#define N (3 * 4096 + 100)
static sigjmp_buf j; static void h(int s) { siglongjmp(j, s); }
static int dies(volatile char *p, int write) { int s = sigsetjmp(j, 1); if (!s) { if (write) *p = 1; else (void)*p; } return s; }
struct box { pthread_mutex_t m; pthread_cond_t c; int turn; long n; };
static volatile int told; static void hear(int s) { told = syscall(SYS_gettid); }
static void *wait_for_it(void *at) { int *a = at; a[0] = syscall(SYS_gettid); while (!told) usleep(1000); a[1] = told == a[0]; return 0; }
static long tg(int p, int t, int s) { return syscall(SYS_tgkill, p, t, s) ? -errno : 0; }
static void add(int e, int fd, int ev) { struct epoll_event x = { ev, { .fd = fd } }; epoll_ctl(e, EPOLL_CTL_ADD, fd, &x); }
int main(void) {
  signal(SIGSEGV, h); signal(SIGBUS, h); char b[64] = ""; int st;
  int fd = open("/tmp/sh", O_RDWR | O_CREAT | O_TRUNC, 0644); for (int i = 0; i < N; i++) { char c = 'a' + i % 26; write(fd, &c, 1); }
  char *p = mmap(0, N, 3, MAP_SHARED, fd, 0), *q = mmap(0, N, 1, MAP_SHARED, fd, 0), *r = mmap(0, N, 3, MAP_PRIVATE, fd, 0);
  p[5] = '!'; pread(fd, b, 8, 2); printf("a mapping's write is read: %s, the other mapping %c, private %c\n", b, q[5], r[5]);
  pwrite(fd, "WRITTEN", 7, 4094); printf("a write is mapped: %.9s\n", q + 4093);
  r[4096] = 'P'; printf("private stays private: %c %c\n", r[4096], q[4096]);
  if (!fork()) { p[8192] = 'C'; r[8192] = 'x'; _exit(7); } wait(&st); printf("a child's write: %c, its private one: %c, %d\n", q[8192], r[8192], WEXITSTATUS(st));
  printf("read-only: %d, past the last page: %d, in it: %d\n", dies(q, 1), dies(mmap(0, 65536, 3, MAP_SHARED, fd, 0) + 5 * 4096, 0), p[N + 5]);
  ftruncate(fd, 4096); printf("cut: %d %d", dies(p, 0), dies(p + 4096, 0)); ftruncate(fd, N); printf(", grown again: %d %d\n", dies(p + 4096, 0), p[4097]);
  int ro = open("/tmp/sh", O_RDONLY); printf("shared to write from a read-only file: %d\n", mmap(0, 4096, 3, MAP_SHARED, ro, 0) == MAP_FAILED && errno == EACCES);
  munmap(p, N); munmap(q, N); unlink("/tmp/sh"); pread(fd, b, 4, 0); b[4] = 0; printf("unlinked, still open: %s\n", b);
  // a file of the archive, mapped before it is written
  int e = open("/etc/motd", O_RDONLY); char *m = mmap(0, 4096, 1, MAP_SHARED, e, 0); char was = m[0]; int w = open("/etc/motd", O_RDWR); if (w >= 0) { pwrite(w, "Z", 1, 0); printf("mapped, then written: %c", m[0]); pwrite(w, &was, 1, 0); printf(" %d\n", m[0] == was); }
  // anonymous, and locks between processes
  struct box *x = mmap(0, sizeof *x, 3, MAP_SHARED | MAP_ANONYMOUS, -1, 0); pthread_mutexattr_t ma; pthread_mutexattr_init(&ma); pthread_mutexattr_setpshared(&ma, 1); pthread_mutex_init(&x->m, &ma);
  pthread_condattr_t ca; pthread_condattr_init(&ca); pthread_condattr_setpshared(&ca, 1); pthread_cond_init(&x->c, &ca);
  for (int k = 0; k < 3; k++) if (!fork()) { for (int i = 0; i < 5000; i++) { pthread_mutex_lock(&x->m); x->n++; pthread_mutex_unlock(&x->m); }
      for (int i = 0; i < 50; i++) { pthread_mutex_lock(&x->m); while (x->turn % 3 != k) pthread_cond_wait(&x->c, &x->m); x->turn++; pthread_cond_broadcast(&x->c); pthread_mutex_unlock(&x->m); } _exit(0); }
  while (wait(&st) > 0); printf("three processes: %ld, turns %d\n", x->n, x->turn);
  // memfd
  int mf = memfd_create("pool", MFD_CLOEXEC | MFD_ALLOW_SEALING); struct stat s; ftruncate(mf, 40 << 20); fstat(mf, &s); int *big = mmap(0, 40 << 20, 3, MAP_SHARED, mf, 0); for (int i = 0; i < 10 << 20; i += 5000) big[i] = i;
  long sum = 0; int v; for (int i = 0; i < 10 << 20; i += 5000) { pread(mf, &v, 4, 4L * i); sum += v; } printf("memfd %ld %ld", (long)s.st_size, sum);
  int s1 = fcntl(mf, F_ADD_SEALS, F_SEAL_SHRINK), s2 = ftruncate(mf, 100) == -1 && errno == EPERM; printf(", seals %d %d %d\n", s1, s2, fcntl(mf, F_GET_SEALS));
  for (int i = 0; i < 40; i++) { int t = memfd_create("t", 0); ftruncate(t, 16 << 20); char *z = mmap(0, 16 << 20, 3, MAP_SHARED, t, 0); memset(z, i, 16 << 20); close(t); munmap(z, 16 << 20); } printf("640 MB, by turns\n");
  int d0 = open("/tmp", O_RDONLY | O_DIRECTORY); chdir("/"); fchdir(d0); printf("fchdir %s", getcwd(b, 64)); DIR *d = opendir("/proc/self/fd"); struct dirent *de; int ds = dirfd(d), n = 0; while ((de = readdir(d))) if (de->d_name[0] != '.' && atoi(de->d_name) <= 2) n++; printf(", fds %d", n);
  FILE *f = fopen("/proc/self/maps", "r"); char l[400]; int here = 0; while (fgets(l, 400, f)) { unsigned long lo, hi; char pr[8]; sscanf(l, "%lx-%lx %4s", &lo, &hi, pr); if ((unsigned long)b >= lo && (unsigned long)b < hi) here = !strncmp(pr, "rw", 2); } printf(", maps %d, %s\n", here, realpath("/proc/self/exe", l) ? "exe" : "no exe");
  void *fa = mmap(0, 8192, 3, MAP_SHARED, (posix_fallocate(fd, 0, 3 * N), fd), 8192); printf("fallocate %d %ld\n", fa != MAP_FAILED, (long)lseek(fd, 0, SEEK_END));
  // a signal for one thread of another process
  int *a = mmap(0, 4096, 3, MAP_SHARED | MAP_ANONYMOUS, -1, 0); struct sigaction sa = { .sa_handler = hear }; int c = fork();
  if (!c) { sigaction(SIGUSR1, &sa, 0); pthread_t t; pthread_create(&t, 0, wait_for_it, a); pthread_join(t, 0); _exit(a[1] ? 9 : 1); }
  while (!a[0]) usleep(1000); printf("tgkill: there %ld, not of this process %ld", tg(c, a[0], 0), tg(getpid(), a[0], 0)); printf(", told %ld", tg(c, a[0], SIGUSR1)); waitpid(c, &st, 0); printf(", heard %d, gone %ld\n", WEXITSTATUS(st), tg(c, a[0], 0));
  // epoll: what came first is first; a hang-up is told to who asked for nothing
  int pp[4][2], ep = epoll_create1(0); struct epoll_event ev[4]; for (int i = 0; i < 4; i++) { pipe(pp[i]); add(ep, pp[i][0], i < 3 ? EPOLLIN : 0); }
  write(pp[2][1], "x", 1); write(pp[0][1], "x", 1); write(pp[1][1], "x", 1); int got = epoll_wait(ep, ev, 4, 0); printf("epoll: %d,", got); for (int i = 0; i < got; i++) for (int k = 0; k < 4; k++) if (ev[i].data.fd == pp[k][0]) printf(" %d", k);
  for (int i = 0; i < 3; i++) read(pp[i][0], b, 1); close(pp[3][1]); got = epoll_wait(ep, ev, 4, 0); printf(", hang-up %d %x\n", got, ev[0].events);
  return 0; }
