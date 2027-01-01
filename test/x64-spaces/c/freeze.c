/* freeze.c -- three processes and some threads that hand a number round, by a pipe, a socket, a futex in shared memory and a
   condition, and work it over with what lies in each kind of memory: the line at the end is the same whenever they were
   frozen meanwhile, and however often (net/x64-linux-freeze.lisp; ../freeze.py). */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/futex.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <sys/timerfd.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
typedef uint64_t u; static u mix(u a, u b) { a ^= b + 0x9E3779B97F4A7C15ull + (a << 6) + (a >> 2); return a * 0xBF58476D1CE4E5B9ull; }
#define PAGES 3000
static u *heap, *shared, *hidden, *copy; static int up[2], down[2], pair[2], memfd; static volatile int hits; static u bias = 77;
static void hit(int s) { hits++; }
static u work(u x) {                                         /* reads and writes a few pages of each kind */
  for (int i = 0; i < 40; i++) { u *p = heap + 512 * (x % PAGES); x = mix(x, p[i]); if (i % 3 == 0) p[i + 8] ^= x; }
  u *s = shared + 512 * (1 + x % 63); s[3] += x; x = mix(x, s[3]); u *c = copy + 512 * (x % 64); x = mix(x, c[5]); if (x & 1) c[5] = x;
  if (x % 7 == 0) { mprotect(hidden, 8192, PROT_READ | PROT_WRITE); hidden[1 + x % 900] += x; x = mix(x, hidden[1 + x % 900]); mprotect(hidden, 8192, PROT_NONE); }
  return mix(x, bias);
}
static pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER; static pthread_cond_t c = PTHREAD_COND_INITIALIZER; static u in, out; static int full, done;
static void *helper(void *a) {
  static __thread u own; own = (u)(long)a; double d = 1.0;
  for (;;) { pthread_mutex_lock(&m); while (full != 1) pthread_cond_wait(&c, &m); if (done) { pthread_mutex_unlock(&m); return (void *)(own + (u)(d * 1e6)); }
    own = mix(own, in); d = d * 1.0000001 + 1e-9; out = mix(work(in), own); full = 2; pthread_cond_broadcast(&c); pthread_mutex_unlock(&m); }
}
static void *sleeper(void *a) { for (;;) pause(); }
static void futex_wait(int *p, int v) { syscall(SYS_futex, p, FUTEX_WAIT, v, 0, 0, 0); }
static void second(void) {                                   /* pipe to shared futex */
  int *f = (int *)shared; u x; while (read(up[0], &x, 8) == 8) { shared[1] = work(x); __atomic_store_n(f, 1, 5); syscall(SYS_futex, f, FUTEX_WAKE, 1, 0, 0, 0); } _exit(3);
}
static void third(void) {                                    /* socket to socket, by epoll */
  int ep = epoll_create1(0); struct epoll_event e = {EPOLLIN, {.fd = pair[1]}}; epoll_ctl(ep, EPOLL_CTL_ADD, pair[1], &e); u x;
  for (;;) { if (epoll_wait(ep, &e, 1, 60000) != 1) continue; if (read(pair[1], &x, 8) != 8) _exit(4); x = work(x); write(pair[1], &x, 8); }
}
int main(int argc, char **argv) {
  int rounds = atoi(argv[1]); u x = 1; long page = 4096;
  heap = mmap(0, PAGES * page, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); for (int i = 0; i < PAGES * 512; i++) heap[i] = (i / 512) % 5 ? mix(i, 5) : 0;
  shared = mmap(0, 64 * page, 3, MAP_SHARED | MAP_ANONYMOUS, -1, 0); hidden = mmap(0, 8192, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); hidden[7] = 99; mprotect(hidden, 8192, PROT_NONE);
  memfd = memfd_create("m", 0); ftruncate(memfd, 64 * page); for (int i = 0; i < 64; i++) { u v = mix(i, 9); pwrite(memfd, &v, 8, i * page + 40); }
  copy = mmap(0, 64 * page, 3, MAP_PRIVATE, memfd, 0); for (int i = 0; i < 64; i += 3) copy[512 * i + 5] ^= 1;
  char *mine = mmap(0, page, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); *mine = 1; madvise(mine, page, MADV_WIPEONFORK);
  pipe(up); pipe(down); socketpair(AF_UNIX, SOCK_STREAM, 0, pair); signal(SIGALRM, hit);
  pid_t a = fork(); if (!a) { close(up[1]); close(pair[0]); second(); } pid_t b = fork(); if (!b) { close(up[1]); close(pair[0]); third(); }
  pthread_t t, s; pthread_create(&t, 0, helper, (void *)5); pthread_create(&s, 0, sleeper, 0);
  int tick = timerfd_create(CLOCK_MONOTONIC, 0); struct itimerspec every = {{0, 2000000}, {0, 2000000}}; timerfd_settime(tick, 0, &every, 0);
  int file = open("/tmp/log", O_RDWR | O_CREAT | O_APPEND, 0600); struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0); int back = 0;
  puts("ready"); fflush(stdout);
  for (int i = 0; i < rounds; i++) {
    u v; read(tick, &v, 8); int *f = (int *)shared;
    write(up[1], &x, 8); while (!__atomic_load_n(f, 5)) futex_wait(f, 0); __atomic_store_n(f, 0, 5); x = mix(x, shared[1]);
    write(pair[0], &x, 8); read(pair[0], &x, 8);
    pthread_mutex_lock(&m); in = x; full = 1; pthread_cond_broadcast(&c); while (full != 2) pthread_cond_wait(&c, &m); x = out; full = 0; pthread_mutex_unlock(&m);
    if (i % 50 == 0) { write(file, &x, 8); pread(memfd, &v, 8, page * (x % 64) + 40); x = mix(x, v); v = x; pwrite(memfd, &v, 8, page * (x % 64) + 2048); }
    if (i % 100 == 99) { raise(SIGALRM); pid_t k = fork(); if (!k) _exit(work(x) & 127); int st; waitpid(k, &st, 0); x = mix(x, WEXITSTATUS(st));      /* a child gets what this one is owed, too */
      madvise(heap + 512 * (x % PAGES), page, MADV_DONTNEED); }
    if (i == rounds * 3 / 4) { u *to = mremap(heap, PAGES * page, (PAGES + 100) * page, MREMAP_MAYMOVE); if (to != MAP_FAILED) heap = to; }
    if (i & 1) syscall(SYS_clock_gettime, CLOCK_MONOTONIC, &t0);      /* asked, or read from the page: one clock */
    clock_gettime(CLOCK_MONOTONIC, &t1); if (t1.tv_sec < t0.tv_sec || (t1.tv_sec == t0.tv_sec && t1.tv_nsec < t0.tv_nsec)) back++; t0 = t1;
  }
  pthread_mutex_lock(&m); done = 1; full = 1; pthread_cond_broadcast(&c); pthread_mutex_unlock(&m); void *r; pthread_join(t, &r); x = mix(x, (u)r);
  for (int i = 0; i < PAGES * 512; i++) x = mix(x, heap[i]); lseek(file, 0, SEEK_SET); u v; int n = 0; while (read(file, &v, 8) == 8) { x = mix(x, v); n++; }
  close(up[1]); close(pair[0]); int st, st2; waitpid(a, &st, 0); waitpid(b, &st2, 0);
  printf("sum %016lx, %d signals, %d lines, children %d %d, the clock went back %d\n", x, hits, n, WEXITSTATUS(st), WEXITSTATUS(st2), back); printf("only the first has %d\n", *mine); return 0;
}
