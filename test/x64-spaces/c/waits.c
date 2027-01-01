/* waits.c -- hundreds of threads that wait, each for something of its own (net/x64-linux.lisp, LX-NEWS; ../linux.py):
   every line is what Linux prints. */
#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/socket.h>
#include <sys/timerfd.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#define N 300
static int ev[N], back; static long ms(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1000 + t.tv_nsec / 1000000; }
static int watch(int ep, int fd, int how) { struct epoll_event e = {how, {.fd = fd}}; return epoll_ctl(ep, EPOLL_CTL_ADD, fd, &e); }
static int one(int ep, int t) { struct epoll_event e; int n = epoll_wait(ep, &e, 1, t); return n == 1 ? e.data.fd : -1; }
static void *own(void *a) {                                  /* an epoll that watches an epoll that watches its event */
  long i = (long)a; int in = epoll_create1(0), out = epoll_create1(0); uint64_t v = 0; watch(in, ev[i], EPOLLIN); watch(out, in, EPOLLIN);
  long sum = 0; for (int k = 0; k < 3; k++) { if (one(out, -1) != in || one(in, 0) != ev[i]) sum += 1000000; read(ev[i], &v, 8); sum += v; v = 1; write(back, &v, 8); }
  close(in); close(out); return (void *)sum;
}
static void *slow(void *a) { int ep = epoll_create1(0); watch(ep, ev[0], EPOLLIN); long t = ms(); int r = one(ep, 20 + (long)a); t = ms() - t; return (void *)(long)(r == -1 && t >= 19 + (long)a && t < 1000); }
static int P[4]; static void *later(void *a) { usleep(20000); if (a) { struct itimerspec t = {{0, 0}, {0, 10000000}}; timerfd_settime(P[1], 0, &t, 0); } else watch(P[0], P[2], EPOLLIN); return 0; }
static void *sig(void *a) { sigset_t s; sigemptyset(&s); sigaddset(&s, SIGUSR2); long r; do r = sigwaitinfo(&s, 0); while (r == -1 && errno == EINTR); return (void *)r; }
int main(void) {
  pthread_t t[N]; void *r; long sum = 0; uint64_t v; pthread_attr_t at; pthread_attr_init(&at); pthread_attr_setstacksize(&at, 65536);
  back = eventfd(0, EFD_SEMAPHORE); for (long i = 0; i < N; i++) { ev[i] = eventfd(0, 0); pthread_create(&t[i], &at, own, (void *)i); }
  for (int k = 0; k < 3; k++) { for (int i = 0; i < N; i++) { v = i + 1; write(ev[(i * 7) % N], &v, 8); } for (int i = 0; i < N; i++) read(back, &v, 8); }
  for (int i = 0; i < N; i++) { pthread_join(t[i], &r); sum += (long)r; } printf("each woken for its own %ld\n", sum);
  sum = 0; for (long i = 0; i < 100; i++) pthread_create(&t[i], &at, slow, (void *)i); for (int i = 0; i < 100; i++) { pthread_join(t[i], &r); sum += (long)r; } printf("each in time %ld\n", sum);
  int ep = epoll_create1(0), ep2 = epoll_create1(0), tf = timerfd_create(CLOCK_MONOTONIC, 0); struct itimerspec it = {{0, 3000000}, {0, 3000000}}; watch(ep, tf, EPOLLIN); watch(ep2, ep, EPOLLIN);
  timerfd_settime(tf, 0, &it, 0); long t0 = ms(), rung = 0, turns = 0; while (rung < 50) { one(ep2, -1); read(tf, &v, 8); rung += v; turns++; } t0 = ms() - t0; printf("fifty rings in their time %d, not all at once %d\n", t0 >= 146 && t0 < 1000, turns > 5);
  it.it_interval.tv_nsec = 5000000; timerfd_settime(tf, 0, &it, 0); struct epoll_event e = {EPOLLIN | EPOLLET, {.fd = tf}}; epoll_ctl(ep, EPOLL_CTL_MOD, tf, &e); int edges = 0; for (int i = 0; i < 5; i++) edges += one(ep, 500) == tf; printf("unread, told of once %d\n", edges);
  P[0] = epoll_create1(0); P[1] = timerfd_create(CLOCK_MONOTONIC, 0); watch(P[0], P[1], EPOLLIN); pthread_create(t, 0, later, (void *)1); printf("a timer set meanwhile %d", one(P[0], -1) == P[1]); pthread_join(*t, 0); read(P[1], &v, 8);
  P[2] = eventfd(3, 0); pthread_create(t, 0, later, 0); printf(", a watch added meanwhile %d\n", one(P[0], -1) == P[2]); pthread_join(*t, 0);
  sigset_t s; sigemptyset(&s); sigaddset(&s, SIGUSR2); sigprocmask(SIG_BLOCK, &s, 0); for (int i = 0; i < 20; i++) pthread_create(&t[i], &at, sig, 0); usleep(20000);
  sum = 0; for (int i = 0; i < 20; i++) { kill(getpid(), SIGUSR2); usleep(1000); } for (int i = 0; i < 20; i++) pthread_kill(t[i], SIGUSR2); for (int i = 0; i < 20; i++) { pthread_join(t[i], &r); sum += (long)r == SIGUSR2; } printf("signals waited for %ld\n", sum);
  int q[2], b[2]; pipe(q); socketpair(AF_UNIX, SOCK_STREAM, 0, b); int k = fork();
  if (!k) { char c = 0; read(q[0], &c, 1); write(b[1], &c, 1); struct timespec z = {0, 30000000}; nanosleep(&z, 0); _exit(c); }
  usleep(20000); kill(k, SIGSTOP); int st; waitpid(k, &st, WUNTRACED); write(q[1], "s", 1); usleep(50000); char c = 0; int early = recv(b[0], &c, 1, MSG_DONTWAIT); kill(k, SIGCONT); recv(b[0], &c, 1, 0); waitpid(k, &st, 0);
  printf("stopped %d, then on %c %c\n", early, c, WEXITSTATUS(st));
  int full = 0; char big[4096] = {0}; for (;;) { int n = send(b[0], big, sizeof big, MSG_DONTWAIT); if (n < 0) break; full = 1; } struct epoll_event o = {EPOLLOUT, {.fd = b[0]}}; int eo = epoll_create1(0); epoll_ctl(eo, EPOLL_CTL_ADD, b[0], &o);
  int before = one(eo, 0); if (!fork()) { usleep(20000); long n = 0, m; while ((m = recv(b[1], big, sizeof big, MSG_DONTWAIT)) > 0) n += m; usleep(300000); _exit(0); } t0 = ms(); int after = one(eo, 2000); printf("room again %d %d %d %d\n", full, before, after == b[0], ms() - t0 < 250); wait(0);
  return 0;
}
