// sockets between processes: named, abstract, pairs, loopback; open files sent through them; timers that are files
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/timerfd.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>
#define E(x) ((x) < 0 ? -errno : 0)
static int un(struct sockaddr_un *a, const char *n) { memset(a, 0, sizeof *a); a->sun_family = AF_UNIX; strcpy(a->sun_path + (*n == '@'), n + (*n == '@')); return offsetof(struct sockaddr_un, sun_path) + strlen(n) + (*n != '@'); }
static int look(int fd) { struct pollfd p = {fd, POLLIN | POLLOUT | POLLRDHUP, 0}; poll(&p, 1, 0); return p.revents; }
static long pass(int s, const char *t, int n, int *fd, int k) {
  char c[CMSG_SPACE(16 * 4)] = {0}; struct iovec v = {(void *)t, n}; struct msghdr m = {0}; m.msg_iov = &v; m.msg_iovlen = 1; m.msg_control = c; m.msg_controllen = CMSG_SPACE(4 * k);
  struct cmsghdr *h = CMSG_FIRSTHDR(&m); h->cmsg_level = SOL_SOCKET; h->cmsg_type = SCM_RIGHTS; h->cmsg_len = CMSG_LEN(4 * k); memcpy(CMSG_DATA(h), fd, 4 * k); return sendmsg(s, &m, 0); }
static long take(int s, char *t, int n, int *fd, int room, int *got, int *fl, struct ucred *u) {
  char c[256]; struct iovec v = {t, n}; struct msghdr m = {0}; m.msg_iov = &v; m.msg_iovlen = 1; m.msg_control = c; m.msg_controllen = room; *got = 0;
  long r = recvmsg(s, &m, MSG_CMSG_CLOEXEC); *fl = m.msg_flags & (MSG_TRUNC | MSG_CTRUNC);
  for (struct cmsghdr *h = CMSG_FIRSTHDR(&m); r >= 0 && h; h = CMSG_NXTHDR(&m, h)) { if (h->cmsg_type == SCM_RIGHTS) { *got = (h->cmsg_len - CMSG_LEN(0)) / 4; memcpy(fd, CMSG_DATA(h), 4 * *got); } if (h->cmsg_type == SCM_CREDENTIALS && u) memcpy(u, CMSG_DATA(h), sizeof *u); } return r; }
static volatile int rings; static void ring(int s) { rings++; }
int main() {
  struct sockaddr_un a, b; struct sockaddr_in in, me; socklen_t l; char t[300], big[70000]; int st, p[2], fd[16], got, fl, on = 1; struct ucred u; setvbuf(stdout, 0, _IOLBF, 0); signal(SIGPIPE, SIG_IGN); alarm(40);
  // a name in the file system
  int n = un(&a, "/tmp/sock"), s = socket(AF_UNIX, SOCK_STREAM, 0), c = socket(AF_UNIX, SOCK_STREAM, 0); printf("new: %x, nobody: %d", look(s), E(connect(c, (void *)&a, n)));
  printf(", bind %d", E(bind(s, (void *)&a, n))); printf(", not listening %d", E(connect(c, (void *)&a, n))); int s2 = socket(AF_UNIX, SOCK_STREAM, 0); printf(", again %d, listen %d\n", E(bind(s2, (void *)&a, n)), E(listen(s, 5)));
  pid_t kid = fork(); if (!kid) { connect(c, (void *)&a, n); write(c, "hello", 5); int r = read(c, t, 100); t[r] = 0; l = sizeof b; getpeername(c, (void *)&b, &l); printf("client heard %s of %s, %d\n", t, b.sun_path, l == n); getsockopt(c, SOL_SOCKET, SO_PEERCRED, &u, (l = sizeof u, &l)); _exit(u.pid == getppid() ? 5 : 6); }
  close(c); l = sizeof b; int y = accept4(s, (void *)&b, &l, SOCK_CLOEXEC); printf("accepted, its name %d bytes, cloexec %d, ", l, fcntl(y, F_GETFD)); int r = read(y, t, 100); getsockopt(y, SOL_SOCKET, SO_PEERCRED, &u, (l = sizeof u, &l)); printf("%.*s, from %d %d\n", r, t, u.pid == kid, u.uid != getuid()); write(y, "HELLO", 5); wait(&st); r = read(y, t, 9);
  printf("client %d, then %d %x, write %d\n", WEXITSTATUS(st), r, look(y), E(write(y, "x", 1))); close(y);
  // many of them, from three processes
  for (int k = 0; k < 3; k++) if (!fork()) { for (int i = 0; i < 100; i++) { int c = socket(AF_UNIX, SOCK_STREAM, 0); while (connect(c, (void *)&a, n)) usleep(100); int v = k * 1000 + i, w; write(c, &v, 4); read(c, &w, 4); if (w != v + 1) _exit(1); close(c); } _exit(0); }
  long sum = 0; for (int i = 0; i < 300; i++) { int y = accept(s, 0, 0), v; read(y, &v, 4); sum += v++; write(y, &v, 4); close(y); } r = 0; while (wait(&st) > 0) r += st; printf("300 connections: %ld %d\n", sum, r);
  c = socket(AF_UNIX, SOCK_STREAM, 0); connect(c, (void *)&a, n); printf("waiting: %x, ", look(s)); close(s); printf("listener gone: %x %d", look(c), (int)read(c, t, 9)); printf(", name left: %d\n", E(connect(s2, (void *)&a, n))); close(c); unlink(a.sun_path);
  // no name in the file system
  n = un(&a, "@modus"); s = socket(AF_UNIX, SOCK_SEQPACKET | SOCK_NONBLOCK, 0); bind(s, (void *)&a, n); listen(s, 5); printf("abstract: accept %d", E(accept(s, 0, 0))); c = socket(AF_UNIX, SOCK_STREAM, 0); printf(", wrong type %d", E(connect(c, (void *)&a, n))); close(c);
  c = socket(AF_UNIX, SOCK_SEQPACKET, 0); printf(", connect %d, ", E(connect(c, (void *)&a, n))); y = accept(s, 0, 0); write(c, "packet one", 10); write(c, "two", 3); r = read(y, t, 6); printf("%.*s %d ", r, t, (int)recv(y, t, 2, MSG_TRUNC | MSG_PEEK)); r = read(y, t, 100); printf("%.*s\n", r, t); close(c); close(y); close(s);
  // open files through a pair
  socketpair(AF_UNIX, SOCK_STREAM, 0, p); int mf = memfd_create("shared", 0); ftruncate(mf, 8192); char *m = mmap(0, 8192, 3, MAP_SHARED, mf, 0); int q[2]; pipe(q);
  if (!(kid = fork())) { close(p[0]); close(q[0]); close(q[1]); usleep(20000); r = take(p[1], t, 2, fd, 200, &got, &fl, 0); char *z = mmap(0, 8192, 3, MAP_SHARED, fd[0], 0); strcpy(z + 4096, "from the child"); printf("child: %d bytes, %d files, cloexec %d", r, got, fcntl(fd[1], F_GETFD)); r = take(p[1], t, 9, fd + 4, 200, &got, &fl, 0); printf(", then %.*s, %d\n", r, t, got); write(fd[1], "through a pipe", 14); _exit(0); }
  int two[2] = {mf, q[1]}; printf("pass %ld", pass(p[0], "abcd", 4, two, 2)); write(p[0], "efgh", 4); printf(" bad %d\n", E(pass(p[0], "x", 1, (int[]){99}, 1))); close(mf); close(q[1]); r = read(q[0], t, 100); printf("%.*s, %s", r, t, m + 4096); wait(&st); r = read(q[0], t, 100); printf(", end %d, peer gone %x\n", r, look(p[0])); close(p[0]); close(p[1]); close(q[0]);
  // nobody takes them; too little room for them
  socketpair(AF_UNIX, SOCK_STREAM, 0, p); pipe(q); pass(p[0], "x", 1, q + 1, 1); close(q[1]); close(p[0]); struct pollfd pf = {q[0], POLLIN, 0}; printf("in a message: %d", poll(&pf, 1, 0)); close(p[1]); printf(", in none: %d %x\n", poll(&pf, 1, 0), pf.revents); close(q[0]);
  socketpair(AF_UNIX, SOCK_DGRAM, 0, p); pipe(q); pass(p[0], "three files", 11, (int[]){q[1], q[1], q[1]}, 3); close(q[1]); r = take(p[1], t, 5, fd, CMSG_SPACE(4), &got, &fl, 0); printf("cut: %d %d %x", r, got, fl); for (int i = 0; i < got; i++) close(fd[i]); printf(", pipe ends %d\n", (int)read(q[0], t, 1));
  setsockopt(p[1], SOL_SOCKET, SO_PASSCRED, &on, 4); write(p[0], "", 0); write(p[0], "me", 2); memset(&u, 1, sizeof u); r = take(p[1], t, 9, fd, 200, &got, &fl, &u); printf("empty %d, by %d %d", r, u.pid == getpid(), u.uid != getuid()); r = read(p[1], t, 9); printf(", %.*s, ready %x\n", r, t, look(p[1])); close(p[0]); printf("datagram's end gone: %x %d\n", look(p[1]) & ~POLLERR, E(write(p[1], "x", 1))); close(p[1]);
  // datagrams by name
  s = socket(AF_UNIX, SOCK_DGRAM, 0); c = socket(AF_UNIX, SOCK_DGRAM, 0); n = un(&a, "/tmp/in"); bind(s, (void *)&a, n); int nb = un(&b, "/tmp/out"); bind(c, (void *)&b, nb); printf("sendto %d ", (int)sendto(c, "mail", 4, 0, (void *)&a, n)); memset(&b, 0, sizeof b); l = sizeof b; r = recvfrom(s, t, 9, 0, (void *)&b, &l); printf("%.*s from %s %d\n", r, t, b.sun_path, l); close(s); close(c); unlink("/tmp/in"); unlink("/tmp/out");
  // loopback
  s = socket(AF_INET, SOCK_STREAM, 0); memset(&in, 0, sizeof in); in.sin_family = AF_INET; in.sin_addr.s_addr = htonl(INADDR_LOOPBACK); setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &on, 4); bind(s, (void *)&in, sizeof in); listen(s, 5); l = sizeof in; getsockname(s, (void *)&in, &l); printf("port %d", ntohs(in.sin_port) > 1024);
  if (!fork()) { c = socket(AF_INET, SOCK_STREAM, 0); connect(c, (void *)&in, sizeof in); for (int i = 0; i < 100; i++) { memset(big, i, sizeof big); for (int o = 0; o < sizeof big;) o += write(c, big + o, sizeof big - o); } shutdown(c, SHUT_WR); r = read(c, t, 9); printf("client: %.*s after its end, write %d\n", r, t, E(write(c, "x", 1))); _exit(0); }
  l = sizeof me; y = accept(s, (void *)&me, &l); struct sockaddr_in w; l = sizeof w; getsockname(y, (void *)&w, &l); printf(", from %s, at its port %d\n", inet_ntoa(me.sin_addr), w.sin_port == in.sin_port); long bytes = 0, bad = 0; while ((r = recv(y, big, sizeof big, MSG_WAITALL)) > 0) { for (int i = 0; i < r; i++) bad += big[i] != (bytes + i) / (long)sizeof big; bytes += r; }
  printf("%ld bytes, %ld bad, half closed %x\n", bytes, bad, look(y)); write(y, "thanks", 6); wait(0); close(y); close(s); c = socket(AF_INET, SOCK_STREAM, 0); printf("closed again: %d\n", E(connect(c, (void *)&in, sizeof in))); close(c);
  s = socket(AF_INET, SOCK_DGRAM, 0); in.sin_port = 0; bind(s, (void *)&in, sizeof in); l = sizeof in; getsockname(s, (void *)&in, &l); c = socket(AF_INET, SOCK_DGRAM, 0); connect(c, (void *)&in, sizeof in); send(c, "udp", 3, 0); l = sizeof me; r = recvfrom(s, t, 9, 0, (void *)&me, &l); sendto(s, "back", 4, 0, (void *)&me, l); write(1, t, r); r = read(c, t, 9); printf(" %.*s\n", r, t); close(s); close(c);
  // edges: ready again once there is room
  socketpair(AF_UNIX, SOCK_STREAM | SOCK_NONBLOCK, 0, p); int ep = epoll_create1(0); struct epoll_event ev = {EPOLLOUT | EPOLLET, {.fd = 1}}, out[4]; epoll_ctl(ep, EPOLL_CTL_ADD, p[0], &ev); printf("edge %d", epoll_wait(ep, out, 4, 0)); while (write(p[0], big, 4096) > 0); printf(", full %d %d", errno, epoll_wait(ep, out, 4, 0)); while (read(p[1], big, sizeof big) > 0); printf(", again %d", epoll_wait(ep, out, 4, 1000)); printf(", no news %d\n", epoll_wait(ep, out, 4, 0)); close(p[0]); close(p[1]);
  // timers
  int tf = timerfd_create(CLOCK_MONOTONIC, TFD_NONBLOCK); struct itimerspec ts = {{0, 20000000}, {0, 30000000}}, old; long v = 0; ev.events = EPOLLIN; epoll_ctl(ep, EPOLL_CTL_ADD, tf, &ev); printf("timer: %d", E(read(tf, &v, 8))); timerfd_settime(tf, 0, &ts, 0); struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0); printf(", heard %d", (int)0 + (r = epoll_wait(ep, out, 4, 5000))); clock_gettime(CLOCK_MONOTONIC, &t1); long ms = (t1.tv_sec - t0.tv_sec) * 1000 + (t1.tv_nsec - t0.tv_nsec) / 1000000; r = read(tf, &v, 8); printf(" %d %d %d", r, v >= 1, ms >= 29);
  usleep(100000); r = read(tf, &v, 8); printf(", some later %d", v >= 3); memset(&ts, 0, sizeof ts); timerfd_settime(tf, 0, &ts, &old); printf(", was every %ld ms, off %d\n", old.it_interval.tv_nsec / 1000000, epoll_wait(ep, out, 4, 60));
  // flags nobody knows, counts taken one by one
  printf("odd flags: %d %d", E(memfd_create("x", ~0)), E(eventfd(0, ~0))); int ef = eventfd(2, EFD_SEMAPHORE | EFD_NONBLOCK); for (int i = 0; i < 3; i++) { v = 0; r = E(read(ef, &v, 8)); printf(", %ld %d", v, r); } printf("\n");
  // alarms
  signal(SIGALRM, ring); struct itimerval it = {{0, 10000}, {0, 10000}}, was; printf("alarm: %d left", alarm(0) > 20); setitimer(ITIMER_REAL, &it, 0); while (rings < 5) pause(); memset(&it, 0, sizeof it); setitimer(ITIMER_REAL, &it, &was); printf(", 5 rang, every %ld us", (long)was.it_interval.tv_usec); if (!fork()) { alarm(1); signal(SIGALRM, SIG_DFL); for (;;); } wait(&st); printf(", a child ended by %d\n", WTERMSIG(st));
  printf("sockets done\n");
}
