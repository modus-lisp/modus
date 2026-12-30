/* pty.c -- a terminal whose keys and screen a program has: ../linux.py has the same program say the same here and on Linux. */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <termios.h>
#include <unistd.h>
static int m; static char name[64];
/* all that comes within MS of the last, as text */
static void screen(const char *what, int ms) {
  char b[4096]; int n = 0, r; struct pollfd p = {m, POLLIN};
  while (n < 4000 && poll(&p, 1, ms) > 0) { r = read(m, b + n, 4000 - n); if (r <= 0) { if (r < 0) printf("[%s] ", strerror(errno)); break; } n += r; }
  printf("%s: |", what); for (int i = 0; i < n; i++) if (b[i] < 32 || b[i] == 127 || b[i] == 92) printf("<%d>", b[i]); else putchar(b[i]); printf("|\n"); fflush(stdout);
}
static void type(const char *s) { write(m, s, strlen(s)); }
static int open_one(void) { m = posix_openpt(O_RDWR | O_NOCTTY); int r = grantpt(m) | unlockpt(m); strcpy(name, ptsname(m)); return r; }
static pid_t child(void) {
  fflush(stdout); pid_t p = fork(); if (p) return p;
  setsid(); int s = open(name, O_RDWR); close(m); dup2(s, 0); dup2(s, 1); dup2(s, 2); if (s > 2) close(s); setbuf(stdout, 0); return 0;
}
static volatile int got[64]; static void on(int s) { got[s]++; }
int main(void) {
  int s, st; pid_t p; struct winsize w = {30, 100, 1000, 600}, z = {0}; struct termios t; struct stat a, b; char c[100];
  setenv("PS1", "$ ", 1);
  printf("open %d", open_one()); s = open(name, O_RDWR | O_NOCTTY); fstat(s, &a); stat(name, &b);
  printf(", a terminal %d %d, its name %d, its number %d %d\n", isatty(s), isatty(m), !strcmp(ttyname(s) ?: "", name), a.st_rdev == b.st_rdev, S_ISCHR(a.st_mode) && a.st_rdev >> 8 == 136);
  ioctl(m, TIOCSWINSZ, &w); ioctl(s, TIOCGWINSZ, &z); printf("size %d %d %d %d\n", z.ws_row, z.ws_col, z.ws_xpixel, z.ws_ypixel);
  write(s, "one\ntwo\n", 8); screen("written", 50);
  type("abX\177c\rnext"); screen("echoed", 50); st = read(s, c, 99); c[st < 0 ? 0 : st] = 0; printf("a line: %d %s", st, c);
  type("\r"); st = read(s, c, 3); printf("its beginning: %.*s", st, c); st = read(s, c, 99); printf(", the rest: %.*s", st, c); type("\4"); printf("end: %d\n", (int)read(s, c, 99)); screen("", 50);
  tcgetattr(s, &t); cfmakeraw(&t); tcsetattr(s, TCSANOW, &t); type("r\3w\r"); st = read(s, c, 99); printf("raw: %d %d %d %d %d\n", st, c[0], c[1], c[2], c[3]); write(s, "\n", 1); screen("no more than that", 50);
  struct pollfd q = {m, POLLIN | POLLOUT}; poll(&q, 1, 0); printf("ready %x", q.revents); close(s); poll(&q, 1, 100); printf(", none has it: %x, ", q.revents); screen("read", 50);
  s = open(name, O_RDWR | O_NOCTTY); q.revents = 0; poll(&q, 1, 0); printf("opened again: %x", q.revents); close(m); q.fd = s; poll(&q, 1, 100); printf(", the other end gone: %x, read %d, ", q.revents, (int)read(s, c, 9)); st = write(s, "x", 1); printf("write %d %s\n", st, strerror(errno)); close(s);
  /* the terminal of a session */
  open_one(); if (!(p = child())) {
    int o = open("/dev/tty", O_RDWR); printf("mine %d %d %d %d\n", o >= 0, tcgetsid(0) == getpid(), tcgetpgrp(0) == getpid(), tcgetpgrp(o) == getpgrp());
    signal(SIGINT, on); signal(SIGWINCH, on); signal(SIGQUIT, on); signal(SIGHUP, on); printf("ready\n"); while (!got[SIGINT]) pause(); printf("int\n"); while (!got[SIGQUIT]) pause(); printf("quit\n"); while (!got[SIGWINCH]) pause();
    ioctl(0, TIOCGWINSZ, &z); printf("size %d %d\n", z.ws_row, z.ws_col); while (!got[SIGHUP]) pause(); _exit(read(0, c, 9) + 5);
  }
  screen("child", 200); type("\3"); screen("^C", 100); type("\34"); screen("^ and backslash", 100); ioctl(m, TIOCSWINSZ, &w); screen("resized", 100); close(m); waitpid(p, &st, 0); printf("hung up: %x\n", st);
  /* one that has none */
  if (!(p = fork())) { setsid(); int o = open("/dev/tty", O_RDWR); printf("none: %d %s\n", o, strerror(errno)); fflush(stdout); _exit(0); } waitpid(p, 0, 0);
  /* a shell in it */
  open_one(); if (!(p = child())) { execl("/bin/busybox", "sh", "-i", NULL); _exit(9); }
  screen("shell", 300); type("echo $((6*7))\r"); screen("", 200); type("/bin/busybox sleep 9\r"); screen("", 200); type("\3"); screen("", 200); type("exit 3\r"); screen("", 200); waitpid(p, &st, 0); printf("ended %x\n", st);
  return 0;
}
