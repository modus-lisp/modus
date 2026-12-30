/* bus.c -- D-Bus clients that write the protocol's bytes themselves (net/x64-linux-bus.lisp; ../bus.py).
   bus talk: two programs, names, calls, files, signals, one that goes away.  bus bad N: a wrong thing.  bus noise SEED. */
#include <fcntl.h>
#include <poll.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <signal.h>
#include <unistd.h>
typedef unsigned char u8; typedef unsigned u32;
static u8 b[70000]; static int n;
static void pad(int k) { while (n % k) b[n++] = 0; }
static void w32(u32 v) { pad(4); memcpy(b + n, &v, 4); n += 4; }
static void str(const char *s) { w32(strlen(s)); strcpy((char *)b + n, s); n += strlen(s) + 1; }
static void sig(const char *s) { b[n++] = strlen(s); strcpy((char *)b + n, s); n += strlen(s) + 1; }
static void field(int k, const char *t, const char *s, u32 v) {
  if (!s && !v) return; pad(8); b[n++] = k; sig(t); if (*t == 'u') w32(v); else if (*t == 'g') sig(s); else str(s); }
static int door(const char *path) {
  int s = socket(AF_UNIX, SOCK_STREAM, 0); struct sockaddr_un a = {AF_UNIX}; strcpy(a.sun_path, path);
  if (connect(s, (void *)&a, sizeof a)) { perror("connect"); exit(1); } return s; }
static u32 serial = 1;
/* a message whose body is one or no string; a file with it if FD >= 0 */
static u32 msg(int s, int type, const char *dest, const char *path, const char *iface, const char *member, u32 reply, const char *arg, int fd) {
  u32 me = serial++, len; n = 0; b[n++] = 'l'; b[n++] = type; b[n++] = 0; b[n++] = 1; w32(arg ? 5 + strlen(arg) : 0); w32(me); w32(0);
  field(1, "o", path, 0); field(2, "s", iface, 0); field(3, "s", member, 0); if (type == 3) field(4, "s", "a.b.C", 0); field(5, "u", 0, reply); field(6, "s", dest, 0); field(7, "s", ":9.9", 0);
  field(8, "g", arg ? "s" : 0, 0); field(9, "u", 0, fd >= 0); len = n - 16; memcpy(b + 12, &len, 4); pad(8); if (arg) str(arg);
  struct iovec v = {b, n}; char c[64]; struct msghdr m = {0, 0, &v, 1};
  if (fd >= 0) { m.msg_control = c; m.msg_controllen = CMSG_SPACE(4); struct cmsghdr *h = CMSG_FIRSTHDR(&m); h->cmsg_level = SOL_SOCKET; h->cmsg_type = SCM_RIGHTS; h->cmsg_len = CMSG_LEN(4); memcpy(CMSG_DATA(h), &fd, 4); }
  sendmsg(s, &m, 0); return me; }
/* what comes: its fields and, if it is one, the string of its body */
static struct in { int type, fd; u32 serial, reply; char member[99], sender[99], err[99], arg[999]; } in;
static int all(int s, u8 *p, int k) { while (k) { struct iovec v = {p, k}; char c[64]; struct msghdr m = {0, 0, &v, 1, c, sizeof c}; struct pollfd f = {s, POLLIN}; if (poll(&f, 1, 3000) < 1) return 0;
    int r = recvmsg(s, &m, 0); if (r <= 0) return 0; struct cmsghdr *h = CMSG_FIRSTHDR(&m); if (h && h->cmsg_type == SCM_RIGHTS) memcpy(&in.fd, CMSG_DATA(h), 4); p += r; k -= r; } return 1; }
static int hear(int s) {
  static u8 r[70000]; memset(&in, 0, sizeof in); in.fd = -1; if (!all(s, r, 16)) return 0;
  u32 body = *(u32 *)(r + 4), f = *(u32 *)(r + 12); int h = 16 + f + 7 & ~7, at = 16; if (!all(s, r + 16, h + body - 16)) return 0;
  in.type = r[1]; in.serial = *(u32 *)(r + 8); char g = 0;
  while (at < 16 + f) { at = at + 7 & ~7; int k = r[at], t = r[at + 2]; at += 4; if (t == 'g') { if (r[at]) g = r[at + 1]; at += r[at] + 2; continue; } at = at + 3 & ~3; u32 v = *(u32 *)(r + at); at += 4;
    if (t == 'u') { if (k == 5) in.reply = v; continue; } char *to = k == 3 ? in.member : k == 7 ? in.sender : k == 4 ? in.err : 0; if (to) strncpy(to, (char *)r + at, 98); at += v + 1; }
  if (g == 's') strncpy(in.arg, (char *)r + h + 4, 998); else if (g == 'u') sprintf(in.arg, "%u", *(u32 *)(r + h)); return 1; }
static int until(int s, int type, const char *member) { while (hear(s)) if (in.type == type && (!member || !strcmp(in.member, member))) return 1; printf("NOT HEARD %d %s\n", type, member ? member : ""); return 0; }
static int answer(int s, u32 to) { while (hear(s)) if ((in.type == 2 || in.type == 3) && in.reply == to) return 1; printf("NO ANSWER\n"); return 0; }
static char me[99];
static int hello(const char *path) {
  int s = door(path); char t[200], u[20], *q = t + 1; sprintf(u, "%d", getuid()); *t = 0; q += sprintf(q, "AUTH EXTERNAL "); for (char *i = u; *i; i++) q += sprintf(q, "%02x", *i); q += sprintf(q, "\r\n"); write(s, t, q - t); int k = read(s, t, 199); if (k < 3 || memcmp(t, "OK ", 3)) printf("NO OK\n");
  write(s, "NEGOTIATE_UNIX_FD\r\nBEG", 22); write(s, "IN\r\n", 4); k = read(s, t, 199); if (k < 5 || memcmp(t, "AGREE", 5)) printf("NO AGREE\n");
  answer(s, msg(s, 1, "org.freedesktop.DBus", "/", "org.freedesktop.DBus", "Hello", 0, 0, -1)); strcpy(me, in.arg); return s; }
#define BUS "/run/modus/bus"
#define D "org.freedesktop.DBus"
static u32 bus(int s, const char *member, const char *arg) { return msg(s, 1, D, "/", D, member, 0, arg, -1); }
static void name(int s, const char *what) {                                 /* RequestName has a number after its string */
  u32 me = serial++, len; n = 0; memcpy(b, "l\1\0\1", 4); n = 4; w32((5 + strlen(what) + 3 & ~3) + 4); w32(me); w32(0);
  field(1, "o", "/", 0); field(3, "s", "RequestName", 0); field(6, "s", D, 0); field(8, "g", "su", 0); len = n - 16; memcpy(b + 12, &len, 4); pad(8); int at = n; str(what); while ((n - at) % 4) b[n++] = 0; w32(4); write(s, b, n); answer(s, me); }
static void talk(void) {
  int s = hello(BUS), i; char t[99] = ""; printf("I am %s\n", me); name(s, "a.b.Test"); printf("name: %s\n", in.arg);
  if (!fork()) {
    close(s); s = hello(BUS); name(s, "a.b.Test"); printf("the other's name: %s\n", in.arg);
    answer(s, bus(s, "AddMatch", "type='signal',sender='a.b.Test',arg0='two'"));
    int f = open("/tmp/f", O_RDWR | O_CREAT, 0600); write(f, "in a file", 9); lseek(f, 0, 0);
    answer(s, msg(s, 1, "a.b.Test", "/", "a.b", "Echo", 0, "say this", f)); printf("answer: %s from the right one: %d\n", in.arg, !strcmp(in.sender, ":9.9") ? 0 : in.sender[0] == ':');
    until(s, 4, "Told"); printf("signal: %s\n", in.arg);
    answer(s, bus(s, "GetNameOwner", "no.such")); printf("nobody: %s\n", in.err);
    answer(s, msg(s, 1, "no.such", "/", "a.b", "Echo", 0, 0, -1)); printf("nobody: %s\n", in.err);
    answer(s, bus(s, "AddMatch", "type='signal',member='NameOwnerChanged',arg0='a.b.Test'"));
    msg(s, 2, "a.b.Test", 0, 0, 0, 77, "I was not asked", -1);
    u32 q = msg(s, 1, "a.b.Test", "/", "a.b", "Die", 0, 0, -1); int e = 0, c = 0; while ((!e || !c) && hear(s)) { if (in.type == 3 && in.reply == q) e = printf("it went: %s\n", in.err); if (in.type == 4) c = printf("changed: %s\n", in.arg); }
    printf("talk over\n"); exit(0); }
  until(s, 1, "Echo"); read(in.fd, t, 98); printf("call: %s, %s\n", in.arg, t); char to[99]; strcpy(to, in.sender); msg(s, 2, to, 0, 0, 0, in.serial, "said", -1);
  msg(s, 4, 0, "/", "a.b", "Told", 0, "one", -1); msg(s, 4, 0, "/", "a.b", "Told", 0, "two", -1);
  while (hear(s) && in.type != 1) if (in.type == 2) printf("HEARD AN ANSWER TO NOTHING\n"); printf("asked to %s\n", in.member); close(s); wait(0); }
static void bad(int k) {
  int s, i; u8 z[64] = {0}; char t[99];
  if (k < 3) { s = door(BUS); if (k == 0) write(s, "AUTH EXTERNAL 30\r\n", 18); if (k == 1) write(s, "\0BEGIN\r\n", 8); if (k == 2) { memset(b, 'A', 5000); b[0] = 0; write(s, b, 5000); } }
  else { if (k == 3) { s = door(BUS); write(s, "\0AUTH EXTERNAL 30\r\nBEGIN\r\n", 26); read(s, t, 99); bus(s, "ListNames", 0); }
    else s = hello(BUS);
    if (k == 4) { memcpy(b, "B\1\0\1", 4); write(s, b, 64); }
    if (k == 5) { memcpy(b, "l\1\0\1\377\377\377\177\1\0\0\0\0\0\0\0", 16); write(s, b, 16); }
    if (k == 6) { memcpy(b, "l\1\0\1\0\0\0\0\1\0\0\0\0\0\0\0", 16); write(s, b, 16); }
    if (k == 7) { bus(s, "AddMatch", "x"); b[n - 6] = 200; b[4] = 6; write(s, b, n); }                         /* a string longer than its message */
    if (k == 8) { bus(s, "NameHasOwner", "\xff\xfe"); }
    if (k == 9) { bus(s, "Ping", 0); int at = 16; for (at = 16; at < n; at++) if (!memcmp(b + at, "Ping", 4)) break; b[4] = 0; field(9, "u", 0, 1); u32 len = n - 16; memcpy(b + 12, &len, 4); pad(8); write(s, b, n); } }
  for (i = 0; i < 200; i++) { struct pollfd p = {s, POLLIN}; if (poll(&p, 1, 2000) < 1) { printf("STILL THERE\n"); return; } if (read(s, b, 4096) <= 0) { printf("ended\n"); return; } }
  printf("STILL THERE\n"); }
static void noise(int seed) {
  srand(seed); int i, j; for (i = 0; i < 60; i++) { int s = hello(i % 7 ? BUS : "/run/dbus/system_bus_socket"); signal(13, (void *)1);
    for (j = 0; j < 12; j++) { const char *m[] = {"ListNames", "GetNameOwner", "AddMatch", "Introspect", "GetAll", "Notify", "OpenURI", "ReleaseName", "GetConnectionCredentials"};
      const char *d[] = {D, "org.freedesktop.Notifications", "org.freedesktop.portal.Desktop", me, 0}; int p[2]; int fd = rand() % 9 ? -1 : (pipe(p), p[0]);
      int z = dup(s), y = open("/dev/null", 1); dup2(y, s); msg(s, 1 + rand() % 4, d[rand() % 5], "/", rand() % 3 ? 0 : D, m[rand() % 9], rand() % 2, rand() % 3 ? me : 0, -1); dup2(z, s); close(z); close(y);
      int k = rand() % 4; while (k--) b[rand() % n] = rand(); if (rand() % 8 == 0) n = rand() % n;
      struct iovec v = {b, n}; char c[64]; struct msghdr mm = {0, 0, &v, 1}; if (fd >= 0) { mm.msg_control = c; mm.msg_controllen = CMSG_SPACE(4); struct cmsghdr *h = CMSG_FIRSTHDR(&mm); h->cmsg_level = SOL_SOCKET; h->cmsg_type = SCM_RIGHTS; h->cmsg_len = CMSG_LEN(4); memcpy(CMSG_DATA(h), &fd, 4); }
      sendmsg(s, &mm, 0); if (fd >= 0) { close(p[0]); close(p[1]); } }
    close(s); }
  printf("noise over\n"); }
int main(int c, char **v) { setvbuf(stdout, 0, _IOLBF, 0); if (!strcmp(v[1], "talk")) talk(); else if (!strcmp(v[1], "bad")) bad(atoi(v[2])); else noise(atoi(v[2])); return 0; }
