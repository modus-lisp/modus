/* wayland.c -- a Wayland client that writes the protocol's bytes itself (net/x64-linux-wayland.lisp; ../wayland.py).
   draw: a window of 64 x 48, whose pixels are X + 256 Y; prints the keys and presses it is told of.
   view: the 16 x 12 pixels of it at 16, 8, shown through a viewport at 64 x 48.
   hold: locks the pointer, prints how far it goes, and asks again at once when it is taken away.
   size: asks to be moved, pulled, maximized and made small again; prints each size it is told, with the states.
   slow: takes 0.7 s to draw itself in the size it is told.
   bad N: a rule broken, the Nth; prints the error it is told, if any, and that the connection ended.
   noise SEED: 300 connections that say nonsense, some of it nearly right. */
#define _GNU_SOURCE
#include <errno.h>
#include <poll.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>
typedef unsigned u32;
static int s, fd_in = -1; static u32 in[16384]; static int have, used;
static int dial(void) {
  struct sockaddr_un a = {AF_UNIX, "/run/modus/wayland-0"}; s = socket(AF_UNIX, SOCK_STREAM, 0); have = used = 0;
  if (connect(s, (void *)&a, sizeof a)) { perror("connect"); exit(1); } return s;
}
static int raw(const void *p, int n, int fd) {
  struct iovec v = {(void *)p, n}; char c[CMSG_SPACE(4)] = {0}; struct msghdr m = {0, 0, &v, 1};
  if (fd >= 0) { m.msg_control = c; m.msg_controllen = sizeof c; struct cmsghdr *h = CMSG_FIRSTHDR(&m); h->cmsg_level = SOL_SOCKET; h->cmsg_type = SCM_RIGHTS; h->cmsg_len = CMSG_LEN(4); memcpy(CMSG_DATA(h), &fd, 4); }
  return sendmsg(s, &m, MSG_NOSIGNAL);
}
static int say(u32 id, u32 op, int n, const u32 *a, int fd) { u32 b[64] = {id, op | (8 + 4 * n) << 16}; memcpy(b + 2, a, 4 * n); return raw(b, 8 + 4 * n, fd); }
#define SAY(id, op, ...) ({ u32 a[] = {0, ##__VA_ARGS__}; say(id, op, sizeof a / 4 - 1, a + 1, -1); })
/* the next event into in, or 0 at the end, or -1 after MS */
static int hear(int ms) {
  memmove(in, (char *)in + used, have -= used); used = 0;
  for (;;) {
    if (have >= 8 && have >= (int)(in[1] >> 16)) { used = in[1] >> 16; return used; }
    struct pollfd p = {s, POLLIN}; if (poll(&p, 1, ms) <= 0) return -1;
    char c[CMSG_SPACE(16)]; struct iovec v = {(char *)in + have, sizeof in - have}; struct msghdr m = {0, 0, &v, 1, c, sizeof c}; int n = recvmsg(s, &m, 0);
    for (struct cmsghdr *h = CMSG_FIRSTHDR(&m); h; h = CMSG_NXTHDR(&m, h)) { if (fd_in >= 0) close(fd_in); fd_in = *(int *)CMSG_DATA(h); }
    if (n <= 0) { used = 0; return 0; } have += n;
  }
}
static void bind_to(u32 name, const char *what, u32 ver, u32 id) {
  u32 a[16] = {name, strlen(what) + 1}; strcpy((char *)(a + 2), what); int n = 2 + (strlen(what) + 4) / 4; a[n] = ver; a[n + 1] = id; say(2, 0, n + 2, a, -1);
}
static int pool(int id, int size) { int f = memfd_create("p", 0); ftruncate(f, size); u32 a[] = {id, size}; say(4, 0, 2, a, f); return f; }
/* 2 registry, 3 compositor, 4 shm, 5 wm_base, 6 seat, 7 keyboard, 8 pointer, 10 surface, 11 xdg_surface, 12 toplevel */
static void begin(void) {
  dial(); SAY(1, 1, 2); bind_to(1, "wl_compositor", 4, 3); bind_to(3, "wl_shm", 1, 4); bind_to(7, "xdg_wm_base", 1, 5); bind_to(5, "wl_seat", 5, 6);
  SAY(6, 1, 7); SAY(6, 0, 8); SAY(3, 0, 10); SAY(5, 2, 11, 10); SAY(11, 1, 12); SAY(10, 6);
}
/* the first configure answered: a buffer of 64 x 48, X + 256 Y, on the surface, and a viewport, 41, for it */
static void through(void) {
  int r; while ((r = hear(4000)) > 0 && !(in[0] == 11 && (in[1] & 0xffff) == 0)); SAY(11, 4, in[2]);
  int f = pool(20, 64 * 48 * 4); u32 *p = mmap(0, 64 * 48 * 4, 3, MAP_SHARED, f, 0); close(f); for (int i = 0; i < 64 * 48; i++) p[i] = i % 64 + 256 * (i / 64);
  SAY(20, 0, 21, 0, 64, 48, 256, 1); SAY(10, 1, 21, 0, 0); SAY(10, 2, 0, 0, 64, 48); bind_to(9, "wp_viewporter", 1, 40); SAY(40, 1, 41, 10);
}
static int ends(void) {
  int r, said = 0;
  while ((r = hear(3000)) > 0) if (in[0] == 1 && (in[1] & 0xffff) == 0) { printf("%s: ", (char *)(in + 5)); said = 1; }
  close(s); return r == 0 ? said : -1;
}
/* the request OP of ID with a string, and a file if FD >= 0 */
static void ask(u32 id, u32 op, const char *t, int fd) { u32 a[32] = {strlen(t) + 1}; strcpy((char *)(a + 1), t); say(id, op, 1 + (strlen(t) + 4) / 4, a, fd); }
static int paste(u32 offer, const char *kind) { int p[2]; pipe(p); ask(offer, 1, kind, p[1]); close(p[1]); return p[0]; }
static void show(const char *what, int f) { char t[200]; int n = 0, r; while (n < 199 && (r = read(f, t + n, 199 - n)) > 0) n += r; t[n] = 0; close(f); printf("%s: %s.\n", what, t); }
/* 50 data device manager, 51 device, 52 source.  WAIT: only looks, and that late */
static void clip(int wait) {
  begin(); bind_to(6, "wl_data_device_manager", 3, 50); SAY(50, 1, 51, 6); int f = pool(20, 64 * 48 * 4), r, own = -1, told = 0, stage = 0, given = 0; close(f); SAY(20, 0, 21, 0, 64, 48, 256, 1); u32 offer = 0;
  while ((r = hear(4000)) > 0) {
    u32 op = in[1] & 0xffff;
    if (in[0] == 11 && op == 0) { SAY(11, 4, in[2]); SAY(10, 1, 21, 0, 0); SAY(10, 2, 0, 0, 64, 48); SAY(10, 6); }
    if (in[0] == 7 && op == 3 && in[5]) stage |= 1;
    if (in[0] == 51 && op == 0 && in[2] != 0xff000000 + given++) printf("A NUMBER OUT OF TURN\n");
    if (in[0] == 51 && op == 5) { offer = in[2]; if (!offer) printf("nothing to paste\n"); else if (stage & 2) { if (own < 0) own = paste(offer, "x/own"); } }
    if (in[0] == 52 && op == 1) { char *k = (char *)(in + 3); if (!strcmp(k, "x/own")) write(fd_in, "own bytes", 9); else write(fd_in, "from the program", 16); close(fd_in); fd_in = -1; told++; if (told == 2) { show("its own kind", own); SAY(1, 0, 60); } }
    if (in[0] == 52 && op == 2) printf("cancelled\n");
    if (in[0] == 60) { usleep(300000); return; }
    if ((stage & 3) == 1 && offer) {
      stage |= 2; if (wait) usleep(3300000);
      int f = paste(offer, "text/plain;charset=utf-8"); show("pasted", f); if (wait) return;
      SAY(50, 0, 52); ask(52, 0, "text/plain;charset=utf-8", -1); ask(52, 0, "x/own", -1); SAY(51, 1, 52, 1);
    } } }
/* 53 pointer constraints, 54 relative pointer manager, 55 output manager, 56 a lock, 57 the relative pointer, 58 the next lock */
static void hold(void) {
  begin(); bind_to(10, "zwp_pointer_constraints_v1", 1, 53); bind_to(11, "zwp_relative_pointer_manager_v1", 1, 54); bind_to(12, "zxdg_output_manager_v1", 3, 55); bind_to(4, "wl_output", 3, 59);
  SAY(55, 1, 60, 59); SAY(53, 1, 56, 10, 8, 0, 2); SAY(54, 1, 57, 8); int f = pool(20, 64 * 48 * 4), r, times = 0; close(f); SAY(20, 0, 21, 0, 64, 48, 256, 1);
  while ((r = hear(2500)) > 0) {
    u32 op = in[1] & 0xffff;
    if (in[0] == 11 && op == 0) { SAY(11, 4, in[2]); SAY(10, 1, 21, 0, 0); SAY(10, 2, 0, 0, 64, 48); SAY(10, 6); }
    if (in[0] == 60 && op == 1) printf("a screen of %d %d\n", in[2], in[3]);
    if (in[0] == 56 || in[0] == 58) { printf(op ? "unlocked\n" : "locked\n"); if (op && times == 1) { SAY(56, 0); SAY(53, 1, 58, 10, 8, 0, 2); ask(12, 2, "again", -1); } else if (!op && ++times == 2) { SAY(58, 0); SAY(1, 0, 61); } }
    if (in[0] == 57) printf("by %d %d\n", (int)in[4] >> 8, (int)in[5] >> 8);
    if (in[0] == 8 && op == 2) printf("to %d %d\n", (int)in[3] >> 8, (int)in[4] >> 8);
    if (in[0] == 8 && op == 3) printf("button %d\n", in[5]);
    if (in[0] == 61) return;
  }
  printf("NO MORE CAME\n");
}
/* 53 the manager of frames in KDE's words, 54 the frame: always the desk's */
static void frame(void) {
  int r; begin(); bind_to(13, "org_kde_kwin_server_decoration_manager", 1, 53); SAY(53, 0, 54, 10); SAY(54, 1, 1); SAY(54, 0); SAY(1, 0, 61);
  while ((r = hear(2500)) > 0) { if (in[0] == 53 || in[0] == 54) printf("%d says %d\n", in[0], in[2]); if (in[0] == 61) { printf("framed\n"); return; } }
  printf("NO MORE CAME\n");
}
static void size(void) {
  begin(); int f = pool(20, 64 * 48 * 4), r, times = 0; close(f); SAY(20, 0, 21, 0, 64, 48, 256, 1);
  while ((r = hear(2500)) > 0) {
    u32 op = in[1] & 0xffff;
    if (in[0] == 12 && op == 0) { printf("%d %d as", in[2], in[3]); for (u32 i = 0; i < in[4] / 4; i++) printf(" %d", in[5 + i]); printf(";\n"); }
    if (in[0] == 61) return;
    if (in[0] == 11 && op == 0) {
      SAY(11, 4, in[2]); if (times) SAY(10, 6);              /* seen, and drawn as it was */
      switch (times++) {
        case 0: SAY(10, 1, 21, 0, 0); SAY(10, 2, 0, 0, 64, 48); SAY(10, 6); SAY(12, 5, 6, 1); break;
        case 2: SAY(12, 6, 6, 1, 3); SAY(12, 6, 6, 1, 9); SAY(12, 9); break;      /* top and bottom at once is no edge */
        case 4: SAY(12, 10); break;
        case 5: SAY(1, 0, 61); break;
      } } }
  printf("NO MORE CAME\n");
}
static void slow(void) {
  begin(); int f = pool(20, 100 * 50 * 4), r, times = 0; close(f); SAY(20, 0, 21, 0, 64, 48, 256, 1); SAY(20, 0, 22, 0, 100, 50, 400, 1);
  while ((r = hear(1500)) > 0) {
    u32 op = in[1] & 0xffff;
    if (in[0] == 12 && op == 0) { printf("%d %d as", in[2], in[3]); for (u32 i = 0; i < in[4] / 4; i++) printf(" %d", in[5 + i]); printf(";\n"); }
    if (in[0] == 11 && op == 0) {
      int k = times++ ? 22 : 21; if (times == 2) usleep(700000);
      SAY(11, 4, in[2]); SAY(10, 1, k, 0, 0); SAY(10, 2, 0, 0, 100, 50); SAY(10, 6); if (times == 1) SAY(12, 5, 6, 1);
    } }
  printf("quiet\n");
}
int main(int n, char **v) {
  setbuf(stdout, 0);
  if (!strcmp(v[1], "clip")) { clip(n > 2); return 0; }
  if (!strcmp(v[1], "frame")) { frame(); return 0; }
  if (!strcmp(v[1], "slow")) { slow(); return 0; }
  if (!strcmp(v[1], "size")) { size(); return 0; }
  if (!strcmp(v[1], "hold")) { hold(); return 0; }
  if (!strcmp(v[1], "draw")) {
    begin(); int f = pool(20, 64 * 48 * 4); u32 *p = mmap(0, 64 * 48 * 4, 3, MAP_SHARED, f, 0); close(f);
    for (int i = 0; i < 64 * 48; i++) p[i] = i % 64 + 256 * (i / 64);
    SAY(20, 0, 21, 0, 64, 48, 256, 1); int keys = 0, r;
    while (keys < 4 && (r = hear(4000)) > 0) {
      u32 op = in[1] & 0xffff;
      if (in[0] == 11 && op == 0) { SAY(11, 4, in[2]); SAY(10, 1, 21, 0, 0); SAY(10, 2, 0, 0, 64, 48); SAY(10, 6); }
      if (in[0] == 21) printf("released\n");
      if (in[0] == 7 && op == 3 && in[5]) { printf("key %u\n", in[4]); keys++; }
      if (in[0] == 8 && op == 3 && in[5]) { printf("button %x\n", in[4]); keys++; }
      if (in[0] == 8 && op == 0) printf("at %d %d\n", (int)in[4] >> 8, (int)in[5] >> 8);
    }
    /* one row more, only that said to have changed */
    for (int i = 0; i < 128; i++) p[i] = 0xABCDEF; SAY(10, 1, 21, 0, 0); SAY(10, 2, 0, 1, 64, 1); SAY(10, 6); SAY(1, 0, 30);
    while ((r = hear(4000)) > 0 && in[0] != 30); printf("drawn again\n"); return 0;
  }
  if (!strcmp(v[1], "view")) {
    begin(); through(); SAY(41, 1, 16 * 256, 8 * 256, 16 * 256, 12 * 256); SAY(41, 2, 64, 48); SAY(10, 6); SAY(1, 0, 30); int r;
    while ((r = hear(4000)) > 0 && in[0] != 30); printf("shown\n"); return r <= 0;
  }
  if (!strcmp(v[1], "bad")) {
    begin(); int k = atoi(v[2]); u32 z[2] = {1, 4 << 16};
    switch (k) {
      case 0: SAY(99, 0); break;                                          /* no such object */
      case 1: SAY(3, 9); break;                                           /* no such request */
      case 2: raw(z, 8, -1); break;                                       /* shorter than its own head */
      case 3: SAY(3, 0, 10); break;                                       /* an id twice */
      case 4: { int f = pool(20, 4096); SAY(20, 0, 21, 0, 64, 48, 256, 1); break; }      /* a buffer longer than its pool */
      case 5: { int f = pool(20, 4096); SAY(20, 0, 21, -4096, 16, 16, 64, 1); break; }
      case 6: { int f = pool(20, 4096); SAY(20, 0, 21, 0, 0x40000001, 1, 4, 1); break; }  /* 4 times its width is 4 */
      case 7: { u32 a[] = {20, 4096}; say(4, 0, 2, a, -1); break; }       /* a pool without its file */
      case 8: { u32 a[] = {20, 4096}; int p[2]; pipe(p); say(4, 0, 2, a, p[0]); break; }
      case 9: SAY(10, 1, 12, 0, 0); break;                                /* a toplevel for a buffer */
      case 10: { u32 a[] = {3, 0xfffffff0, 0, 0}; say(2, 0, 4, a, -1); break; }  /* a string without end */
      case 11: for (u32 i = 100; i < 40000; i++) if (SAY(3, 1, i) < 0) break; break;  /* objects without end */
      case 12: { pool(20, 1 << 28); for (int i = 0; i < 8; i++) { SAY(3, 0, 100 + i); SAY(20, 0, 200 + i, 0, 4096, 4096, 16384, 1); SAY(100 + i, 1, 200 + i, 0, 0); if (SAY(100 + i, 6) < 0) break; } break; }  /* pixels without end */
      case 13: through(); SAY(41, 1, 60 * 256, 0, 16 * 256, 256); SAY(41, 2, 9, 9); SAY(10, 6); break;  /* a source outside the buffer */
      case 14: through(); SAY(41, 1, 0, 0, 300, 256); SAY(10, 6); break;  /* a part of a pixel, and no size */
      case 15: through(); SAY(40, 1, 42, 10); break;                      /* a second viewport */
      case 16: through(); SAY(41, 2, 0, 5); break;                        /* a size of nothing */
      case 17: through(); bind_to(10, "zwp_pointer_constraints_v1", 1, 53); SAY(53, 1, 56, 10, 8, 0, 2); SAY(53, 2, 57, 10, 8, 0, 2); break;  /* the pointer twice */
      case 18: through(); bind_to(10, "zwp_pointer_constraints_v1", 1, 53); SAY(53, 1, 56, 10, 7, 0, 2); break;  /* a keyboard for a pointer */
    }
    int r = ends(); printf("%s\n", r < 0 ? "STILL THERE" : r ? "over" : "over, unsaid"); return 0;
  }
  srand(atoi(v[2]));
  for (int i = 0; i < 300; i++) {
    begin(); int f = pool(20, 65536); close(f); SAY(20, 0, 21, 0, 64, 48, 256, 0); bind_to(6, "wl_data_device_manager", 3, 50); SAY(50, 1, 51, 6); SAY(50, 0, 52);
    if (i % 2) { bind_to(10, "zwp_pointer_constraints_v1", 1, 13); bind_to(11, "zwp_relative_pointer_manager_v1", 1, 14); bind_to(12, "zxdg_output_manager_v1", 3, 15); SAY(13, 1, 16, 10, 8, 0, 2); SAY(14, 1, 17, 8); }
    for (int j = 0; j < 40; j++) {
      u32 a[8]; int m = rand() % 8; for (int q = 0; q < m; q++) a[q] = rand() % 3 ? rand() % 32 : rand() % 2 ? (u32)rand() << rand() % 8 : -(rand() % 9);
      if (say(1 + rand() % (rand() % 3 ? 24 : 60), rand() % 12, m, a, rand() % 9 ? -1 : 0) < 0) break;
    }
    close(s);
  }
  printf("noise over\n"); return 0;
}
