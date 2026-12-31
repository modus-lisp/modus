/* binder.c -- two processes that speak binder's own bytes (net/x64-linux-android.lisp; ../android.py), and one that
   speaks them wrong. */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#include <linux/android/binder.h>
typedef struct binder_transaction_data T; typedef struct flat_binder_object O;
#define ROOM (128 * 1024)
static int fd; static char *map; static binder_uintptr_t death; static char notes[200];
static const char *e(long r) { return r == -1 ? strerror(errno) : "fine"; }
static int wr(void *w, size_t n, void *r, size_t m, size_t *got) {
  struct binder_write_read b = {n, 0, (uintptr_t)w, m, 0, (uintptr_t)r}; int x = ioctl(fd, BINDER_WRITE_READ, &b); if (got) *got = b.read_consumed; return x; }
static void say(uint32_t cmd, void *p, size_t n) { char b[256]; memcpy(b, &cmd, 4); memcpy(b + 4, p, n); if (wr(b, n + 4, 0, 0, 0)) printf("say %x: %s\n", cmd, e(-1)); }
static void start(void) { fd = open("/dev/binder", O_RDWR | O_CLOEXEC); map = mmap(0, ROOM, PROT_READ, MAP_PRIVATE | MAP_NORESERVE, fd, 0); if (fd < 0 || map == MAP_FAILED) { printf("no binder %s\n", e(-1)); exit(1); } }
static void drop(T *t) { binder_uintptr_t p = t->data.ptr.buffer; say(BC_FREE_BUFFER, &p, sizeof p); }
static void serve(T *t);
/* read until a reply (or until UNTIL is seen): 1 and *T, or the BR_ that came instead */
static uint32_t turn(T *t, uint32_t until) {
  static char b[1024], *p = b; static size_t n;      /* what one read brought, and is not looked at yet, stays */
  for (;;) { if (p >= b + n && (p = b, wr(0, 0, b, sizeof b, &n))) { printf("read: %s\n", e(-1)); return 0; }
    while (p < b + n) { uint32_t c = *(uint32_t *)p; p += 4; char *q = p; p += _IOC_SIZE(c); T x;
      switch (c) {
        case BR_NOOP: case BR_TRANSACTION_COMPLETE: case BR_SPAWN_LOOPER: if (c == until) return c; break;
        case BR_INCREFS: case BR_ACQUIRE: { struct binder_ptr_cookie k; memcpy(&k, q, sizeof k); say(c == BR_INCREFS ? BC_INCREFS_DONE : BC_ACQUIRE_DONE, &k, sizeof k); break; }
        case BR_RELEASE: case BR_DECREFS: if (c == until) return c; break;
        case BR_TRANSACTION: memcpy(&x, q, sizeof x); serve(&x); break;
        case BR_REPLY: memcpy(t, q, sizeof *t); return 1;
        case BR_DEAD_BINDER: { binder_uintptr_t k; memcpy(&k, q, 8); say(BC_DEAD_BINDER_DONE, &k, 8); death = k; if (until == c) return c; break; }
        case BR_CLEAR_DEATH_NOTIFICATION_DONE: if (c == until) return c; break;
        default: return c; } } } }
static void send_(uint32_t cmd, uint32_t h, uint32_t code, uint32_t flags, void *d, size_t n, void *off, size_t k) {
  T t = {0}; t.target.handle = h; t.code = code; t.flags = flags; t.data_size = n; t.offsets_size = k; t.data.ptr.buffer = (uintptr_t)d; t.data.ptr.offsets = (uintptr_t)off; say(cmd, &t, sizeof t); }
static uint32_t call(uint32_t h, uint32_t code, void *d, size_t n, void *off, size_t k, T *r) { send_(BC_TRANSACTION, h, code, 0x10, d, n, off, k); return turn(r, 0); }
static void serve(T *t) {
  char *d = (char *)t->data.ptr.buffer, out[4096] = ""; binder_size_t *off = (void *)t->data.ptr.offsets; size_t n = t->data_size; T r; static uint32_t kept;
  switch (t->code) {
    case 1: for (size_t i = 0; i < n; i++) out[i] = d[n - 1 - i]; break;
    case 2: { O *o = (O *)(d + off[0]); kept = o->hdr.type == BINDER_TYPE_HANDLE ? o->handle : 0; say(BC_ACQUIRE, &kept, 4); uint32_t c = call(kept, 7, "ping", 5, 0, 0, &r); n = sprintf(out, "called back: %s, pid %d", c == 1 ? (char *)r.data.ptr.buffer : "?", t->sender_pid > 0) + 1; if (c == 1) drop(&r); break; }
    case 3: { struct binder_fd_object *o = (void *)(d + off[0]); write(o->fd, "written over there", 18); close(o->fd); n = sprintf(out, "%d", o->hdr.type == BINDER_TYPE_FD) + 1; break; }
    case 4: strcat(notes, d); usleep(1000); break;
    case 5: n = strlen(notes) + 1; strcpy(out, notes); break;
    case 7: n = sprintf(out, "%s at home, object %llx %llx", d, t->target.ptr, t->cookie) + 1; break;
    case 8: { struct { uint32_t h; binder_uintptr_t c; } __attribute__((packed)) k = {kept, 0xDEAD}; say(BC_REQUEST_DEATH_NOTIFICATION, &k, 12); n = 1; break; }
    case 9: _exit(0);
    case 10: { O o = {{BINDER_TYPE_HANDLE}}; binder_size_t z = 0; o.handle = kept; drop(t); send_(BC_REPLY, 0, 0, 0, &o, sizeof o, &z, 8); return; }
    case 11: { int s = -13; drop(t); send_(BC_REPLY, 0, 0, TF_STATUS_CODE, &s, 4, 0, 0); return; } }
  drop(t); if (!(t->flags & TF_ONE_WAY)) send_(BC_REPLY, 0, 0, 0, out, n, 0, 0); }
static void show(const char *what, uint32_t c, T *r) { if (c == 1) { printf("%s: %s\n", what, (char *)r->data.ptr.buffer); drop(r); } else printf("%s: %s\n", what, c == BR_DEAD_REPLY ? "dead" : c == BR_FAILED_REPLY ? "failed" : "?"); }
int main(int c, char **v) {
  setvbuf(stdout, 0, _IOLBF, 0); T r; int up[2]; pipe(up); struct binder_version ver;
  if (!fork()) { start(); int z = 0; printf("manager %s", e(ioctl(fd, BINDER_SET_CONTEXT_MGR, &z))); printf(", twice %s\n", e(ioctl(fd, BINDER_SET_CONTEXT_MGR, &z))); say(BC_ENTER_LOOPER, 0, 0); write(up[1], "x", 1); turn(&r, 1); _exit(0); }
  read(up[0], &c, 1); start(); ioctl(fd, BINDER_SET_MAX_THREADS, &(uint32_t){0}); printf("version %s", e(ioctl(fd, BINDER_VERSION, &ver))); printf(" %d, another manager %s\n", ver.protocol_version, e(ioctl(fd, BINDER_SET_CONTEXT_MGR, &(int){0})));
  show("backwards", call(0, 1, "\0olleh", 6, 0, 0, &r), &r);
  static char big[60000]; memset(big, 'a', sizeof big); big[0] = 0; for (int i = 0; i < 30; i++) { uint32_t k = call(0, 1, "\0again", 6, 0, 0, &r); if (k != 1) printf("lost %d\n", i); else drop(&r); }
  O o = {{BINDER_TYPE_BINDER}}; binder_size_t z = 0; o.flags = 0x7f | FLAT_BINDER_FLAG_ACCEPTS_FDS; o.binder = 0x1111; o.cookie = 0x2222;
  show("an object of mine", call(0, 2, &o, sizeof o, &z, 8, &r), &r);
  if (call(0, 10, 0, 0, 0, 0, &r) == 1) { O *b = (O *)r.data.ptr.buffer; printf("it comes home as it went: %d %llx %llx\n", b->hdr.type == BINDER_TYPE_BINDER, b->binder, b->cookie); drop(&r); }
  int p[2]; pipe(p); struct binder_fd_object f = {{BINDER_TYPE_FD}}; f.fd = p[1]; show("a file sent", call(0, 3, &f, sizeof f, &z, 8, &r), &r); close(p[1]); char t[64] = ""; read(p[0], t, 63); printf("%s, and closed there %d\n", t, (int)read(p[0], t, 1));
  for (int i = 0; i < 9; i++) { char s[2] = {'a' + i}; send_(BC_TRANSACTION, 0, 4, TF_ONE_WAY, s, 2, 0, 0); turn(&r, BR_TRANSACTION_COMPLETE); } usleep(100000); show("one way, in order", call(0, 5, 0, 0, 0, 0, &r), &r);
  if (call(0, 11, 0, 0, 0, 0, &r) == 1) { printf("a status %d %d\n", !!(r.flags & TF_STATUS_CODE), *(int *)r.data.ptr.buffer); drop(&r); }
  /* wrong ones: each fails, and the next call works */
  show("no such object", call(77, 1, "x", 2, 0, 0, &r), &r); show("offsets past the end", call(0, 2, &o, sizeof o, (binder_size_t[]){4000}, 8, &r), &r); show("one inside another", call(0, 2, &o, sizeof o, (binder_size_t[]){0, 4}, 16, &r), &r);
  O bad = o; bad.hdr.type = 0x12345678; show("no such kind", call(0, 2, &bad, sizeof bad, &z, 8, &r), &r); bad.hdr.type = BINDER_TYPE_HANDLE; bad.handle = 99; show("a handle that is not mine", call(0, 2, &bad, sizeof bad, &z, 8, &r), &r);
  f.fd = 99; show("a file that is not open", call(0, 3, &f, sizeof f, &z, 8, &r), &r); show("more than fits", call(0, 1, big, 1 << 20, 0, 0, &r), &r); show("from nowhere", call(0, 1, (void *)0x1234000, 64, 0, 0, &r), &r);
  uint32_t w = 0x12345678; printf("no such command %s", e(wr(&w, 4, 0, 0, 0))); binder_uintptr_t q = (uintptr_t)map + 0x5000; say(BC_FREE_BUFFER, &q, 8); struct binder_write_read b = {64, 0, 0x1234000, 0, 0, 0}; printf(", from nowhere %s", e(ioctl(fd, BINDER_WRITE_READ, &b))); printf(", no such ioctl %s\n", e(ioctl(fd, _IO('b', 200), 0)));
  printf("not written by hand %s", e(mprotect(map, 4096, 3))); printf(", nor mapped so %s\n", e((long)mmap(0, 4096, 3, MAP_PRIVATE, open("/dev/binder", O_RDWR), 0)));
  show("still there", call(0, 1, "\0sey", 4, 0, 0, &r), &r);
  /* deaths */
  struct { uint32_t h; binder_uintptr_t c; } __attribute__((packed)) k = {0, 0xCAFE}; say(BC_ACQUIRE, &k.h, 4); say(BC_REQUEST_DEATH_NOTIFICATION, &k, 12);
  show("it ends", call(0, 9, 0, 0, 0, 0, &r), &r); if (!death) turn(&r, BR_DEAD_BINDER); printf("told of a death: %llx\n", death); show("nobody there", call(0, 1, "x", 2, 0, 0, &r), &r); while (wait(0) > 0); puts("binder done"); return 0; }
