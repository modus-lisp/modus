// one attack on the kernel under it, named by its number; what is left standing afterwards is for the caller to see
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <unistd.h>
#define VH 0xFFFFFF8000000000ul                  // where the kernel's own entry code is, in every space
static long S(long n, long a, long b, long c, long d, long e, long f) { long r; register long r10 asm("r10") = d, r8 asm("r8") = e, r9 asm("r9") = f; asm volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9) : "rcx", "r11", "memory"); return r; }
static void segv(int s) { write(1, "fault\n", 6); _exit(3); }
static char *elf(long off, long va, long fs, long ms, int n) { static long h[600]; memset(h, 0, sizeof h); memcpy(h, "\177ELF\2\1\1", 7); ((short *)h)[8] = 3; ((short *)h)[9] = 62; h[3] = 0x100; h[4] = 64; ((short *)h)[28] = n; int *p = (int *)(h + 8); p[0] = 1; p[1] = 7; h[9] = off; h[10] = va; h[12] = fs; h[13] = ms; return (char *)h; }
static void run(char *b) { int f = open("/tmp/bad", O_RDWR | O_CREAT | O_TRUNC, 0755); write(f, b, 4800); close(f); char *v[] = {"/tmp/bad", 0}; execve(v[0], v, v + 1); }
int main(int c, char **v) {
  int k = atoi(v[1]); long r = 0, big = 1l << 40; char *p = mmap(0, 65536, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); int f = open("/etc/motd", O_RDONLY), t = open("/tmp/t", O_RDWR | O_CREAT, 0600), q[2]; signal(SIGSEGV, segv); signal(SIGBUS, segv); alarm(20);
  switch (k) {
  case 0: r = S(10, VH, 0x5000, 7, 0, 0, 0); break;                          // the kernel's entry code, writable for me?
  case 1: r = S(9, VH, 0x5000, 7, 0x32, -1, 0); if (r > 0 || r < -4095) *(char *)r = 1; break;
  case 2: r = S(11, VH, 0x5000, 0, 0, 0, 0); break;
  case 3: r = S(11, 0, -4096l, 0, 0, 0, 0); break;                           // everything
  case 4: r = S(10, 0, -4096l, 7, 0, 0, 0); break;
  case 5: r = S(9, 0, 65536, 1, 2, f, 0); if (r > 0) { long s = 0; for (int i = 4096; i < 65536; i++) s += ((unsigned char *)r)[i]; r = s; } break;       // past a file's end: whose bytes are those?
  case 6: r = S(9, 0, 4096, 1, 2, f, 1l << 30); if (r > 0) r = *(char *)r; break;
  case 7: r = S(9, 0, 4096, 1, 2, f, -(1l << 30)); if (r > 0) r = *(char *)r; break;
  case 8: r = S(158, 0x1002, 0x8000000000000000l, 0, 0, 0, 0); break;        // FS, not an address at all
  case 9: { static long u[64]; u[21] = 0x8000000000000000l; asm volatile("mov %0, %%rsp; mov $15, %%eax; syscall" :: "r"(u)); } break;      // back from a signal to nowhere
  case 10: r = S(56, 0x10900 | 0x80000, (long)p + 60000, 0, 0, 0x8000000000000000l, 0); sleep(1); break;
  case 11: r = S(1, 1, (long)p, big, 0, 0, 0); break;                        // sizes
  case 12: r = S(0, open("/dev/zero", 0), (long)p, big, 0, 0, 0); break;
  case 13: r = S(77, t, 1l << 60, 0, 0, 0, 0); break;
  case 14: r = S(1, t, (long)p, big, 0, 0, 0); break;
  case 15: r = S(318, (long)p, big, 0, 0, 0, 0); break;
  case 16: r = S(20, 1, (long)p, big, 0, 0, 0); break;
  case 17: pipe(q); r = S(1, q[1], (long)p, big, 0, 0, 0); break;
  case 18: r = S(17, f, (long)p, big, big, 0, 0); break;
  case 19: r = S(7, (long)p, big, 0, 0, 0, 0); break;
  case 20: memset(p, 'x', 65536); r = S(2, (long)p, 0, 0, 0, 0, 0); break;
  case 21: { char **a = (char **)p; for (int i = 0; i < 8191; i++) a[i] = v[0]; for (int i = 0; i < 8191; i += 2) a[i] = p; char *e[] = {0}; r = S(59, (long)v[0], (long)a, (long)e, 0, 0, 0); } break;
  case 22: run(elf(0x40000000, 0x1000, 4096, 4096, 1)); break;               // a program whose bytes are not in its file
  case 23: run(elf(0, VH, 4096, 4096, 1)); break;
  case 24: run(elf(0, 0, 4096, 1l << 50, 1)); break;
  case 25: run(elf(0, 0x123, 4801, 9000, 1)); break;
  case 26: { long n = 0; while (n < 100000 && S(319, (long)"x", 0, 0, 0, 0, 0) >= 0) { S(77, 3 + n, 1l << 33, 0, 0, 0, 0); n++; } r = n; } break;
  case 27: { int n = 0; while (n < 5000 && (r = fork()) >= 0) { if (!r) pause(); n++; } r = n; kill(0, 9); } break;
  case 28: { long n = 0; while (n < 200000) { long a = S(9, 0, 8192, 3, 0x22, -1, 0); if (a < 0 && a > -4096) break; S(11, a, 4096, 0, 0, 0, 0); n++; } r = n; } break;
  case 29: { for (int i = 0; i < 100000; i++) { char w[40]; sprintf(w, "/tmp/f%d", i); r = open(w, O_CREAT | O_RDWR, 0600); if (r < 0) break; char *b = malloc(60000); write(r, b, 60000); close(r); } } break;
  case 30: { struct iovec i = {p, big}; r = writev(1, &i, 1); } break;
  case 31: { socketpair(1, 1, 0, q); r = S(1, q[0], (long)p, big, 0, 0, 0); } break;
  case 32: r = S(25, (long)p, 65536, -4096l, 1, 0, 0); break;
  case 33: r = S(12, VH, 0, 0, 0, 0, 0); r = S(12, 0x7FFFFFFFF000, 0, 0, 0, 0, 0); break;
  case 34: r = S(131, (long)(long[]){0x7FFFFFFFFF00000l, 0, 4096}, 0, 0, 0, 0, 0); break;
  case 35: { int p[2], w; pipe(p); if (!(w = fork())) { int k = vfork(); if (!k) { char c; read(p[0], &c, 1); static char big[1 << 20]; for (int i = 0; i < sizeof big; i += 4096) big[i] = 1; _exit(0); } _exit(0); }
    usleep(20000); kill(w, 9); waitpid(w, 0, 0); write(p[1], "x", 1); usleep(50000); r = 0; } break;       /* the parent dies while its vfork child uses its memory */
  }
  printf("%d: %ld\n", k, r);
}
