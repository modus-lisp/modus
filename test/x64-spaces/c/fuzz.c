/* fuzz SEED: random system calls with random arguments, and random machine code, in four processes that are
   replaced every 200 ms.  What it does is nobody's business; what is left of Modus afterwards is (fuzz.py). */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <signal.h>
#include <time.h>
#include <sys/mman.h>
#include <sys/wait.h>
static unsigned long x; static char *b; static long page;
static unsigned long rnd(void) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; return x * 0x2545F4914F6CDD1Dul >> 8; }
static long pick(void) {
  static const long odd[] = {0, -1, 1, 0x7FFFFFFFF000, 0x7FFFFFFFEFFF, 0x800000000000, 0xFFFFFF8000000000, 0xFFFFFF8000004000, 0x400000, 0x100000, 0x10000000, 0x38000000, 0x80000000, 0xFFFFFFFF, 0x7FFFFFFF, 1l << 63, ~(1l << 63), 4095, 4096, 4097, 1l << 32, 1l << 40, -4096, -14, 0x1000};
  switch (rnd() % 16) {
    case 0: case 1: return odd[rnd() % (sizeof odd / 8)];
    case 2: return rnd() | rnd() << 40;
    case 3: return (long)b + page * (rnd() % 17) - rnd() % 9;                 /* about the end of a page */
    case 4: case 5: case 6: case 7: return (long)b + (rnd() % 8192) * 8;
    case 8: return 1l << rnd() % 64;
    case 9: return ((long)b & -page) + page * (rnd() % 64);
    case 10: return rnd() % 4096;
    case 11: return (rnd() % 8) * page;
    default: return rnd() % 24; } }
static void mess(int n) {
  static const char *names[] = {"/tmp/a", "/tmp/b", "/tmp/a/b", "/proc/self/maps", "/dev/zero", "/bin/fuzz", "/", ".", "/dev/shm/x", "/proc/self/fd/3", "/dev/ptmx"};
  while (n--) { long *w = (long *)(b + (rnd() % 8192) * 8);
    if (rnd() % 8 == 0) strcpy((char *)w, names[rnd() % 11]); else if (rnd() % 8 == 0) { w[0] = 1 | rnd() % 11 << (rnd() % 2 * 16); w[1] = pick(); } else *w = pick(); } }
static void go(void) {
  static const short usual[] = {0, 1, 2, 3, 5, 7, 8, 9, 9, 9, 10, 10, 11, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 25, 28, 32, 33, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 53, 54, 55, 56, 57, 59, 61, 72, 77, 82, 83, 84, 86, 87, 88, 89, 131, 158, 202, 213, 217, 218, 232, 233, 257, 262, 263, 270, 271, 273, 281, 283, 285, 286, 288, 290, 291, 292, 293, 294, 299, 302, 307, 318, 319, 332, 334, 435, 439, 441};
  if (rnd() % 6 == 0) { unsigned char *c = mmap(0, 65536, 7, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); static const unsigned char call[] = {0x0f, 0x05};
    for (int i = 0; i < 65536; i++) c[i] = rnd(); for (int i = 0; i < 4000; i++) memcpy(c + rnd() % 65000, call, 2); ((void (*)(long, long, long))c)(pick(), pick(), pick()); }
  mess(3000);
  for (;;) { long n = rnd() % 5 ? usual[rnd() % (sizeof usual / 2)] : rnd() % 470;
    if ((n == 60 || n == 231 || n == 15 || n == 62 || n == 200 || n == 34 || n == 35) && rnd() % 20) continue;
    register long r10 asm("r10") = pick(), r8 asm("r8") = pick(), r9 asm("r9") = pick(); long r;
    if (n == 9 && rnd() % 4) { r10 = rnd() % 2 ? 0x22 : 0x32; if (rnd() % 3 == 0) r10 = 1 + rnd() % 2 + (rnd() % 2) * 16; }
    if (n == 56 && rnd() % 2) { long f = rnd() % 2 ? 0x3d0f00 : 17; asm volatile("syscall" : "=a"(r) : "a"(n), "D"(f), "S"(0), "d"(0), "r"(r10), "r"(r8) : "rcx", "r11", "memory"); continue; }
    asm volatile("syscall" : "=a"(r) : "a"(n), "D"(rnd() % 3 ? pick() : (long)(rnd() % 12)), "S"(pick()), "d"(rnd() % 2 ? pick() : (long)(rnd() % 8)), "r"(r10), "r"(r8), "r"(r9) : "rcx", "r11", "memory");
    if (rnd() % 4 == 0) mess(20); } }
int main(int c, char **v) {
  unsigned long seed = atol(v[1]); int kid[4] = {0}, st; page = 4096; setvbuf(stdout, 0, _IONBF, 0);
  for (unsigned long k = 0;; k++) { int i = k % 4;
    if (kid[i] > 0) { kill(kid[i], 9); waitpid(kid[i], &st, 0); }
    if (!(kid[i] = fork())) { setpgid(0, 0); x = (seed * 1000003 + k) * 0x9E3779B97F4A7C15ul | 1; for (int j = 0; j < 5; j++) rnd();
      b = mmap(0, 65536, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); go(); }
    nanosleep(&(struct timespec){0, 50000000}, 0); } }
