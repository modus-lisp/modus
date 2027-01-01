/* table.c -- a thousand pages mapped, protected, emptied and unmapped at random (net/x64-linux.lisp, LX-MAPS;
   ../linux.py): what each page then has and allows is what Linux says. */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#define P 4096
#define N 1000
static unsigned long s = 7; static unsigned r(unsigned n) { s = s * 6364136223846793005ul + 1442695040888963407ul; return (s >> 33) % n; }
int main(void) {
  static char there[N]; int p[2], z = open("/dev/zero", O_RDONLY); pipe(p); if (z < 0) return 1;
  char *a = mmap(0, N * P, 0, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); memset(there, 1, N);
  for (int round = 0; round < 12; round++) {
    for (int k = 0; k < 400; k++) {
      int i = r(N), n = 1 + r(r(4) ? 6 : 200), whole = 1, prot = (int[]){0, 1, 3, 3}[r(4)]; if (i + n > N) n = N - i;
      for (int j = i; j < i + n; j++) whole &= there[j];
      switch (r(5)) {
        case 0: mmap(a + i * P, n * P, prot, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0); memset(there + i, 1, n); break;
        case 1: if (n < 7) { munmap(a + i * P, n * P); memset(there + i, 0, n); } break;
        case 2: if (whole) mprotect(a + i * P, n * P, prot); break;
        case 3: madvise(a + i * P, n * P, MADV_DONTNEED); break;
        case 4: { int f = open("/dev/urandom", O_RDONLY); char c = 1 + r(250); int q[2]; pipe(q); write(q[1], &c, 1); read(q[0], a + i * P, 1); close(q[0]); close(q[1]); close(f); }
      }
    }
    unsigned long h = 0; int can = 0, may = 0; char c;
    for (int i = 0; i < N; i++) {
      int e = write(p[1], a + i * P, 1); if (e == 1) { read(p[0], &c, 1); can++; } else c = 0;
      int w = read(z, a + i * P + 1, 1) == 1; may += w; h = h * 31 + (unsigned char)c * 4 + (e == 1) * 2 + w;
    }
    printf("round %d: %d can be read, %d written, %lx\n", round, can, may, h);
  }
  return 0;
}
