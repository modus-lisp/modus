// writes files of /work through mappings: unmapped, synced, protected, left to the exit, by a child, then written as a file again
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
static char *map(const char *n, int len) { int f = open(n, O_RDWR | O_CREAT, 0644); ftruncate(f, len); char *p = mmap(0, len, 3, MAP_SHARED, f, 0); close(f); return p; }
int main(int argc, char **argv) {
  char *a = map("/work/unmapped", 200000); strcpy(a + 100000, "one"); a[199999] = 'z'; munmap(a, 200000);
  char *b = map("/work/synced", 5000); strcpy(b, "two"); msync(b, 5000, MS_SYNC); strcpy(b + 4096, "again");
  char *c = map("/work/protected", 4096); strcpy(c, "three"); mprotect(c, 4096, PROT_READ);
  char *d = map("/work/child", 4096); if (!fork()) { strcpy(d, "four"); _exit(0); } wait(0);
  int f = open("/work/both", O_RDWR | O_CREAT, 0644); write(f, "a file", 6); char *e = mmap(0, 6, 3, MAP_SHARED, f, 0); e[0] = 'A'; pwrite(f, "FILE", 4, 2); lseek(f, 0, SEEK_END); write(f, ", longer", 8);
  char *g = mmap(0, 4096, 3, MAP_PRIVATE, f, 0); strcpy(g, "not this");
  if (argc > 1) { msync(e, 6, MS_SYNC); fsync(f); write(1, "synced\n", 7); for (;;) pause(); }
}
