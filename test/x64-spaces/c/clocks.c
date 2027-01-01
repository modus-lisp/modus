/* the time from the page (clock.c) and by syscalls: one clock, which never goes back.  Then how many readings take how long. */
#define _GNU_SOURCE
#include <stdio.h>
#include <time.h>
#include <sys/time.h>
#include <sys/auxv.h>
#include <sys/wait.h>
#include <sys/syscall.h>
#include <unistd.h>
static long long ns(struct timespec t) { return t.tv_sec * 1000000000LL + t.tv_nsec; }
static int look(void) {
  int back = 0, far = 0; int clocks[] = {0, 1, 4, 5, 6, 7, 8, 11};
  for (int k = 0; k < 8; k++) {
    long long last = 0;
    for (int i = 0; i < 300; i++) {
      struct timespec a, b; clock_gettime(clocks[k], &a); syscall(SYS_clock_gettime, clocks[k], &b);
      if (ns(a) < last || ns(b) < ns(a)) back++; if (ns(b) - ns(a) > 500000000) far++; last = ns(b); } }
  struct timeval v, w; gettimeofday(&v, 0); syscall(SYS_gettimeofday, &w, 0); time_t t = time(0), u = syscall(SYS_time, 0);
  if (w.tv_sec < v.tv_sec || w.tv_sec > v.tv_sec + 1 || u < t || u > t + 1 || t < v.tv_sec || t > v.tv_sec + 1) far++;
  struct timespec c; if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &c)) far++;
  return back * 1000 + far; }
int main(void) {
  printf("page %d, wrong %d", getauxval(AT_SYSINFO_EHDR) != 0, look()); fflush(stdout);
  if (!fork()) _exit(look() != 0); int st; wait(&st);
  struct timespec a, b; clock_gettime(CLOCK_MONOTONIC, &a); for (int i = 0; i < 1000000; i++) clock_gettime(CLOCK_MONOTONIC, &b);
  printf(", in a child %d, %lld ns each\n", WEXITSTATUS(st), (ns(b) - ns(a)) / 1000000); return 0; }
