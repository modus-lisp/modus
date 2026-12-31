/* hands.c -- a display that is touched and a keyboard, as programs of Android's read them; and pages that a program
   fills itself, userfaultfd (net/x64-linux-android-screen.lisp, -android.lisp; ../android.py). */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/input.h>
#include <linux/userfaultfd.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>
#define P 4096
static int u; static char *a; static int faults;
static void bus(int s, siginfo_t *i, void *c) {
  char src[2 * P]; char *from = (char *)(((uintptr_t)src + P - 1) & -P), *at = (char *)((uintptr_t)i->si_addr & -P); memset(from, 'A' + (at - a) / P, P); faults++;
  struct uffdio_copy k = {(uintptr_t)at, (uintptr_t)from, P, 0, 0}; if (ioctl(u, UFFDIO_COPY, &k)) _exit(9);
}
int main(int c, char **v) {
  setvbuf(stdout, 0, _IOLBF, 0);
  if (c < 2) {
    u = syscall(SYS_userfaultfd, O_CLOEXEC | 1); struct uffdio_api api = {UFFD_API, UFFD_FEATURE_SIGBUS}; printf("userfaultfd %d %d\n", u >= 0, ioctl(u, UFFDIO_API, &api));
    a = mmap(0, 8 * P, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); struct uffdio_register r = {{(uintptr_t)a, 6 * P}, UFFDIO_REGISTER_MODE_MISSING}; printf("watched %d\n", ioctl(u, UFFDIO_REGISTER, &r));
    struct sigaction s = {0}; s.sa_sigaction = bus; s.sa_flags = SA_SIGINFO; sigaction(SIGBUS, &s, 0);
    printf("filled when touched %c %c %c, %d times", a[3 * P + 5], a[0], a[3 * P], faults); printf(", beyond them %d\n", a[6 * P]);
    struct uffdio_zeropage z = {{(uintptr_t)a + P, P}}; printf("zeroes %d", ioctl(u, UFFDIO_ZEROPAGE, &z)); printf(" %d, %d times", a[P], faults);
    struct uffdio_copy k = {(uintptr_t)a, (uintptr_t)a + 3 * P, P}; printf(", over what is there %s\n", ioctl(u, UFFDIO_COPY, &k) ? strerror(errno) : "fine");
    int p[2]; pipe(p); printf("the kernel may not %s\n", write(p[1], a + 2 * P, 1) == -1 ? strerror(errno) : "fine"); madvise(a, P, MADV_DONTNEED); a[1] = 1; printf("emptied it is missing again %c, %d times\n", a[0], faults);
    ioctl(u, UFFDIO_UNREGISTER, &r.range); printf("watched no more %d, %d times\n", a[4 * P], faults); return 0;
  }
  struct pollfd p[2] = {{open("/dev/input/event0", O_RDWR | O_NONBLOCK), POLLIN}, {open("/dev/input/event1", O_RDWR | O_NONBLOCK), POLLIN}}; struct input_absinfo x, y; char n[80] = "";
  ioctl(p[0].fd, EVIOCGABS(ABS_MT_POSITION_X), &x); ioctl(p[0].fd, EVIOCGABS(ABS_MT_POSITION_Y), &y); ioctl(p[0].fd, EVIOCGNAME(80), n); printf("%s, %d by %d\n", n, x.maximum + 1, y.maximum + 1);
  while (poll(p, 2, 400) > 0) for (int i = 0; i < 2; i++) { struct input_event e; while (read(p[i].fd, &e, sizeof e) == sizeof e) if (e.type) printf("%d:%x:%d ", e.type, e.code, e.value); }
  printf("done\n"); return 0;
}
