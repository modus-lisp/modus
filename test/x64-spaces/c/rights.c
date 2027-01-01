/* rights.c -- what a program is told that asks for an administrator's rights, or for namespaces: as on a Linux whose users have neither. */
#define _GNU_SOURCE
#include <stdio.h>
#include <string.h>
#include <errno.h>
#include <sched.h>
#include <signal.h>
#include <unistd.h>
#include <sys/wait.h>
#include <sys/syscall.h>
#include <sys/prctl.h>
#include <linux/capability.h>
#define SAY(what, x) do { errno = 0; long r = (x); printf("%s %ld %s\n", what, r, r < 0 ? strerror(errno) : ""); } while (0)
int main(void) {
  struct __user_cap_header_struct h = {_LINUX_CAPABILITY_VERSION_3, 0}; struct __user_cap_data_struct d[2];
  memset(d, 255, sizeof d); SAY("capget", syscall(SYS_capget, &h, d)); printf("has %x %x %x\n", d[0].effective, d[0].permitted, d[1].effective);
  h.version = 7; SAY("capget of another version", syscall(SYS_capget, &h, d)); printf("wants %x\n", h.version);
  memset(d, 0, sizeof d); SAY("capset none", syscall(SYS_capset, &h, d));
  d[0].effective = d[0].permitted = 1 << CAP_SYS_CHROOT; SAY("capset one", syscall(SYS_capset, &h, d));
  SAY("no new privileges", prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0));
  SAY("clone with a user namespace", syscall(SYS_clone, CLONE_NEWUSER | SIGCHLD, 0, 0, 0, 0));
  SAY("clone with a pid namespace", syscall(SYS_clone, CLONE_NEWPID | SIGCHLD, 0, 0, 0, 0));
  SAY("unshare the mounts", unshare(CLONE_NEWNS)); SAY("unshare nothing", unshare(0));
  int p[2], q[2], g; char c; pipe(p); pipe(q);              /* one that wants SIGTERM when its parent ends; it is this one's to know */
  if (!fork()) {
    if (!(g = fork())) { int w = 0; prctl(PR_SET_PDEATHSIG, SIGTERM, 0, 0, 0); prctl(PR_GET_PDEATHSIG, &w, 0, 0, 0); write(p[1], w == SIGTERM ? "a" : "x", 1); for (;;) pause(); }
    read(p[0], &c, 1); write(q[1], &c, 1); _exit(0); }
  wait(0); close(p[1]); close(q[1]); read(q[0], &c, 1); printf("told %c, and then it ends: %ld\n", c, (long)read(p[0], &c, 1));
  puts("rights done"); return 0;
}
