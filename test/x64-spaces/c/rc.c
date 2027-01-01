/* rc.c -- a service of ../android.py's small Android: who it is, and what properties say (net/x64-linux-android-init.lisp). */
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
int main(int c, char **v) {
  struct stat s = {0}; stat("/data/mine", &s); FILE *f = fopen("/data/mine/said", "a"); if (!f) return 1;
  fprintf(f, "%s: %d %d, directory %o of %d %d\n", v[1], getuid(), getgid(), s.st_mode & 0777, s.st_uid, s.st_gid); return 0;
}
