/* snp-count0-preload.c -- TEST ONLY, for test/snp/stage0-cpuid-count.sh: what a hostile host can do with
 * the CPUID page, and how a guest ended.  Preloaded into QEMU, it sets COUNT to $SNP_TEST_COUNT in the page QEMU is about to hand
 * the PSP as an SNP guest's CPUID page (KVM_SEV_SNP_LAUNCH_UPDATE, page type 6) and says what the PSP
 * answered; without SNP_TEST_COUNT it changes nothing.  When the guest ends itself it prints the GHCB
 * TERMINATE word (or that the CPU shut down), which QEMU does not.  Our own guest is what it tests.  cc -shared -fPIC -o x.so snp-count0-preload.c -ldl */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <linux/kvm.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

struct sev_cmd { uint32_t id, pad; uint64_t data; uint32_t error, fd; };
struct launch_update { uint64_t gfn, uaddr, len; uint8_t type; };

static void *run_of[4096];              /* fd -> its struct kvm_run, for the vCPU's */

void *mmap(void *addr, size_t len, int prot, int flags, int fd, off_t off)
{
    static void *(*real)(void *, size_t, int, int, int, off_t);
    if (!real)
        real = (void *(*)(void *, size_t, int, int, int, off_t))dlsym(RTLD_NEXT, "mmap");
    void *p = real(addr, len, prot, flags, fd, off);
    if (fd >= 0 && fd < 4096 && off == 0)
        run_of[fd] = p;
    return p;
}
void *mmap64(void *addr, size_t len, int prot, int flags, int fd, off_t off)
{
    return mmap(addr, len, prot, flags, fd, off);
}

int ioctl(int fd, unsigned long req, ...)
{
    static int (*real)(int, unsigned long, void *);
    va_list ap;
    va_start(ap, req);
    void *arg = va_arg(ap, void *);
    va_end(ap);
    if (!real)
        real = (int (*)(int, unsigned long, void *))dlsym(RTLD_NEXT, "ioctl");
    if (req == KVM_MEMORY_ENCRYPT_OP && arg && ((struct sev_cmd *)arg)->id == 101) {
        struct sev_cmd *c = arg;
        struct launch_update *u = (struct launch_update *)(uintptr_t)c->data;
        if (u->type == 6 && getenv("SNP_TEST_COUNT")) {
            uint32_t *count = (uint32_t *)(uintptr_t)u->uaddr, was = *count;
            *count = atoi(getenv("SNP_TEST_COUNT"));
            int r = real(fd, req, arg);
            fprintf(stderr, "preload: CPUID page COUNT was %u, launched with %s: ret %d, firmware error %u\n",
                    was, getenv("SNP_TEST_COUNT"), r, c->error);
            return r;
        }
    }
    int r = real(fd, req, arg);
    if (req == KVM_RUN && fd >= 0 && fd < 4096 && run_of[fd]) {
        struct kvm_run *k = run_of[fd];
        if (k->exit_reason == KVM_EXIT_SYSTEM_EVENT)
            fprintf(stderr, "preload: system event %u, GHCB MSR %#llx\n", k->system_event.type,
                    (unsigned long long)k->system_event.data[0]);
        if (k->exit_reason == KVM_EXIT_SHUTDOWN)
            fprintf(stderr, "preload: the CPU shut down\n");
    }
    return r;
}
