/* host.c -- TEST ONLY: a hostile SEV-SNP host, preloaded into QEMU, for stage0/test/snp.sh and
 * test/snp/builder-inject-test.py.  It says on stderr
 * what the guest's end was (the GHCB's TERMINATE word, or a shutdown), and does what the environment asks:
 *   S0_COUNT=N        the CPUID page's COUNT is N
 *   S0_LEAF=E,EBX     leaf 8000_001F's entry has E for its subleaf and EBX for its EBX (hex)
 *   S0_DUP=EBX        a copy of leaf 8000_001F's entry, with this EBX (hex), put before all the others
 *   S0_INJECT=N,V[,E] before the Nth KVM_RUN from now (1 is the first), inject exception V (2: an NMI), error code E;
 *                     with E `irq', V as an external interrupt; `soft', as a software interrupt (EVENTINJ type 4)
 *   S0_INJECT_THEN=V[,E]  and this one two milliseconds later
 *   S0_INJECT_FILE=F  do that when the file F appears (then it is removed): N is counted from there
 *   S0_INJECT_TEXT=T  the same, once the guest has written T to COM1; S0_INJECT_DELAY=US: that many microseconds
 *                     after, and the CPU is made to leave the guest for it, wherever it is
 *   S0_AGAIN=N        after a shutdown, run the CPU again, N times
 * The PSP's answer to a changed CPUID page is printed.  cc -shared -fPIC -o host.so host.c -ldl -lpthread */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <linux/kvm.h>
#include <pthread.h>
#include <signal.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

/* linux/kvm.h of a kernel with SEV-SNP: KVM_SEV_SNP_LAUNCH_UPDATE is 101 */
struct sev_cmd { uint32_t id, pad; uint64_t data; uint32_t error, fd; };
struct launch_update { uint64_t gfn, uaddr, len; uint8_t type; };
struct leaf { uint32_t eax_in, ecx_in; uint64_t xcr0, xss; uint32_t eax, ebx, ecx, edx; uint64_t reserved; };
struct cpuid_page { uint32_t count, r1; uint64_t r2; struct leaf leaf[64]; };

static struct kvm_run *run_of[4096];    /* fd -> its struct kvm_run, for the vCPU's */

void *mmap(void *addr, size_t len, int prot, int flags, int fd, off_t off)
{
    void *(*real)(void *, size_t, int, int, int, off_t) = (void *(*)(void *, size_t, int, int, int, off_t))dlsym(RTLD_NEXT, "mmap");
    void *p = real(addr, len, prot, flags, fd, off);
    if (fd >= 0 && fd < 4096 && off == 0)
        run_of[fd] = p;
    return p;
}
void *mmap64(void *addr, size_t len, int prot, int flags, int fd, off_t off) { return mmap(addr, len, prot, flags, fd, off); }

static int real_ioctl(int fd, unsigned long req, void *arg)
{
    static int (*real)(int, unsigned long, void *);
    if (!real)
        real = (int (*)(int, unsigned long, void *))dlsym(RTLD_NEXT, "ioctl");
    return real(fd, req, arg);
}

static int cpuid_page(int fd, unsigned long req, struct sev_cmd *c, struct cpuid_page *p)
{
    char *s;
    int changed = 0;
    for (uint32_t i = 0; i < p->count && i < 64; i++)
        if (p->leaf[i].eax_in == 0x8000001f) {
            fprintf(stderr, "host: COUNT %u, 8000001f:%x EBX %#x\n", p->count, p->leaf[i].ecx_in, p->leaf[i].ebx);
            if ((s = getenv("S0_LEAF"))) {
                p->leaf[i].ecx_in = strtoul(s, &s, 16);
                p->leaf[i].ebx = strtoul(s + 1, 0, 16);
                changed = 1;
            }
            if ((s = getenv("S0_DUP"))) {
                struct leaf l = p->leaf[i];
                memmove(p->leaf + 1, p->leaf, 63 * sizeof l);
                l.ebx = strtoul(s, 0, 16);
                p->leaf[0] = l;
                p->count++;
                changed = 1;
            }
            break;
        }
    if ((s = getenv("S0_COUNT")))
        p->count = atoi(s), changed = 1;
    int r = real_ioctl(fd, req, c);
    if (changed)
        fprintf(stderr, "host: the PSP %s the changed CPUID page: ret %d, firmware error %u\n", r ? "refused" : "took", r, c->error);
    return r;
}

/* S0_INJECT_TEXT: seen on COM1, then the delay, then KICK until INJECT has run */
static volatile int text_seen, injected;
static pthread_t vcpu;

static void *kick(void *arg)
{
    usleep(atoi((char *)arg));
    text_seen = 1;
    while (!injected) {
        pthread_kill(vcpu, SIGUSR1);        /* QEMU's own signal for that */
        usleep(1000);
    }
    return 0;
}

static void watch(struct kvm_run *k)
{
    static size_t at;
    static int done;
    const char *t = getenv("S0_INJECT_TEXT"), *d = getenv("S0_INJECT_DELAY");
    if (!t || done || k->exit_reason != KVM_EXIT_IO || k->io.port != 0x3f8 || k->io.direction != KVM_EXIT_IO_OUT)
        return;
    char c = *((char *)k + k->io.data_offset);
    at = c == t[at] ? at + 1 : c == t[0];
    if (t[at])
        return;
    done = 1;
    vcpu = pthread_self();
    pthread_t p;
    if (!d)
        text_seen = 1;
    else if (pthread_create(&p, 0, kick, (void *)d))
        abort();
}

/* S: ",V", ",V,E", ",V,irq" or ",V,soft" */
static void event(int fd, char *s, long at)
{
    struct kvm_mp_state runnable = { KVM_MP_STATE_RUNNABLE };      /* a CPU in a HLT, too */
    real_ioctl(fd, KVM_SET_MP_STATE, &runnable);
    int v = strtol(s + 1, &s, 10), r, soft = !strcmp(s, ",soft");
    if (v == 2 && !soft)
        r = real_ioctl(fd, KVM_NMI, 0);
    else {
        struct kvm_vcpu_events e;
        memset(&e, 0, sizeof e);
        real_ioctl(fd, KVM_GET_VCPU_EVENTS, &e);
        if (soft || !strcmp(s, ",irq")) {
            e.interrupt.injected = 1;
            e.interrupt.nr = v;
            e.interrupt.soft = soft;
        } else
            e.exception.injected = 1;
        e.exception.nr = v;
        e.exception.has_error_code = *s == ',';
        e.exception.error_code = *s == ',' ? strtoul(s + 1, 0, 16) : 0;
        r = real_ioctl(fd, KVM_SET_VCPU_EVENTS, &e);
    }
    fprintf(stderr, "host: injected vector %d before KVM_RUN %ld: %d\n", v, at, r);
}

/* S0_INJECT_THEN: two milliseconds after the first */
static volatile int second_due, second_done;

static void *kick_again(void *arg)
{
    usleep(2000);
    second_due = 1;
    while (!second_done) {
        pthread_kill(vcpu, SIGUSR1);
        usleep(100);
    }
    return arg;
}

static void inject(int fd)
{
    static long n = -1, seen;
    char *s = getenv("S0_INJECT"), *f = getenv("S0_INJECT_FILE"), *then = getenv("S0_INJECT_THEN");
    if (n == 0 && second_due && !second_done) {
        char at[80] = ",";
        strncat(at, then, sizeof at - 2);
        event(fd, at, seen);
        second_done = 1;
    }
    if (!s || n == 0 || (getenv("S0_INJECT_TEXT") && !text_seen))
        return;
    if (n < 0) {
        if (f && access(f, F_OK))
            return;
        if (f)
            unlink(f);
        n = strtol(s, 0, 10);
    }
    if (++seen < n)
        return;
    n = 0;
    injected = 1;
    event(fd, strchr(s, ','), seen);
    if (then) {
        pthread_t p;
        vcpu = pthread_self();
        if (pthread_create(&p, 0, kick_again, 0))
            abort();
    }
}

int ioctl(int fd, unsigned long req, ...)
{
    va_list ap;
    va_start(ap, req);
    void *arg = va_arg(ap, void *);
    va_end(ap);
    if (req == KVM_MEMORY_ENCRYPT_OP && arg && ((struct sev_cmd *)arg)->id == 101) {
        struct launch_update *u = (struct launch_update *)(uintptr_t)((struct sev_cmd *)arg)->data;
        if (u->type == 6)
            return cpuid_page(fd, req, arg, (struct cpuid_page *)(uintptr_t)u->uaddr);
    }
    if (req != KVM_RUN || fd < 0 || fd >= 4096 || !run_of[fd])
        return real_ioctl(fd, req, arg);
    struct kvm_run *k = run_of[fd];
    static int again = -1;
    if (again < 0)
        again = getenv("S0_AGAIN") ? atoi(getenv("S0_AGAIN")) : 0;
    for (;;) {
        inject(fd);
        int r = real_ioctl(fd, req, arg);
        if (r == 0)
            watch(k);
        if (r == 0 && k->exit_reason == KVM_EXIT_SYSTEM_EVENT)
            fprintf(stderr, "host: the guest asked to end, GHCB MSR %#llx\n", (unsigned long long)k->system_event.data[0]);
        if (r == 0 && k->exit_reason == KVM_EXIT_SHUTDOWN) {
            fprintf(stderr, "host: the CPU shut down\n");
            if (again-- > 0) {          /* with nothing of the event left for KVM to inject again */
                struct kvm_vcpu_events e;
                memset(&e, 0, sizeof e);
                real_ioctl(fd, KVM_GET_VCPU_EVENTS, &e);
                e.exception.injected = e.exception.pending = e.nmi.injected = e.nmi.pending = e.interrupt.injected = 0;
                fprintf(stderr, "host: running it again (%d)\n", real_ioctl(fd, KVM_SET_VCPU_EVENTS, &e));
                continue;
            }
        }
        return r;
    }
}
