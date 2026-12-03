// modus-shim.c — run a hosted-aarch64 modus image natively on macOS
// (docs/macos-hosting.md, M0/M2).
//
// The image is the ordinary Linux/aarch64 ELF, built with the Darwin layout
// (MODUS_DARWIN=1 MODUS_CODE_BASE=... MODUS_CONV_DELTA=... ...), embedded in
// this executable's own signed __TEXT,__modus section.  At start-up the shim:
//
//   1. mach_vm_remaps those signed pages to the image's link address (the
//      hosted equivalent of the RPi head.S MMU remap): the image is not PIC,
//      and macOS will not let anything create executable pages at a fixed
//      address any other way;
//   2. maps the page one 16 KB below the code base and stores the address of
//      the syscall stub in its first word — the slot the image's syscall
//      sites load (translate-aarch64 A64-SVC);
//   3. builds the Linux initial stack (argc, argv, envp, auxv) on a fresh
//      stack and jumps to the ELF entry.
//
// Everything else — the runtime-data region, the heap, the (absent) JIT
// arena — the image's own boot stub maps, through the syscall translator
// below, exactly as it does on Linux.

#include <errno.h>
#include <stdint.h>
// host/macos/modus-audio.c: the speaker, pseudo-syscalls 1010-1012, every Apple target.
extern int64_t modus_audio_call(int64_t nr, int64_t a0, int64_t a1);
#include <fcntl.h>
#include <dirent.h>
#include <dlfcn.h>
#include <mach-o/dyld.h>
#include <mach-o/getsect.h>
#include <libgen.h>
#include <mach-o/ldsyms.h>
#include <mach/mach.h>
#include <TargetConditionals.h>
#if TARGET_OS_IPHONE
// iOS: mach_vm.h is unsupported, but the vm_* calls take the same arguments and
// their addresses are 64-bit on arm64.  No JIT there (no MAP_JIT without the
// entitlement; pthread_jit_write_protect_np unavailable): the iOS image is
// built with MODUS_NO_JIT, so the JIT paths below never run.
#include <mach/vm_map.h>
typedef vm_address_t modus_vaddr_t;
typedef vm_size_t modus_vsize_t;
#define mach_vm_remap vm_remap
#define mach_vm_allocate vm_allocate
#else
#include <mach/mach_vm.h>
typedef mach_vm_address_t modus_vaddr_t;
typedef mach_vm_size_t modus_vsize_t;
#endif
#include <os/os_sync_wait_on_address.h>
#include <os/clock.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <sched.h>
#include <sys/socket.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/utsname.h>
#include <time.h>
#include <unistd.h>

// MAP_JIT's per-thread write/execute switch — macOS only (see the iOS note at
// the mach includes).
static inline void modus_jit_wp(int executable) {
#if TARGET_OS_IPHONE
    (void)executable;
#else
    pthread_jit_write_protect_np(executable);
#endif
}

extern void modus_syscall_stub(void);
extern int64_t modus_keychain_call(int64_t nr, int64_t a0, int64_t a1, int64_t a2);   // host/macos/modus-keychain.m

extern void modus_enter(uint64_t sp, uint64_t entry) __attribute__((noreturn));
// sigaltstack is prohibited on watchOS and tvOS: there the fault handler runs on the
// faulting thread's own stack.
#define MODUS_NO_ALTSTACK (TARGET_OS_WATCH || TARGET_OS_TV)
static inline void modus_altstack(stack_t *ss) {
#if MODUS_NO_ALTSTACK
    (void)ss;
#else
    sigaltstack(ss, NULL);
#endif
}
// A WATCH (watchOS on a device, not the Simulator) refuses sigaction on a fatal signal -- the app is killed
// ("sigaction on fatal signals is not supported").  So there is no fault reporter and no recovery from a fault:
// the image's handlers for them are accepted and dropped, and a fault ends the app with a crash report.
#if TARGET_OS_WATCH && !TARGET_OS_SIMULATOR
#define MODUS_NO_FATAL_SIGNALS 1
#else
#define MODUS_NO_FATAL_SIGNALS 0
#endif
static int fatal_signal(int sig) {
    return sig == SIGSEGV || sig == SIGBUS || sig == SIGILL || sig == SIGTRAP || sig == SIGFPE ||
           sig == SIGABRT || sig == SIGSYS;
}

// The thread the image STARTED on: Linux's thread-group leader, whose TID is
// the PID.  The process's main thread on macOS; on iOS a thread of its own,
// because the main thread belongs to UIKit (below).
static __thread int image_leader;

#if TARGET_OS_IPHONE
// AN iOS APP MUST FINISH LAUNCHING WITHIN 20 SECONDS, or FrontBoard's launch
// watchdog kills it (0x8BADF00D, "process-launch watchdog transgression":
// measured on an iPhone 15 Pro, every run over 20 s).  Launching finishes
// when UIApplicationMain has called the delegate's didFinishLaunching, so the
// main thread runs UIKit and the image runs on a thread of its own.  The
// delegate class is built at run time so the shim stays C.
#include <objc/runtime.h>
#include <objc/message.h>
#include <CoreFoundation/CoreFoundation.h>
// host/ios/modus-ui.m (host/watch/modus-watch.swift on watchOS): a framebuffer
// and touch events for the image.
extern void modus_ui_init(void);
extern void modus_ui_start(void *scene);
extern void modus_ui_opened(void *contexts);
extern int64_t modus_ui_call(int64_t nr, int64_t a0, int64_t a1, int64_t a2, int64_t a3);
extern int64_t modus_objc_call(int64_t frame);                              // host/ios/modus-objc.m
extern int64_t modus_swift_call(int64_t frame);                             // host/ios/modus-swift.m
#if TARGET_OS_WATCH
// watchOS has no public UIKit: the SwiftUI app in host/watch/modus-watch.swift
// owns the main thread instead.
extern void modus_watch_main(void) __attribute__((noreturn));
#else
extern int UIApplicationMain(int argc, char **argv, CFStringRef principal, CFStringRef delegate);
static signed char modus_did_finish(void *self, SEL cmd, void *app, void *opts) {
    (void)self; (void)cmd; (void)opts;
    // Keep the screen from AUTO-LOCKING while modus is in front: a locked
    // device backgrounds the app and iOS suspends it within seconds, which
    // froze long runs mid-way.  (A lock by the user still suspends it.)
    ((void (*)(void *, SEL, signed char))objc_msgSend)(app, sel_registerName("setIdleTimerDisabled:"), 1);
    return 1;
}
// THE SCENE, not the application, owns the window (iOS 27 refuses the legacy
// lifecycle).  UIKit calls this on the main thread when it connects the scene.
static void modus_scene_will_connect(void *self, SEL cmd, void *scene, void *session, void *opts) {
    (void)self; (void)cmd; (void)session;
    modus_ui_start(scene);
    // what the app was LAUNCHED WITH: a file opened with it, or a link in its URL scheme
    if (opts) modus_ui_opened(((void *(*)(void *, SEL))objc_msgSend)(opts, sel_registerName("URLContexts")));
}
// ...and what is OPENED WITH IT while it runs (host/ios/modus-ui.m keeps them for the image: 1009).
static void modus_scene_open_urls(void *self, SEL cmd, void *scene, void *contexts) {
    (void)self; (void)cmd; (void)scene;
    modus_ui_opened(contexts);
}
#endif
struct image_start { uint64_t sp, entry; };
static void *image_thread(void *arg) {
    struct image_start st = *(struct image_start *)arg;
    // sigaltstack is per thread: the fault handler needs one here too.
    stack_t ss = { .ss_sp = malloc(1 << 16), .ss_size = 1 << 16, .ss_flags = 0 };
    modus_altstack(&ss);
    image_leader = 1;
    modus_enter(st.sp, st.entry);
}
static void run_image_beside_uikit(int argc, char **argv, uint64_t sp, uint64_t entry)
    __attribute__((noreturn));
static void run_image_beside_uikit(int argc, char **argv, uint64_t sp, uint64_t entry) {
    static struct image_start st;
    st.sp = sp; st.entry = entry;
    modus_ui_init();
    pthread_attr_t at; pthread_attr_init(&at);
    pthread_attr_setdetachstate(&at, PTHREAD_CREATE_DETACHED);
    pthread_t th;
    if (pthread_create(&th, &at, image_thread, &st) != 0) {
        fprintf(stderr, "modus-shim: could not start the image thread\n");
        _exit(1);
    }
#if TARGET_OS_WATCH
    (void)argc; (void)argv;
    modus_watch_main();
#else
    Class c = objc_allocateClassPair(objc_getClass("UIResponder"), "ModusAppDelegate", 0);
    class_addMethod(c, sel_registerName("application:didFinishLaunchingWithOptions:"),
                    (IMP)modus_did_finish, "c@:@@");
    objc_registerClassPair(c);
    Class sc = objc_allocateClassPair(objc_getClass("UIResponder"), "ModusSceneDelegate", 0);
    class_addMethod(sc, sel_registerName("scene:willConnectToSession:options:"),
                    (IMP)modus_scene_will_connect, "v@:@@@");
    class_addMethod(sc, sel_registerName("scene:openURLContexts:"), (IMP)modus_scene_open_urls, "v@:@@");
    // UIKit refuses a scene delegate that does not declare the protocol.
    class_addProtocol(sc, objc_getProtocol("UIWindowSceneDelegate"));
    objc_registerClassPair(sc);
    UIApplicationMain(argc, argv, NULL, CFSTR("ModusAppDelegate"));
    _exit(0);   // UIApplicationMain does not return; the image's exit() ends the app
#endif
}
#endif

#if defined(MODUS_MAC_GUI)
// THE MACOS WINDOW (build-macos.sh --gui).  AppKit owns the main thread: its run loop must be there.
// The image runs on a thread of its own, exactly as on iOS, and reaches the window through the
// pseudo-syscalls 1001-1008, which modus-ui-mac.m answers.  host/macos/modus-ui-mac.m.
extern void modus_mac_init(void);
extern void modus_mac_main(void) __attribute__((noreturn));
extern int64_t modus_mac_call(int64_t nr, int64_t a0, int64_t a1, int64_t a2, int64_t a3);
extern int64_t modus_objc_call(int64_t frame);   // host/ios/modus-objc.m: built into the Mac window too
extern int64_t modus_swift_call(int64_t frame);  // host/ios/modus-swift.m: the registry; host/macos/swift/ fills it
extern void modus_mac_wait_ready(void);          // host/macos/modus-ui-mac.m: until the window is up
struct mac_image_start { uint64_t sp, entry; };
static void *mac_image_thread(void *arg) {
    struct mac_image_start st = *(struct mac_image_start *)arg;
    stack_t ss = { .ss_sp = malloc(1 << 16), .ss_size = 1 << 16, .ss_flags = 0 };
    modus_altstack(&ss);
    image_leader = 1;
    modus_enter(st.sp, st.entry);
}
static void run_image_beside_appkit(uint64_t sp, uint64_t entry) __attribute__((noreturn));
static void run_image_beside_appkit(uint64_t sp, uint64_t entry) {
    static struct mac_image_start st;
    st.sp = sp; st.entry = entry;
    modus_mac_init();
    pthread_attr_t at; pthread_attr_init(&at);
    pthread_attr_setdetachstate(&at, PTHREAD_CREATE_DETACHED);
    pthread_t th;
    if (pthread_create(&th, &at, mac_image_thread, &st) != 0) {
        fprintf(stderr, "modus-shim: could not start the image thread\n");
        _exit(1);
    }
    modus_mac_main();
}
#endif

// THE LINUX WORD.  Every syscall argument and result is a 64-bit register on the image's side; a C long is
// 32 bits on a watch (arm64_32, ILP32), so the syscall interface says int64_t, and an address in one of these
// words reaches C through uintptr_t (an arm64_32 layout lies below 4 GB: image-segments.sh MODUS_SEGMENT_SHIFT).
typedef int64_t lw;
#define PTR(x) ((void *)(uintptr_t)(x))

#define PAGE16K 0x4000ULL
#define ROUND_UP(x, a) (((x) + (a) - 1) & ~((a) - 1))

static void die(const char *what, long code) {
    fprintf(stderr, "modus-shim: %s (%ld)\n", what, code);
    _exit(111);
}

// ---------------------------------------------------------------- errno ---
// Darwin errno -> Linux errno, for the values that differ.  The image checks
// results as -errno the Linux way.
static lw lx_errno(int e) {
    switch (e) {
    case EAGAIN:       return 11;
    case EINPROGRESS:  return 115;
    case EALREADY:     return 114;
    case ENOTSOCK:     return 88;
    case EDESTADDRREQ: return 89;
    case EMSGSIZE:     return 90;
    case EPROTOTYPE:   return 91;
    case ENOPROTOOPT:  return 92;
    case EPROTONOSUPPORT: return 93;
    case ENOTSUP:      return 95;
    case EAFNOSUPPORT: return 97;
    case EADDRINUSE:   return 98;
    case EADDRNOTAVAIL: return 99;
    case ENETDOWN:     return 100;
    case ENETUNREACH:  return 101;
    case ECONNABORTED: return 103;
    case ECONNRESET:   return 104;
    case ENOBUFS:      return 105;
    case EISCONN:      return 106;
    case ENOTCONN:     return 107;
    case ETIMEDOUT:    return 110;
    case ECONNREFUSED: return 111;
    case ELOOP:        return 40;
    case ENAMETOOLONG: return 36;
    case EHOSTUNREACH: return 113;
    case ENOTEMPTY:    return 39;
    case ENOLCK:       return 37;
    case ENOSYS:       return 38;
    default:           return e;   // 1..34 agree
    }
}
#define RET(expr) do { lw _r = (lw)(expr); return _r < 0 ? -lx_errno(errno) : _r; } while (0)

// ------------------------------------------------------- flag / constant ---
static int dx_dirfd(lw fd) { return (int)fd == -100 ? AT_FDCWD : (int)fd; }   // Linux AT_FDCWD = -100

static int dx_open_flags(lw f) {
    int o = (int)(f & 3);                          // O_RDONLY/O_WRONLY/O_RDWR agree
    if (f & 0x40)     o |= O_CREAT;
    if (f & 0x80)     o |= O_EXCL;
    if (f & 0x100)    o |= O_NOCTTY;
    if (f & 0x200)    o |= O_TRUNC;
    if (f & 0x400)    o |= O_APPEND;
    if (f & 0x800)    o |= O_NONBLOCK;
    if (f & 0x14000)  o |= O_DIRECTORY;            // aarch64 0x4000; the runtime may pass x86-64's 0x10000
    if (f & 0x8000)   o |= O_NOFOLLOW;
    if (f & 0x80000)  o |= O_CLOEXEC;
    return o;
}

static int dx_at_flags(lw f) {
    int o = 0;
    if (f & 0x100) o |= AT_SYMLINK_NOFOLLOW;
    if (f & 0x200) o |= AT_REMOVEDIR;              // same bit Linux uses for unlinkat
    return o;
}

static clockid_t dx_clock(lw c) {
    switch (c) {
    case 0: return CLOCK_REALTIME;
    case 1: return CLOCK_MONOTONIC;
    case 2: return CLOCK_PROCESS_CPUTIME_ID;
    case 3: return CLOCK_THREAD_CPUTIME_ID;
    case 4: return CLOCK_MONOTONIC_RAW;
    case 7: return CLOCK_MONOTONIC;                // BOOTTIME
    default: return CLOCK_REALTIME;
    }
}

// Linux aarch64 struct stat (128 bytes).
struct lx_stat {
    uint64_t dev, ino; uint32_t mode, nlink, uid, gid; uint64_t rdev, pad1;
    int64_t size; int32_t blksize, pad2; int64_t blocks;
    int64_t atime, atime_ns, mtime, mtime_ns, ctime, ctime_ns; uint32_t unused[2];
};
static void to_lx_stat(const struct stat *s, struct lx_stat *l) {
    memset(l, 0, sizeof *l);
    l->dev = s->st_dev; l->ino = s->st_ino; l->mode = s->st_mode; l->nlink = s->st_nlink;
    l->uid = s->st_uid; l->gid = s->st_gid; l->rdev = s->st_rdev; l->size = s->st_size;
    l->blksize = s->st_blksize; l->blocks = s->st_blocks;
    l->atime = s->st_atimespec.tv_sec; l->atime_ns = s->st_atimespec.tv_nsec;
    l->mtime = s->st_mtimespec.tv_sec; l->mtime_ns = s->st_mtimespec.tv_nsec;
    l->ctime = s->st_ctimespec.tv_sec; l->ctime_ns = s->st_ctimespec.tv_nsec;
}

// Linux aarch64 struct timespec (and timeval): two 64-bit words.  Darwin's is the same on LP64 and narrower on a
// watch, so every one that crosses is converted.
struct lx_timespec { int64_t sec, nsec; };
static void to_lx_timespec(const struct timespec *t, struct lx_timespec *l) {
    if (l) { l->sec = t->tv_sec; l->nsec = t->tv_nsec; }
}

// JIT regions: MAP_JIT memory is writable OR executable per thread, never
// both (pthread_jit_write_protect_np).  The image writes code and then runs
// it exactly as on Linux; the fault handler below flips the mode.
#define MAXJIT 64
static struct { uint64_t lo, hi; } jit_regions[MAXJIT];
static int n_jit;
static int in_jit(uint64_t a) {
    for (int i = 0; i < n_jit; i++) if (a >= jit_regions[i].lo && a < jit_regions[i].hi) return 1;
    return 0;
}

// RESERVED RANGES: the runtime-data region, heap and JIT arena of an image
// running in place, which the executable reserves as zero-fill segments
// (host/macos/image-segments.sh) so nothing else can take the address space
// before the image's boot stub maps them.  A fixed request that lies inside
// one maps OVER it in place.
#define MAXRES 4
static struct { uint64_t lo, hi; } reserved[MAXRES];
static int n_reserved;
static int in_reserved(uint64_t a, uint64_t len) {
    for (int i = 0; i < n_reserved; i++)
        if (a >= reserved[i].lo && a + len <= reserved[i].hi) return 1;
    return 0;
}
static void note_reservation(const char *seg) {
    unsigned long n = 0;
    uint8_t *p = getsectiondata(&_mh_execute_header, seg, "__reserve", &n);
    if (p && n && n_reserved < MAXRES) {
        reserved[n_reserved].lo = (uint64_t)(uintptr_t)p;
        reserved[n_reserved].hi = (uint64_t)(uintptr_t)p + n;
        n_reserved++;
    }
}

// PRELOADED JIT CODE: an app built from a snapshot (host/macos/image-
// segments.sh, MODUS_CORE) carries the arena's code pages as the signed,
// read-only segment __MODUSC at the arena base, and reserves the rest of the
// arena as __MODUSA.  The boot stub still asks for the whole arena there: it
// is already in place, so answer with its address and map nothing.
static uint64_t preloaded_lo;

// THE ARENA'S DATA END IS NOT MAP_JIT.  Data pages (linkage cells, mutex
// cells: mvm-eval.lisp %JIT-DATA-PAGE) grow down from the arena's top, and
// image code writes them on every lock.  Inside MAP_JIT each such write
// faulted the thread into write mode and its return to JIT code faulted it
// back -- two signals, ~4 us, per lock and per unlock (measured: bt:with-lock-
// held 80 us).  So a JIT region big enough to be the arena keeps its top
// JIT_DATA_SLICE as ordinary RW memory.  Code grows up from the bottom and
// uses a quarter of the arena; should it ever reach the slice, the exec fault
// there is reported by name (on_fault) rather than flipped.
#define JIT_DATA_SLICE (16ull << 20)
static uint64_t data_slice_lo, data_slice_hi;
static uint64_t jit_split(void *p, uint64_t len) {
    if (len < (64ull << 20)) return len;
    uint64_t lo = (uint64_t)(uintptr_t)p + len - JIT_DATA_SLICE;
    munmap((void *)(uintptr_t)lo, JIT_DATA_SLICE);
    void *d = mmap((void *)(uintptr_t)lo, JIT_DATA_SLICE, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1, 0);
    if (d == MAP_FAILED) {
        // Put it back as it was: slower, still correct.
        fprintf(stderr, "modus-shim: could not map the arena's data end RW (%s); keeping MAP_JIT\n", strerror(errno));
        mmap((void *)(uintptr_t)lo, JIT_DATA_SLICE, PROT_READ | PROT_WRITE | PROT_EXEC,
             MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
        return len;
    }
    data_slice_lo = lo; data_slice_hi = lo + JIT_DATA_SLICE;
    return len - JIT_DATA_SLICE;
}

// MODUS_SHIM_RESIDENT=1: at exit, which pages of each large mapping the image ever touched (mincore), to size
// a layout by what is used rather than by what is reserved -- the runtime region is ~800 MB of address space.
#define MAXBIG 16
static struct { uint64_t lo, len; } big_maps[MAXBIG];
static int n_big;
static void note_big(uint64_t lo, uint64_t len) {
    if (len >= (8ull << 20) && n_big < MAXBIG) { big_maps[n_big].lo = lo; big_maps[n_big].len = len; n_big++; }
}
static void report_resident(void) {
    if (!getenv("MODUS_SHIM_RESIDENT")) return;
    for (int i = 0; i < n_big; i++) {
        uint64_t lo = big_maps[i].lo, len = big_maps[i].len, pages = len / PAGE16K, run = 0, total = 0;
        char *vec = malloc((size_t)pages);
        if (!vec || mincore((void *)(uintptr_t)lo, (size_t)len, vec) != 0) { free(vec); continue; }
        fprintf(stderr, "modus-shim: mapping %#llx +%#llx:", (unsigned long long)lo, (unsigned long long)len);
        for (uint64_t p = 0; p <= pages; p++) {
            int in = p < pages && (vec[p] & 1);
            if (in) { if (!run) run = p + 1; total++; }
            else if (run) {
                fprintf(stderr, " [+%#llx,+%#llx)", (unsigned long long)((run - 1) * PAGE16K), (unsigned long long)(p * PAGE16K));
                run = 0;
            }
        }
        fprintf(stderr, "  %llu KB resident\n", (unsigned long long)(total * PAGE16K >> 10));
        free(vec);
    }
}

static lw dx_mmap_1(lw addr, lw len, lw prot, lw flags, lw fd, lw off);
static lw dx_mmap(lw addr, lw len, lw prot, lw flags, lw fd, lw off) {
    lw r = dx_mmap_1(addr, len, prot, flags, fd, off);
    if (r >= 0 || r < -4096) note_big((uint64_t)r, (uint64_t)len);
    return r;
}

static lw dx_mmap_1(lw addr, lw len, lw prot, lw flags, lw fd, lw off) {
    if (preloaded_lo && (uint64_t)addr == preloaded_lo) return addr;
    int f = (int)(flags & 3);                      // SHARED/PRIVATE agree
    if (flags & 0x20) f |= MAP_ANON;
    int noreplace = (flags & 0x100000) != 0;       // MAP_FIXED_NOREPLACE
    int jit = (prot & PROT_EXEC) && (flags & 0x20);
    // A JIT request names its address as a HINT (Darwin refuses MAP_JIT with MAP_FIXED); inside a reservation
    // it is ours just the same.
    if (((flags & 0x10) || noreplace || jit) && addr && in_reserved((uint64_t)addr, (uint64_t)len)) {
        // Ours already: map over the reservation at exactly that address.
        // JIT memory cannot be MAP_FIXED on Darwin, so release the range and
        // take it back as MAP_JIT at the (now free) address; where there is
        // no JIT (iOS without the entitlement) it becomes plain RW data.
        if (jit) {
            munmap(PTR(addr), (size_t)len);
            void *p = mmap(PTR(addr), (size_t)len, (int)prot, f | MAP_JIT, (int)fd, (off_t)off);
            if (p == PTR(addr)) {
                uint64_t jl = jit_split(p, (uint64_t)len);
                if (n_jit < MAXJIT) { jit_regions[n_jit].lo = (uint64_t)(uintptr_t)p; jit_regions[n_jit].hi = (uint64_t)(uintptr_t)p + jl; n_jit++; }
                modus_jit_wp(1);
                return (lw)(uintptr_t)p;
            }
            if (p != MAP_FAILED) munmap(p, (size_t)len);
            prot &= ~PROT_EXEC;
        }
        void *p = mmap(PTR(addr), (size_t)len, (int)prot, f | MAP_FIXED, (int)fd, (off_t)off);
        return p == MAP_FAILED ? -lx_errno(errno) : (lw)(uintptr_t)p;
    }
    // macOS refuses RWX anonymous memory without MAP_JIT, and MAP_JIT with
    // MAP_FIXED; it does honour MAP_JIT's address HINT (probed), which keeps
    // the JIT arena at its fixed address for save-and-die.
    if (jit) f |= MAP_JIT;
    else if ((flags & 0x10) && !noreplace) f |= MAP_FIXED;
    void *p = mmap(PTR(addr), (size_t)len, (int)prot, f, (int)fd, (off_t)off);
    if (p != MAP_FAILED && jit) {
        if (noreplace && (lw)(uintptr_t)p != addr) { munmap(p, (size_t)len); return -17; }
        uint64_t jl = jit_split(p, (uint64_t)len);
        if (n_jit < MAXJIT) { jit_regions[n_jit].lo = (uint64_t)(uintptr_t)p; jit_regions[n_jit].hi = (uint64_t)(uintptr_t)p + jl; n_jit++; }
        modus_jit_wp(1);           // running mode: executable
        return (lw)(uintptr_t)p;
    }
    if (p == MAP_FAILED && (prot & PROT_EXEC) && (prot & PROT_WRITE) && addr == 0) {
        // An unfixed RWX request is the runtime's exec-page primitive with no
        // JIT arena: on an M0 (JIT-off) image it only ever holds DATA (the GC
        // bitmaps).  Give it RW.  Real JIT pages need MAP_JIT and
        // pthread_jit_write_protect_np — M3.
        static int said;
        if (!said) { said = 1; fprintf(stderr, "modus-shim: RWX mmap refused by macOS; mapping RW (no JIT)\n"); }
        p = mmap(NULL, (size_t)len, (int)(prot & ~PROT_EXEC), f, (int)fd, (off_t)off);
    }
    if (p == MAP_FAILED) return -lx_errno(errno);
    if (noreplace && (lw)(uintptr_t)p != addr) { munmap(p, (size_t)len); return -17; }   // EEXIST
    return (lw)(uintptr_t)p;
}

// ------------------------------------------------------------- signals ---
// Linux and Darwin agree on most signal numbers but not all.
static int dx_sig(lw l) {
    switch (l) {
    case 7:  return SIGBUS;   case 10: return SIGUSR1;  case 12: return SIGUSR2;
    case 17: return SIGCHLD;  case 18: return SIGCONT;  case 19: return SIGSTOP;
    case 20: return SIGTSTP;  case 23: return SIGURG;   case 29: return SIGIO;
    case 31: return SIGSYS;   default: return (int)l;   // 1-6, 8, 9, 11, 13-16, 21-22, 24-28
    }
}
static sigset_t dx_sigset(uint64_t lx) {
    sigset_t s; sigemptyset(&s);
    for (long l = 1; l < 32; l++) if (lx & (1ULL << (l - 1))) sigaddset(&s, dx_sig(l));
    return s;
}
static uint64_t lx_sigset(sigset_t s) {
    uint64_t m = 0;
    for (long l = 1; l < 32; l++) if (sigismember(&s, dx_sig(l))) m |= 1ULL << (l - 1);
    return m;
}
// Linux aarch64 struct sigaction as rt_sigaction takes it.
struct lx_sigaction { uint64_t handler, flags, restorer, mask; };

// SIGSEGV and SIGBUS stay the shim's own (the JIT mode flip must see them
// first); what the image registers for them is kept here and chained to.
// SIGFPE and SIGILL too: the image's stub READS its siginfo and ucontext (translate-aarch64
// A64-EMIT-FAULT-RECORD: si_addr, the interrupted SP and PC), in Linux's layouts, so every
// signal it handles must reach it through ON_FAULT, which builds those (LX_FAULT_FRAMES).
static struct lx_sigaction image_fault_handler[4];      // [0] SEGV, [1] BUS, [2] FPE, [3] ILL
static int fault_slot(int sig) {
    return sig == SIGSEGV ? 0 : sig == SIGBUS ? 1 : sig == SIGFPE ? 2 : sig == SIGILL ? 3 : -1;
}
static const int fault_slot_lx_sig[4] = { 11, 7, 8, 4 };

static lw dx_rt_sigaction(lw lsig, struct lx_sigaction *nw, struct lx_sigaction *old) {
    int sig = dx_sig(lsig);
    int slot = fault_slot(sig);
    if (slot >= 0) {
        if (old) *old = image_fault_handler[slot];
        if (nw) image_fault_handler[slot] = *nw;
        return 0;
    }
    if (MODUS_NO_FATAL_SIGNALS && fatal_signal(sig)) {
        if (old) memset(old, 0, sizeof *old);
        return 0;
    }
    struct sigaction dn, dold; memset(&dn, 0, sizeof dn);
    if (nw) {
        // The image's handler (translate-aarch64 trap #x0520) is a stub that
        // ignores its arguments and branches into the armed handler-case
        // frame without returning, so Darwin can call it directly.
        dn.sa_sigaction = (void (*)(int, siginfo_t *, void *))(uintptr_t)nw->handler;
        int f = 0;
        if (nw->flags & 0x4)        f |= SA_SIGINFO;
        if (nw->flags & 0x08000000) f |= SA_ONSTACK;
        if (nw->flags & 0x10000000) f |= SA_RESTART;
        if (nw->flags & 0x40000000) f |= SA_NODEFER;
        if (nw->flags & 0x80000000) f |= SA_RESETHAND;
        dn.sa_flags = f;
        dn.sa_mask = dx_sigset(nw->mask);
    }
    if (sigaction(sig, nw ? &dn : NULL, &dold) < 0) return -lx_errno(errno);
    if (old) {
        old->handler = (uint64_t)(uintptr_t)dold.sa_sigaction;
        old->flags = ((dold.sa_flags & SA_SIGINFO) ? 0x4 : 0) | ((dold.sa_flags & SA_NODEFER) ? 0x40000000 : 0)
                   | ((dold.sa_flags & SA_RESTART) ? 0x10000000 : 0) | ((dold.sa_flags & SA_ONSTACK) ? 0x08000000 : 0);
        old->restorer = 0; old->mask = lx_sigset(dold.sa_mask);
    }
    return 0;
}

// sigaltstack(2): Linux's stack_t is { ss_sp, int ss_flags, ss_size }, Darwin's { ss_sp, ss_size,
// int ss_flags }; SS_ONSTACK is 1 in both, SS_DISABLE 2 on Linux and 4 here.  The image arms one per
// thread (trap #x0520 for main, net/hosted-sync %THR-SIGALTSTACK for a worker) for SA_ONSTACK.
struct lx_stack { uint64_t sp; int32_t flags, pad; uint64_t size; };
static lw dx_sigaltstack(const struct lx_stack *nw, struct lx_stack *old) {
#if MODUS_NO_ALTSTACK
    if (old) memset(old, 0, sizeof *old);
    (void)nw; return 0;                     // none here: a fault is handled on the faulting stack
#else
    stack_t dn, dold;
    if (nw) {
        memset(&dn, 0, sizeof dn);
        dn.ss_sp = (void *)(uintptr_t)nw->sp; dn.ss_size = (size_t)nw->size;
        dn.ss_flags = (nw->flags & 2) ? SS_DISABLE : 0;
    }
    if (sigaltstack(nw ? &dn : NULL, &dold) < 0) return -lx_errno(errno);
    if (old) {
        old->sp = (uint64_t)(uintptr_t)dold.ss_sp; old->size = dold.ss_size; old->pad = 0;
        old->flags = ((dold.ss_flags & SS_ONSTACK) ? 1 : 0) | ((dold.ss_flags & SS_DISABLE) ? 2 : 0);
    }
    return 0;
#endif
}

static lw dx_rt_sigprocmask(lw how, const uint64_t *set, uint64_t *old) {
    int h = how == 0 ? SIG_BLOCK : how == 1 ? SIG_UNBLOCK : SIG_SETMASK;
    sigset_t ns, os; if (set) ns = dx_sigset(*set);
    if (sigprocmask(h, set ? &ns : NULL, &os) < 0) return -lx_errno(errno);
    if (old) *old = lx_sigset(os);
    return 0;
}

// ----------------------------------------------------------- directories ---
// getdents64 reads packed linux_dirent64 records from an fd.  Darwin has no
// public equivalent, so keep a DIR* per fd (fdopendir on a dup, so closedir
// cannot close the image's fd) and refill from readdir; one record that did
// not fit waits for the next call.
struct lx_dirent64 { uint64_t ino; int64_t off; uint16_t reclen; uint8_t type; char name[]; };
#define MAXDIRFD 1024
static DIR *dirs[MAXDIRFD];
static struct dirent *pending[MAXDIRFD];

static lw dx_getdents64(lw fd, uint8_t *buf, lw len) {
    if (fd < 0 || fd >= MAXDIRFD) return -9;       // EBADF
    if (!dirs[fd]) {
        int d = dup((int)fd);
        if (d < 0) return -lx_errno(errno);
        if (!(dirs[fd] = fdopendir(d))) { close(d); return -lx_errno(errno); }
    }
    lw used = 0;
    for (;;) {
        struct dirent *e = pending[fd] ? pending[fd] : readdir(dirs[fd]);
        pending[fd] = NULL;
        if (!e) break;
        size_t nlen = strlen(e->d_name);
        size_t rec = ROUND_UP(sizeof(struct lx_dirent64) + nlen + 1, 8);
        if (used + (lw)rec > len) {
            if (used == 0) return -22;             // EINVAL: buffer too small
            pending[fd] = e; break;
        }
        struct lx_dirent64 *d = (struct lx_dirent64 *)(buf + used);
        d->ino = e->d_ino; d->off = used + (lw)rec; d->reclen = (uint16_t)rec;
        d->type = e->d_type;                       // DT_* values agree
        memcpy(d->name, e->d_name, nlen + 1);
        used += (lw)rec;
    }
    return used;
}
static void forget_dir(lw fd) {
    if (fd >= 0 && fd < MAXDIRFD && dirs[fd]) { closedir(dirs[fd]); dirs[fd] = NULL; pending[fd] = NULL; }
}

// -------------------------------------------------------------- sockets ---
// Linux sockaddr: u16 family then data; Darwin: u8 length, u8 family, data.
// AF_INET is 2 on both; Linux AF_INET6 = 10, Darwin 30.
static socklen_t dx_sockaddr(const uint8_t *lx, socklen_t len, struct sockaddr_storage *out) {
    if (!lx || len < 2) return 0;
    if (len > sizeof *out) len = sizeof *out;
    memcpy(out, lx, len);
    uint16_t fam = (uint16_t)(lx[0] | (lx[1] << 8));
    ((uint8_t *)out)[0] = (uint8_t)len;
    ((uint8_t *)out)[1] = (uint8_t)(fam == 10 ? AF_INET6 : fam);
    return len;
}
static void lx_sockaddr(const struct sockaddr_storage *d, uint8_t *lx, uint32_t *lxlen, socklen_t dlen) {
    if (!lx || !lxlen) return;
    socklen_t n = dlen < *lxlen ? dlen : *lxlen;
    memcpy(lx, d, n);
    uint16_t fam = ((const uint8_t *)d)[1] == AF_INET6 ? 10 : ((const uint8_t *)d)[1];
    if (n >= 2) { lx[0] = (uint8_t)fam; lx[1] = (uint8_t)(fam >> 8); }
    *lxlen = dlen;
}
static int dx_sockopt(lw level, lw opt, int *dlevel) {
    if (level == 1) {                              // SOL_SOCKET
        *dlevel = SOL_SOCKET;
        switch (opt) {
        case 2: return SO_REUSEADDR;  case 4: return SO_ERROR;   case 6: return SO_BROADCAST;
        case 7: return SO_SNDBUF;     case 8: return SO_RCVBUF;  case 9: return SO_KEEPALIVE;
        case 13: return SO_LINGER;    case 15: return SO_REUSEPORT;
        case 20: return SO_RCVTIMEO;  case 21: return SO_SNDTIMEO;
        default: return -1;
        }
    }
    *dlevel = (int)level;                          // IPPROTO_TCP = 6, TCP_NODELAY = 1 agree
    return (int)opt;
}
static lw dx_socket(lw domain, lw type, lw proto) {
    int d = domain == 10 ? AF_INET6 : (int)domain;
    int fd = socket(d, (int)(type & 0xF), (int)proto);   // SOCK_STREAM/DGRAM agree
    if (fd < 0) return -lx_errno(errno);
    if (type & 0x800) fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);   // SOCK_NONBLOCK
    if (type & 0x80000) fcntl(fd, F_SETFD, FD_CLOEXEC);                     // SOCK_CLOEXEC
    int one = 1; setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one); // Linux callers expect EPIPE
    return fd;
}

// A read(2) INTO the JIT arena fails with EFAULT: the kernel's copy-out does
// not honour the thread's MAP_JIT write mode, and no fault reaches the flip
// handler.  (Restoring a core reads its JIT pages straight into the arena.)
// Read into ordinary memory and copy in with write mode open.
static int jit_overlap(uint64_t p, uint64_t n) { return n && (in_jit(p) || in_jit(p + n - 1)); }
static lw jit_read(int fd, void *buf, size_t n) {
    if (!jit_overlap((uint64_t)(uintptr_t)buf, n)) {
        lw r = read(fd, buf, n);
        if (getenv("MODUS_SHIM_TRACE") && (r < 0 || (size_t)r < n))
            fprintf(stderr, "modus-shim: read(fd=%d, buf=%p, n=%zu) = %lld\n", fd, buf, n, (long long)r);
        return r;
    }
    void *tmp = malloc(n);
    if (!tmp) { errno = ENOMEM; return -1; }
    lw r = read(fd, tmp, n);
    int e = errno;
    if (r > 0) {
        modus_jit_wp(0);
        memcpy(buf, tmp, (size_t)r);
        modus_jit_wp(1);
    }
    free(tmp);
    errno = e;
    return r;
}

// -------------------------------------------------------------- threads ---
// The image's threads are Linux threads: clone(CLONE_VM|...|CLONE_THREAD|
// PARENT_SETTID|CHILD_CLEARTID) with a stack of its own, a per-thread window
// delta (translate-aarch64.lisp, THE PER-THREAD WINDOW, AARCH64), exit(93) for
// the thread alone, and a join that polls the TID word the kernel clears.
//
// clone returns TWICE, in the parent and in the child, with every register
// but x0 and SP the parent's.  A pthread cannot be born that way, so the
// stub's frame (every register at the call) is copied into a resume context
// and the new pthread jumps into the image with it: PC = the instruction after
// the stub call, SP = the image's stack, x0 = 0.  The C pthread's own stack
// is left behind after that; syscalls from the thread run on the image's
// stack, as the main thread's do.
//
// The delta lives in a pthread key the image reads at TPIDRRO_EL0 + 8*key.
// Keys are handed out lowest-free-first, so creating keys until we hold
// MODUS_TSD_KEY reserves it; the image was linked against the same number
// (hosted-layout-env.lisp +LAYOUT-DARWIN-TSD-KEY+).
//
// WHERE A POINTER IS 4 BYTES (a watch, arm64_32) so is a TSD slot, and the image's 8-byte read at TPIDRRO_EL0 +
// 8*K spans slots 2K and 2K+1: such an image is linked with K = 150 (hosted-layout-env MODUS_DARWIN_TSD_KEY),
// and the delta's two halves live in keys 300 and 301.
#define MODUS_TSD_KEY 300
#define LX_SYS_SET_THREAD_DELTA 1000     // translate-aarch64 +A64-DARWIN-SYS-SET-THREAD-DELTA+
#define LX_SYS_BACKTRACE 1081           // the caller's frame chain: see modus_backtrace
#define LX_SYS_MLOCK 1020                // natrium's secret arena (gossamer): mlock(addr, len).  Linux's
                                         // aarch64 mlock is 228, which the shim faults on, so Darwin uses this

struct stub_frame {                       // syscall-stub.S, 608 bytes
    uint64_t x1_15[15];                   // x1..x15            @0
    uint64_t x17, x29, x30;               //                    @120
    uint64_t q[48];                       // q0-7, q16-31       @144
    uint64_t x19_28[10];                  // x19..x28           @528
};
struct resume_ctx { uint64_t x[31]; uint64_t sp, pc; };
extern void modus_resume(struct resume_ctx *) __attribute__((noreturn));

static pthread_key_t delta_key;
#if !__LP64__
static pthread_key_t delta_key_hi;              // the delta's high half (see MODUS_TSD_KEY)
#endif
static void set_delta(int64_t d) {
    pthread_setspecific(delta_key, PTR((uint64_t)d));
#if !__LP64__
    pthread_setspecific(delta_key_hi, PTR((uint64_t)d >> 32));
#endif
}
static int64_t get_delta(void) {
    uint64_t d = (uint64_t)(uintptr_t)pthread_getspecific(delta_key);
#if !__LP64__
    d |= (uint64_t)(uintptr_t)pthread_getspecific(delta_key_hi) << 32;
#endif
    return (int64_t)d;
}
static __thread uint32_t *my_ctid;        // CLONE_CHILD_CLEARTID word, or NULL
static __thread int is_clone;             // a thread this shim started

static void reserve_delta_key(void) {
    pthread_key_t k;
    for (;;) {
        if (pthread_key_create(&k, NULL) != 0) die("pthread_key_create failed", 0);
        if (k == MODUS_TSD_KEY) break;
        if (k > MODUS_TSD_KEY) die("the per-thread-window pthread key is already taken", (long)k);
    }
    delta_key = k;
#if !__LP64__
    if (pthread_key_create(&delta_key_hi, NULL) != 0 || delta_key_hi != MODUS_TSD_KEY + 1)
        die("the per-thread-window pthread key's high half is already taken", (long)delta_key_hi);
#endif
}

// A Linux TID is a positive 32-bit number; Darwin's thread ids are 64-bit
// and sequential.  Keep the low 31 bits (distinct for 2^31 consecutive
// threads) and never answer 0, which the join reads as "exited".
static lw lx_tid(uint64_t id) {
    lw t = (lw)(id & 0x7FFFFFFF);
    return t ? t : 1;
}
static lw my_tid(void) {
    if (image_leader) return getpid();          // Linux: the group leader's TID is the PID
    uint64_t id = 0;
    pthread_threadid_np(NULL, &id);
    return lx_tid(id);
}

struct clone_start { struct resume_ctx ctx; int64_t delta; uint32_t *ctid; };

static void *clone_child(void *arg) {
    struct clone_start cs = *(struct clone_start *)arg;
    free(arg);
    is_clone = 1;
    my_ctid = cs.ctid;
    set_delta(cs.delta);                        // the parent's window, as Linux inherits TPIDR_EL0
    // sigaltstack is per thread: the fault handler needs one here too.
    stack_t ss = { .ss_sp = malloc(1 << 16), .ss_size = 1 << 16, .ss_flags = 0 };
    modus_altstack(&ss);
    modus_resume(&cs.ctx);
}

static lw dx_clone(lw flags, lw newsp, uint32_t *ptid, uint32_t *ctid,
                     struct stub_frame *f) {
    if ((flags & 0x10000) == 0) return -38;     // only CLONE_THREAD: fork is not a clone here
    struct clone_start *cs = calloc(1, sizeof *cs);
    for (int i = 1; i <= 15; i++) cs->ctx.x[i] = f->x1_15[i - 1];
    cs->ctx.x[17] = f->x17;
    for (int i = 19; i <= 28; i++) cs->ctx.x[i] = f->x19_28[i - 19];
    cs->ctx.x[29] = f->x29;
    cs->ctx.x[30] = f->x30;
    cs->ctx.x[0] = 0;
    // The stub returns to the instruction after its BLR, which pops the saved
    // LR: start 16 below the new stack so that pop leaves SP where clone put it.
    cs->ctx.sp = (uint64_t)newsp - 16;
    cs->ctx.pc = f->x30;
    cs->delta = get_delta();
    cs->ctid = (flags & 0x200000) ? ctid : NULL;
    pthread_attr_t at;
    pthread_attr_init(&at);
    pthread_attr_setdetachstate(&at, PTHREAD_CREATE_DETACHED);
    pthread_attr_setstacksize(&at, 1 << 18);
    pthread_t th;
    int e = pthread_create(&th, &at, clone_child, cs);
    pthread_attr_destroy(&at);
    if (e) { free(cs); return -lx_errno(e); }
    uint64_t id = 0;
    pthread_threadid_np(th, &id);
    lw tid = lx_tid(id);
    // PARENT_SETTID and CHILD_CLEARTID name the same word here; Linux writes it
    // before clone returns in the parent, and so must we — the join polls it.
    if (flags & 0x100000) __atomic_store_n(ptid, (uint32_t)tid, __ATOMIC_SEQ_CST);
    return tid;
}

static void thread_exit(void) {
    if (my_ctid) {
        __atomic_store_n(my_ctid, 0, __ATOMIC_SEQ_CST);
        os_sync_wake_by_address_all(my_ctid, 4, OS_SYNC_WAKE_BY_ADDRESS_NONE);
    }
    pthread_exit(NULL);
}

// futex(uaddr, op, val, timeout): WAIT and WAKE, private or not.
static lw dx_futex(uint32_t *ua, lw op, lw val, const struct lx_timespec *to) {
    switch (op & 0x7F) {
    case 0: {                                   // FUTEX_WAIT
        if (__atomic_load_n(ua, __ATOMIC_SEQ_CST) != (uint32_t)val) return -11;   // EAGAIN
        int r;
        if (to) {
            uint64_t ns = (uint64_t)to->sec * 1000000000ULL + (uint64_t)to->nsec;
            if (ns == 0) return -110;
            r = os_sync_wait_on_address_with_timeout(ua, (uint64_t)(uint32_t)val, 4,
                    OS_SYNC_WAIT_ON_ADDRESS_NONE, OS_CLOCK_MACH_ABSOLUTE_TIME, ns);
        } else {
            r = os_sync_wait_on_address(ua, (uint64_t)(uint32_t)val, 4, OS_SYNC_WAIT_ON_ADDRESS_NONE);
        }
        if (r >= 0) return 0;
        return errno == ETIMEDOUT ? -110 : errno == EINTR ? -4 : 0;
    }
    case 1: {                                   // FUTEX_WAKE
        if (val <= 0) return 0;
        int r = val == 1 ? os_sync_wake_by_address_any(ua, 4, OS_SYNC_WAKE_BY_ADDRESS_NONE)
                         : os_sync_wake_by_address_all(ua, 4, OS_SYNC_WAKE_BY_ADDRESS_NONE);
        return r == 0 ? 1 : 0;                  // ENOENT: nobody was waiting
    }
    default: return -38;
    }
}

static unsigned char unknown_seen[512];
static void prof_write(void);         // the profiler's output, written at exit (below, with the profiler)

// THE CALLER'S FRAME CHAIN (pseudo-syscall 1081: buffer, capacity in words).  Every compiled function's
// prologue leaves a frame record -- [x29] the caller's x29, [x29+8] the return address -- and the syscall stub
// saved the calling function's x29, so the chain is walkable from here.  Return addresses go out as LINK
// addresses (the slide taken off), so they name themselves through the build's symbol map (MODUS_SYMMAP);
// the count is the result.  Stops at a link that does not go up the stack or goes implausibly far.
static int64_t g_image_slide;
static lw modus_backtrace(uint64_t fp, uint64_t *out, lw cap) {
    lw n = 0;
    uint64_t start = fp;
    while (n < cap && fp >= 4096 && (fp & 7) == 0) {
        uint64_t next = ((uint64_t *)(uintptr_t)fp)[0], ret = ((uint64_t *)(uintptr_t)fp)[1];
        if (ret < 4096) break;
        out[n++] = ret - (uint64_t)g_image_slide;
        if (next <= fp || next - start > (256ull << 20)) break;
        fp = next;
    }
    return n;
}

// C FROM LISP (docs/macos-hosting.md, "C from Lisp"): the image calls any C function -- a framework's, libSystem's
// -- by its address, which it looks up by name.  No glue per API: what to call and with what is the image's
// business, written in Lisp.
//
//   1041 C-CALL rec     REC is a record of raw 64-bit words in the image's memory:
//                         +0 the function's address    +8..+64 x0..x7    +72..+128 d0..d7 (a double's bits)
//                         +136..+192 eight stack words +200 flags: bit 0, the result is floating-point
//                         on return: +208 x0, +216..+240 d0..d3 (a double's bits), +248 x1
//                       -- so a struct comes back too: up to 16 bytes of integers in x0/x1, up to four
//                       doubles (a CGRect, a CLLocationCoordinate2D) in d0..d3.  A LARGER struct (a
//                       CMRotationMatrix, a CGAffineTransform) comes back in memory: flags bit 1, and +208
//                       holds, before the call, where (up to 128 bytes; x8 points there, AAPCS64's way).
//                       The call is made on the calling thread, with whatever it passes.  Arguments in registers
//                       may be any integer, pointer or floating-point kinds, mixed (each takes the next x or d);
//                       stack arguments must be 8-byte ones.  A struct up to 16 bytes is passed in registers as
//                       its words; a larger one by its address, as AAPCS64 does.  Returns 0.
//   1042 C-SYMBOL name  the address of the C symbol NAME (a NUL-terminated string): a function, or a variable
//                       (a framework's constant -- read the word there for a CFStringRef key).  0 if there is no
//                       such symbol.  The shim's own MODUS_RECORD_CALLBACK and MODUS_C_CALL are found here
//                       too: MODUS_C_CALL is C-CALL itself, as a void (*)(void *) -- handed to
//                       dispatch_sync_f with a record, it makes that call on another thread (the main one).
//
// MODUS_RECORD_CALLBACK is a callback for any C API whose callback takes its context pointer first (VideoToolbox's
// decoder output, a run loop's observers, ...).  Pass it as the function and a RECORD RING as the context:
//   +0 a function to retain one argument with (CFRetain), or 0   +8 which argument (0..7)
//   +16 how many calls have been recorded                          +24 how many entries the ring holds
//   +32 the entries: each call's x0..x7, 64 bytes
// A call past the ring's end is counted and not kept.  It runs on whatever thread the API calls it on, and touches
// only the ring; the image reads the ring after the API call that calls it (a decoder told to decode synchronously
// calls it before DecodeFrame returns).
typedef struct { uint64_t x0, x1; } c_pair;
typedef struct { double d0, d1, d2, d3; } c_quad;
typedef c_pair (*c_call_x)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             double, double, double, double, double, double, double, double,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
typedef struct { uint64_t w[16]; } c_big;
typedef c_big (*c_call_m)(
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           double, double, double, double, double, double, double, double,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
typedef c_quad (*c_call_d)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           double, double, double, double, double, double, double, double,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

static lw c_call(uint64_t *r) {
    double d[8];
    memcpy(d, r + 9, sizeof d);
    if (!r[0]) return -22;
    if (r[25] & 2) {
        c_big v = ((c_call_m)(uintptr_t)r[0])(r[1], r[2], r[3], r[4], r[5], r[6], r[7], r[8],
                                              d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7],
                                              r[17], r[18], r[19], r[20], r[21], r[22], r[23], r[24]);
        if (r[26]) memcpy((void *)(uintptr_t)r[26], &v, sizeof v);
    } else if (r[25] & 1) {
        c_quad v = ((c_call_d)(uintptr_t)r[0])(r[1], r[2], r[3], r[4], r[5], r[6], r[7], r[8],
                                               d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7],
                                               r[17], r[18], r[19], r[20], r[21], r[22], r[23], r[24]);
        memcpy(r + 27, &v, 32);
    } else {
        c_pair v = ((c_call_x)(uintptr_t)r[0])(r[1], r[2], r[3], r[4], r[5], r[6], r[7], r[8],
                                               d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7],
                                               r[17], r[18], r[19], r[20], r[21], r[22], r[23], r[24]);
        r[26] = v.x0;
        r[31] = v.x1;
    }
    return 0;
}

// On the main queue a block's autoreleased objects go when the block ends: an object a getter answered there
// (connectedScenes' set) is gone before the image's next call.  So flags bit 2 asks for the result retained HERE,
// on the thread that got it; the image releases it.
extern void *objc_retain(void *);       // libobjc's, declared here: this file is C, before objc/runtime.h
void modus_c_call(void *record) {
    uint64_t *r = (uint64_t *)record;
    c_call(r);
    if ((r[25] & 4) && r[26]) objc_retain((void *)(uintptr_t)r[26]);
}

void modus_record_callback(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3,
                           uint64_t a4, uint64_t a5, uint64_t a6, uint64_t a7) {
    uint64_t *ring = (uint64_t *)(uintptr_t)a0;
    uint64_t args[8] = { a0, a1, a2, a3, a4, a5, a6, a7 };
    if (!ring) return;
    uint64_t n = ring[2];
    if (n < ring[3]) {
        memcpy(ring + 4 + 8 * n, args, sizeof args);
        if (ring[0] && ring[1] < 8 && args[ring[1]])
            ((void *(*)(uint64_t))(uintptr_t)ring[0])(args[ring[1]]);
    }
    ring[2] = n + 1;
}

// MODUS_RECORD_BLOCK and MODUS_RECORD_METHOD: the same for what comes at any time, on any thread -- a completion
// block, a delegate's method.  Their ring WRAPS: +0 a function to retain arguments with (objc_retain), or 0;
// +8 a MASK of which of x0..x7 to retain (bit i); +16 the calls so far, never reset (the reader keeps its own
// count); +24 the entries the ring holds; +32 a lock (os_unfair_lock, zero to start); +40 a MASK of which
// arguments are BLOCKS to keep -- copied (_Block_copy), since a block handed to a delegate may live on the caller's
// stack, which retaining does not keep; +48 the entries,
// call N's x0..x7 at entry N mod the size.  Calls may come on several threads at once (dispatch_apply's do), so
// each is recorded under the lock; the count is stored after the entry, with a barrier, so a reader that sees it
// sees the entry.
//   MODUS_RECORD_BLOCK is a block's invoke function: the block is 32 bytes (isa, flags, reserved, invoke,
//   descriptor) and its ring follows it, at x0 + 32.  The image builds the block in C memory, a global one.
//   MODUS_RECORD_METHOD is a method's IMP: its ring is the object's indexed ivars (class_createInstance's extra
//   bytes), and x1, the selector, says which method was called.  Its masks are not the ring's: one object answers
//   several methods, whose arguments differ, so what it keeps is what THIS method's type encoding names -- each
//   object argument ('@') retained, each block ('@?') copied -- read from the class as it is called.
#include <objc/runtime.h>
#include <objc/message.h>
#include <dispatch/dispatch.h>
#include <os/lock.h>
#include <Block.h>
static void ring_record_with(uint64_t *ring, const uint64_t *args, uint64_t retain_fn, uint64_t keep, uint64_t blocks) {
    if (!ring[3]) return;
    os_unfair_lock_lock((os_unfair_lock *)(ring + 4));
    uint64_t n = ring[2];
    memcpy(ring + 6 + 8 * (n % ring[3]), args, 64);
    uint64_t *e = ring + 6 + 8 * (n % ring[3]);
    for (int i = 0; i < 8; i++) {
        if (!args[i]) continue;
        if ((blocks >> i) & 1) e[i] = (uint64_t)(uintptr_t)_Block_copy((const void *)(uintptr_t)args[i]);
        else if (retain_fn && ((keep >> i) & 1)) ((void *(*)(uint64_t))(uintptr_t)retain_fn)(args[i]);
    }
    __atomic_store_n(&ring[2], n + 1, __ATOMIC_RELEASE);
    os_unfair_lock_unlock((os_unfair_lock *)(ring + 4));
}
static void ring_record(uint64_t *ring, const uint64_t *args) { ring_record_with(ring, args, ring[0], ring[1], ring[5]); }

// ONE TYPE of a method's encoding at T: its kind (0 an integer or pointer, 1 an object, 2 a block, 3 a float) and
// where the next begins -- qualifiers and offsets stepped over, a struct or a pointer as one.
static const char *one_type(const char *t, int *kind) {
    while (*t && strchr("rnNoORV", *t)) t++;
    *kind = 0;
    switch (*t) {
    case '@':
        if (t[1] == '?') { *kind = 2; t += 2; }
        else { *kind = 1; t++; if (*t == '"') { t++; while (*t && *t != '"') t++; if (*t) t++; } }
        break;
    case 'd': case 'f': *kind = 3; t++; break;
    case '^': { int k; t = one_type(t + 1, &k); break; }
    case '{': { int depth = 0; do { if (*t == '{') depth++; else if (*t == '}') depth--; t++; } while (*t && depth); break; }
    default: if (*t) t++;
    }
    while (*t >= '0' && *t <= '9') t++;
    return t;
}
static void method_masks(uint64_t self, uint64_t cmd, uint64_t *keep, uint64_t *blocks) {
    *keep = *blocks = 0;
    Method m = class_getInstanceMethod(object_getClass((id)(uintptr_t)self), (SEL)(uintptr_t)cmd);
    const char *t = m ? method_getTypeEncoding(m) : NULL;
    if (!t) return;
    int k, x = 0;
    t = one_type(t, &k);                                  // the return
    while (*t && x < 8) {
        t = one_type(t, &k);
        if (k == 3) continue;                             // a float: a d register, not an x
        if (x >= 2) { if (k == 1) *keep |= 1ull << x; else if (k == 2) *blocks |= 1ull << x; }
        x++;
    }
}
// Both recorders ANSWER 0 -- NO, nil, a handler's success (MPRemoteCommandHandlerStatusSuccess) -- for a caller
// that wants an answer back at once; what the image makes of the call comes later.
uint64_t modus_record_block(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3,
                            uint64_t a4, uint64_t a5, uint64_t a6, uint64_t a7) {
    uint64_t args[8] = { a0, a1, a2, a3, a4, a5, a6, a7 };
    if (a0) ring_record((uint64_t *)(uintptr_t)(a0 + 32), args);
    return 0;
}
// MODUS_CONSTANT_BLOCK: a block's invoke function that answers the word stored after its 32-byte header -- for an
// API that asks a block for a value (an artwork's image) the image knows already.
uint64_t modus_constant_block(uint64_t block) { return block ? ((uint64_t *)(uintptr_t)block)[4] : 0; }
uint64_t modus_record_method(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3,
                             uint64_t a4, uint64_t a5, uint64_t a6, uint64_t a7) {
    uint64_t args[8] = { a0, a1, a2, a3, a4, a5, a6, a7 };
    if (!a0) return 0;
    uint64_t keep, blocks;
    method_masks(a0, a1, &keep, &blocks);
    ring_record_with((uint64_t *)object_getIndexedIvars((id)(uintptr_t)a0), args, (uint64_t)(uintptr_t)objc_retain, keep, blocks);
    return 0;
}

// MODUS_ANSWER_METHOD: an IMP that ANSWERS -- for a data source UIKit asks as it draws (a picker's rows, a row's
// title), when the image is not there to be asked: the answers are put in ahead, in a table after the object's ring
// (see MODUS_RECORD_METHOD): +0 the entries' count, then 32 bytes each -- selector, kind, value, extra.  Kind 0: VALUE.
// Kind 1: VALUE an array of words, EXTRA (k << 32) | length -- the word at x_k, or 0 past the end.  Kind 2: x_k an
// NSIndexPath (section, row); VALUE +0 the sections' count S, +8.. S offsets, then the words; EXTRA (k << 32) | the
// words' count -- the word at the section's offset plus the row (a table's cell).  Kind 3: VALUE pairs of words (a
// key, its answer), EXTRA (k << 32) | the pairs' count -- the answer paired with x_k (the page after this one), or
// 0.  A selector not in the table answers 0.
uint64_t modus_answer_method(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3,
                             uint64_t a4, uint64_t a5, uint64_t a6, uint64_t a7) {
    uint64_t args[8] = { a0, a1, a2, a3, a4, a5, a6, a7 };
    if (!a0) return 0;
    uint64_t *ring = (uint64_t *)object_getIndexedIvars((id)(uintptr_t)a0);
    uint64_t *table = (uint64_t *)((char *)ring + 48 + 64 * ring[3]);
    for (uint64_t i = 0; i < table[0]; i++) {
        uint64_t *e = table + 1 + 4 * i;
        if (e[0] != a1) continue;
        if (e[1] == 0) return e[2];
        uint64_t k = e[3] >> 32, n = e[3] & 0xFFFFFFFFull, x = k < 8 ? args[k] : n;
        if (e[1] == 3) {
            uint64_t *v = (uint64_t *)(uintptr_t)e[2];
            for (uint64_t j = 0; j < n; j++) if (v[2 * j] == x) return v[2 * j + 1];
            return 0;
        }
        if (e[1] == 2) {
            uint64_t *v = (uint64_t *)(uintptr_t)e[2];
            static SEL at;
            if (!at) at = sel_registerName("indexAtPosition:");
            if (!x) return 0;
            uint64_t (*send)(uint64_t, SEL, uint64_t) = (uint64_t (*)(uint64_t, SEL, uint64_t))objc_msgSend;
            uint64_t section = send(x, at, 0), row = send(x, at, 1);
            if (section >= v[0]) return 0;
            uint64_t end = section + 1 < v[0] ? v[2 + section] : n;   // the section's own rows, not the next's
            x = v[1 + section] + row;
            return x < end ? v[1 + v[0] + x] : 0;
        }
        return x < n ? ((uint64_t *)(uintptr_t)e[2])[x] : 0;
    }
    return 0;
}

// LISP CALLED BACK, SYNCHRONOUSLY.  UIKit asks some things while it works and wants the answer then: a view's
// layoutSubviews, a delegate's should-I, a cell for a row, an audio tap's buffer, valid only while it is called.
// The image runs on a thread of its own, so a callback from the main thread (or any other) is put in THE MAILBOX
// and that thread waits there while the image answers it -- running, meanwhile, any C call the image makes for the
// main thread (as answering one may take several), and any callback nested inside one of those.  Both sides wait
// in the mailbox, so neither ever blocks in dispatch_sync on the other:
//   1043 POST-MAIN record done   a C-CALL record for the main thread: run there (dispatch_async_f), or, while the
//                                main thread waits in a callback, by it in the mailbox; *DONE (a word) is set to 1
//                                when it has run.  Returns 0.
//   1044 WAIT done ms serve      wait until *DONE (0: none) is 1 -- 0 -- or, SERVE 1, a callback is waiting for
//                                the image: its address (the image answers it with 1045 and waits again) -- or MS
//                                milliseconds pass: -1.  Only the image's own thread serves (its handlers write
//                                its globals, which a worker thread may not): a worker waits with SERVE 0.
//   1045 ANSWER callback         the callback answered: the image wrote its answer into it first.  Returns 0.
// A callback is +0 its handler (the image's number for a Lisp function), +8.. x0..x7, +72.. d0..d3, +104 the
// integer answer, +112.. the doubles' (up to four: a CGSize, a CGRect, UIEdgeInsets -- written by the image; 64-bit
// words, which a syscall's argument may not carry).  MODUS_CALLBACK_METHOD and MODUS_CALLBACK_METHOD_D are IMPs that
// ask the handler registered for their class (or a superclass) and selector by modus_callback_register(class,
// selector, handler) -- answering in x0, or in d0..d3 (a double, or a struct of up to four); MODUS_MAIN_SYNC(fn, ctx) runs FN(CTX) on the main thread for C (the Swift bridge), by the mailbox
// while the main thread waits in a callback.  A callback on the image's own thread cannot be answered (the image is
// in C, not waiting): it answers 0, and says so.
_Static_assert(sizeof(uint64_t) == 8 && sizeof(double) == 8, "the callback's layout, as the image reads it");
typedef struct modus_cb {
    uint64_t handler, x[8]; double d[4];
    uint64_t rx; double rd[4]; int taken, done;
    struct modus_cb *next;
} modus_cb;
_Static_assert(__builtin_offsetof(modus_cb, rx) == 104 && __builtin_offsetof(modus_cb, rd) == 112, "the answer's place");
typedef struct modus_post { void (*fn)(void *); void *ctx; uint64_t *done; struct modus_post *next; } modus_post;
static pthread_mutex_t mb_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t mb_cond = PTHREAD_COND_INITIALIZER;
static modus_cb *mb_callbacks;          // the ones the main thread (or another) waits on, innermost first
static modus_post *mb_posts;            // C calls for the main thread, while it waits in a callback
static int mb_main_waiting;
static pthread_t mb_image;              // the image's thread: the one that waits (1044)
static int mb_image_known;

// The posts waiting, run in turn -- by the main queue (a drain dispatched with each post), or by the main thread
// waiting in a callback (mb_ask), whichever comes first: a post dispatched as a block of its own would wait behind
// the callback the main thread is in, and the image, waiting for it, would never answer that callback.
static int mb_drain_one(void) {          // with mb_lock held; 1 if one ran
    modus_post *post = mb_posts;
    if (!post) return 0;
    mb_posts = post->next;
    pthread_mutex_unlock(&mb_lock);
    post->fn(post->ctx);
    pthread_mutex_lock(&mb_lock);
    *post->done = 1;
    free(post);
    pthread_cond_broadcast(&mb_cond);
    return 1;
}
static void mb_drain(void *unused) {
    (void)unused;
    pthread_mutex_lock(&mb_lock);
    while (mb_drain_one()) {}
    pthread_mutex_unlock(&mb_lock);
}
static void mb_record(void *record) { modus_c_call(record); }

// FN(CTX) on the main thread; DONE set when it has run.  The caller waits for DONE as it can.
static void mb_post(void (*fn)(void *), void *ctx, uint64_t *done) {
    modus_post *post = malloc(sizeof *post);
    post->fn = fn; post->ctx = ctx; post->done = done; post->next = NULL;
    pthread_mutex_lock(&mb_lock);
    modus_post **tail = &mb_posts;
    while (*tail) tail = &(*tail)->next;
    *tail = post;
    pthread_cond_broadcast(&mb_cond);                  // a main thread waiting in a callback runs it there
    pthread_mutex_unlock(&mb_lock);
    dispatch_async_f(dispatch_get_main_queue(), NULL, mb_drain);   // or the main queue does
}

void modus_main_sync(void (*fn)(void *), void *ctx) {
    if (pthread_main_np()) { fn(ctx); return; }
    uint64_t done = 0;
    mb_post(fn, ctx, &done);
    pthread_mutex_lock(&mb_lock);
    while (!done) pthread_cond_wait(&mb_cond, &mb_lock);
    pthread_mutex_unlock(&mb_lock);
}

static lw mb_wait(uint64_t *done, lw ms, lw serve) {
    struct timespec until;
    clock_gettime(CLOCK_REALTIME, &until);
    until.tv_sec += ms / 1000;
    until.tv_nsec += (ms % 1000) * 1000000;
    if (until.tv_nsec >= 1000000000) { until.tv_sec++; until.tv_nsec -= 1000000000; }
    pthread_mutex_lock(&mb_lock);
    if (serve && !mb_image_known) { mb_image = pthread_self(); mb_image_known = 1; }
    lw r = -1;
    for (;;) {
        if (done && *done) { r = 0; break; }
        modus_cb *cb = serve ? mb_callbacks : NULL;
        if (cb && !cb->taken) { cb->taken = 1; r = (lw)(uintptr_t)cb; break; }
        if (pthread_cond_timedwait(&mb_cond, &mb_lock, &until) != 0) {
            if (done && *done) r = 0;
            break;
        }
    }
    pthread_mutex_unlock(&mb_lock);
    return r;
}

static lw mb_answer(modus_cb *cb) {
    pthread_mutex_lock(&mb_lock);
    cb->done = 1;
    pthread_cond_broadcast(&mb_cond);
    pthread_mutex_unlock(&mb_lock);
    return 0;
}

// The image asked, from whatever thread calls this: wait in the mailbox (running the main thread's posts, if this
// is it) until it answers.
static modus_cb mb_ask(uint64_t handler, const uint64_t *x, const double *d) {
    modus_cb cb = { .handler = handler };
    memcpy(cb.x, x, sizeof cb.x);
    memcpy(cb.d, d, sizeof cb.d);
    if (mb_image_known && pthread_equal(pthread_self(), mb_image)) {
        fprintf(stderr, "modus: a callback on the image's own thread (handler %llu) answers 0\n",
                (unsigned long long)handler);
        return cb;
    }
    int main = pthread_main_np();
    pthread_mutex_lock(&mb_lock);
    cb.next = mb_callbacks;
    mb_callbacks = &cb;
    if (main) mb_main_waiting++;
    pthread_cond_broadcast(&mb_cond);
    while (!cb.done) {
        if (main && mb_drain_one()) continue;
        pthread_cond_wait(&mb_cond, &mb_lock);
    }
    for (modus_cb **p = &mb_callbacks; *p; p = &(*p)->next)
        if (*p == &cb) { *p = cb.next; break; }
    if (main) mb_main_waiting--;
    pthread_cond_broadcast(&mb_cond);
    pthread_mutex_unlock(&mb_lock);
    return cb;
}

// Whether a callback waits for the image (the frame wait returns early for it: host/ios/modus-ui.m).
int modus_callback_waiting(void) {
    pthread_mutex_lock(&mb_lock);
    int w = mb_callbacks && !mb_callbacks->taken;
    pthread_mutex_unlock(&mb_lock);
    return w;
}

// The handlers for a class's selectors: (class, selector, handler), found up the class's superclasses.
#define MB_HANDLERS 1024
static struct { uint64_t cls, sel, handler; } mb_handlers[MB_HANDLERS];
static uint64_t mb_handler_count;
uint64_t modus_callback_register(uint64_t cls, uint64_t sel, uint64_t handler) {
    pthread_mutex_lock(&mb_lock);
    uint64_t i;
    for (i = 0; i < mb_handler_count; i++)
        if (mb_handlers[i].cls == cls && mb_handlers[i].sel == sel) break;
    if (i == mb_handler_count) {
        if (i == MB_HANDLERS) { pthread_mutex_unlock(&mb_lock); return 0; }
        mb_handlers[i].cls = cls; mb_handlers[i].sel = sel;
        __atomic_store_n(&mb_handler_count, i + 1, __ATOMIC_RELEASE);
    }
    mb_handlers[i].handler = handler;
    pthread_mutex_unlock(&mb_lock);
    return 1;
}
static uint64_t mb_handler_for(uint64_t self, uint64_t sel) {
    uint64_t n = __atomic_load_n(&mb_handler_count, __ATOMIC_ACQUIRE);
    for (Class c = object_getClass((id)(uintptr_t)self); c; c = class_getSuperclass(c))
        for (uint64_t i = 0; i < n; i++)
            if (mb_handlers[i].cls == (uint64_t)(uintptr_t)c && mb_handlers[i].sel == sel) return mb_handlers[i].handler;
    return 0;
}
uint64_t modus_callback_method(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3,
                               uint64_t a4, uint64_t a5, uint64_t a6, uint64_t a7,
                               double d0, double d1, double d2, double d3) {
    uint64_t x[8] = { a0, a1, a2, a3, a4, a5, a6, a7 };
    double d[4] = { d0, d1, d2, d3 };
    uint64_t h = a0 ? mb_handler_for(a0, a1) : 0;
    return h ? mb_ask(h, x, d).rx : 0;
}
// d0..d3 all four, which is how arm64 returns a double and a struct of up to four (a CGSize, a CGRect): a caller
// expecting fewer reads the ones it wants
c_quad modus_callback_method_d(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3,
                               uint64_t a4, uint64_t a5, uint64_t a6, uint64_t a7,
                               double d0, double d1, double d2, double d3) {
    uint64_t x[8] = { a0, a1, a2, a3, a4, a5, a6, a7 };
    double d[4] = { d0, d1, d2, d3 };
    uint64_t h = a0 ? mb_handler_for(a0, a1) : 0;
    if (!h) return (c_quad){ 0, 0, 0, 0 };
    modus_cb cb = mb_ask(h, x, d);
    return (c_quad){ cb.rd[0], cb.rd[1], cb.rd[2], cb.rd[3] };
}
// MODUS_CALLBACK_BLOCK: a block's invoke function asking the handler stored after its 32-byte header.
uint64_t modus_callback_block(uint64_t block, uint64_t a1, uint64_t a2, uint64_t a3,
                              uint64_t a4, uint64_t a5, uint64_t a6, uint64_t a7,
                              double d0, double d1, double d2, double d3) {
    uint64_t x[8] = { block, a1, a2, a3, a4, a5, a6, a7 };
    double d[4] = { d0, d1, d2, d3 };
    return block ? mb_ask(((uint64_t *)(uintptr_t)block)[4], x, d).rx : 0;
}

static lw c_symbol(const char *name) {
    if (!strcmp(name, "modus_record_callback")) return (lw)(uintptr_t)modus_record_callback;
    if (!strcmp(name, "modus_c_call")) return (lw)(uintptr_t)modus_c_call;
    if (!strcmp(name, "modus_record_block")) return (lw)(uintptr_t)modus_record_block;
    if (!strcmp(name, "modus_record_method")) return (lw)(uintptr_t)modus_record_method;
    if (!strcmp(name, "modus_constant_block")) return (lw)(uintptr_t)modus_constant_block;
    if (!strcmp(name, "modus_answer_method")) return (lw)(uintptr_t)modus_answer_method;
    if (!strcmp(name, "modus_callback_method")) return (lw)(uintptr_t)modus_callback_method;
    if (!strcmp(name, "modus_callback_method_d")) return (lw)(uintptr_t)modus_callback_method_d;
    if (!strcmp(name, "modus_callback_block")) return (lw)(uintptr_t)modus_callback_block;
    if (!strcmp(name, "modus_callback_register")) return (lw)(uintptr_t)modus_callback_register;
    if (!strcmp(name, "modus_main_sync")) return (lw)(uintptr_t)modus_main_sync;
    return (lw)(uintptr_t)dlsym(RTLD_DEFAULT, name);
}

static lw modus_syscall_1(lw a0, lw a1, lw a2, lw a3, lw a4, lw a5, lw nr,
                          struct stub_frame *frame);
static int strace_on = -1;
// MODUS_SHIM_STRACE=1: every translated call and its result, on stderr.
lw modus_syscall(lw a0, lw a1, lw a2, lw a3, lw a4, lw a5, lw nr,
                 struct stub_frame *frame) {
    if (strace_on < 0) strace_on = getenv("MODUS_SHIM_STRACE") != NULL;
    lw r = modus_syscall_1(a0, a1, a2, a3, a4, a5, nr, frame);
    if (strace_on)
        fprintf(stderr, "[%lld] sys %lld(%#llx, %#llx, %#llx, %#llx) = %lld\n",
                (long long)my_tid(), (long long)nr, (unsigned long long)a0, (unsigned long long)a1,
                (unsigned long long)a2, (unsigned long long)a3, (long long)r);
    return r;
}

static lw modus_syscall_1(lw a0, lw a1, lw a2, lw a3, lw a4, lw a5, lw nr,
                          struct stub_frame *frame) {
    struct stat st;
    switch (nr) {
    case 63:  RET(jit_read((int)a0, (void *)(uintptr_t)a1, (size_t)a2));
    case 64:  RET(write((int)a0, (const void *)(uintptr_t)a1, (size_t)a2));
    case 56:  RET(openat(dx_dirfd(a0), (const char *)(uintptr_t)a1, dx_open_flags(a2), (int)a3));
    case 57:  forget_dir(a0); RET(close((int)a0));
    case 61:  return dx_getdents64(a0, (uint8_t *)(uintptr_t)a1, a2);
    case 62:  RET(lseek((int)a0, (off_t)a1, (int)a2));
    case 79: {                                     // newfstatat
        if (fstatat(dx_dirfd(a0), (const char *)(uintptr_t)a1, &st, dx_at_flags(a3)) < 0) return -lx_errno(errno);
        to_lx_stat(&st, (struct lx_stat *)(uintptr_t)a2); return 0; }
    case 80: {                                     // fstat
        if (fstat((int)a0, &st) < 0) return -lx_errno(errno);
        to_lx_stat(&st, (struct lx_stat *)(uintptr_t)a1); return 0; }
    case 222: return dx_mmap(a0, a1, a2, a3, a4, a5);
    case 215: RET(munmap((void *)(uintptr_t)a0, (size_t)a1));
    case 226: RET(mprotect((void *)(uintptr_t)a0, (size_t)a1, (int)a2));
    case 132: return dx_sigaltstack((const struct lx_stack *)(uintptr_t)a0, (struct lx_stack *)(uintptr_t)a1);
    case 93: if (is_clone) thread_exit(); report_resident(); _exit((int)a0);   // exit: the THREAD
    case 94: report_resident(); prof_write(); _exit((int)a0);             // exit_group
    case 220: return dx_clone(a0, a1, (uint32_t *)(uintptr_t)a2, (uint32_t *)(uintptr_t)a4, frame);
    case 98:  return dx_futex((uint32_t *)(uintptr_t)a0, a1, a2, (const struct lx_timespec *)(uintptr_t)a3);
    case LX_SYS_SET_THREAD_DELTA: set_delta(a0); return 0;
    case LX_SYS_MLOCK: RET(mlock((const void *)(uintptr_t)a0, (size_t)a1));
    case LX_SYS_BACKTRACE: return modus_backtrace(frame->x29, (uint64_t *)(uintptr_t)a0, a1);
    case 25: {                                                // fcntl.  O_NONBLOCK is 2048 in Linux and 4 in
        int fd = (int)a0, cmd = (int)a1;                      // Darwin, so the bit is translated both ways
        if (cmd == F_GETFL) {
            int fl = fcntl(fd, F_GETFL);
            if (fl < 0) return -lx_errno(errno);
            return (fl & ~O_NONBLOCK) | ((fl & O_NONBLOCK) ? 2048 : 0);
        }
        if (cmd == F_SETFL) {
            lw v = a2;
            int dv = (int)(v & ~2048L) | ((v & 2048L) ? O_NONBLOCK : 0);
            RET(fcntl(fd, F_SETFL, dv));
        }
        RET(fcntl(fd, cmd, (int)a2)); }
    case 73: {                                                // ppoll(fds, n, timespec *, sigmask) as poll(2)
        const struct lx_timespec *t = (const struct lx_timespec *)(uintptr_t)a2;
        int ms = t ? (int)(t->sec * 1000 + t->nsec / 1000000) : -1;
        int r = poll((struct pollfd *)(uintptr_t)a0, (nfds_t)a1, ms);
        return r < 0 ? -lx_errno(errno) : r; }
    case 113: {                                    // clock_gettime
        struct timespec ts;
        if (clock_gettime(dx_clock(a0), &ts) < 0) return -lx_errno(errno);
        to_lx_timespec(&ts, (struct lx_timespec *)(uintptr_t)a1); return 0; }
    case 169: {                                    // gettimeofday: a Linux timeval, two 64-bit words too
        struct timeval tv;
        if (gettimeofday(&tv, NULL) < 0) return -lx_errno(errno);
        struct lx_timespec *l = (struct lx_timespec *)(uintptr_t)a0;
        if (l) { l->sec = tv.tv_sec; l->nsec = tv.tv_usec; }
        return 0; }
    case 101: {                                    // nanosleep
        const struct lx_timespec *l = (const struct lx_timespec *)(uintptr_t)a0;
        struct timespec req = { .tv_sec = (time_t)l->sec, .tv_nsec = (long)l->nsec }, rem;
        int r = nanosleep(&req, &rem);
        if (r < 0 && a1) to_lx_timespec(&rem, (struct lx_timespec *)(uintptr_t)a1);
        return r < 0 ? -lx_errno(errno) : 0; }
    case 124: RET(sched_yield());
    case 172: return getpid();
    case 178: return my_tid();                     // gettid
    case 17: {                                     // getcwd: Linux returns the length
        if (!getcwd((char *)(uintptr_t)a0, (size_t)a1)) return -lx_errno(errno);
        return (lw)strlen((char *)(uintptr_t)a0) + 1; }
    case 49:  RET(chdir((const char *)(uintptr_t)a0));
    case 34:  RET(mkdirat(dx_dirfd(a0), (const char *)(uintptr_t)a1, (mode_t)a2));
    case 35:  RET(unlinkat(dx_dirfd(a0), (const char *)(uintptr_t)a1, dx_at_flags(a2)));
    case 38:  RET(renameat(dx_dirfd(a0), (const char *)(uintptr_t)a1, dx_dirfd(a2), (const char *)(uintptr_t)a3));
    case 48:  RET(faccessat(dx_dirfd(a0), (const char *)(uintptr_t)a1, (int)a2, 0));
    case 78:  RET(readlinkat(dx_dirfd(a0), (const char *)(uintptr_t)a1, (char *)(uintptr_t)a2, (size_t)a3));
    case 46:  RET(ftruncate((int)a0, (off_t)a1));
    case 23:  RET(dup((int)a0));
    case 29:  return -25;                          // ioctl: ENOTTY (no terminal control yet)
    case 278: arc4random_buf((void *)(uintptr_t)a0, (size_t)a1); return a1;   // getrandom
    case 214: return -12;                          // brk: ENOMEM (the image mmaps)
    case 134: return dx_rt_sigaction(a0, (struct lx_sigaction *)(uintptr_t)a1, (struct lx_sigaction *)(uintptr_t)a2);
    case 135: return dx_rt_sigprocmask(a0, (const uint64_t *)(uintptr_t)a1, (uint64_t *)(uintptr_t)a2);
    case 129: RET(kill((pid_t)a0, dx_sig(a1)));
    case 198: return dx_socket(a0, a1, a2);
    case 200: case 203: {                          // bind, connect
        struct sockaddr_storage ss; socklen_t n = dx_sockaddr((const uint8_t *)(uintptr_t)a1, (socklen_t)a2, &ss);
        if (nr == 200) RET(bind((int)a0, (struct sockaddr *)&ss, n));
        RET(connect((int)a0, (struct sockaddr *)&ss, n)); }
    case 201: RET(listen((int)a0, (int)a1));
    case 202: case 242: {                          // accept, accept4
        struct sockaddr_storage ss; socklen_t n = sizeof ss;
        int fd = accept((int)a0, (struct sockaddr *)&ss, &n);
        if (fd < 0) return -lx_errno(errno);
        lx_sockaddr(&ss, (uint8_t *)(uintptr_t)a1, (uint32_t *)(uintptr_t)a2, n);
        int one = 1; setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
        return fd; }
    case 204: case 205: {                          // getsockname, getpeername
        struct sockaddr_storage ss; socklen_t n = sizeof ss;
        if ((nr == 204 ? getsockname : getpeername)((int)a0, (struct sockaddr *)&ss, &n) < 0) return -lx_errno(errno);
        lx_sockaddr(&ss, (uint8_t *)(uintptr_t)a1, (uint32_t *)(uintptr_t)a2, n); return 0; }
    case 206: {                                    // sendto
        struct sockaddr_storage ss; socklen_t n = a4 ? dx_sockaddr((const uint8_t *)(uintptr_t)a4, (socklen_t)a5, &ss) : 0;
        RET(sendto((int)a0, (const void *)(uintptr_t)a1, (size_t)a2, (int)(a3 & 0x1), a4 ? (struct sockaddr *)&ss : NULL, n)); }
    case 207: {                                    // recvfrom
        struct sockaddr_storage ss; socklen_t n = sizeof ss;
        lw r = recvfrom((int)a0, (void *)(uintptr_t)a1, (size_t)a2, (int)(a3 & 0x2 ? MSG_PEEK : 0),
                          a4 ? (struct sockaddr *)&ss : NULL, a4 ? &n : NULL);
        if (r < 0) return -lx_errno(errno);
        if (a4) lx_sockaddr(&ss, (uint8_t *)(uintptr_t)a4, (uint32_t *)(uintptr_t)a5, n);
        return r; }
    case 208: case 209: {                          // setsockopt, getsockopt
        int lvl; int opt = dx_sockopt(a1, a2, &lvl);
        if (opt < 0) return nr == 208 ? 0 : -92;   // unknown option: accept a set, ENOPROTOOPT a get
        if (lvl == SOL_SOCKET && (opt == SO_RCVTIMEO || opt == SO_SNDTIMEO)) {
            // a Linux timeval is two 64-bit words; a Darwin one is narrower where a long is 32 bits
            struct lx_timespec *l = (struct lx_timespec *)(uintptr_t)a3;
            struct timeval tv = { 0, 0 };
            if (nr == 208) {
                tv.tv_sec = (time_t)l->sec; tv.tv_usec = (suseconds_t)l->nsec;
                RET(setsockopt((int)a0, lvl, opt, &tv, sizeof tv));
            }
            socklen_t n = sizeof tv;
            if (getsockopt((int)a0, lvl, opt, &tv, &n) < 0) return -lx_errno(errno);
            l->sec = tv.tv_sec; l->nsec = tv.tv_usec;
            if (a4) *(uint32_t *)(uintptr_t)a4 = 16;
            return 0;
        }
        if (nr == 208) RET(setsockopt((int)a0, lvl, opt, (const void *)(uintptr_t)a3, (socklen_t)a4));
        socklen_t n = a4 ? *(uint32_t *)(uintptr_t)a4 : 0;
        if (getsockopt((int)a0, lvl, opt, (void *)(uintptr_t)a3, &n) < 0) return -lx_errno(errno);
        if (a4) *(uint32_t *)(uintptr_t)a4 = n;
        return 0; }
    case 210: RET(shutdown((int)a0, (int)a1));      // SHUT_* agree
    case 103: return 0;                            // setitimer
    case 1030: case 1031: case 1032:                                    // the keychain, random bytes (modus-keychain.m)
        return modus_keychain_call(nr, a0, a1, a2);
#if defined(MODUS_MAC_GUI)
    case 1001: case 1002: case 1003: case 1004: case 1005: case 1006: case 1007: case 1008:   // the window (host/macos/modus-ui-mac.m)
        return modus_mac_call(nr, a0, a1, a2, a3);
    // the bridges wait for the window, as the window's own calls do: an app's first call can come before it is up
    case 1040:   // the Objective-C runtime: a frame in the image's memory (host/ios/modus-objc.m, the same bridge)
        modus_mac_wait_ready();
        return modus_objc_call(a0);
    case 1060:   // Lisp calls a Swift function by name (host/ios/modus-swift.m; the Mac's are host/macos/swift/)
        modus_mac_wait_ready();
        return modus_swift_call(a0);
#elif TARGET_OS_IPHONE
    case 1001: case 1002: case 1003: case 1004: case 1005: case 1006: case 1007: case 1008:   // screen, input, copy, frame clock (host/ios/modus-ui.m)
    case 1009:   // files and links opened with the app
        return modus_ui_call(nr, a0, a1, a2, a3);
    case 1040:   // the Objective-C runtime: a frame in the image's memory (host/ios/modus-objc.m)
        return modus_objc_call(a0);
    case 1060:   // Lisp calls a Swift function by name (host/ios/modus-swift.m)
        return modus_swift_call(a0);
#endif
    case 1041: return c_call((uint64_t *)(uintptr_t)a0);                 // C from Lisp (above)
    case 1042: return c_symbol((const char *)(uintptr_t)a0);
    case 1043: mb_post(mb_record, (void *)(uintptr_t)a0, (uint64_t *)(uintptr_t)a1); return 0;   // the mailbox (above)
    case 1044: return mb_wait((uint64_t *)(uintptr_t)a0, a1, a2);
    case 1045: return mb_answer((modus_cb *)(uintptr_t)a0);
    case 1010: case 1011: case 1012: case 1013:               // the speaker (host/macos/modus-audio.c)
        return modus_audio_call(nr, a0, a1);
    default:
        if (nr >= 0 && nr < 512 && !unknown_seen[nr]) {
            unknown_seen[nr] = 1;
            fprintf(stderr, "modus-shim: unimplemented Linux syscall %lld\n", (long long)nr);
        }
        return -38;                                // ENOSYS
    }
}

// ---------------------------------------------------------- diagnostics ---
// Until the image installs its own handlers on Darwin (M2), a fault would
// die silently.  Print where it happened: PC and the registers, as offsets
// into the image where they point at it, so a symbol map can name them.
#include <sys/ucontext.h>
static uint64_t g_code_lo, g_code_hi;
// FAULT REPORTS WITHOUT STDIO.  A recoverable fault's handler does not return: the image's stub branches into
// its armed handler-case frame.  A report made with fprintf there left stdio's state behind (the stream's lock
// and its buffer, taken in a signal handler that never came back), and MODUS_SHIM_FAULTS=1 -- the switch for
// finding faults -- made every boot fail, at its first recovered fault (the Darwin kernel pads' write, which
// is how read-only code is found).  Formatted into a stack buffer and written with write(2), which is
// async-signal-safe.
__attribute__((format(printf, 1, 2)))
static void sig_printf(const char *fmt, ...) {
    char b[512];
    va_list ap; va_start(ap, fmt); int n = vsnprintf(b, sizeof b, fmt, ap); va_end(ap);
    if (n > 0) { ssize_t w = write(2, b, (size_t)(n < (int)sizeof b ? n : (int)sizeof b - 1)); (void)w; }
}
static void pr_reg(const char *n, uint64_t v) {
    if (v >= g_code_lo && v < g_code_hi)
        sig_printf(" %s=%#llx(+%#llx)", n, (unsigned long long)v, (unsigned long long)(v - g_code_lo));
    else sig_printf(" %s=%#llx", n, (unsigned long long)v);
}
static void report_fault(int sig, siginfo_t *si, void *uc_);

// ---------------------------------------------------------- the profiler ---
// MODUS_SHIM_PROFILE=FILE: a sampling profiler.  ITIMER_PROF interrupts the process every millisecond of CPU,
// and the handler records the interrupted PC, its LR and the frame chain above it (modus_backtrace's walk:
// [x29] the caller's x29, [x29+8] the return address) into a buffer allocated up front.  At exit -- or on
// SIGTERM, so a `timeout' around a hung run still leaves its samples -- the samples are written to FILE, one per
// line, LINK addresses innermost first, for host/macos/modus-prof.py to name through the build's symbol map
// (MODUS_SYMMAP) and fold into stacks.
#define PROF_DEPTH 48
#define PROF_MAX 200000
static uint64_t *prof_buf;            // PROF_MAX samples of PROF_DEPTH+2 words: count, pc, lr, returns...
static volatile long prof_n;
static const char *prof_path;
static void prof_write(void) {
    if (!prof_buf || !prof_path) return;
    FILE *f = fopen(prof_path, "w");
    if (!f) return;
    long n = prof_n < PROF_MAX ? prof_n : PROF_MAX;
    for (long i = 0; i < n; i++) {
        uint64_t *s = prof_buf + i * (PROF_DEPTH + 3);
        for (uint64_t k = 0; k < s[0] && k < PROF_DEPTH + 2; k++)
            fprintf(f, k ? " %llx" : "%llx", (unsigned long long)s[k + 1]);
        fputc('\n', f);
    }
    fclose(f);
    fprintf(stderr, "modus-shim: %ld profile samples written to %s\n", n, prof_path);
    prof_path = NULL;
}
static void on_prof(int sig, siginfo_t *si, void *uc_) {
    (void)sig; (void)si;
    long i = __atomic_fetch_add(&prof_n, 1, __ATOMIC_RELAXED);
    if (i >= PROF_MAX) return;
    uint64_t *s = prof_buf + i * (PROF_DEPTH + 3);
    ucontext_t *uc = uc_;
    __typeof__(uc->uc_mcontext->__ss) *ts = &uc->uc_mcontext->__ss;
    uint64_t pc = __darwin_arm_thread_state64_get_pc(*ts), lr = __darwin_arm_thread_state64_get_lr(*ts);
    uint64_t fp = __darwin_arm_thread_state64_get_fp(*ts);
    s[1] = pc - (uint64_t)g_image_slide;
    s[2] = lr - (uint64_t)g_image_slide;
    uint64_t k = 2, start = fp;
    // only a chain that lies in a stack: the image's or a thread's, never the code
    while (k < PROF_DEPTH + 2 && fp >= 4096 && (fp & 7) == 0 && !(fp >= g_code_lo && fp < g_code_hi)) {
        uint64_t next = ((uint64_t *)(uintptr_t)fp)[0], ret = ((uint64_t *)(uintptr_t)fp)[1];
        if (ret < 4096) break;
        s[++k] = ret - (uint64_t)g_image_slide;
        if (next <= fp || next - start > (256ull << 20)) break;
        fp = next;
    }
    s[0] = k;
}
static void on_prof_term(int sig) { prof_write(); _exit(128 + sig); }
static void start_profiler(void) {
    prof_path = getenv("MODUS_SHIM_PROFILE");
    if (!prof_path || !*prof_path) { prof_path = NULL; return; }
    prof_buf = calloc((size_t)PROF_MAX * (PROF_DEPTH + 3), sizeof(uint64_t));
    if (!prof_buf) { prof_path = NULL; return; }
    struct sigaction sa; memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = on_prof; sa.sa_flags = SA_SIGINFO | SA_RESTART;
    sigaction(SIGPROF, &sa, NULL);
    signal(SIGTERM, on_prof_term);
    atexit(prof_write);
    struct itimerval it = { { 0, 1000 }, { 0, 1000 } };
    setitimer(ITIMER_PROF, &it, NULL);
}
static __thread uint64_t last_flip_pc; static __thread int same_pc_flips;   // per thread: W^X is

// Linux aarch64's siginfo and ucontext, as far as an image's fault stub reads them:
// si_addr at +16; uc_mcontext (struct sigcontext) at +176 = fault_address, regs[31], sp (+432),
// pc (+440), pstate.  The kernel's ucontext: uc_flags, uc_link, uc_stack (24), a 128-byte
// sigmask, then the sigcontext aligned to 16.
struct lx_siginfo { int32_t signo, errno_, code, pad; uint64_t addr; uint8_t rest[104]; };
struct lx_sigcontext { uint64_t fault_address, regs[31], sp, pc, pstate; };
struct lx_ucontext { uint64_t flags, link; uint64_t ss_sp; int32_t ss_flags, pad0; uint64_t ss_size;
                     uint8_t sigmask[128]; uint64_t pad1; struct lx_sigcontext mc; };
_Static_assert(__builtin_offsetof(struct lx_siginfo, addr) == 16, "Linux si_addr");
_Static_assert(__builtin_offsetof(struct lx_ucontext, mc) == 176, "Linux uc_mcontext");
_Static_assert(__builtin_offsetof(struct lx_ucontext, mc.sp) == 432, "Linux uc_mcontext.sp");
_Static_assert(__builtin_offsetof(struct lx_ucontext, mc.pc) == 440, "Linux uc_mcontext.pc");
static void lx_fault_frames(int lsig, siginfo_t *si, ucontext_t *uc,
                            struct lx_siginfo *lsi, struct lx_ucontext *luc) {
    memset(lsi, 0, sizeof *lsi); memset(luc, 0, sizeof *luc);
    lsi->signo = lsig; lsi->code = si->si_code; lsi->addr = (uint64_t)(uintptr_t)si->si_addr;
    __typeof__(uc->uc_mcontext->__ss) *ts = &uc->uc_mcontext->__ss;
    luc->mc.fault_address = lsi->addr;
    for (int i = 0; i < 29; i++) luc->mc.regs[i] = ts->__x[i];
    luc->mc.regs[29] = __darwin_arm_thread_state64_get_fp(*ts);
    luc->mc.regs[30] = __darwin_arm_thread_state64_get_lr(*ts);
    luc->mc.sp = __darwin_arm_thread_state64_get_sp(*ts);
    luc->mc.pc = __darwin_arm_thread_state64_get_pc(*ts);
    luc->mc.pstate = ts->__cpsr;
}

static void on_fault(int sig, siginfo_t *si, void *uc_) {
    ucontext_t *uc = uc_;
    uint64_t pc = __darwin_arm_thread_state64_get_pc(uc->uc_mcontext->__ss);
    uint64_t a = (uint64_t)si->si_addr;
    if ((sig == SIGBUS || sig == SIGSEGV) && in_jit(a)) {
        // A fetch from the JIT arena in write mode (pc == fault address), or
        // a write to it in exec mode.  Flip and retry.  JIT code WRITING the
        // arena would ping-pong (each flip re-faults its own fetch): stop
        // loudly rather than livelock.
        if (pc == last_flip_pc && ++same_pc_flips > 8) {
            fprintf(stderr, "\nmodus-shim: JIT code writes JIT memory at pc=%#llx (cannot run under MAP_JIT)\n",
                    (unsigned long long)pc);
            report_fault(sig, si, uc_);
        }
        if (pc != last_flip_pc) { last_flip_pc = pc; same_pc_flips = 0; }
        modus_jit_wp(a == pc ? 1 : 0);
        return;
    }
    if (a == pc && a >= data_slice_lo && a < data_slice_hi)
        fprintf(stderr, "\nmodus-shim: code ran at %#llx, in the JIT arena's RW data end: the arena's code has "
                "grown into it (see JIT_DATA_SLICE)\n", (unsigned long long)pc);
    int slot = fault_slot(sig);
    // MODUS_SHIM_FAULTS=1: say where every fault the image recovers from was.
    static int show = -1;
    if (show < 0) show = getenv("MODUS_SHIM_FAULTS") != NULL;
    if (show) {
        __typeof__(uc->uc_mcontext->__ss) *ts = &uc->uc_mcontext->__ss;
        sig_printf("modus-shim: [%lld] signal %d", (long long)my_tid(), sig);
        pr_reg("pc", pc);
        sig_printf(" addr=%p", si->si_addr);
        pr_reg("lr", __darwin_arm_thread_state64_get_lr(*ts));
        pr_reg("sp", __darwin_arm_thread_state64_get_sp(*ts));
        sig_printf("\n");
        // A jump to nowhere: show where it came from — every register, and
        // the code before the return address, for an offline disassembly.
        if (sig == SIGTRAP) {
            sig_printf("modus-shim: code at pc %#llx:", (unsigned long long)pc);
            const uint32_t *w = (const uint32_t *)(uintptr_t)((pc & ~3ULL) - 0x200);
            for (int i = 0; i < 0x90; i++) sig_printf("%s%08x", i % 8 ? " " : "\n  ", w[i]);
            sig_printf("\n");
        }
        if (pc < 0x10000) {
            for (int i = 0; i < 29; i++) { char n[8]; snprintf(n, sizeof n, "x%d", i); pr_reg(n, ts->__x[i]); if (i % 4 == 3) sig_printf("\n"); }
            pr_reg("fp", __darwin_arm_thread_state64_get_fp(*ts));
            uint64_t lr = __darwin_arm_thread_state64_get_lr(*ts);
            sig_printf("\nmodus-shim: code before lr %#llx:", (unsigned long long)lr);
            const uint32_t *w = (const uint32_t *)(uintptr_t)((lr & ~3ULL) - 0x100);
            for (int i = 0; i < 0x48; i++) sig_printf("%s%08x", i % 8 ? " " : "\n  ", w[i]);
            sig_printf("\n");
        }
    }
    if (slot >= 0 && image_fault_handler[slot].handler > 1) {
        // The image's handler: a stub that ignores its arguments and branches
        // into the armed handler-case frame, never returning.
        // In LINUX's layouts, which is what the stub reads (it used to ignore its
        // arguments, and Darwin's were passed through: si_addr read as si_uid and
        // the SP as zero, so every recoverable fault looked like a stack overflow).
        // On this stack: the handler never returns, and the stub has read them by then.
        // INTO THE STUB BY RETURNING, NOT BY CALLING.  The stub never returns: it branches into the armed
        // handler-case frame.  Called from here as a C function it ran (a) with this handler's own values in
        // the callee-saved x19-x28, the image's dedicated registers (x26 is NIL: the resumed code read NIL as
        // 0xDEAD0000, and MODUS_SHIM_FAULTS's reporting made every boot fail), and (b) without the handler ever
        // returning, so the kernel still had the thread on its alternate signal stack: the NEXT signal was
        // delivered on the thread's own stack, and a stack overflow -- no room there -- killed the process
        // with SIGILL (every boot recovers one fault first, the kernel pads' write).  So the interrupted
        // context is redirected to the stub, x0-x2 its arguments, and the handler returns: sigreturn ends
        // the alternate-stack episode and restores every other register as it was.  The stub's two blocks
        // must outlive this frame: they go at the BOTTOM of this thread's alternate stack, which the
        // handler's frame (at the top) never reaches and which the stub has read before anything else
        // could be delivered there.
#if !MODUS_NO_ALTSTACK                   // a watch and a TV have no sigaltstack (watchOS's SDK refuses the call)
        stack_t cur; memset(&cur, 0, sizeof cur);
        if (sigaltstack(NULL, &cur) == 0 && cur.ss_sp && cur.ss_size >= 8192) {
            struct lx_siginfo *lsi = (struct lx_siginfo *)cur.ss_sp;
            struct lx_ucontext *luc = (struct lx_ucontext *)((uint8_t *)cur.ss_sp + 256);
            lx_fault_frames(fault_slot_lx_sig[slot], si, uc, lsi, luc);
            __typeof__(uc->uc_mcontext->__ss) *ts = &uc->uc_mcontext->__ss;
            ts->__x[0] = (uint64_t)fault_slot_lx_sig[slot];
            ts->__x[1] = (uint64_t)(uintptr_t)lsi;
            ts->__x[2] = (uint64_t)(uintptr_t)luc;
            __darwin_arm_thread_state64_set_pc_fptr(*ts, (void *)(uintptr_t)image_fault_handler[slot].handler);
            return;
        }
#endif
        // no alternate stack to keep them on: the old way, which at least runs the stub
        struct lx_siginfo lsi; struct lx_ucontext luc;
        lx_fault_frames(fault_slot_lx_sig[slot], si, uc, &lsi, &luc);
        ((void (*)(int, void *, void *))(uintptr_t)image_fault_handler[slot].handler)
            (fault_slot_lx_sig[slot], &lsi, &luc);
    }
    report_fault(sig, si, uc_);
}

static void report_fault(int sig, siginfo_t *si, void *uc_) {
    ucontext_t *uc = uc_;
    __typeof__(uc->uc_mcontext->__ss) *ts = &uc->uc_mcontext->__ss;
    sig_printf("\nmodus-shim: signal %d at", sig);
    pr_reg("pc", __darwin_arm_thread_state64_get_pc(*ts));
    sig_printf(" fault-addr=%p\n ", si->si_addr);
    for (int i = 0; i < 29; i++) { char n[8]; snprintf(n, sizeof n, "x%d", i); pr_reg(n, ts->__x[i]); if (i % 4 == 3) sig_printf("\n "); }
    pr_reg("fp", __darwin_arm_thread_state64_get_fp(*ts));
    pr_reg("lr", __darwin_arm_thread_state64_get_lr(*ts));
    pr_reg("sp", __darwin_arm_thread_state64_get_sp(*ts));
    sig_printf("\n");
    _exit(128 + sig);
}
static void install_fault_report(void) {
    if (MODUS_NO_FATAL_SIGNALS) return;
    static uint8_t altstack[1 << 16];
    stack_t ss = { .ss_sp = altstack, .ss_size = sizeof altstack, .ss_flags = 0 };
    modus_altstack(&ss);
    struct sigaction sa; memset(&sa, 0, sizeof sa);
    // SA_NODEFER: a chained image handler never returns (it branches into a
    // handler-case frame), so the signal must not stay blocked afterwards.
    sa.sa_sigaction = on_fault; sa.sa_flags = SA_SIGINFO | SA_ONSTACK | SA_NODEFER;
    int sigs[] = { SIGSEGV, SIGBUS, SIGILL, SIGTRAP, SIGFPE };
    for (unsigned i = 0; i < sizeof sigs / sizeof *sigs; i++) sigaction(sigs[i], &sa, NULL);
}

// ------------------------------------------------------------------ ELF ---
struct elf64_ehdr { unsigned char ident[16]; uint16_t type, machine; uint32_t version;
                    uint64_t entry, phoff, shoff; uint32_t flags; uint16_t ehsize, phentsize,
                    phnum, shentsize, shnum, shstrndx; };
struct elf64_phdr { uint32_t type, flags; uint64_t offset, vaddr, paddr, filesz, memsz, align; };

#if TARGET_OS_IPHONE && !TARGET_OS_WATCH
// A launch from the home screen has no console: stderr goes nowhere, and every
// startup failure below is a message on stderr and an _exit -- no crash report,
// the app just closes.  So, with no terminal on stderr, stdout and stderr append
// to Documents/modus.log, which the Files app shows (UIFileSharingEnabled):
// On My iPhone > modus > modus.log.  Truncated past 1 MB; a dated line per launch.
static void log_to_documents(void) {
    if (isatty(2)) return;
    const char *home = getenv("HOME");
    if (!home) return;
    char path[1024];
    snprintf(path, sizeof path, "%s/Documents/modus.log", home);
    struct stat st;
    int flags = O_WRONLY | O_CREAT | O_APPEND;
    if (stat(path, &st) == 0 && st.st_size > (1 << 20)) flags |= O_TRUNC;
    int fd = open(path, flags, 0644);
    if (fd < 0) return;
    dup2(fd, 1); dup2(fd, 2); close(fd);
    setvbuf(stderr, NULL, _IONBF, 0);
    setvbuf(stdout, NULL, _IOLBF, 0);
    time_t now = time(NULL);
    char when[64];
    strftime(when, sizeof when, "%Y-%m-%d %H:%M:%S", localtime(&now));
    fprintf(stderr, "\n---- modus launch %s ----\n", when);
}
#endif

#if TARGET_OS_TV
// A TV GIVES AN APP NO DOCUMENTS: its container's Documents cannot be written, and only Caches (which the system
// may clear when space runs low) and tmp can.  So HOME is moved to Library/Caches, with a Documents folder of its
// own, before anything reads it: the image's HOME/Documents and Files.swift's files_documents both land there.
extern void modus_keep_restore(void);
static void home_in_caches(void) {
    const char *home = getenv("HOME");
    if (!home) return;
    char caches[1024], docs[1100];
    snprintf(caches, sizeof caches, "%s/Library/Caches", home);
    snprintf(docs, sizeof docs, "%s/Documents", caches);
    mkdir(caches, 0755);
    mkdir(docs, 0755);
    setenv("HOME", caches, 1);
    modus_keep_restore();                    // what the defaults kept of it, if Caches was emptied (modus-ui.m)
}
#endif

int main(int argc, char **argv, char **envp) {
#if TARGET_OS_TV
    home_in_caches();
#endif
#if TARGET_OS_IPHONE && !TARGET_OS_WATCH
    log_to_documents();
#endif
    unsigned long size = 0;
    // IN PLACE (docs/macos-hosting.md, "Running in place"): a PC-relative
    // image linked into its own segments (host/macos/image-segments.sh) runs
    // where the loader put it — code in __MODUS, the syscall slot page in
    // __MODUSS just below, the BSS tail in __MODUSB just above.  Otherwise
    // the image sits in __TEXT,__modus and is remapped to its link address.
    uint8_t *img = getsectiondata(&_mh_execute_header, "__MODUS", "__image", &size);
    int in_place = img != NULL;
    if (!in_place) img = getsectiondata(&_mh_execute_header, "__TEXT", "__modus", &size);
    if (!img || size < 64) die("no embedded image (__MODUS,__image or __TEXT,__modus)", 0);
    if ((uintptr_t)img & (PAGE16K - 1)) die("embedded image is not 16 KB aligned", (long)(uintptr_t)img);
    const struct elf64_ehdr *eh = (const void *)img;
    if (memcmp(eh->ident, "\177ELF", 4) || eh->machine != 183) die("not an aarch64 ELF", 0);
    const struct elf64_phdr *ph = (const void *)(img + eh->phoff);
    if (ph->type != 1 || ph->offset != 0) die("unexpected program header", ph->type);

    // MODUS_SLIDE (hex, 16 KB multiple, "-" for down): map the whole layout
    // that far from where it was linked.  Only a PC-relative image (built with
    // MODUS_PCREL=1, docs/macos-hosting.md) runs slid; its boot stub then maps
    // the region, heap and arena at the same slide by itself.
    int64_t slide = 0;
    if (in_place) slide = (int64_t)((uint64_t)(uintptr_t)img - ph->vaddr);
    else { const char *e = getenv("MODUS_SLIDE");
      if (e && *e) {
          slide = (int64_t)strtoull(e[0] == '-' ? e + 1 : e, NULL, 16);
          if (e[0] == '-') slide = -slide;
          if (slide & (int64_t)(PAGE16K - 1)) die("MODUS_SLIDE is not a 16 KB multiple", (long)slide);
      } }
#if defined(MODUS_LAYOUT_LO) && defined(MODUS_LAYOUT_HI) && !(TARGET_OS_IPHONE)   /* iOS images run in place */
    // THE LAYOUT MUST BE WHOLE, AND STAY OURS.  The code, the runtime-data region, the heap and the JIT arena sit
    // at fixed distances (ADRP reaches +/-4 GB), and macOS's own reservations -- libmalloc takes a 12 GB range at a
    // different address every launch -- landed inside the span one launch in six or so: the code could not be
    // mapped, or the arena's hint came back gigabytes away, out of reach, and every JIT page that named a region
    // slot read and wrote the wrong memory (memory faults while the boot files loaded, then ~300x slower).  A
    // PC-relative image runs at any slide, so: the requested slide if the whole span is free, else the next free
    // one a GB up; then the data part is RESERVED at once, and the boot stub's mappings go over the reservation
    // (DX_MMAP, as an image running in place does).  The code is mapped right after, over a span just checked.
    if (!in_place) {
        uint64_t want = (uint64_t)slide, base_lo = ph->vaddr - PAGE16K;
        uint64_t lo0 = MODUS_LAYOUT_LO < base_lo ? MODUS_LAYOUT_LO : base_lo;
        uint64_t hi0 = MODUS_LAYOUT_HI > ph->vaddr + ROUND_UP(ph->memsz, PAGE16K) ? MODUS_LAYOUT_HI
                                                                                   : ph->vaddr + ROUND_UP(ph->memsz, PAGE16K);
        int found = 0;
        for (int k = 0; k < 256 && !found; k++) {
            uint64_t sl = want + (uint64_t)k * 0x40000000ull;
            mach_vm_address_t ra = lo0 + sl; mach_vm_size_t rs = 0;
            vm_region_basic_info_data_64_t info; mach_msg_type_number_t cnt = VM_REGION_BASIC_INFO_COUNT_64;
            mach_port_t obj = MACH_PORT_NULL;
            kern_return_t kr = mach_vm_region(mach_task_self(), &ra, &rs, VM_REGION_BASIC_INFO_64,
                                              (vm_region_info_t)&info, &cnt, &obj);
            if (kr != KERN_SUCCESS || ra >= hi0 + sl) {          // nothing at or after lo within the span
                mach_vm_address_t r = MODUS_LAYOUT_LO + sl;
                if (mach_vm_allocate(mach_task_self(), &r, MODUS_LAYOUT_HI - MODUS_LAYOUT_LO, VM_FLAGS_FIXED) == KERN_SUCCESS) {
                    mach_vm_protect(mach_task_self(), r, MODUS_LAYOUT_HI - MODUS_LAYOUT_LO, FALSE, VM_PROT_NONE);
                    if (n_reserved < MAXRES) {
                        reserved[n_reserved].lo = r; reserved[n_reserved].hi = r + (MODUS_LAYOUT_HI - MODUS_LAYOUT_LO);
                        n_reserved++;
                    }
                    if (sl != want && getenv("MODUS_SHIM_TRACE"))
                        fprintf(stderr, "modus-shim: layout slid by %#llx, not %#llx (that span was taken)\n",
                                (unsigned long long)sl, (unsigned long long)want);
                    slide = (int64_t)sl; found = 1;
                }
            }
        }
        if (!found) die("no free address span for the image's layout", 0);
    }
#endif
    uint64_t link = ph->vaddr + (uint64_t)slide;

    modus_vsize_t file_span = ROUND_UP(ph->filesz, PAGE16K);
    modus_vaddr_t slot = link - PAGE16K;
    if (in_place) {
        // The loader already placed all three segments, slid together; check
        // they are where the image's PC-relative sites expect them.
        unsigned long n = 0;
        uint8_t *s = getsectiondata(&_mh_execute_header, "__MODUSS", "__slot", &n);
        if ((uint64_t)(uintptr_t)s != slot || n < 8) die("__MODUSS is not one page below the image", (long)(uintptr_t)s);
        if (ph->memsz > file_span) {
            uint8_t *b = getsectiondata(&_mh_execute_header, "__MODUSB", "__bss", &n);
            if ((uint64_t)(uintptr_t)b != link + file_span || n < ph->memsz - file_span)
                die("__MODUSB is not the image's BSS tail", (long)(uintptr_t)b);
        }
    } else {
    // 1. the code: remap our own signed pages to the link address.
    modus_vaddr_t code = link;
    vm_prot_t cur = 0, max = 0;
    kern_return_t kr = mach_vm_remap(mach_task_self(), &code, file_span, 0,
                                     VM_FLAGS_FIXED, mach_task_self(),
                                     (modus_vaddr_t)(uintptr_t)img, FALSE,
                                     &cur, &max, VM_INHERIT_NONE);
    if (kr != KERN_SUCCESS || code != link) {
        // Say what is in the way: the fixed layout collides with whatever the
        // loader or the allocator put there this launch.
        vm_address_t ra = (vm_address_t)link; vm_size_t rs = 0;
        vm_region_basic_info_data_64_t info; mach_msg_type_number_t cnt = VM_REGION_BASIC_INFO_COUNT_64;
        mach_port_t obj = MACH_PORT_NULL;
        if (vm_region_64(mach_task_self(), &ra, &rs, VM_REGION_BASIC_INFO_64,
                         (vm_region_info_t)&info, &cnt, &obj) == KERN_SUCCESS)
            fprintf(stderr, "modus-shim: in the way at %#llx: region [%#lx, %#lx) prot %d\n",
                    (unsigned long long)link, (unsigned long)ra, (unsigned long)(ra + rs), info.protection);
        fprintf(stderr, "modus-shim: this executable is at %p (image section %p, %#lx bytes)\n",
                (void *)&_mh_execute_header, (void *)img, size);
        die("mach_vm_remap of the image code failed", kr);
    }
    // p_memsz slack past the file (a page of BSS on a high-linked image).
    if (ph->memsz > file_span) {
        modus_vaddr_t tail = link + file_span;
        kr = mach_vm_allocate(mach_task_self(), &tail, ROUND_UP(ph->memsz - file_span, PAGE16K), VM_FLAGS_FIXED);
        if (kr != KERN_SUCCESS) die("could not map the image's BSS tail", kr);
    }

    // 2. the syscall slot, one 16 KB page below the code base.
    kr = mach_vm_allocate(mach_task_self(), &slot, PAGE16K, VM_FLAGS_FIXED);
    if (kr != KERN_SUCCESS) die("could not map the syscall slot page", kr);
    }
    // the image loads the slot as an 8-byte word, whatever a pointer's size here
    *(uint64_t *)(uintptr_t)slot = (uint64_t)(uintptr_t)modus_syscall_stub;

    { unsigned long n = 0;
      uint8_t *c = getsectiondata(&_mh_execute_header, "__MODUSC", "__code", &n);
      if (c && n) preloaded_lo = (uint64_t)(uintptr_t)c; }

    // NO ARGUMENTS: take them from modus.args beside the executable, one per
    // line -- an app is launched with none, so this is how it says what to run
    // (`kiln ios' writes `--core', `@kiln.core', `--eval', `(main)').
    char exedir0[4096] = "";
    { char exe[4096]; uint32_t n = sizeof exe;
      if (_NSGetExecutablePath(exe, &n) == 0) strncpy(exedir0, dirname(exe), sizeof exedir0 - 1); }
    // A Mac app's are in its Resources (Contents/MacOS holds only code, as codesign wants): `kiln mac' writes
    // them there, so the app opens from the Finder, the Dock or `open' as well as from `kiln mac run'.
    if (argc == 1 && exedir0[0]) {
        char path[4200]; snprintf(path, sizeof path, "%s/modus.args", exedir0);
        FILE *af = fopen(path, "r");
        if (!af) {
            snprintf(path, sizeof path, "%s/../Resources/modus.args", exedir0);
            af = fopen(path, "r");
        }
        if (af) {
            char **nv = calloc(64, sizeof *nv); int nc = 0; char line[4096];
            nv[nc++] = argv[0];
            while (nc < 63 && fgets(line, sizeof line, af)) {
                size_t l = strlen(line);
                while (l && (line[l - 1] == '\n' || line[l - 1] == '\r')) line[--l] = 0;
                if (l) nv[nc++] = strdup(line);
            }
            fclose(af);
            argc = nc; argv = nv;
        }
    }
    // Preloaded code cannot be written, so the image must not compile any:
    // MODUS_NO_RUNTIME_JIT (lib/save-image.lisp %CORE-POST-RESTORE).
    if (preloaded_lo) {
        int n = 0; while (envp[n]) n++;
        char **ne = calloc((size_t)n + 2, sizeof *ne);
        for (int i = 0; i < n; i++) ne[i] = envp[i];
        ne[n] = "MODUS_NO_RUNTIME_JIT=1";
        envp = ne;
    }

    // 3. a Linux initial stack: argc, argv..., NULL, envp..., NULL, AT_NULL.
    size_t stack_size = 64ULL << 20;
    uint8_t *stack = mmap(NULL, stack_size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (stack == MAP_FAILED) die("could not map the image stack", errno);
    int envc = 0; while (envp[envc]) envc++;
    size_t words = 1 + (size_t)argc + 1 + (size_t)envc + 1 + 2;
    uint64_t *sp = (uint64_t *)(stack + stack_size - ROUND_UP(words * 8, 16) - 64);
    sp = (uint64_t *)((uintptr_t)sp & ~15ULL);
    // Copy every argv/envp string to a 16-byte-aligned home.  Some runtime
    // paths read a char* back through a fixnum-shaped load, (* 2 (mem-ref
    // ... :u64)), which drops bit 0 — the restore path reads argv[2] that way
    // (the same class 455f7780 fixed for getenv).  Linux happened to hand us
    // even addresses; macOS does not.
    // An argument "@NAME" names a file beside the executable — in an iOS app
    // bundle nothing else knows where that is (the working directory is /).
    char exedir[4096] = "";
    { char exe[4096]; uint32_t n = sizeof exe;
      if (_NSGetExecutablePath(exe, &n) == 0) { strncpy(exedir, dirname(exe), sizeof exedir - 1); } }
    char **args = calloc((size_t)argc + (size_t)envc + 1, sizeof *args);
    for (int i = 0; i < argc + envc; i++) {
        const char *src = i < argc ? argv[i] : envp[i - argc];
        char resolved[4096];
        if (i > 0 && i < argc && src[0] == '@' && exedir[0]) {
            snprintf(resolved, sizeof resolved, "%s/%s", exedir, src + 1);
            src = resolved;
        }
        size_t n = strlen(src) + 1;
        char *dst = aligned_alloc(16, ROUND_UP(n, 16));
        memcpy(dst, src, n);
        args[i] = dst;
    }
    size_t k = 0;
    sp[k++] = (uint64_t)argc;
    for (int i = 0; i < argc; i++) sp[k++] = (uint64_t)(uintptr_t)args[i];
    sp[k++] = 0;
    for (int i = 0; i < envc; i++) sp[k++] = (uint64_t)(uintptr_t)args[argc + i];
    sp[k++] = 0;
    sp[k++] = 0; sp[k++] = 0;                      // auxv: AT_NULL

    g_code_lo = link; g_code_hi = link + ph->memsz;
    g_image_slide = (int64_t)(link - ph->vaddr);
    if (in_place) {
        note_reservation("__MODUSR");
        note_reservation("__MODUSH");
        note_reservation("__MODUSA");
    }
    reserve_delta_key();
    install_fault_report();
    start_profiler();
#if defined(MODUS_MAC_GUI)
    run_image_beside_appkit((uint64_t)(uintptr_t)sp, eh->entry + (uint64_t)slide);
#elif TARGET_OS_IPHONE
    run_image_beside_uikit(argc, argv, (uint64_t)(uintptr_t)sp, eh->entry + (uint64_t)slide);
#else
    image_leader = 1;
    modus_enter((uint64_t)(uintptr_t)sp, eh->entry + (uint64_t)slide);
#endif
}
