// modus-swift.m — Lisp calls Swift: a registry of named Swift functions, and the call itself
// (pseudo-syscall 1060).  The Swift side (host/ios/swift/) names each function with
// modus_swift_register, from modus_swift_install, which runs once before the first call.
//
// A call's frame is 256 bytes in the image's memory, read and written in place:
//    0  nargs     0..6
//    8  args      six words (pointers and integers)
//   64  result    the function's word
//  128  name      NUL-terminated: the function's name
// The return is 0, or -2 (ENOENT) for a name no Swift function was given.  The function runs on the
// main thread, where UIKit lives: dispatch_sync from the image's thread, or directly when the caller
// already is there.  Calls are made one at a time: the frame is the image's.

#import <Foundation/Foundation.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>

typedef uintptr_t (*swift_fn)(uintptr_t, uintptr_t, uintptr_t, uintptr_t, uintptr_t, uintptr_t);

enum { F_NARGS = 0, F_ARGS = 8, F_RESULT = 64, F_NAME = 128 };

// THE NAMES, hashed (open addressing): a call looks its name up every time, and there are hundreds.  Fixed at
// SLOTS (a power of two), kept under three quarters full; a full table says so, rather than dropping names
// silently -- a 256-entry list once lost every name past the 256th, and the window's events with them.
#define SLOTS 2048
static struct { const char *name; void *fn; } table[SLOTS];
static int nfns;
static int installed;

static uint32_t name_hash(const char *s) {
    uint32_t h = 2166136261u;                        // FNV-1a
    for (; *s; s++) { h ^= (uint8_t)*s; h *= 16777619u; }
    return h;
}

extern void modus_swift_install(void) __attribute__((weak));

void modus_swift_register(const char *name, void *fn) {
    for (uint32_t i = name_hash(name) & (SLOTS - 1);; i = (i + 1) & (SLOTS - 1)) {
        if (!table[i].name) {
            if (nfns >= SLOTS * 3 / 4) {
                fprintf(stderr, "modus-swift: too many Swift functions (%d): raise SLOTS; %s is not registered\n",
                        nfns, name);
                return;
            }
            table[i].name = strdup(name);
            table[i].fn = fn;
            nfns++;
            return;
        }
        if (strcmp(table[i].name, name) == 0) { table[i].fn = fn; return; }   // registered again: the later
    }
}

// A frame word is 8 bytes even where a pointer is 4 (a watch's arm64_32): read it whole, and hand the function
// its low half there.  The addresses in it are below 4 GB on such a target, as the image's layout puts them.
static uintptr_t fword(const uint8_t *f, int off) { uint64_t w; memcpy(&w, f + off, 8); return (uintptr_t)w; }

static long run(uint8_t *f) {
    if (!installed) {
        installed = 1;
        if (modus_swift_install) modus_swift_install();
    }
    const char *name = (const char *)(f + F_NAME);
    for (uint32_t i = name_hash(name) & (SLOTS - 1); table[i].name; i = (i + 1) & (SLOTS - 1)) {
        if (strcmp(table[i].name, name) == 0) {
            swift_fn fn = (swift_fn)table[i].fn;
            // a Swift function takes six words; one that takes fewer ignores the rest (arm64's
            // calling convention passes the first eight in registers)
            uintptr_t r = fn(fword(f, F_ARGS), fword(f, F_ARGS + 8), fword(f, F_ARGS + 16),
                             fword(f, F_ARGS + 24), fword(f, F_ARGS + 32), fword(f, F_ARGS + 40));
            uint64_t r64 = r;                    // zero-extended where uintptr_t is 32 bits
            memcpy(f + F_RESULT, &r64, 8);
            return 0;
        }
    }
    return -2;
}

// On the main thread by the shim's MODUS_MAIN_SYNC: dispatch_sync, but by the mailbox while the main thread waits for
// the image in a callback (modus-shim.c), where dispatch_sync would never be served.  The watch has no mailbox.
#if TARGET_OS_WATCH
static void run_sync(uint8_t *f, long *rc) { dispatch_sync(dispatch_get_main_queue(), ^{ *rc = run(f); }); }
#else
extern void modus_main_sync(void (*fn)(void *), void *ctx);
typedef struct { uint8_t *f; long rc; } swift_job;
static void run_job(void *p) { swift_job *j = p; j->rc = run(j->f); }
static void run_sync(uint8_t *f, long *rc) { swift_job j = { f, 0 }; modus_main_sync(run_job, &j); *rc = j.rc; }
#endif

int64_t modus_swift_call(int64_t frame) {   // int64_t: the shim's word (a long is 32 bits on a watch)
    uint8_t *f = (uint8_t *)(uintptr_t)frame;
    if ([NSThread isMainThread]) return run(f);
    long rc = 0;
    run_sync(f, &rc);
    return rc;
}
