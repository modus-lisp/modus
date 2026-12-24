# Hosted macOS (and the road to iOS)

> **The host code is vessel's now** (2026-12-04): the shims (`host/macos`, `host/apple`, `host/ios`,
> `host/android`), the Mach-O compiler, writer and signer, and the builders (`build-macos-cli`,
> `build-ios-app`, `build-mac-app`) live in vessel, under `host/` (`host/build/` for the Lisp tools).
> Paths below written `host/...` or `mvm/macho-*` / `mvm/build-macos-cli.lisp` name them there.  modus
> keeps the image: its hosted layout, its Linux-syscall ABI and what this file says about them.

Written 2026-09-26.  Status: **M1 in progress** — the runtime-data region, heap and JIT arena move (option B, verified on aarch64 Linux); the code VA does not yet.

## Goal

A native `modus` CLI on macOS/arm64 — a Mach-O that runs on the Mac, not the
Linux ELF under OrbStack or a bare-metal image under QEMU (which is how modus
"runs on the Mac" today; every modus binary here is ELF).  macOS is also the
stepping stone to iOS: the same Mach-O, x18, address-layout and syscall work,
with iOS then adding "no runtime codegen" on top.

## What exists to build on

Hosted Linux/AArch64 (`mvm/build-aarch64-cli.lisp`, shared
`build-cli-common.lisp`) isolates the OS well:

- `*aarch64-linux-mode*` switches the OS-dependent traps (console write
  0x0300, sys-exit 0x0500) from bare-metal UART to Linux syscalls.
- The runtime issues syscalls by **x86-64 number**; each target remaps.
  `*aarch64-linux-syscall-remap*` (translate-aarch64.lisp) is therefore the
  complete list of syscalls hosted AArch64 makes — 18 of them.
- Native code reaches the runtime's convention block through a **base
  register** (x18 = `#x10000000`): `a64-load-imm64` folds any address in
  `[#x10000000, #x10001000)` into `add xd, x18, #off`.
- **Load-address agnosticism already exists — for the RPi CL image
  (`4a03744`).**  Not position-independent code: the translator still writes
  absolute addresses (function pointers, code bounds, the constant pool,
  veneers, the GC trampoline, absolute intra-module calls).  Instead it copies
  Linux's `head.S`: the image is linked once at a fixed virtual address
  (`:code-vaddr-base`, `0x30000000`, read by `mvm/cross.lisp`), and the boot
  stub's first instruction (`adr x20,#0`) records where it actually loaded,
  maps `[0x30000000, +128MB)` onto that with the MMU, and jumps to the entry
  at its virtual address.  One image boots at both `0x80000` and `0x300000`.
  Only `boot/boot-rpi-cl.lisp` sets the field; without it every other image
  builds byte-identically to before.

## Measured on this Mac (macOS 26.6.2, arm64) — probes in C, not guesses

| probe | result | consequence |
|---|---|---|
| RW `MAP_FIXED` at `0x10000000` | ENOMEM | inside the 4 GB `__PAGEZERO` |
| link with `-pagezero_size 0x4000` | **SIGKILL at launch** | arm64 macOS enforces a 4 GB `__PAGEZERO`; no escape hatch |
| RW `MAP_FIXED` at 8 / 63 / 64 / 128 GB | EPERM | reserved ranges — they vary by OS and hardware |
| RW `MAP_FIXED` at 32 / 60 / 448 GB | OK | usable today, but not something to depend on |
| RWX, no `MAP_JIT` | EPERM | W^X enforced |
| RWX `MAP_JIT` + `MAP_FIXED` | EINVAL | a JIT arena cannot sit at a fixed address |
| RWX `MAP_JIT`, unfixed, `pthread_jit_write_protect_np` toggles | wrote `mov x0,#42; ret`, returned 42 | the JIT can stay on for macOS bringup |
| unhinted `mmap` | `0x102b30000` | the kernel places memory wherever it likes |
| **`mach_vm_remap` own signed code → `0x7000000000`** | **`r-x`, call through the new address returned 42** | **the RPi `head.S` trick has a hosted equivalent** |
| `mach_vm_remap` own code → `0x800000000` | "no space" in that process (a fresh process could map it RW) | the reserved map shifts; reserve early, check, fail clearly |
| `mach_vm_remap` own code → `0x30000000` (the RPi link VA) | invalid address | anything below 4 GB is `__PAGEZERO` |

## The central problem: modus is a fixed-address program

- The hosted CLI is `ET_EXEC` at `0x400000` (entry `0x400078`); x64 is the same.
- The runtime's own Lisp source names fixed addresses:
  `(mem-ref #x10000208 …)` (argv), `#x10000200` (argc), `#x10000180`,
  `#x10000190`, and `#x10010000` (the handler-frame stack) — the last is
  **outside** the 4 KB fold window, so it compiles to an absolute immediate.
- The AArch64 heap base is fixed (`0x2000000000`) for save-and-die, and the
  JIT arena is one `PROT_RWX` mapping holding code with absolute targets.
- arm64 Mach-O executables are always PIE and slid by ASLR.

**We do not need true PIC for macOS.**  The RPi approach carries over: link
the code at a fixed virtual address, and at startup map it there — with
`mach_vm_remap` of the process's own signed pages instead of the MMU, which
the probe above shows keeps them executable.  Absolute addresses in the code
then resolve exactly as they do on the Pi.

What does NOT carry over is the **data** base: `0x10000000` is inside
`__PAGEZERO`, and no mapping of any kind is allowed there.  The convention
block / BSS, and the `#x1000…` literals that name it in runtime Lisp source,
have to move above 4 GB.

### Inventory of the data side (2026-09-26, regex estimates — not an audit)

Sub-4 GB literals in the 41 runtime files the aarch64 CLI bakes in, plus its
build scripts: **534 uses, 146 distinct values, 27 files.**  But a literal in
`[0x10000000, 0x20000000)` is not necessarily an address: A64 opcodes live in
exactly that range (`ADR` = `0x10000000`, `B` = `0x14000000`, LDR-literal =
`0x18000000`), and the translators — which are compiled into the image too —
use them as instruction encodings.  So no rule can fold "every value in the
region".

The fold already had to learn this.  After the Pi bug (a tagged fixnum
`#x08000000` has machine word `#x10000000`; it was folded, and the GC's stack
scan window came out empty), folding moved out of `a64-load-imm64` into
**`a64-load-conv-addr`, which a caller uses to ASSERT it is naming a
convention slot**; everything else is plain `MOVZ`/`MOVK`.  Its docstring says
a missed call site "costs two instructions, never correctness" — true only
while the base IS `0x10000000`.  **Once the base moves, a missed call site is a
correctness bug.**  M1's invariant flips from "folding is an optimisation" to
"every runtime-data address is base-relative".

### Moving the data region: option B, a link-time delta (2026-09-26)

Two ways were on the table: a runtime base register (A), or a link-time
constant (B).  **B was chosen**: arm64 macOS has no spare register (x18 is
Apple's; x19–x28 are all taken — vreg homes, alloc pointer/limit, NIL, closure
env, GC trampoline VA), and the code already needs a fixed VA because it is not
PIC, so fixing the data VA is the same bet.  A remains the route if iOS forces
true PIC.

The region `[0x10000000, 0x40000000)` has a **virtual** address (what the
source says) and a **real** one: real = virtual + `*conv-delta*`, a build
constant (`MODUS_CONV_DELTA`, hex; default 0 = unmoved).  `conv-real` maps one
to the other.  Every kind of reference is rebased at compile or translate time:

- **`mem-ref` operands the compiler can prove** — a constant (literal or
  `defconstant`), or constant + index.  `compile-mem-ref` / `compile-setf`
  compile the rebased form; the access also carries `+width-conv-bit+` and is
  recorded by `MODUS_CONV_AUDIT`.  Gated by `*conv-relative*`.
- **Addresses used as values** — `(%conv-addr K)` in runtime source: returned
  from accessor defuns, passed to `%gc-read64` / `%core-slice` /
  `%gc-forward-slot`, stored in defvars (the file-I/O buffers).  Substituted by
  `%conv-subst` before a top-level form is compiled, so the compiler's
  source-shape analyses see the literal (without that, `%gc-region-0` lost its
  MV-count store).  About 70 sites across gc, save-image, mvm-eval, prelude,
  cl-fileio, mcgc-pin, interp and the hosted net files — including files the
  CLI bakes as SOURCE TEXT and evaluates at boot (`net/cooperative-atomics.lisp`
  and the sb-* shims), which a scan of the compiled file list misses.  The
  pre-pass runs on every form the image evaluates, so it hashes each list head
  once against read-time constants: written with two `name-eq`s it cost 2.7 MB
  of boot allocation, now 0.4 MB (0.8%).
- **Compiler-emitted IR** — the MV buffer, the global-cell cache root, the
  binding gate, the handler-active check: `conv-real` at the `:li`.
- **Translator** — x18 holds the region's REAL base, so the fold window stays
  one `add`; everything outside it (`a64-load-conv-addr`'s other arm,
  `a64-load-imm64-general` sites, the GC trampoline's roots, seven hand-split
  MOVZ/MOVK pairs, the constvec root, the x18 reload after longjmp) goes
  through `conv-real`.
- **Boot + ELF** — when moved, the ELF segment ends at `0x0F000000` and the
  boot stub maps the region at its real base (`MAP_FIXED_NOREPLACE`, exit 97
  on refusal) before its first store.  The argv copy blocks now patch their
  own skip branch, since a high address takes more than two words.
- **Cross-emit** (`--compile`, `--compile-aarch64`) resets both variables:
  the images it writes are ordinary, unmoved Linux ELFs.

**Verified.**  Delta 0 is neutral: the aarch64 and x64 CLIs are per-function
identical to the pre-change build for every runtime function — only the
compiler, translator and boot functions that were edited differ, and every
other difference is a branch, `movabs` or RIP-relative displacement.  With
`MODUS_CONV_DELTA=7000000000` the region lives at `0x7010000000` with **nothing
mapped at the old address**, so a missed site faults rather than passing by
luck; the smoke, stress (17 collections, file I/O, CLOS, restarts, hash
tables) and GC-count probes give identical output to the baseline.

**Differential testing** is the gate for this: every `test/*.lisp` runs under
the baseline image and the moved one, and the outputs are compared.  A
difference is either a missed site or a test that prints an address.  The
first run found the source-baked `%atomics-lock-addr` (via `hosted-atomics`).
Final run: **67 of 72 byte-identical**; the other five differ only in printed
addresses — `hosted-atomics` (the lock word) and the four `region-gc*` tests
(control-block address, address-bearing checksums) — with identical `ok`
counts, and `region-gc`'s one FAIL is on the baseline too.  (Run the tests
with stdin from `/dev/null`: a REPL that inherits a pipe eats the rest of it.)  Cross-emit from the moved image writes
x64 and aarch64 ELFs byte-identical to the baseline's.

**The heap and the JIT arena** are the layout's other two fixed mappings
(save-and-die restores both in place).  They are build-time layout constants
too: `MODUS_HEAP_BASE` / `MODUS_JIT_ARENA_BASE` (hex; defaults `0x2000000000`
/ `0x3000000000`, which macOS may refuse — 128 GB was EPERM in the probe) set
`*hosted-layout*`, read by the boot stub's two `MAP_FIXED_NOREPLACE` calls and,
through `(%layout :jit-arena-base …)`, by save-image.  The runtime otherwise
reads both dynamically (`%gc-from-start`, the bump word).

A macOS-shaped layout, all inside the 448 GB band the probe allowed, runs on
Linux: region `0x7010000000`, heap `0x7040000000`, arena `0x7080000000`
(`MODUS_CONV_DELTA=7000000000 MODUS_HEAP_BASE=7040000000
MODUS_JIT_ARENA_BASE=7080000000`).  Smoke/stress/GC probes match the baseline;
a core saved and restored in a fresh process carries a JIT'd function, a
closure, an `equal` table and a CLOS method, and keeps collecting; a core from
a different layout is refused.  The default layout is per-function neutral.

**The code** is the last fixed mapping: `MODUS_CODE_BASE` (hex, layout key
`:code-base`; default `0x400000`).  Linux maps an `ET_EXEC` at its `p_vaddr`,
so on Linux this is only a link-time change — no remap stub.  Two things had
to follow it:

- **Code addresses above 4 GB.**  Every placeholder the cross-linker patches
  with a code address (function addresses, code bounds, the x28 trampoline VA,
  the handler-helper VAs) was a MOVZ+MOVK pair — 32 bits.  They now come from
  one helper that adds a third MOVK when the code base is high
  (`*a64-code-addr-wide*`), and one patcher that fills however many halfwords
  follow and **fails the build** when an address does not fit — the link-time
  counterpart of leaving the old region unmapped.
- **The BSS tail below the region.**  Restore staged the metadata window at
  `0x0FF00000` and hosted-storage parks `*block-scratch*` at `0x0FC00000`: both
  in the ELF's BSS tail, which exists only because the image is linked at
  `0x400000`.  The moving range now starts at `0x0F000000`
  (`+conv-region-low+`) so they move with the region at their old virtual
  addresses (restore failed with `core: short read` until they did).

A code base above the old region requires the region moved, and above 4 GB
requires the wide placeholders; both are build-time errors, as is code that
would overlap the moved region.  That last check fired on the ANSI gate: its
image is 264 MB (301 MB without x18), and the layout below left the code only
240 MB.  **The recommended layout gives the code 1.2 GB:**

```
MODUS_CODE_BASE=7000000000       code          0x7000000000
MODUS_CONV_DELTA=7040000000      region        0x704F000000 .. 0x7080000000
MODUS_HEAP_BASE=7080000000       heap          0x7080000000 .. 0x70F1000000
MODUS_JIT_ARENA_BASE=7100000000  JIT arena     0x7100000000 .. 0x7120000000
```

The heap is 896 MB without threads and 1808 MB with them (the CLI's
default; see "Native threads on AArch64"), so the arena sits above the larger.
`check-layout-overlaps` refuses a layout whose heap runs into the arena.

All knobs live in `mvm/hosted-layout-env.lisp`, loaded by both the CLI and the
ANSI gate builds (`build-cli-common`, `build-ansi-common`), which apply them
host-side and splice the same values into their JIT co-init.

**ANSI gate: run, 2026-09-27.**  aarch64 hosted runner (`build-aarch64-linux`,
JIT on), upstream ansi-test `ca06bd9` in `get-ansi-corpus.sh`'s layout, run
on Linux/aarch64 under Apple `container`, 12 shards.  The runner needed
`(init-all-globals)` in its `kernel-main` to boot at all (a `main` bug,
reported upstream); both images carry that one line.

| layout (code 0x7000000000, region delta 0x7040000000) | pass | fail | lost |
|---|---|---|---|
| with x18 | 18,855 | 1,357 | 1,321 |
| **without x18** (`MODUS_NO_X18`, x18 poisoned) | 18,854 | 1,358 | 1,321 |

Of 21,533 ids.  One test differs, and it is not an x18 defect: 25396
(`format.f.38`) belongs to a pre-existing, nondeterministic class of about 27
tests in BOTH runs that return garbage objects (`#<?NN>`) where floats should
be (25361 and 25362 fail in both, with different garbage each run; 25392
passed in both full runs and failed under gdb).  With the JIT off, 25396 fails
10/10 on the x18 image too.  Hybrid builds that move only the nargs slot back
to x18 make it pass, which changes code size and timing, not semantics: the
fallback's address is identical, no JIT page faults, and moving its scratch
from x17 to x9 changes nothing.  Shard timings match between the two images.

The gate also found two more missed sites, both fixed: its long-range entry
jump to KERNEL-MAIN patched only 32 bits, and its `kernel-main` set its
scratch buffers from literal addresses in the build script's source string.
The low layout cannot hold this image (273 MB from 0x400000 overruns
0x10000000; the build now warns), which is why both runs link high.

The full macOS-shaped layout runs on Linux — `/proc/self/maps` of a live
image, nothing of modus below 4 GB:

```
7000000000-7003e46000 rwxp  code (the ELF)
700f000000-7040000000 rw-p  runtime-data region (virtual 0x0F000000–0x40000000)
7040000000-7078000000 rw-p  heap
7080000000-70a0000000 rwxp  JIT arena
```

(`MODUS_CODE_BASE=7000000000 MODUS_CONV_DELTA=7000000000
MODUS_HEAP_BASE=7040000000 MODUS_JIT_ARENA_BASE=7080000000`.)  Smoke, stress,
GC, save/restore, `functionp`, and cross-emit (byte-identical x64 and aarch64
ELFs) all match; `test/*.lisp` 67/72 byte-identical, the other five differ
only in printed addresses.  The default layout is per-function neutral.
x18 is still the base register on Linux; Darwin runs without it (see Darwin
differences).
The interpreter honours the move for its simulated MV buffer; it still
masks `+width-conv-bit+`, which is correct because addresses arrive real.

True PIC remains the fallback if iOS forbids the remap or its address-space
limit leaves no room for a fixed VA.

## Darwin differences the port must absorb

- **x18 is zeroed by the kernel — on macOS too, not only iOS.**  Measured on
  this Mac (a C probe parks 0xDEADBEEF in x18 and spins under 1 kHz signals
  and 16 competing threads): 214 of 3000 rounds came back 0.  So a Darwin
  image may not depend on x18 at all.  There is no other register to spare
  (x19–x28 are all taken), so on Darwin the convention base is not a register:
  `*a64-x18-base*` off, and every slot address is loaded as an immediate.

  Measured cost of that (fully moved image, x18 vs none, on Linux): code
  +13% (65.5 → 74.2 MB); `sort` / `intern` / hash tables +3–5%; reader and
  printer within noise; call/MV/special/handler-case/allocation loops
  +1–2.5%.  A cheaper Darwin option exists but is unbuilt: code and region sit
  at fixed VAs within ±4 GB, so `ADRP`+`ADD`/`LDR` reaches a slot in two
  instructions with no register (vs one with x18, four as an immediate).
  Linux and bare metal keep x18: it is free there and fastest.

  The native GC trampoline used x18 as its Cheney slot cursor — preserved
  across calls, and the one use a zeroing kernel would actually break (a
  cursor reset mid-object scans from address 0).  It now uses x23, whose
  value (stack_base) is dead once the root window is scanned, and no longer
  saves or restores x18.  The longjmp path reloads x18 only when it is the
  base.

  **`MODUS_NO_X18=1` runs the Darwin discipline on Linux**: no x18 base (host
  and JIT co-init), and the boot stub poisons x18 with the non-canonical
  `0x0018DEAD0018DEAD`, so anything still depending on it faults here
  instead of intermittently on a Mac.
- **Syscall convention**: `svc #0x80`, number in **x16** (Linux: `svc #0`,
  x8).  Errors set the **carry flag** and return a **positive** errno; Linux
  returns `-errno`.  The trap must `b.cc` past a `neg x0, x0` so the runtime
  keeps seeing `-errno` — otherwise every failed syscall reads as success.
- **Numbers** (from the SDK's `sys/syscall.h`, x64 → Darwin): read 0→3,
  write 1→4, close 3→6, fstat 5→189, lseek 8→199, mmap 9→197, getpid 39→20,
  socket 41→97, connect 42→98, accept 43→30, bind 49→104, listen 50→106,
  exit 60→1, ioctl 16→54.  Different semantics: exit_group 231→exit (1),
  getdents64 217→getdirentries64 (344, different record), clock_gettime
  228→gettimeofday (116) or the commpage.  None: perf_event_open 298 (drop).
- **Constants and structs**: `MAP_ANON` is `0x1000` (Linux `0x20`); `stat`
  layout differs; `sockaddr` carries a leading `sin_len` byte and `AF_INET6`
  is 30; `SOL_SOCKET` is `0xffff`.
- **Linking**: let Apple's `ld` produce the executable — dyld, code signing
  (arm64 kernels kill unsigned code) and later Xcode integration come free.
  Modus emits code and data; a tiny shim provides the entry point.

## Milestones

**M0 — native on macOS: DONE (2026-09-27).**  `vessel's host/macos/`: the Linux
aarch64 ELF, built with `MODUS_DARWIN=1`, embedded in a signed Mach-O that
`mach_vm_remap`s it to its link address and calls it through a syscall stub.
Natively on this Mac: `--eval`, `--load`, the smoke/stress/GC probes (200
collections, file I/O, CLOS, conditions, restarts) and save-and-die /
`--core` restore all give the same results as on Linux.  See *Running
natively* below.

*The plan as first written:* **M0 — Darwin trap spike (small).**  A `*aarch64-darwin-mode*` beside the
Linux one: `svc #0x80`, x16, carry→negate, the remap table.  Compile a
trivial MVM program (no runtime) that writes and exits, link it with Apple
`ld`, run it on macOS.  Proves the toolchain path and the syscall ABI in
isolation.

**M1 — move modus above 4 GB, on aarch64 LINUX.**  *Data region, heap
and JIT arena: done (option B above).  Remaining: code VA, x18.*  The platform-neutral part
of the move, done where everything else works and the existing gates can
prove nothing broke.  Linux loads an `ET_EXEC` at its link address, so no
remap is needed there yet:
- inventory every fixed address below 4 GB: the `#x1000…` literals in
  runtime Lisp source, `+a64-conv-base+`, the GC metadata constants, the
  handler-frame stack at `#x10010000`, the `0x400000` load address;
- move the runtime data base above 4 GB and rebuild from one constant;
- link the code at a high VA with `:code-vaddr-base` (e.g. `0x7000000000`);
- move the base register off x18 (Darwin reserves it).
Done when the hosted aarch64 CLI runs under OrbStack at the new addresses and
the ANSI gate / glass witness still pass.

**M2 — native macOS CLI.**  M1's image embedded in a signed Mach-O (code in
`__TEXT`, data in `__DATA`, linked by Apple `ld`), a shim that reserves the
fixed VAs early and `mach_vm_remap`s the code (r-x) and data (rw-) there
before jumping in — the hosted `head.S` — plus M0's trap mode and the
constant/struct differences.  Done when `modus --eval '(+ 1 2)'` and
`modus --load script.lisp` run natively on this Mac.

**M3 — JIT on macOS: DONE (2026-09-27).**  Build the Darwin image WITHOUT
`MODUS_NO_JIT`.  See *The JIT on macOS* below.  (Planned as "unfixed arena,
saved images relocate"; neither turned out to be needed.)

**M4 — sockets natively.**  The glass RFB server serving from a native
macOS modus.

**M5 — iOS.**  AOT the whole image, JIT off, syscalls through libSystem
function pointers handed in by the shim (no raw `svc` on iOS), and a small
Swift host that blits the glass framebuffer to a Metal texture and feeds
touches back.

## iOS spike (M5, 2026-09-28)

`vessel's host/ios/build-ios.sh IMAGE OUT.app [sim|device] [IDENTITY] [PROFILE]` wraps a
JIT-off Darwin image in a minimal app bundle, using the macOS shim built with
the iOS SDK.
- **Shim changes for iOS.** iOS has no `mach_vm.h`, so it uses the `vm_*`
  calls, which take the same arguments.  The JIT's write-protect toggle
  compiles to nothing.
- **Bundled files.** An argument `@NAME` names a file beside the executable,
  since an app's working directory is `/`.
- **Simulator results (iOS 18.1).**  The bundle installs, launches with console
  output, and passes `hosted-threads`, `hosted-thread-gc` and
  `hosted-handler-depth`.

**The address space is the constraint.**  Without the (paid-account)
extended-virtual-addressing entitlement, an iOS app on a device with more
than 3 GB of RAM gets about 15.375 GB, of which only about 7.4 GB is usable.
Page-zero takes the first 4 GB, and the shared region takes 4 GB from
`0x180000000`.  The macOS layout at 448 GB cannot work there.
- **What the layout needs** (measured): 77 MB of code, a 2.6 GB block (the
  784 MB data region, then the heap), and a 512 MB JIT arena.
- **The iOS layout** sits where iOS allows it AND macOS leaves room, so the Mac
  and the Simulator can test it: `MODUS_CODE_BASE=300010000
  MODUS_CONV_DELTA=2FA000000 MODUS_HEAP_BASE=33A000000
  MODUS_JIT_ARENA_BASE=3AC000000`.  Its top is `0x3CC000000`, 15.2 GB.  The
  first version, 64 MB lower (region delta `2F6000000`), started cleanly in 40
  of 40 launches on macOS; it moved up when the code outgrew its 80 MB gap.
- **The 24 GB layout collided.**  The macOS allocator reserves about 24 GB at
  a random base between 16 and 39 GB; a 24 GB layout collided in about 20%
  of launches.  `ld` caps `-pagezero_size` at 4 GB on arm64, so the range
  cannot be claimed at link time.

**Relocating at startup is impossible on iOS.**  The iOS-layout image
materialises about 1.08 million data-region addresses and 11,600 code
addresses as `MOVZ`/`MOVK` immediates, all in signed code, and iOS never lets
a process modify signed code.  The robust answer is PC-relative addressing:
`ADRP`+`ADD` for every address inside the layout.  The image is then correct
wherever it is mapped, provided code and data keep their distance, so the
shim can place the whole layout wherever the kernel has room.

## PC-relative layout addresses (`MODUS_PCREL=1`, 2026-09-28)

`MODUS_PCREL=1` builds an AArch64 image in which every address inside its own
layout (code, runtime-data region, heap, JIT arena, and the Darwin syscall
slot) is formed from the PC as `ADRP Xd` + `ADD Xd,Xd,#lo12`.  The whole layout
can then be mapped at any 4 KB-aligned slide, and nothing in the code is
patched.  The flag is off by default, and an image built without it is
unchanged: per-function sizes match HEAD, apart from the edited functions and
gensym renumbering.

**Where addresses come from, and what each became:**
- **Translator.**  `A64-LOAD-REAL-ADDR` records an `:adrp-abs` fixup, which
  `a64-resolve-fixups` resolves against the image base VA.  This covers
  `a64-load-conv-addr`, every `conv-real` load, the syscall slot and the boot
  stub's region, heap and arena mappings.  These were about 1.08 million
  three-instruction loads, so the image shrinks 4.3 MB.
- **Cross-linker placeholders.**  The `fn-addr`, code-bounds, x28-trampoline,
  handler-helper and constant-pool sites emit `ADRP`/`ADD` instead of
  `MOVZ`/`MOVK`.  `patch-aarch64-mov-address` sees the `ADRP` and fills the pair
  relative to the site's own VA (`patch-aarch64-pcrel-address`).
- **Compiler.**  Runtime source names region words by value, and after
  `%conv-subst` they are plain literals.  Under the flag, an integer the
  compiler loads that lies in the layout becomes the new opcode `LI-ADDR`
  (raw) or `LI-TADDR` (fixnum, `addr<<1`).  Both have the same wire format as
  `LI`, and only the AArch64 translator implements them.
  `PCREL-LAYOUT-ADDR-P` recognises layout addresses **by value**, which is only
  sound where the source contains no ordinary numbers in that range.  So the
  build refuses a PC-relative layout that is not wholly above 4 GB: the stock
  region's range, 0x0F000000..0x40000000, would claim masks such as
  `#x3FFFFFFF`.
- **`(%LINK-INT K)`** is a literal that is never PC-relative.  The co-init
  needs it: it measures the slide as `(- (%conv-addr #x10000000) (%link-int
  REAL))`, and a bare `REAL` would itself be a layout address, so it would
  slide too and the difference would always be 0.  That actually happened
  before `%LINK-INT` existed.
- **Runtime state.**  The co-init (`LAYOUT-COINIT-TEXT`) builds `*conv-delta*`,
  `*hosted-layout*`'s address keys and the syscall slot from the measured
  slide.  Code compiled at runtime (the in-image compiler, and the JIT) stays
  absolute and uses these slid values.

**Checking a build.**  Scan the image for `MOVZ`/`MOVK` sequences whose value
lands in the layout, both raw and `<<1`.  The iOS-layout image has 0 raw
sequences, and the 5 tagged hits are exactly the co-init's `%LINK-INT`
constants.  Beforehand it had 1,088,046 raw and 4,147 tagged.

**Testing a slide.**  The macOS shim's `MODUS_SLIDE` (hex, a multiple of
16 KB, with `-` for downward) maps the code and syscall slot that far from
their link address and enters the image there.  The image's own boot stub
then maps the region, heap and arena at the same slide.  Results on this Mac:
- The iOS-layout image ran at slides of −16 KB, +16 MB, +256 MB and +4 GB.
- At 0 and +256 MB, with JIT off and on: `hosted-threads`, `hosted-thread-gc`,
  `hosted-handler-depth`, `hosted-stw` (JIT off) and `setq-closure-escape`
  pass.  `hosted-arena-evac` passes with the JIT.
- Two failures also occurred in the absolute build of the same layout, and
  both are explained:
  - `hosted-arena-evac` with JIT off was a reused thread slot's stale GC
    bitmaps.  It is fixed; see the slot-reuse item under "Stop the world".
  - `hosted-stw` with JIT on is not a hang: it takes about 4 minutes on
    macOS, against 67 s on Linux.  The cause is the runtime-lock contention
    described under "Running in place".
- A large slide can land on the macOS allocator's randomly placed
  reservation.  The boot stub's `MAP_FIXED_NOREPLACE` then refuses, and the
  process exits 97.
- On Linux (OrbStack alpine), the same layout built PC-relative (with x18
  loaded PC-relative in the boot stub) passes all six tests, unslid.  A Linux
  `ET_EXEC` cannot slide.

## Running in place (`MODUS_IN_PLACE=1`, 2026-09-29)

A PC-relative image need not be copied or remapped anywhere, and on an iOS
device it could not be.  `MODUS_IN_PLACE=1 vessel's host/macos/build-macos.sh` (and
`vessel's host/ios/build-ios.sh`) links the image into three Mach-O segments of its own
(`vessel's host/macos/image-segments.sh`), each at its ELF link address:

| segment | prot | contents |
|---|---|---|
| `__MODUSS` | rw- | the 16 KB syscall-slot page, just below the code |
| `__MODUS` | r-x | the loaded bytes of the ELF (`p_filesz`; the symbol table after it is dropped) |
| `__MODUSB` | rw- | the BSS tail (`p_memsz` past the file) |

The loader slides the whole executable by one amount, so the distances the
image's `ADRP`+`ADD` sites encode hold.  The shim finds `__MODUS`, checks the
other two sit where the image expects them, writes the syscall stub's address
into the slot, and enters the image at its slid entry.  No `mach_vm_remap`
happens and no page is ever writable and executable.  It keeps the remap path
for an image in `__TEXT,__modus`.  The runtime-data region, heap and arena are
still mapped by the image's boot stub, at the same slide.

Results:
- **macOS:** ASLR gives a different slide every launch (e.g. `0x42B0000`,
  `0xBE4000`).  40 of 40 launches ran, and the thread suite passes in place,
  with the JIT and without.
- **iOS Simulator (18.1):** the in-place bundle passes `hosted-threads`,
  `hosted-thread-gc`, `hosted-handler-depth` and `hosted-stw`.
- **Device:** not yet tried.  Whether the kernel accepts a main executable
  whose segments sit 8 GB above its `__TEXT`, across the shared region, is
  the open question.  If it does not, link the shim's own segments high as
  well, since only the distances matter now.

**The data layout is reserved too (2026-09-29).**  A PC-relative image names
its runtime-data region, heap and JIT arena in its ELF symbol table, as
absolute `MODUS-LAYOUT-{REGION,HEAP,ARENA}-{LO,HI}` symbols
(`LINUX-AARCH64-LAYOUT-SYMS`; other images emit none and are byte-identical).
`image-segments.sh` turns each into a zero-fill segment at its link address:
- `__MODUSR` covers the region, `__MODUSH` the heap and `__MODUSA` the arena.
- They cost no file bytes (2.6 GB reserved in a 33 KB test binary) and slide
  with the code, so nothing else can take that address space first.
- Every segment is generated from one assembly file, with the image bytes via
  `.incbin`, in ascending address order.  `ld` refuses out-of-order segments
  and places `-sectcreate` ones after an object's.

The shim records the reservations.  A fixed request inside one (the boot
stub's `MAP_FIXED_NOREPLACE` mappings) maps over it in place:
- The JIT arena is released and taken back as `MAP_JIT` at the same address,
  because Darwin refuses `MAP_JIT` with `MAP_FIXED`.
- Where there is no JIT (iOS without the entitlement), the arena becomes
  plain RW.

Results:
- **Placement and speed:** on macOS the boot mappings land at exactly their
  slid addresses, and the arena is `rwx` under the JIT.
- **Launches:** 40 of 40 per image, with and without the JIT.
- **Memory:** peak footprint is unchanged (about 277 MB for `hello`).
- **Tests:** the thread suite passes in place on macOS and in the iOS
  Simulator.
- **Device:** see the next section.

## On an iPhone (2026-09-30)

The layout above runs natively on an **iPhone 15 Pro (iOS 26.6.2)**: signed
code, in place, PC-relative, with the data layout reserved.  The kernel
accepted an executable whose segments span ~4 GB to ~15 GB without the
extended-virtual-addressing entitlement.  All 11 tests pass:

| Test | Time |
|---|---|
| hello | 2 s |
| `hosted-threads` | 2 s |
| `hosted-thread-gc` | 2 s |
| `hosted-handler-depth` | 17 s |
| `hosted-stw` | 7 s |
| `hosted-arena-evac` | 66 s |
| `hosted-slot-reuse` | 11 s |
| `hosted-intern-race` | 41 s |
| `hosted-thread-lisp` | 2 s |
| `hosted-dynbind` | 13 s |
| `setq-closure-escape` | 2 s |

**Signing, with a free Personal Team.**
- Xcode made the provisioning profile.  A throwaway project with automatic
  signing and the same bundle id (`org.modus-lisp.modus`), built with
  `xcodebuild -allowProvisioningUpdates`, puts it in
  `~/Library/Developer/Xcode/UserData/Provisioning Profiles/`.
- `build-ios.sh IMAGE OUT.app device "Apple Development: …" PROFILE` signs
  with the profile's entitlements.
- `xcrun devicectl device install app` installs the app.  The phone must be
  unlocked the first time, to mount its developer disk image.
- `xcrun devicectl device process launch --console … --script @TEST.lisp`
  runs it with console output.
- A free team's device list cannot be edited, and this one is full, so only
  the devices already registered can run it.

**Three iOS-only changes to the shim:**
- **The launch watchdog.**  An app must finish launching within 20 s, or
  FrontBoard kills it (`0x8BADF00D`, "process-launch watchdog
  transgression").  The first device runs lost every test over 20 s this way:
  not a crash, and not memory.  The main thread now runs `UIApplicationMain`
  with a delegate class built through the Objective-C runtime (the shim stays
  C), and the image runs on a thread of its own (`RUN-IMAGE-BESIDE-UIKIT`).
  `build-ios.sh` links UIKit and adds `UILaunchScreen`.
- **The thread-group leader.**  Linux gives the first thread TID = PID.  The
  shim used to answer that with `pthread_main_np`, which is now UIKit's
  thread, so the image's starting thread is marked explicitly
  (`image_leader`).
- **Auto-lock.**  A locked device backgrounds the app, and iOS suspends it
  within seconds.  The delegate sets `idleTimerDisabled`, so the phone does
  not auto-lock while modus is in front.  A lock by hand still suspends it.

## Drawing on the phone (2026-09-30)

The image speaks Linux syscalls and cannot reach UIKit, so the iOS shim offers
a framebuffer through four pseudo-syscalls past every Linux number
(`vessel's host/ios/modus-ui.m`, dispatched from `modus_syscall_1`):

| call | arguments | result |
|---|---|---|
| 1001 `UI-INFO` | `k` | width (`k=0`), height (`k=1`), scale (`k=2`) |
| 1002 `FILL` | `x \| y<<16`, `w \| h<<16`, `0xRRGGBB` | fills the rectangle, clipped |
| 1003 `PRESENT` | — | shows the buffer (coalesced on the main thread) |
| 1004 `NEXT-EVENT` | — | `type<<40 \| y<<20 \| x`; type 1 down, 2 move, 3 up; 0 = none |

- **The view:** a full-screen view whose layer shows the buffer, at 2 pixels
  per point, nearest-neighbour.  The shim's app delegate puts it up.
- **Before UIKit is ready:** the image thread starts first, so every call
  waits for the view.
- **Speed:** filling is native, so interpreted Lisp only decides what to
  draw.
- **Access:** a script reaches the calls through `%GC-SAFE-BLOCK-6`, a
  compiled image function; the in-image compiler's `SYSCALL6` does not issue
  the call.  So drawing needed no image rebuild.
- **The demo:** `test/ios-draw.lisp` draws a grid of coloured tiles.  Tapping
  a tile cycles its colour, and dragging paints.  It ran on the iPhone
  15 Pro, driven by touch.

### Interning without the runtime lock (2026-09-29)

In a threaded image the shared runtime tables sit behind one global mutex
(`%RT-ENTER`).  Interpreted code took it constantly: about 33–37 times per
function call, and about 0.5 times per iteration of an empty loop.
- A JIT-off image, which is what iOS runs, therefore serialised its threads
  on that lock.
- `hosted-stw`'s main thread ran ~1 ms per cons under four workers on macOS,
  where waking a waiter is slower than on Linux.
- Spinning before parking made it worse: the workers barged the lock and
  starved main.

Counting per call site found that the entries were nearly all two wrappers:
`%INTERN-KEYWORD` (~116 entries per call, one for every keyword literal
evaluated) and `%INTERN-SYMBOL-PKG` (~31).  Nearly every one was a hit on an
entry that already exists.

**Hits are now lock-free.**  `%HT-GET-RO` probes a table for a fixnum key
without the lock.  It never writes (unlike `GETHASH`, which builds the bucket
index lazily) and never allocates, so no collection can move the table under
it.  A miss takes the lock, and the locked body looks again before it
inserts.  It is sound because every change a writer makes publishes a
finished object with one store:
- a new pair onto the alist (`SET-CAR`);
- a new chain head into a bucket (one vector store);
- a whole rebuilt index into the holder (one store);
- an update (`SET-CDR`).

A racing reader sees the old state or the new, never half of one.  Each
writer calls `%PUBLISH-FENCE` just before that store.  It is a no-op in the
prelude, and the hosted runtime overrides it with a barrier once threads are
armed, so a reader on another core sees the new object's fields.  Writers
already hold the lock, so readers pay nothing.  `%GV-CELL`, the compiled
special-variable read, already probed the globals table this way; the
fences make that safe too.

Results:
- **Lock use:** acquisitions per call and per loop iteration are now 0.  Only
  CL `INTERN` of a string still locks.
- **`hosted-stw` speed:** 243 s → 4.4 s with the JIT, and 32 s → 4.1 s
  without it.
- **`test/hosted-intern-race.lisp`:** four threads intern the same 20,000
  fresh keywords and symbols at once, through repeated index rebuilds.  It
  passes, and it fails (5 duplicate keywords) with the miss path's lock
  removed.

**CL `INTERN` and `FIND-SYMBOL` of strings, too.**  A package's symbol tables
are alists with a derived hash index that `%SYMTAB-INDEX-SYNC` brings up to
date lazily, and that sync is a write.  `FIND-SYMBOL` and the printer used to
run it with no lock at all:
- Two threads could rebuild one index at once.
- A worker's sync allocated the index in its own region and stored it into
  the package, in region 0.

Now:
- An index already in sync with its alist is probed without the lock.
- A stale one is synced under the (recursive) runtime lock.
- A rebuilt index is filled privately and installed with one store, and its
  HEAD moves last, after the fence.
- `INTERN` looks up external, internal and inherited symbols this way and
  takes the lock only to create.

Results:
- `(intern "FOO")` takes the lock 0 times per call, down from 0.25.
- The race test adds four threads interning the same 5,000 names in one
  package, alongside `FIND-SYMBOL`, and it passes.
- `test/hosted-worker-intern.lisp` ("a worker thread that interns fresh
  symbols dies") timed out on HEAD and now reports `ARM intern-fresh: CLEAN`
  on AArch64.  On x86-64 its `intern-fresh` arm still dies with a
  `TYPE-ERROR`, exactly as it did on HEAD, so a second cause remains there.

## Running natively (M0)

```
MODUS_DARWIN=1 MODUS_NO_JIT=1 MODUS_CODE_BASE=7000010000 \
MODUS_CONV_DELTA=7040000000 MODUS_HEAP_BASE=7080000000 \
MODUS_JIT_ARENA_BASE=7100000000 MODUS_CLI_OUT=/tmp/modus-darwin.elf \
  sbcl --dynamic-space-size 16384 --script mvm/build-aarch64-cli.lisp
vessel's host/macos/build-macos.sh /tmp/modus-darwin.elf ./modus
./modus --eval '(+ 1 2)'
```

- **Syscalls.**  `MODUS_DARWIN=1` makes `a64-svc` emit, for SVC #0,
  `str x30,[sp,#-16]!; x16 = slot; ldr x16,[x16]; blr x16; ldr x30,[sp],#16`
  (other SVC immediates become BRK).  The slot is one 16 KB page below the
  code base; the shim stores `modus_syscall_stub` there.  The stub
  (`syscall-stub.S`) preserves every register but x0 — SVC semantics — and
  `modus_syscall` (`modus-shim.c`) translates the LINUX aarch64 call the
  image makes: numbers, open/at flags, `struct stat`, mmap flags
  (`MAP_FIXED_NOREPLACE` emulated), clock ids, errno.  Unknown calls return
  `-ENOSYS` and are logged once.  Translating in the host's C, not a second
  trap ABI in the translator, is also the iOS shape (no raw syscalls there).
- **Mappings.**  Only the code is the shim's job (remapped from `__TEXT`,
  16 KB-aligned via `-sectalign`); the boot stub maps the region, heap and
  arena itself, through the translator, exactly as on Linux.  An unfixed RWX
  request (the exec-page primitive with no arena — GC bitmaps) is retried RW.
- **macOS reserves `[0x1000000000, 0x7000000000)`** (64–448 GB, no access;
  probed with `mach_vm_region`), which is why fixed maps at 64/128 GB fail and
  why 448 GB is the floor.  Nothing can sit below `0x7000000000`, so the code
  base is `0x7000010000` and the slot page `0x700000C000`.
- **The JIT-off boot applies the layout too** (`%jit-boot-init` /
  `%aa64-jit-boot-init`): the in-image compiler serves the interpreter, and
  without it the first native run faulted on the MV-count slot's old
  address.  (This also invalidates the earlier moved-layout JIT-OFF gate
  spot-checks; the stock-`main` reproduction of the format-f failures stands.)
- **argv strings are copied to 16-byte-aligned storage**: the restore path
  reads `argv[2]` as `(* 2 (mem-ref … :u64))`, which drops bit 0 — the class
  `455f7780` fixed for getenv; macOS put argv at odd addresses.
- **Fault report.**  The image installs no signal handlers on Darwin yet, so
  the shim prints the PC and registers (as image offsets) on SIGSEGV/BUS/ILL/
  TRAP.  `lldb` cannot attach to the ad-hoc-signed binary without
  `get-task-allow`.

- **Signals.**  `rt_sigaction` / `rt_sigprocmask` / `kill` translate Linux
  signal numbers (SIGBUS 7 -> 10, …), flags and masks.  The image's handler
  (trap `#x0520`) is a stub that ignores its arguments and branches into the
  armed handler-case frame, so Darwin calls it directly: real SIGSEGVs unwind
  into handler-case natively, repeated and nested.
- **Directories.**  `getdents64` is emulated with a `DIR*` per fd.

**The test scripts, native vs a Linux twin** (same layout, no x18, no JIT —
only the OS differs): 68 of 72 byte-identical.  Three `region-gc*` tests
differ only in heap checksums and live-byte counts (the process's own strings:
macOS passes a far larger environment), with identical pass counts;
`rfb-static` needs sockets.

- **Sockets.**  socket/bind/listen/accept/connect/getsockname/sendto/recvfrom/
  set-/getsockopt/shutdown, translating `sockaddr` (Darwin's length byte),
  `SOL_SOCKET` and option numbers, and `SOCK_NONBLOCK`/`SOCK_CLOEXEC`;
  sockets get `SO_NOSIGPIPE` so writes fail with EPIPE as Linux callers
  expect.  `test/run-rfb-static.sh` — modus serving a framebuffer over RFB to
  a real (Python) VNC client — PASSES natively.  Getting there found a hosted
  aarch64 LINUX bug: the syscall remap table lacked getsockname/setsockopt/
  sendto/recvfrom, so they ran as chroot/fchownat/fstatfs/truncate (the
  Linux twin printed `PORT -1`); fixed in its own commit, and the same test
  now passes on Linux too.

Running programs (fork/exec/wait): see *Running programs* below.  Native threads: see below.

## The JIT on macOS (M3)

- **The arena stays fixed.**  `MAP_JIT` with `MAP_FIXED` is refused, but
  macOS honours a `MAP_JIT` address *hint* (probed), so the boot stub's arena
  request — any exec `mmap` — becomes `MAP_JIT` at the hint, and
  `MAP_FIXED_NOREPLACE` is still emulated.  JIT pages keep their addresses,
  so save-and-die carries them exactly as on Linux.
- **Write/exec is flipped by faults.**  A thread sees `MAP_JIT` memory
  writable OR executable (`pthread_jit_write_protect_np`).  The image writes
  JIT code with ordinary stores and then calls it, as on Linux; the shim owns
  SIGSEGV/SIGBUS and, for a fault inside a JIT region, flips the mode and
  returns so the instruction retries — a fetch in write mode (pc == fault
  address) flips to exec, a store in exec mode flips to write.  Probed with
  1000 alternating rounds.  Other faults chain to the handler the image
  registered (handler-case recovery), else the fault report.  JIT code that
  writes JIT memory would ping-pong; the shim stops it loudly after 8 flips at
  one pc.  The handler runs `SA_NODEFER` because a chained image handler
  never returns.
- **The GC bitmaps leave the arena on Darwin** (`gc.lisp`
  `%gc-bitmap-map`, `(%layout :darwin 0)`): written on every allocation,
  they would flip the mode twice per allocation.  They are plain RW `mmap`s
  there; everywhere else they still come from the exec-page primitive.
- **`read(2)` into the arena bounces through ordinary memory**: the kernel's
  copy-out fails with EFAULT on `MAP_JIT` pages even in write mode, and no
  fault reaches the handler.  Core restore reads JIT pages that way.

Verified natively: `(jit-eager)` translates 121 runtime functions (37 fail —
the same count as Linux), `(jit-eager '(fib 24))` runs native, 6.7 MB of JIT
code in the arena; a core saved after `jit-eager` restores with its JIT pages
and keeps running them; smoke/stress/GC/fault/RFB all pass on the JIT build.
(Runtime DEFUNs start as interpreter trampolines and the JIT is hot-gated;
`jit-eager` is how to exercise it — the same on Linux.)

## Native threads on AArch64 (Linux and macOS)

Hosted x86-64 has had up to 16 OS threads for a while: a per-thread *window*
(the MV buffer, nargs, handler frames, the dynamic-binding stack) addressed
through the FS segment, and a per-CPU block (CPU id, active GC region) through
GS.  AArch64 has no segments, so the port keeps the same design and changes how
the two bases are reached.

**The per-thread window.**  Every window access adds a per-thread DELTA to its
literal address (translate-aarch64.lisp, THE PER-THREAD WINDOW, AARCH64).  The
delta is 0 on the main thread, so the main thread needs no set-up, exactly as
FS = 0 did.
- Linux: TPIDR_EL0, which the kernel saves per thread and a static image
  starts with 0.
- macOS: TPIDR_EL0 is **not** usable.  The kernel rewrites it with the CPU
  number on context switches: a probe that wrote it and read it back 3M times
  lost the value ~50 times per thread, and read values 0..13 on a 14-core
  machine.  TPIDRRO_EL0 points at the thread's pthread TSD array, so the
  delta lives in a pthread key (300).  The shim reserves the key at start-up
  and the image reads `[TPIDRRO_EL0 + 2400]`: one extra load per window access.
  A probe of 16 threads x 20M reads saw no mismatch.
- The AArch64 window is bigger than x86-64's.  The handler-frame stack is at
  0x10010000, not in the first page, and there are two more words: the
  helper-call LR save at 0x1000FFF0 and the per-CPU pointer at 0x1000FFE8.  A
  worker's block is therefore 0x11000 bytes.
- On macOS the thread page is mapped *below* the relocated region, so deltas
  can be negative.  The register add wraps correctly; the Lisp readers of the
  self slot sign-extend.

**The per-CPU block.**  EL0 cannot touch TPIDR_EL1, so the block's address is
a word in the window (0x1000FFE8) that PERCPU-REF/-SET load through.  One
consequence: a thread cannot have its own per-CPU block without its own
window.  The older two-thread path (`%ha-spawn-t2`) never gave threads a
window, so on AArch64 `%ha-percpu-init-cpu` now installs one first.  That is
also why `hosted-mv-handler-unsync`, a negative control that relies on a
window-less thread colliding, now "comes back clean" on AArch64.

**Spawn and the rest.**
- TRAP #x0540 is clone(220) with x64's flags, in generic-ABI argument order.
  The child branches off in the stub, before any compiled Lisp runs.
- TRAP #x0541 (`%set-thread-delta`) sets the delta.  Runtime source reaches it
  through `(%layout-if :a64-threads ...)`, a compile-time choice made in the
  %CONV-SUBST pre-pass, so x86-64 never sees an AArch64-only trap.
- ATOMIC-XCHG is now LDAXR/STLXR + DMB ISH.  x86-64's XCHG is a full barrier,
  and the spin locks were written against that.
- futex, gettid, nanosleep, sched_yield, fcntl and getuid are remapped.  The
  remap is a sequential cmp/csel chain, so x64 futex (202) must come before
  `(43 . 202)`, or every accept becomes a futex.
- The GC trampoline scans this thread's MV buffer and dynamic-binding stack,
  and reads this CPU's active-region cell.
- The CLI takes x86-64's heap geometry with threads: 896 MB semispaces in an
  1808 MB mapping (layout key `:heap-size`), where it had 128 MB semispaces.
  Thread regions, the actor band and the lock arena are carved from region
  0's semispace, so 128 MB afforded two regions and 432 MB twelve.

**Collisions on the per-CPU region table.**  `0x10000F08 + 8*cpu`, sixteen
cells, overlapped two AArch64-only word sets:
- The JIT constant-vector root at 0x10000F10, which is CPU 1's cell.  The
  first worker's region adoption overwrote the JIT's constants, and
  sb-thread:make-thread's `'SLOT` read back as 0.  The root is now at
  0x10000FD0; save-image slices the new place.
- The GC pause statistics and the JIT arena bump at 0x10000F20..F58, which are
  CPU 3..10's cells.  With threads these move to 0x1000FF00..FF38.

**Two fixes in shared code.**  Both apply to x86-64 as well, and its suite is
unchanged by them.
- `%rt-threads-on` ran JIT-EAGER *after* opening the gate.  Installing ~140
  native functions grows the symbol-function table inside one locked section,
  which outgrows the 64 KB slice and collects the slice (the B-lite landmine).
  It now compiles before the gate opens, in region 0, since the caller may be
  in a private region.
- `%rt-arena-carve` collects once and retries when the frontier is in the way,
  as `%ha-carve-room` does.

**macOS shim.**
- `clone` copies the syscall stub's frame, which now also stores x19..x28,
  into a resume context.  A detached pthread jumps into the image with it:
  PC after the stub call, SP 16 below the new stack so the stub's LR pop
  lands on it, x0 = 0.
- `exit(93)` on such a thread clears the CHILD_CLEARTID word, wakes waiters,
  and calls pthread_exit.
- `futex` maps to os_sync_wait_on_address / os_sync_wake_by_address_*.
- `gettid` returns the pid on the main thread, as on Linux.
- Each thread gets its own sigaltstack.
- `MODUS_SHIM_STRACE=1` traces every translated call.

**Actors (green threads) on AArch64.**  Hosted SAVE-CTX/RESTORE-CTX now
follow translate-x64's contract.
- The save area holds SP, FP (x29), CENV (x27), x19 and the continuation, and
  nothing goes on the stack.  The bare-metal arm pushed a register block below
  the saved SP and popped it immediately on the save path, so every call that
  path made (YIELD's queue work) built its frames over the block.  A resume
  then popped the wreckage: YIELD came back with FP = 0x20.
- The allocation pointer and limit are no longer saved or restored.  They are
  shared by every fiber on the thread and are moved explicitly by a region
  switch; restoring them rolled the allocator back.
- RESTORE-CTX releases the hosted scheduler lock and does not execute
  `MSR DAIFClr`, which is UNDEFINED at EL0.
- The in-image JIT never register-promotes a local in a function containing
  SAVE-CONTEXT.
- The collector concurrency probe (EE0..EF8: inside / overlap witness /
  barrier) is ported to the AArch64 trampoline with exclusive-monitor loops.
- The bitmap alignment check uses AArch64's unit: bits are set a byte at a
  time, so 128 heap bytes, not x86-64's 1024.

**Status, thread suite (24 tests).**  Linux/aarch64, native macOS and x86-64
now give **identical** results: 19 pass on all three.  The 12 threads, 16
regions and region-0 counts misses are gone, because threaded AArch64 now has
x86-64's heap geometry:
- 896 MB semispaces in an 1808 MB mapping, via the layout key `:heap-size`.
- GC bitmaps sized to the heap, at 1/128 of it.  They were a fixed 8 MB, which
  covers exactly 1 GB, and the collector read past them on a bigger heap.
- The alignment control's offset follows each target's bitmap unit.
- The two tests that compared against unrelocated literals use `%conv-addr`.
- Two selftest windows were measured wrong:
  - `%tl-selftest` opened its "no region-0 collection" window before
    `%rt-threads-on`, whose compile-ahead runs before any second thread exists.
  - The n-region selftest now compiles ahead and collects region 0 before it
    spawns, so the spawns cannot collect region 0 while earlier workers are
    live.  That was the residual race, not a test artifact.

The five failing tests fail on all three platforms: sb-thread, region0-frontier,
term-xregion, worker-xregion and thread-lisp-unsync (a control).
mv-handler-unsync is a race control; x86-64 collides in about 2 of 6 runs.

**sb-thread.**  It passes on all three targets now (44 checks).  It had
crashed on all three.  Three shared fixes, then an AArch64 one:
- **Per-thread condition and non-local-exit state.**  THROW, cross-unit
  RETURN-FROM and handler-case dispatch hand the in-flight exit from frame to
  frame in plain specials (`*catch-tag*`, `*catch-value(s)*`, `*catch-active*`,
  `*current-condition*`, and the restart and handler bookkeeping).  Shared, one
  thread's CATCH read another's tag, re-threw an exit that was its own, and a
  worker longjmped through an empty frame to PC 0.  `%thr-trampoline` now binds
  them per thread (with the gate open, where bindings are per-thread; with it
  shut a LET is shallow and would race).  So is the eval-run state
  `mvm-eval-forms` saves and restores with SETQ.  The compiler needs
  `(declare (special ...))` for those LETs, or it binds them lexically.
- **Nothing escapes a thread.**  `%thr-run-body` catches whatever reaches the
  bottom of a thread, reports it ("thread N: ... escaped the thread body") and
  counts it in the thread record at +0x60.  Before, that was a silent jump to
  PC 0 that took the process down.  The report is contained as well
  (`%contained`): a RETURN-FROM out of a PRINT-OBJECT method it called was the
  same jump.  JOIN-THREAD signals JOIN-THREAD-ERROR for such a thread.
- **The eval lock.**  The in-image compiler is process-wide state, and
  interpreted closures are compiled on their first call, so workers compiled
  concurrently.  `%mvm-eval-forms-1` holds a recursive lock for the compile
  only and drops it before the code runs, because a run can block.  It is
  inert until threads are on.

**AArch64 now passes it too, and on every target.**  The last failure was
region 0 collecting under a running worker.  The worker's interpreter read its
closure's bytecode, which main had compiled into region 0, as
`#<STALE-FORWARDED>` after main collected region 0.  That is CLAUDE.md's
unmet precondition ("region 0 must not collect while threads run Lisp").
AArch64 broke it only because it filled region 0 so fast.
- `%make-native-thread` calls JIT-EAGER on every spawn.
- JIT-EAGER re-attempted the 19 modules the AArch64 JIT cannot translate,
  every time, at about 7 MB of garbage each: 140 MB per spawn.
- `%jit-eager-all` now remembers a failed module (its bytecode is immutable,
  so it fails again).  A retry costs 175 KB.  Five fresh modules cost 6.6 MB
  on AArch64 against 2.7 MB on x86-64.

The stop-the-world handshake below removes that precondition, on AArch64 and
x86-64 alike.

## Stop the world

A region-0 collection with threads armed stops every other thread first.
`translate-aarch64.lisp` and `translate-x64.lisp`, "STOP-THE-WORLD FOR REGION
0", have the layout; this is the shape.  The runtime half
(`net/hosted-sync.lisp`) is under layout key `:stw`, which both hosted CLIs
set.
- **The handshake.**  The collector takes a stop flag (`0x10000FC8`, its token
  `2*cpu+2`, by LDAXR/STLXR) and waits until every other live thread's record
  says PARKED or SAFE.  It then adds to its roots:
  - each such thread's stack, from its published SP to its stack top;
  - its per-thread window (MV buffer and dynamic bindings);
  - every carved thread region, up to the frontier the thread published;
  - the lock arena.

  Then it collects as usual and clears the flag.
- **A thread parks only at an allocation.**  The single-threaded runtime
  already assumes an object moves only where something allocates, and code
  relies on it.  The MVM interpreter keeps raw object words as fixnums between
  allocations (`REG-GET`), where no root scan can see them.
  - The first cut parked at loop back-edges too.  A worker FUNCALLing main's
    interpreted closure then died with a TYPE-ERROR or a SIGSEGV: the
    interpreter's raw words still named from-space.
  - Now a back-edge only polls.  With the flag held, it clamps the thread's
    allocation limit (x25) to 0, keeping the real one in the region's
    saved-limit field.
  - The next allocation enters the trampoline, which parks, takes the real
    limit back and, when the allocation fits under it, returns without
    collecting.
  - AArch64: the gc-check leaves the requested end in x16 (the no-size form
    now puts x24 there), which is how the trampoline knows.
  - x86-64 has nowhere to put it: the no-size check runs before a CONS, with
    the car live in RAX.  So the trampoline RETURNS TO THE CHECK instead.
    Every gc-check ends `cmp <r>, r14 ; jl ; call`, 14 bytes before the
    return address, and re-running the compare against the real limit is the
    caller asking again.  It checks those bytes first, and otherwise collects.
  - Either way, a limit that comes back as 0 means collect.  A region switch
    between the clamp and the allocation (every locked runtime section makes
    one) saves the clamped 0 as the region's limit.  x86-64 first returned to
    the check anyway, and the thread looped between the check and the
    trampoline forever.
- **Safe regions.**  `%GC-SAFE-ENTER` / `%GC-SAFE-LEAVE` bracket the nanosleep
  and futex waits.  A thread blocked there counts as stopped, since its
  published stack is all it holds.  Leaving while a collection runs, it goes
  back to SAFE and waits for the flag to clear.
- **The waits sleep.**  The collector waiting for a running thread, and a
  parked or safe thread waiting for the flag to clear, used to spin on
  `sched_yield`: every waiting thread burned a core in system time for the
  whole collection (6 workers, 300 collections on x86-64: 134 s of system
  time in 48 s of wall time).  Both are futex waits now, with a timeout as a
  safety net (translate-x64, "THE WAITS SLEEP"):
  - The collector sets the thread table's `+0xC0` word to 1, re-reads the
    thread's state and sleeps on that word.  A thread that leaves RUNNING
    with the flag held (park, `%GC-SAFE-ENTER`, exit) clears it and wakes the
    collector.
  - A waiter counts itself in `+0xC8` and sleeps on the stop flag itself.
    The collector clears the flag and wakes every waiter when the count is
    not 0.
  - Hosted Linux and Darwin take the same path: the call is Linux aarch64
    futex (98), which the host shim turns into `os_sync_wait_on_address` /
    `os_sync_wake_by_address_*` (`DX-FUTEX`).  Bare metal keeps the YIELD
    hint spin.
  - `%STW-WAIT-STATS` counts the sleeps, and the sleeps that timed out
    after their condition already held (lost wakes).
    `test/stw-futex-wait.lisp` bounds both.
- **The cost, and where it no longer applies.**  A loop that never allocates
  and never blocks held up a region-0 collection until it did one or the
  other; a worker spinning on `(loop (when *flag* (return)) ...)` while main
  waited on that collection to set `*flag*` hung the process.  On x86-64 a
  JIT-compiled function that holds no raw word now parks at its back-edges
  too (`compiler.lisp` `*PARK-SAFEPOINTS*`): every raw primitive (`UNTAG`,
  `%VAL->WORD`, `MEM-REF` of a computed address, ...) drops a `:RAW-MARK`
  in the function's IR, and a function with none gets `:SAFEPOINT` instead
  of `YIELD`.  Its poll is the same compare; with the flag held it calls a
  per-unit stub that clamps R14 and runs a gc-check of nothing, so the
  trampoline parks it and returns.  The image's AOT code, the MVM
  interpreter and anything with a raw primitive keep the poll-only YIELD
  (`test/stw-spinning-worker.lisp`).  AArch64 does the same
  (`EMIT-AARCH64-STW-SAFEPOINT`), inline: the flag poll, and with the flag
  held the YIELD clamp of x25 then `mov x16, x24 ; blr x28` -- a gc-check of
  nothing, which the trampoline entry parks and returns from early.  Bare
  metal keeps YIELD's clamp there.
- **x86-64 differences.**  Region metadata is raw, not `<<1`.  The other
  threads' regions and the lock arena are walked with the Cheney scan's own
  flat walk (`EMIT-X64-FLAT-WALK`), not object by object, so they need no
  bitmap clearing at the carve.

`test/hosted-stw.lisp` has four workers traverse main's list, vector and
interpreted closure while main collects region 0.  It requires at least three
such collections during the run and no bad traversal.  It passes on AArch64
and on x86-64.

On x86-64 it used to fail for reasons that had nothing to do with collection.
Several workers calling one interpreted closure at once corrupted each other
("unknown opcode", "stack underflow"), even with main asleep and zero
collections.  It was three bugs, each a thread writing another thread's state
(`test/hosted-handler-depth.lisp`):
- **Window blocks too small.**  Linux keeps 512 handler frames at window
  +0x1000..+0x5000, but the per-thread window blocks were 4 KB apart.  A
  worker's frames landed on the next worker's multiple-value slots and nargs;
  the victim was always the even-numbered thread.  The blocks are now 0x5000
  bytes (`%THR-TLS-BLOCK`).
- **Bridge thunks wrote main's nargs.**  The JIT's bridge thunks stored nargs
  to the absolute slot with no FS override; the AArch64 ones added no thread
  delta.  The AArch64 `#'NAME` thunk's index slot was shared the same way; it
  is now a per-thread window offset.
- **The JIT's co-init missed the per-CPU region mode.**  A JIT page carries
  its own GC trampoline and allocation paths, compiled in-image.  Without
  `*X64-GC-REGION-PERCPU*` they used CPU 0's region cell, so a worker's JIT'd
  collection collected main's heap.

### The lock arena is collected

Locked runtime sections (INTERN, the symbol tables) allocate in per-CPU slices
of a lock arena carved off region 0 (`net/hosted-sync.lisp`, B-LITE).  It used
to be immortal.
- **The leak:** about 31 bytes (x86-64) or 95 bytes (AArch64) of it went per
  locked INTERN.
- **The failure:** a worker interning in a loop filled the 31 MB arena, and
  the fallback path then corrupted memory.

Now a stop-the-world region-0 collection **evacuates** it:
- **Evacuation:** `scan_word` counts `[arena base, frontier)` as from-space,
  so live arena objects move into region 0 with every reference updated.  The
  range is kept at thread table `+0x80`/`+0x88` for the length of the
  collection.
- **Reset:** the arena is then zeroed, its bitmaps cleared, its frontier
  rewound, and every CPU's slice emptied.
- **Not while the runtime lock is held:** its holder's allocation pointer is in
  its slice.  That collection walks the arena as roots instead, as before.

**The trigger.**  An outermost lock entry that finds under a quarter of the
arena left collects region 0 first (`%RT-ARENA-REFILL-CHECK`,
`%GC-COLLECT-REGION-0`).  Usually that's a worker, so a worker has to be able
to collect **region 0**, main's heap, without allocating in it:
- **Collecting from a worker:** it points its region cell at region 0, keeps
  its own allocation registers, sets its limit to its pointer and enters the
  collector through a new trap, `%GC-COLLECT-NOW`.  Then it puts the cell and
  its registers back.
- **Hand-off:** every stop-the-world region-0 collection leaves region 0's new
  frontier and limit in region 0's control block.
- **Refresh:** a thread that wakes from a park or a safe region with region 0
  active and an allocation pointer outside region 0's current space reloads
  both from the block.  On AArch64 the gc-check's requested end moves with
  it; on x86-64 so does the saved RAX of a `cmp rax, r14` check.

`test/hosted-arena-evac.lisp` passes on all three targets:
- A worker interns 3000 fresh symbols and collects region 0 three times.  Each
  collection rewinds the arena, every symbol still interns to itself, and
  main's heap is intact.
- A worker interning in a long loop never falls back.

Measured on AArch64 under two interning workers: the arena climbs to about
23 MB, is evacuated to about 3 MB, and repeats, with no fallback.  Before, the
same run filled it and hung.

**A separate bug it tripped, now fixed:** a lambda SETQ'd into a global
(`(setq *fn* (let ((k 7)) (lambda (x) (+ x k))))`) could not be called from a
later form, on x86-64 and AArch64 alike.
- A SETQ of a global whose cell is known stores in place, with no bridge call.
- Only the bridge call wraps an in-module lambda in a native trampoline.
- So the raw closure, whose slot 0 is its module's bytecode offset, outlived
  its module.

Now only a fixnum or NIL is stored in place, and anything else takes the
`%GV-SET` call (`test/setq-closure-escape.lisp`).

**A reused thread slot starts with clean GC bitmaps (2026-09-29).**  Each
thread slot owns one region, which `%THR-PREPARE-REGION` re-initialises for
the slot's next thread.  Before this fix, it left that region's object-start
and cons-kind bitmap bits from the previous thread set, in both semispaces.
- The collector trusts a set bit, so the new thread's first collections walked
  into the middle of objects that no longer existed.
- JIT code in a simple loop allocates too little to leave many bits.  The
  interpreter allocates as it runs, so a JIT-off image hit this at once.
- With an even number of collections by the previous thread, the next thread
  died with a `TYPE-ERROR` that its own `HANDLER-CASE` never saw.
- With an odd number, the collector read past the heap's end.
- The same bug failed `hosted-arena-evac` without the JIT.

The region's bits are now cleared before it is re-initialised
(`test/hosted-slot-reuse.lisp`).  `%ESCAPE-DESCRIBE` also names a
`TYPE-ERROR`'s datum and expected type now.

## Running programs (2026-12-01)

`UIOP:RUN-PROGRAM`, `LAUNCH-PROGRAM`, `WAIT-PROCESS`, `PROCESS-ALIVE-P`,
`TERMINATE-PROCESS` and `SB-EXT:RUN-PROGRAM` (without `:pty`) work on the macOS CLI, and
on hosted AArch64 Linux, with the x86-64 CLI's `net/asdf-interface.lisp` unchanged on top.
So do the SB-POSIX / UIOP floor calls (`UIOP:GETCWD`, `UIOP:CHDIR`, `SB-POSIX:STAT`,
`CHMOD`, `GETUID` ...): `(require :asdf)` no longer warns about `%SBS-*` and `%PROC-*`.
kiln's own `bin/test` passes with this CLI as its Lisp.  The host (modus-shim.c) is not
involved: process creation is in the image.

- **A native Darwin system call.**  SYSCALL6 with number `#x2000000 + N` (bit 25, xnu's own
  x86-64 "UNIX class" encoding) is Darwin's call N: translate-aarch64's trap 0x050B emits
  `x16 = N; SVC #0x80` and negates the positive errno a set carry flag reports
  (`A64-EMIT-DARWIN-NATIVE-SYSCALL`).  Only a Darwin image emits it, so no compiler
  intrinsic was added and the x86-64 and bare-metal compilers are untouched.  pipe (42)
  answers two fds in x0/x1, returned packed `x0 | x1 << 32`.
- **fork never returns to Lisp in the child.**  Linux's child (CLONE_VFORK) runs a few
  syscalls on the parent's stack while the parent sleeps.  Darwin has no such fork: `vfork`
  from a raw SVC is SIGSYS (measured), and `fork` leaves the parent running, and a worker
  thread's stack is a MAP_SHARED mapping the child would share.  So fork's first argument is
  a SYSCALL PROGRAM -- 64-byte records of (number, x0..x5, flags) -- that the trap's child
  arm runs from registers: dup2 the fds, chdir, SIGPIPE to SIG_DFL, empty mask, execve; it
  exits 127 when a fatal record fails or the program ends.  The parent writes it before the
  fork (`net/hosted-process-darwin.lisp`).  4 threads x 25 concurrent spawns: all right.
- **The child needs the image's code**, and the host maps it `VM_INHERIT_NONE`
  (`mach_vm_remap`), so every child died with SIGILL the moment fork returned.  The image
  marks its code range `VM_INHERIT_COPY` with `minherit(2)` before each fork; over a range
  with holes minherit succeeds, so the range is 512 MB from the code base.
- **Darwin's numbers and structs**, checked against the SDK headers: fork 2, wait4 7, kill 37,
  pipe 42, sigaction 46 (`struct __sigaction`, all zero = SIG_DFL), sigprocmask 48
  (SIG_SETMASK 3, a 32-bit mask), execve 59, chdir 12, dup2 90, fcntl 92, poll 230, open 5
  (O_CREAT #x200, O_TRUNC #x400, O_APPEND 8, O_CLOEXEC #x1000000), minherit 250.  Everything
  else (getcwd, faccessat, newfstatat, unlinkat, readlinkat, kill for SB-POSIX) still goes
  through the host's Linux translation; chmod, symlink, getuid, getgid and fsync, which the
  host does not carry, are native.
- **Measured:** 200 x `(uiop:run-program '("/usr/bin/true"))` 5.3 ms each (SBCL on the same
  Mac: 33.7 ms).  `vessel's host/macos/mac-test.sh` still passes.
- **Not done:** pseudo-terminals (`:pty`, `%PROC-OPENPT`) signal an error on macOS; the
  pipe's FD_CLOEXEC is set just after pipe(2) (Darwin has no pipe2), so a fork on another
  thread in between can leak those two fds into that child.

## C from Lisp (2026-12-02)

A Darwin image calls any C function -- a framework's, libSystem's -- by name, with no glue
written per API: what to call, with what, and what to make of the answer is Lisp.  The host
has two pseudo-calls, the same in modus-shim.c (the Mac app, the phone, the TV) and in
shim.lisp (the CLI built without Apple's toolchain):

- **1041 C-CALL rec.**  REC is a record of raw words: +0 the function's address, +8..+64
  x0..x7, +72..+128 d0..d7, +136..+192 eight stack words, +200 flags (modus-shim.c's:
  which prototype to call through), and on return x0 at +208, d0..d3 at +216..+240 and x1
  at +248 -- so a struct comes back too (up to four doubles, a CGRect; or two words).  A larger
  struct (a CMRotationMatrix, a CGAffineTransform) comes back in memory: flags bit 1, +208
  holding where before the call (x8, AAPCS64's indirect result register).  The call is
  made on the calling thread.  It reaches C through the syscall stub, which already saves
  every register the image keeps live, so no call site in the image changed.  Not for
  variadic functions: Apple passes their variable arguments on the stack.
- **1042 C-SYMBOL name.**  dlsym(RTLD_DEFAULT, NAME), and the host's own
  `modus_record_callback`: a C callback for any API whose callback takes its context first.
  The context is a ring the callback copies each call's x0..x7 into, retaining one argument
  if asked (a CVImageBuffer, say).  It touches only the ring, on whatever thread calls it.
  And `modus_c_call`: C-CALL itself as a `void (*)(void *)`.  Handed to `dispatch_sync_f` with
  a record and the main queue, it makes that call on the main thread (UIKit, AppKit, an
  object whose callbacks come on the thread that made it).

**No collection moves an argument mid-call.**  A thread inside a C call reaches no
safepoint, so a stop-the-world collection waits for it; an octet vector's address taken after
the call's record is made, with nothing allocating in between, holds until C returns.
Nothing here enters the GC-safe region a blocking call does (`%gc-safe-enter`): a C call that
blocks for long holds collections up.  Memory that C keeps past the call is C's (calloc).

The Lisp side is vessel's `darwin-c.lisp` (`c-call`, `c-symbol`, `c-library`, `c-alloc`,
`c-copy-out` ...).  Addresses are kept per process: a saved world started elsewhere (the
phone's world is built on the Mac) finds dlsym moved and looks everything up again.

**What comes back later** -- a completion block, a delegate's method -- is recorded by the
host into a ring of C memory, and read by the image when it suits, so no Lisp runs on the
thread the system calls back on.  `modus_record_block` is a block's invoke function (the image
builds a global block in C memory, its ring after the 32-byte header); `modus_record_method` is
an IMP for a class the image makes at run time (its ring in the object's indexed ivars, x1 the
selector); what it keeps of a call is what that method's type encoding names -- each object
argument retained, each block copied -- since one delegate answers methods whose arguments
differ (a mask kept per object retained an integer, and crashed).  The ring wraps and keeps a running count, under an os_unfair_lock (calls come on
several threads at once: dispatch_apply's 100 all arrive); it retains the arguments asked for
and COPIES the blocks asked for (_Block_copy) -- a completion handler handed to a delegate can
be a stack block, which retaining does not keep: calling it later jumped to whatever the stack
held (measured: SIGBUS on the phone's banner).  Notify.swift is gone for this: vessel's
notify.lisp asks, posts, shows while in front and hears the click through them.  And Motion.swift
is the watch's alone now (vessel's host/watch/): the phone's and the Mac's device motion is vessel's
motion.lisp, a CMMotionManager polled through C-CALL.  Link.swift likewise: the phone's WatchConnectivity is vessel's
link.lisp, its WCSessionDelegate a recorder class.

**Objective-C needs nothing more.**  objc_msgSend is a C function, and on arm64 it is called
as the method's own C function, so `objc-send` is a C-CALL; `objc_autoreleasePoolPush` / `Pop`
keep getters' objects alive for a block of calls off the main thread.  Location.swift is gone
for this: vessel's location.lisp makes a CLLocationManager on the main thread and reads its
`authorizationStatus` and `location` when asked -- no delegate (Hello 3D's sun, on the iOS
Simulator, from a simulated fix).

**First use: VideoToolbox.**  vessel's `native-video.lisp` gives cassette the platform's H.264
and HEVC decoder through C-CALL alone: CoreMedia format descriptions and sample buffers, a
synchronous decompression session whose output callback is `modus_record_callback`, and the
planes copied out with memcpy.  The session hands pictures out in DECODING order -- with
temporal processing asked for, synchronous or not, and with every sample's timing given
(measured, macOS 26) -- so display order is kept in Lisp, by reel's own reorder depth.
Measured against ffmpeg on this Mac: H.264 Baseline, Main and High and 8-bit HEVC with
B-frames are bit-identical, picture for picture, and so is every picture after a seek;
10-bit HEVC (Main 10) comes out within 1 (the two 10-to-8-bit conversions round
differently).  1080p: HEVC about 1000 pictures a second, H.264 High about 740, where reel
decodes that H.264 at 11.

## Open questions

- Does the image ever write into its own loaded code bytes?  (Decides how
  cleanly it splits into `__TEXT` and `__DATA`.)
- Which callee-saved register is free to replace x18?  (x24/x25 already hold
  the allocation pointer/limit — see actors.lisp.)
- How many fixed addresses live in runtime Lisp source (`mem-ref #x1000…`)
  versus the translators?  M1 needs the full inventory.
- Choosing the fixed VAs robustly: the reserved map differs by OS version
  and hardware, and even between processes.  Reserve the ranges first thing
  at startup and fail with a clear message rather than a stray fault.
- iOS: an app's address space is far smaller than macOS's (and extended
  addressing needs an entitlement), and it is unverified whether iOS allows
  `mach_vm_remap` of executable pages.  If either fails, iOS needs true PIC
  — which the image now has for its own layout (`MODUS_PCREL`, above).
- Save-and-die cores embed code pointers from the image that saved them —
  the same staleness `4a03744` hit on the Pi.  A core is only valid for the
  image, and the VAs, that wrote it.
- Native threads and the actor (green-thread) layer run on hosted AArch64,
  Linux and macOS (see "Native threads on AArch64").

## On the watch — Simulator (2026-09-30)

*(2026-12-04: this Swift watch app, vessel's host/watch/, is gone with the rest of modus's Swift.  The watch Simulator's
app is now `vessel's host/build/build-ios-app.lisp` with `MODUS_IOS_WATCH=1`: watchOS's own UIKit, from Lisp, with no Apple tool
(kiln `ios watch`).  A real watch waits on the arm64_32 port below.)*

`vessel's host/watch/build-watch.sh IMAGE OUT.app` builds a standalone watchOS app
(`WKWatchOnly`) for the Simulator from the same JIT-off, PC-relative image.
The image runs in place, with its data layout reserved, exactly as on the
phone.  The shim needs three watchOS changes:
- **The UI is SwiftUI** (`vessel's host/watch/modus-watch.swift`).  watchOS has no
  public UIKit, so the main thread runs a SwiftUI app instead of
  `UIApplicationMain`.  It exports the same C entry points as the iOS bridge,
  so pseudo-syscalls 1001–1004 (info, fill, present, next event) mean the
  same thing on the wrist.  The buffer is shown as an `Image`, and a
  zero-distance drag gesture reports down, move and up.
- **No `sigaltstack`.**  It is prohibited on watchOS, so the fault handler
  runs on the faulting thread's own stack (`modus_altstack`).
- **Linking.**  The Swift bridge is linked with the shim by clang, with the
  Swift runtime's library paths.

On an Apple Watch Series 11 (46 mm) Simulator, watchOS 26.4, `hello` runs and
`test/ios-draw.lisp` draws its tile grid, 3×4 on a small screen.

The Simulator runs watch apps as 64-bit Mac processes and shows none of
what follows.

## On a real watch — arm64_32 (2026-11-11)

modus runs on an Apple Watch SE (Watch5,10, watchOS 10.6): `(+ 1 2)` and
`(expt 2 100)` print on its console and it exits 0.  The watch is `arm64_32`:
AArch64 instructions, 32-bit pointers, a 4 GB address space, about 300 MB of
memory.  A probe app measured its address space: the shared cache holds
0x1A000000–0xC0000000; 341 MB is free below it (0x7E8000–0x15D00000, where the
app itself loads); the top gigabyte is free too.

**Link high, place low.**  The by-value PC-relative rule (compiler.lisp
`pcrel-layout-addr-p`) treats any literal inside the layout as an address, so
`check-layout-pcrel` keeps the layout above 4 GB, where no constant lives.
Below 4 GB that would catch SHA-2 round constants, A64 opcode words, masks and
NIL (`#xDEAD0001`).  So the watch image is still LINKED above 4 GB, and
`image-segments.sh` PLACES its segments `MODUS_SEGMENT_SHIFT` lower: the image
is position-independent, so a negative slide is just a slide, and no compiler
change was needed.

**Below 2 GB, not in the top gigabyte.**  The first placement put the segments
at 3 GB.  The linker then put `__LINKEDIT` after them, and dyld sign-extended
its address (it faulted at 0xffffffffd83…).  The image now sits just above the
app's own `__TEXT`: `__MODUS` at 0x810000, everything below 0x12800000.

**A compact layout** (all knobs in `mvm/hosted-layout-env.lisp`):

```
MODUS_PCREL=1 MODUS_DARWIN=1 MODUS_NO_JIT=1 MODUS_DARWIN_TSD_KEY=150
MODUS_CODE_BASE=300010000                         code     58 MB
MODUS_CONV_DELTA=2F5000000 MODUS_REGION_SIZE=1100000   region   17 MB (not 784)
MODUS_HEAP_BASE=306000000 MODUS_HEAP_SIZE=B000000 MODUS_GC_MIDPOINT=5000000
MODUS_JIT_ARENA_BASE=312000000 MODUS_JIT_ARENA_SIZE=2000000
vessel's host/watch/build-watch.sh IMAGE OUT.app device IDENTITY PROFILE   (shift 2FF800000)
```

- **The region.**  `MODUS_SHIM_RESIDENT=1` (the shim, at exit, `mincore` over
  each large mapping) showed that even the full kiln world touches 96 KB of the
  784 MB region: the low block, plus three file-I/O scratch pages at
  0x1DD/1DE/1DF00000.  `MODUS_REGION_SIZE` maps only the low end.  With it set,
  `build-aarch64-cli.lisp` moves the scratch pages to 0x10040000–0x10048000,
  which no runtime constant names.
- **TSD.**  The image reads its per-thread-window delta at `TPIDRRO_EL0 +
  8*key`.  On arm64_32 a TSD slot is 4 bytes, so the image is built with key
  150, and the shim keeps the delta's halves in keys 300 and 301.
- **The shim, ILP32.**  A C `long` is 32 bits here, so the syscall interface
  is `int64_t` (`lw`), and addresses reach C through `uintptr_t`.  Linux's
  `timespec`/`timeval` (two 64-bit words) are converted for futex, ppoll,
  clock_gettime, nanosleep, gettimeofday and the socket timeouts.  The
  syscall slot is written as 8 bytes, and `modus_resume` zero-extends its
  pointer argument.
- **No `sigaction` on fatal signals.**  watchOS kills an app that tries ("sigaction on fatal signals is not
  supported"), so the shim installs no fault reporter there and drops the
  image's SEGV/BUS/ILL/FPE registrations: a fault on the watch ends the app.
- **Deploying.**  A device build of any watch target registers the watch with
  the team and makes the profile:
  `xcodebuild -destination 'platform=watchOS,id=UDID' -allowProvisioningUpdates
  -allowProvisioningDeviceRegistration`.  A generic-destination build does not
  register it.  Then `devicectl device install app` and `devicectl device
  process launch --console`.  The watch must be awake: asleep, it refuses
  launches and drops off the network.  Crash reports come from `devicectl
  device copy from --domain-type systemCrashLogs`.

Next: a slim world with the watch storybook (the kiln world's snapshot is 200
MB), and the watch suite on the device.

## After rebasing onto main (2026-09-30)

Rebasing the iPhone/watch work onto `main` (after the operandi merge) turned
up three problems.  The first two were already on `main`.

- **Region literals that do not move.**  New runtime code addressed runtime-
  region words as raw literals passed to `%GC-WRITE64` or added to a thread's
  self base, which the compiler cannot rebase:
  - the lock arena root, `#x10000D98`;
  - the clone's window word, `#x10005020`;
  - the window words `+0x5040`–`+0x50A8`.

  They are right wherever the region sits at `0x10000000` (x86-64, default
  Linux) and wrong wherever it moves.  On macOS and iOS, `%SB-THREADS-UP`
  faulted, so every `sb-thread` test failed.  They are now `(%CONV-ADDR K)`,
  which is the literal where nothing moves.
- **A locked section can outgrow its lock-arena slice.**  Headroom is topped
  up to 64 KB only when the outermost section begins.  Re-indexing a big
  table inside one section needs more: `COMMON-LISP-USER` at ~2,000 symbols
  takes a 32 KB bucket vector plus two conses an entry.
  - A slice that overflows is collected, and its objects come back as
    garbage.
  - A worker interning fresh symbols died with a `TYPE-ERROR` in
    `%HT-REBUILD-INDEX` while holding the lock.  The lock leaked, and `main`'s
    60-second guard stopped the process.
  - On `main` this is `test/hosted-worker-intern.lisp`'s failing arm.  The
    lock-free lookups only changed which run hit it.

  The fix is `%RT-RESERVE BYTES`: a no-op in the prelude, redefined in the
  hosted runtime.  If the caller holds the lock, is allocating from its slice
  and has too little room, it refills the slice from the arena mid-section.
  `%HT-REBUILD-INDEX` reserves its worst case first, and `%RT-SLICE-ENSURE`
  takes the needed headroom as an argument.  `hosted-worker-intern` is
  `CLEAN` again.
- **A reused thread slot on x86-64 kept its collector bits.**  The
  slot-reuse fix above cleared a slot's bitmaps with `%HA-BITMAP-CLEAR`,
  which is AArch64's layout: x86-64 keeps its object-start bitmap at the word
  in `0x10000E18` and cons-kind bits `#xFE4000` above it.
  - So on x86-64 the fifth thread through one slot died with a `TYPE-ERROR`
    in `test/hosted-slot-reuse.lisp`, on `main` as well.
  - `%THR-PREPARE-REGION` now uses x86-64's own clear
    (`%THR-CLEAR-REGION-BITS-X64`), the arithmetic the actor runtime already
    uses for a reused actor slot (`%AR-CLEAR-REGION-BITS`).
  - That runtime's raw `#x10000E18` is now `(%CONV-ADDR #x10000E18)`.
- **`hosted-stw`'s positive control.**  Its churn of 20,000 conses a round
  never filled region 0, which is ~600 MB after the carve.  The collections it
  counted used to come from lock-arena refills, which lock-free interning
  made rare.  It now churns arrays (~8 MB a round).

How it was found: breakpoints set after launch on the in-place macOS image
(lldb disables ASLR, so its addresses are the symbol map's), and a Python
callback that logs each hit on `%SIGNAL-TYPE-ERROR` / `MAKE-CONDITION` with a
stack scan for return addresses.

## The shared-store guard on AArch64 (2026-09-30)

x86-64 refuses a store that would leave a pointer into a worker's own region
from memory outside it (translate-x64, SHARED-STORE GUARD).  AArch64 now does
the same, so `test/thread-fault-conditions.lisp` runs there instead of
failing.

- **Where.** Every `SETCAR`, `SETCDR`, `OBJ-SET` (object slots, not frame
  slots) and `ASET` in a hosted threaded image, AOT and runtime JIT alike
  (`*A64-TLS-WINDOW*`).
- **How a store calls it.** Four instructions: value to x10, target to x11,
  `ADR x9` for the return, `B` to one guard subroutine per translation unit.
  The guard returns with `BR x9`, so x30 is untouched in leaves that never
  saved it.  Inlining it instead grew the image from 77 MB to 129 MB; the
  subroutine costs about 6 MB.
- **What it checks.** The same window words as x86-64 (`+0x5040` A, `+0x5048`
  B, `+0x5050` size), reached through the thread delta.  The threads gate
  (`0x10000DB8`), a non-pointer or the main thread (delta 0) return at once.
  A refusal writes the site (`+0x5060`) and the marker (`+0x5058`), then
  executes `UDF`.
- **How the error comes out.** The `#x0520` fault stub now counts recovered
  faults at `0x10000CA0` (LDXR/STXR), as x86-64's does.  `%TAKE-PENDING-FAULT`,
  which every handler-case calls, runs `%HC-FAULT-FIXUP` when the pending
  signal is SIGILL.  So the guard's `SIMPLE-ERROR`, not an
  `ILLEGAL-INSTRUCTION-ERROR`, reaches every handler, including those compiled
  without `*HC-FAULT-FIXUP*`, which an image with no JIT never sets.  The
  stub's signal word at `0x10000CB0` was an absolute address and now moves
  with the region.
- **macOS.** Thread pages sit below the moved region there, and
  `%TLS-PREPARE-BLOCK` refused such blocks, so no guard words were ever
  seeded (and a reused block kept its last occupant's handler frames).  The
  refusal is now x86-64-only, like `%TLS-INSTALL`'s.  The same negative
  delta made `%HC-FAULT-FIXUP` read the marker at the wrong address, since it
  built the self base unsigned.  It now reads it signed, as `%TLS-SELF-BASE`
  does.
- **The interpreter's own bookkeeping stays out of the lock arena.** A
  locked section allocates from the shared lock arena, because what it makes
  is meant for the shared tables.  The bytecode interpreter's `SETJMP` (one
  per interpreted `HANDLER-CASE` or `UNWIND-PROTECT`) also allocates a
  record holding its stack and environment.  Made inside `%SB-LOCKED`, that
  record was a shared object pointing into the worker's region.  The guard
  refused it, and it would go stale if that region were collected mid-
  section.  Compiled code makes no such record, but an image with no JIT
  (iOS devices) interprets the whole SB-THREAD shim, so every thread died at
  its first locked section.  `SETJMP` now brackets the record with
  `%RT-OWN-ALLOC-BEGIN` / `-END`.  For a worker that holds the lock, these
  switch back to its own region; everywhere else they are prelude no-ops.
- **A first version broke the runtime JIT.** Built from FLET closures and a
  MACROLET expanding into another, it translated fine on the host but raised
  `TYPE-ERROR` in the in-image translator.  That left 32 more runtime modules
  interpreted, the SB-THREAD shim among them.  The interpreter's `SETJMP`
  allocates its jmpbuf, and under `%SB-LOCKED` that lands in the shared
  arena pointing at worker objects, so the guard refused `JOIN-THREAD`'s
  own result copy.  Plain functions fixed it: `%JIT-EAGER-ALL` reports the
  same 22 untranslatable modules as before the guard.

## Snapshots that run on iOS (2026-10-01)

An iOS app cannot load and compile a library world at startup: there is no
JIT on the device, and loading glass, warp and the media player from source
takes about 3.5 minutes on a Mac.  So the world is loaded and compiled ON THE
MAC, saved with `save-and-die`, and the app carries the snapshot.  kiln's
`kiln ios` does all of it (kiln `boot/ios-world.lisp`, `boot/ios.lisp`).

**The snapshot is restored at another slide.**  iOS slides the whole app on
every launch, so a restore relocates (`lib/save-image.lisp`, RELOCATION):
- **Heap.** Every pointer-bearing word is moved by the slide difference,
  walked object by object as the native collector walks to-space (byte
  vectors count bytes, single-float vectors 4-byte lanes).  The rule is by
  value: a tagged pointer into the old layout, or a fixnum whose value is an
  old layout address.  Nothing hashes on addresses, so moved objects stay
  found.
- **Roots and globals.** The metadata window's restored roots,
  `*conv-delta*` and `*layout-slide*`.
- **The arena's data pages.** The JIT's linkage cells and the mutex-cell
  allocator.

**JIT code needs no relocation, because it is PC-relative now.**  The runtime
JIT forms every layout address as `ADRP`+`ADD`, resolving the `ADRP`s when
the page is placed (`%jit-resolve-adrp-fixups`).  This covers region words,
image entry points, thunks and closures (`%jit-write-pcrel-quad`) and the
constant-vector root.  Bytecode carries layout addresses at their LINK-time
value (`mvm.lisp`, LAYOUT ADDRESSES IN BYTECODE), and the interpreter and the
translator add the running process's slide.  A scan of a 7.6 MB arena found
133,645 absolute layout addresses before and 0 after.

**The app carries the code as signed pages.**  `MODUS_CORE=` makes
`vessel's host/macos/image-segments.sh` put the snapshot's code pages in `__MODUSC`
(r-x) at the arena base.  The restore compares rather than writes, so nothing
touches them.  `MODUS_NO_RUNTIME_JIT` keeps the JIT off afterwards: new code
is interpreted.  The arena's DATA (linkage cells, mutex cells) lives in pages
taken from its top (`%jit-data-page`), so code and data never share a 16 KB
page.  A macOS runner built the same way behaves as the phone does, and is
the quickest test.

**Making a world snapshot-safe turned up:**
- **The lock arena carved region 0 in a single-threaded process.**  The
  first runtime lock (any `bt:make-lock`) took about 270 MB, and the snapshot
  then would not restore into a fresh process.  The arena readers no longer
  carve, and mutex cells come from the arena's data pages.
- **The constant vector reached only 4,096 entries.**  A big world passes
  that early, after which every module with a constant was refused and
  interpreted.  Up to 2^21 now.
- **A native generic function lost its methods.**  CLOS maps a dispatcher
  back to its GF by object (`%fn-to-gf`), which still named the interpreter
  trampoline.  The native install registers the new function too.
- **The eager compile now reaches a fixpoint.**  A function compiles only once
  its callees are native, and a module JIT-EAGER failed on was never tried
  again.  So reel's VP8 loop filter, NEON kernels included, stayed
  interpreted: its kernel is defined twice, and the second (NEON) definition
  came after its callers had already failed.  The #306 retry queue does not
  help here: it only sees definition-time failures, and it is off on hosted
  AArch64 anyway.  `%JIT-EAGER-ALL` now:
  - repeats its pass while the previous pass installed something (at most
    eight);
  - retries a failed module once more functions have gone native since it
    failed;
  - never rebuilds a module that built.

  The world went from 49 interpreted reel/cassette functions to 4, and
  playback from 0.3 s to 9.6 s of film per 10 s.

**The layout moved up 64 MB** when the code outgrew its 80 MB gap (see "The
address space is the constraint").

On the Simulator and an iPhone 15 Pro, the app restores and draws warp's
media player through glass.  On the Mac, with the same snapshot, a VP8 film
decodes at about 28 frames per second.

## The macOS CLI built without Apple's toolchain (2026-11-24)

`vessel's host/build/build-macos-cli.lisp` makes what `vessel's host/macos/build-macos.sh IMAGE OUT cli` makes, on
Linux, from source, with no clang, ld or codesign: the same Darwin-layout image in
`__TEXT,__modus` of an arm64 executable that dyld loads, signed ad hoc.  SBCL and a modus
builder produce the same bytes.

```
# the image (as build-macos.sh's header says; pin MODUS_BUILD_ID and MODUS_SOURCE_COMMIT for
# identical bytes from SBCL and a builder -- unpinned, %CORE-BUILD-ID is random per build)
MODUS_BUILD_ID=N MODUS_SOURCE_COMMIT=SHA MODUS_DARWIN=1 MODUS_CODE_BASE=7000010000 \
MODUS_CONV_DELTA=7040000000 MODUS_HEAP_BASE=7080000000 MODUS_JIT_ARENA_BASE=7100000000 \
MODUS_CLI_OUT=modus-darwin.elf sbcl --dynamic-space-size 16384 --script mvm/build-aarch64-cli.lisp
# the executable
MODUS_MACOS_IMAGE=modus-darwin.elf MODUS_MACOS_OUT=modus \
  sbcl --dynamic-space-size 4096 --script vessel's host/build/build-macos-cli.lisp     # or BUILDER --script
python3 -I vessel's host/macos/check-macho.py modus --modus --elf modus-darwin.elf
vessel's host/macos/mac-test.sh ./modus [./modus-ld]                            # on a Mac
```

**RUN ON A MAC, 2026-11-24: `vessel's host/macos/mac-test.sh` PASSES** (an M-series Mac, against a
`build-macos.sh` control from the same image): `codesign -v` valid (CodeDirectory 0x20400,
flags `adhoc,linker-signed`, 13,630 hashes), `--eval` prints 3, the 19-check script passes
(files, directories, clocks, GC, a caught fault, the JIT, a loopback socket, threads,
threads with GC), the GC loop and the REPL on a pipe work, and every output is identical to
the control's.  `mac-test.sh` is the script to rerun after a change to the host or the
writer; it says what each step rules out.

### Why not the MVM compiler, and not assembly by hand

The host's job is C-ABI work: dyld enters it as `main`, the kernel as a signal handler,
libpthread as a thread start routine, the image through its syscall slot; it calls libSystem
with AAPCS64 arguments (variadic ones on the stack, Apple's rule) and moves raw 64-bit words
between Linux and Darwin structures.  MVM code is tagged values whose every non-fixnum path
calls a runtime helper, with no C-call primitive on aarch64 and nothing callable from C.
So `vessel's host/build/macho-cc.lisp` is a ~600-line compiler for an untagged, C-shaped Lisp whose output
*is* AAPCS64: values in x0, temporaries pushed 16 bytes at a time, locals below x29, and it
never touches x18 (Apple's) or x19-x28 -- which is how the syscall stub keeps the image's
callee-saved registers without saving them.  It uses none of the translator's emission
flags, so a builder needs nothing pinned (`*BUILDER-HOST-JIT-FLAG-NAMES*`).
`vessel's host/macos/shim.lisp` is modus-shim.c and syscall-stub.S in that language, call for call.

### The executable

| | |
|---|---|
| header | `MH_EXECUTE`, `NOUNDEFS\|DYLDLINK\|TWOLEVEL\|PIE` |
| `__PAGEZERO` | 4 GB, no access (xnu `mach_loader.c`: 64-bit arm64 must have it) |
| `__TEXT` r-x | header + load commands, `__text` (host code), `__cstring`, `__modus` (the ELF, 16 KB aligned) |
| `__DATA_CONST` rw-, `SG_READ_ONLY` | `__got`: one slot per libSystem import |
| `__DATA` rw- | `__data`: the host's variables |
| `__LINKEDIT` r-- | bind opcodes, symbols, indirect symbols, strings, code signature |
| load commands | `LC_DYLD_INFO_ONLY`, `LC_SYMTAB`, `LC_DYSYMTAB`, `LC_LOAD_DYLINKER` /usr/lib/dyld, `LC_UUID`, `LC_BUILD_VERSION` (macOS 14.4), `LC_MAIN`, `LC_LOAD_DYLIB` libSystem.B.dylib, `LC_CODE_SIGNATURE` |

**Calls reach libSystem through the GOT**: `ADRP x16, slot; LDR x16, [x16, :lo12:slot];
BLR x16`.  dyld binds each slot from the bind opcodes (dylib ordinal 1, `BIND_TYPE_POINTER`,
segment 2).  No rebases: the host code forms every internal address PC-relatively.

**The signature** is what Apple's ld writes for an arm64 link (ld64 `LinkEdit.hpp`,
`CodeSignatureAtom`): one CodeDirectory, version 0x20400, `CS_ADHOC|CS_LINKER_SIGNED`,
SHA-256 over 4 KB pages of everything before it, identifier = the output's leaf name,
execSeg = `__TEXT`, `CS_EXECSEG_MAIN_BINARY`, padded to 8.  Go's `cmd/internal/codesign`
writes the same, and its hashes recompute identically with the checker below.  SHA-256 is
natrium's (`MODUS_NATRIUM`, else the nearest `natrium/` checkout).

**Against Apple's ld** (what build-macos.sh's link would hold, from ld64's source):
- fixups: ld defaults to chained fixups (`LC_DYLD_CHAINED_FIXUPS` + exports trie) for
  deployment targets that support them (`Options.cpp`, `supportsChainedFixups`); this is
  ld's `-no_fixup_chains` form, which Go's linker writes for every darwin/arm64 binary;
- no `__stubs`/`__unwind_info`, `LC_FUNCTION_STARTS`, `LC_DATA_IN_CODE`,
  `LC_SOURCE_VERSION` (optional, for tools and crash-report symbolication);
- `LC_BUILD_VERSION` names no tool and SDK 14.4 (ld: its own version and the SDK's);
- one dylib, where the C build links AudioToolbox, Security and Foundation too;
- build-macos.sh then re-signs with `codesign --force --sign -`, which replaces ld's
  linker-signed signature with codesign's (requirements blob, no `CS_LINKER_SIGNED`).

### Checked on Linux

- `VERIFY-MACHO` (in the build): re-reads the bytes and checks header, every load
  command, segment/section placement and permissions, the embedded image, the
  CodeDirectory fields and every page hash.  The build fails on a mismatch.
- `vessel's host/macos/check-macho.py` (independent, Python): dyld's and xnu's rules as their sources
  state them (`mach_o/UnsafeHeader.cpp`, `Image.cpp`, `MachOAnalyzer.cpp`,
  `bsd/kern/mach_loader.c`), bind opcodes interpreted slot by slot against the indirect
  symbol table, all page hashes recomputed with hashlib, and every ADRP/branch in the host
  code landing in a mapped section.  It passes on a Go-built darwin/arm64 binary too.
- `test/run-macho-shim-test.sh`: the host code under qemu-aarch64 with libSystem test
  doubles, 234 checks of the compiler and the translation code, including the stub's
  every-register-but-x0 promise and the clone resume context.
- `test/run-macho-e2e.sh IMAGE`: the host code running the **real image** under qemu with
  libSystem played by Linux (`test/macho-e2e-doubles.lisp`); qemu's `-B` lets page 0 be the
  main thread's TSD, where the image reads its delta (TPIDRRO_EL0 is 0 in Linux user
  space).  `--eval`, files, directories, clocks, the collector, a fault caught through the
  signal path into the image's handler, the JIT, a loopback socket.  Not threads.

### Dropped from modus-shim.c, and why

The window (1001-1008), speaker (1010-1013, used only by vessel's desk app, which needs the
window) and keychain (1030-1032, vessel's iOS terminal): the CLI image never calls them;
they answer -ENOSYS like any unknown call, and app.lisp already treats a non-zero 1010 as
"no speaker".  The iOS/tvOS/watchOS arms, the in-place layout (`MODUS_IN_PLACE`,
`image-segments.sh`), `MODUS_SLIDE` and the preloaded `__MODUSC` core (build-macos.sh
options this builder does not make), `modus.args` / `@NAME` arguments (app bundles), and the
diagnostic extras `MODUS_SHIM_PROFILE`, `MODUS_SHIM_RESIDENT`, `MODUS_SHIM_FAULTS`.
`MODUS_SHIM_STRACE` and the fault report are kept.

### Found on the way (image bugs, both hosts)

- **Hosted AArch64 `accept` was a futex.**  `net/hosted-sockets-a64.lisp` passed AArch64's
  accept number (202) to `%gc-safe-block-3`, whose remap translates *x86-64* numbers, and
  x86-64's 202 is futex: every `sb-bsd-sockets:socket-accept` issued `futex(fd, WAIT, 0)`
  (EFAULT on Linux; on macOS a wait on a page-zero address).  It now passes x86-64's 43.
- **`(sb-ext:exit :code 42)` exits 84** from the AArch64 images (Linux too): the code
  reaches exit_group still tagged.  Open.
