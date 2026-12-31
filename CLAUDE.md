# Modus

**Orientation.**  Modus is a self-hosting Common Lisp: a hosted `modus` command on Linux
(six CPUs), Windows x86-64 and macOS AArch64, and bare-metal images for four architectures,
all from one compiler targeting the MVM virtual ISA.  This file is the engineering log for
the compiler, runtime and ports: long, dated, and read by section, not end to end.  Start
from what you are doing:

- **Using Modus, or helping someone who is:** README.md ("Get it", "Coming from SBCL").
  Downloads are dated folders in modus-lisp/dist `bin/`, not GitHub Releases; the release zip
  has a REPL launcher per OS.  Windows: docs/win64.md, and kiln's README for `--kiln sync`.
- **Working in another org repo:** org/AGENTS.md (search before writing; canonical homes)
  and org/CATALOG.md.
- **Building or changing Modus:** README.md "Building and running", docs/building.md, then
  the sections below.  Bare-metal drivers are moving to vessel (next section).

Hosted Modus differs from SBCL in places a REPL user or a tool meets first (no retained
source or docstrings, a partial MOP, no `interrupt-thread`); README.md "Coming from SBCL"
lists them.  Keep that table true when you change one.

Modus began as a bare-metal Lisp operating system, and much of this file comes from then: it runs SSH servers, handles USB devices, and supports cooperative actor-based concurrency, all on bare metal with no OS underneath.

**Concurrency, as of 2026-08: two models, and which one you get depends on the
target.** Bare metal is still the cooperative actor scheduler described above.
**Hosted x86-64 additionally has native OS threads** — up to 16, each with its
own GC region, root window, multiple-value buffer, handler-frame stack and
dynamic bindings — plus Linux sockets, a real mutex/condition-variable pair, a
real `SLEEP`, and `sb-thread` / `sb-bsd-sockets` surfaces. The witness is
`test/run-glass-serve.sh`: the **glass** compositor, unmodified, serving real
VNC clients from its own RFB server on modus. See "Per-region GC" and the
threading sections below; `docs/handler-stack-collision.md` is required reading
before touching the handler stack or the per-thread window.

## modus is the Lisp; vessel is the machine (2026-11-07)

The bare-metal drivers, boot stubs and board runtime a kernel image is compiled from are
moving to **modus-lisp/vessel**, under `kernel/` at the same relative paths
(`kernel/net/dwc2.lisp` is what a build calls `"net/dwc2.lisp"`).  modus keeps the
compiler, the runtime and the hosted platform.  Moved so far: the Raspberry Pi's USB host,
SD, HDMI, GPIO, RNG, `arch-rpi-cl` and `boot-rpi-cl` (stage 1); the x86/QEMU NICs, the PC
console, SEV-SNP's GHCB and attestation, the bare-metal arch adapters, `bare-threads`,
`bare-sync`, `bare-perf`, and the bare-metal network services -- `io-net`, `tcp-conns`,
`bare-sockets`, `net-service`, `main-jobs`, `ssh-inetd`, `http-client` (stage 2).  The 68k
Mac's floppy runtime (`mvm/mac68k-files.lisp`, `mvm/mac68k-disk-io.lisp`) and its Mac-side
assembly -- boot blocks, the LZMA loader and decoder, the cold-code disk driver, disk 2's
prompt, the SCSI boot, the chain loader (`scripts/mac68k-*.s`, `mac68k-lzma.inc`) -- are
vessel's too (2026-11-21); the Mac disk scripts assemble them through
`MAC68K-TOOLS:KERNEL-SOURCE`, MODUS-SOURCE's rule.  The Mac's emulator workbench -- the
period-Lisp MAME harness, the profile readers, the screen-console REPL driver -- is vessel's
`tools/mac68k/`.  (The Mac disk builders, which read the translator's layouts, and the
68k ladder stay here; all of it Lisp now, no Python.)  What
hosted modus reads too (`ip`, `ssh`, `crypto*`, `actors`, the `sb-*` shims) stays here.  So
do the boot descriptors (`boot/*.lisp`), by decision rather than by omission: they are the
compiler's knowledge of how to emit a freestanding image for each target, `lib/load-mvm.lisp`
loads them for every build (hosted included), and moving them would make every modus build
need vessel.

- **A build finds them through `MODUS-SOURCE`** (lib/load-mvm.lisp): modus's own file if it
  has one, else vessel's.  `mvm-load`, `mvm-text` and the `net/` readers all go through it;
  a new reader must too, never `(merge-pathnames "net/..." *modus-base*)`.
- **Which vessel:** `MODUS_VESSEL`, else `.vessel/` in the tree, else a sibling `../vessel`.
  `vessel.pin` names the commit; `scripts/vessel-checkout.sh` puts that commit in `.vessel/`,
  and the acceptance gate does it for both refs.
- **Moving a driver** is a vessel commit (with history) plus deleting it here and bumping
  `vessel.pin`, proved by `build-matrix.sh` on both trees and `build-matrix-compare.sh`
  reporting every image byte-identical.

## Directory Structure

```
lib/            Shared utilities
  load-mvm.lisp        MVM system loading boilerplate
  hash.lisp            Dual-FNV-1a symbol hashing

boot/           Architecture boot sequences
  boot-aarch64.lisp    AArch64 QEMU virt boot
  boot-rpi.lisp        Raspberry Pi (BCM2835/2837) boot
  boot-x64.lisp        x86-64 boot
  boot-riscv.lisp      RISC-V boot
  boot-ppc64.lisp      PowerPC 64 boot
  boot-ppc32.lisp      PowerPC 32 boot
  boot-i386.lisp       i386 boot
  boot-68k.lisp        Motorola 68k boot
  boot-arm32.lisp      ARM32 boot
  boot-uefi-x64.lisp   UEFI x86-64 boot (PE32+ EFI application)

mvm/            MVM compiler, translators, and build scripts
  mvm.lisp             ISA definition (~50 opcodes)
  target.lisp          Target descriptors for all architectures
  compiler.lisp        3-phase compiler: Source → IR → MVM bytecode
  interp.lisp          MVM interpreter (bootstrapping)
  cross.lisp           Universal cross-compilation pipeline
  translate-*.lisp     Native code translators (x64, riscv, aarch64, ppc, i386, 68k, arm32)
  build-*.lisp         Build scripts (see Build Commands below)

net/            Networking, crypto, USB, actor system
  arch-aarch64-cl.lisp QEMU virt PCI/E1000 adapter (the CL image)
  arch-rpi-cl.lisp     RPi adapter (DMA addresses, actor addresses)
  arch-x86-cl.lisp     x64 PC adapter (E1000);  arch-i386-cl.lisp: i386 (NE2000)
  actors.lisp          Cooperative actor system (spawn, yield, send/receive, scheduling)
  isolated-cl.lisp     Qubes-like isolation: the net domain owns the NIC, SSH
                       sessions are bare-threads (Pi and QEMU virt CL images)
  e1000.lisp           Intel E1000 NIC driver
  dwc2.lisp            DWC2 USB host controller (RPi 3B QEMU)
  usb.lisp             USB enumeration + hub support
  cdc-ether.lisp       USB CDC Ethernet
  usb-hid-split.lisp   USB keyboard console (the Pi board image)
  ip.lisp              ARP/IP/TCP/UDP/DHCP/DNS
  crypto.lisp          SHA-256/512, ChaCha20, Poly1305, X25519, Ed25519
  crypto-fast.lisp     limb-vector field arithmetic (all widths; docs/w32.md M4)
  ssh.lisp             SSH-2 server (key exchange, auth, channels)
  ne2000.lisp          NE2000 ISA NIC driver (i386)
  http-client.lisp     HTTP client (URL parsing, GET, fetch)
  pc-console.lisp      VGA text / GOP framebuffer + PS/2 keyboard (x64 PC images)
  bcm2835-gpio.lisp    BCM2835 GPIO, system timer, activity LED (every Pi CL image)

scripts/        Deployment and boot scripts
  run.sh               ONE entry point for every QEMU run config (`run.sh list`)
  run-repl-eval.sh     shared helper: boot a REPL image, eval one expr, print
  fuse-pizero2w.sh     Program USB boot OTP fuse on Pi Zero 2 W
  make-uefi-usb.sh     Create bootable USB image for UEFI hardware

mvm/cl-*.lisp   Common Lisp runtime implementation (10 modules)
  cl-sequences.lisp    837L  find, search, sort, merge, map, reduce
  cl-streams.lisp      145L  Stream type system (9+ types)
  cl-fileio.lisp     1,036L  File I/O, Linux syscalls, pathnames
  cl-printer.lisp    1,545L  Printer + format (50+ directives)
  cl-reader.lisp     1,383L  Reader, readtable, #-dispatch, backquote
  cl-packages.lisp     909L  Package system (intern, defpackage, etc.)
  cl-conditions.lisp   915L  Condition system (24 types, handler-bind, restarts)
  cl-clos.lisp         429L  CLOS (defclass, defgeneric, defmethod, dispatch)
  cl-eval.lisp       3,575L  Eval/compile/load (mvm-eval), symbol-function table
  cl-types.lisp        519L  typep, coerce, numeric helpers
  ansi-test-aux.lisp         ANSI-test helpers (eqlt, scaffold, structures-03 stand-ins)
  gc.lisp                    GC helper functions (Lisp-side)
  mvm-eval.lisp                 Production eval: compile→MVM bytecode→interpret
  interp.lisp                MVM bytecode interpreter (in-image)

runtime/        Runtime type system
  tags.lisp            Tag/subtag definitions
  packages.lisp        Runtime package definitions
```

## ANSI CL Conformance

**THE DENOMINATOR CHANGED 2026-09-23 — the gate now runs the WHOLE corpus.**
A census (`test/ansi-census/`: load the corpus into SBCL with a recording
DEFTEST, diff names against the gate build log) found **1,883 of the 19,508
tests SBCL registers had never been in the gate runner** — not failed, not
counted: file-local test macros never expanded (907), files in no chapter
list (625, `misc.lsp` alone 509), load-time `(eval `(deftest …))` generators
(249), an aux file that failed at READ time so its macros never existed, and
guarded deftests.  Now 0 missing; the runner holds **19,530** (ids
10001..29531).  First full-corpus gate: **19,088 / 19,530 = 97.7%** vs the
old 17,543 / 17,625 on the partial corpus; CHUNK-CRASH 0.  **FILE-WEDGE=30
was never a wedge** — all 30 were files with an empty id range (22 chapter
`load.lsp` loaders); it is 0 now.  Every number below this note is on the OLD
denominator.  Scripts read the last id from the build's
`ansi-file-ranges.txt`; never hardcode 27708/27800 again.  Newly visible gaps:
class-precedence-lists 0/71, format-slash 0/19, format-i 0/16, defclass 2/23.

**Real numbers — HARD per-file name-stable comparison (x64 Linux, 2026-06-15):**
- HEAD passed: **16,489 / 17,465 = 94.4%** (tip 9c6151f)
- NET vs base b2ae056: **+825** (same 32-shard method both sides; base=15,664 this run)
- MEASUREMENT NOTE: ID-based cross-build diffs are INVALID (corpus grows mid-
  session → IDs shift).  Compare by FILE NAME via each build's own
  tmp/ansi-file-ranges.txt → per-file pass counts (see tmp/perfile.sh).  The
  per-file ABSOLUTE count has ~±200 run-to-run variance (timeout-600 shards);
  the NET (same-run apples-to-apples) is the reliable metric.  The old
  single-process "88.10%/15,386" was an UNDERCOUNT (~500 tests lost to
  hangs/timeouts) — base was really ~91%.
- Remaining real regressions (~25): warn −11 (handler-bind/signal boundary,
  NOT closure cells), make-string-input-stream −3, union/nunion −2, scattered −1s.

**UNCOUNTED batch on top (tip 1a279f6, 2026-06-13):** a large fan-out landed
many cluster-gated fixes on top of b2ae056 — cerror(+1), compiler-ecase-signal
(+2), streams(+2), numeric rational/subtypep(+6), map-into fp-vector(+10),
file-io composite-stream+pathname(+7), packages-intern, reader-position, clos-egf
(+2), **cross-unit RETURN-FROM/BLOCK via runtime CATCH frame (b50f758, ≥40 tests
— handler-bind/restart cluster)**, typep-symbol+rationalize+ACOS-hang (+8).  Each
was cluster-gated +N/−0; return-from validated by probes 9520/9521 PASS + healthy
block/catch/handler-bind ranges; ACOS hang gone.  A reliable FULL headline re-count
is PENDING a quiet box — the single-process full sweep (a) hangs in post-ANSI
custom probes 100000+ so ansi-summary.sh never prints its summary, and (b)
range-mode `./binary 10001 27708` loses ~2000 tests to intra-range stalls.  Best
partial signal: of-run pass rate 90.0% (up from 88.5%).  DO NOT trust a full count
until measured on a fully idle box via ansi-summary.sh that completes.
- Failed: 2,035
- Lost-to-crash: 44
- Crash markers (timing-IMMUNE gate): FILE-WEDGE=30, CHUNK-CRASH=0 (was 4).
  NOTE: judge regressions by CRASH MARKERS + passed, NOT raw lost-to-crash
  (wall-clock noisy).  Passed swing vs the prior 15,397 is the CHUNK-CRASH
  4→0 reshuffle (recovered chunks now RUN and mostly fail, so ran rose
  17,395→17,421 while passed is flat-within-noise).  This rotation's wins are
  CORRECTNESS/structural, not ANSI-count movers: GC alloc-obj + alloc-array
  zero-init (2faad76/8a76e16 — eliminated a whole Cheney-flat-scan heap-
  corruption class) and runtime-DEFUN implicit-BLOCK (062edd4 — return-from
  stops escaping to empty stack).  Payoff is the gauntlet: define-package
  cascade GONE, frontier 158-fail-cascade → clean deterministic stop at
  form 56 (runtime ECASE gap).  Sweep noise ~±10-15 on Passed (wider when
  CHUNK-CRASH count changes).

The historical "17,567/17,568" figure was inflated. Per-chunk forks die
silently mid-thunk on unimplemented forms — and the summary only saw
tests that finished AND passed/failed cleanly. Every test after a fork's
first crash was simply lost.

Now the harness:
- Installs a SIGSEGV/SIGBUS/SIGFPE/SIGILL handler at boot. Faults longjmp
  to the nearest handler-case instead of killing the fork.
- Wraps every `rt-run-test` in `(handler-case ... (t (c) :CRASHED))` so a
  fault during a test eval reports `:CRASHED` rather than dying.
- Wraps each `run-ansi-FOO` body in an outer `(handler-case (progn ...) (t (c) nil))`
  so init-form crashes don't kill the chunk.
- Writes one "+" byte per pass to stdout immediately (no buffering,
  survives any later crash); the summary counts those bytes.

**SUPERSEDED (2026-10-23):** the gate is `scripts/acceptance-gate.sh`, which runs
the upstream suite on the CLI (`scripts/ansi-sweep.sh BIN OUTDIR`); see "Build
taxonomy".  The baked runner the numbers above were measured with is retired.

### CL Implementation Status

```
Packages          ✓  make-package, intern, find-symbol, defpackage, 24 functions
Streams           ✓  9 stream types, read/write-char, string/file/broadcast/echo
Reader            ✓  full read, readtable, #-dispatch, backquote, package qualifiers
Printer           ✓  write with *print-* vars, 50+ format directives
Conditions        ~  24 types, handler-case/bind, restart-case, signal/warn/cerror
                     handler-case :no-error landed (commit 334cc83); handler-bind
                     frame inhibition + restart-aware warn/cerror landed via the
                     COND agent fleet.  Restart-case nested invoke + MV
                     propagation landed (b09b978).  Remaining gaps: restart-bind
                     return-from across closure body, with-condition-restarts
                     condition→restart association, assert macro semantics.
CLOS              ~  defclass, defgeneric, defmethod, standard method combination
                     :before/:after/:around, call-next-method, class precedence lists
                     (define-method-combination tests fail)
File I/O          ✓  Linux syscalls, file streams, open/close, pathnames
Eval/Compile/Load ✓  mvm-eval (compile→MVM bytecode→interpret) is production eval/load
Closures          ✓  Mutable closures via heap-allocated cells
unwind-protect    ✓  setjmp/longjmp, cleanup on both normal and error paths
GC                ✓  Cheney semi-space copying collector
Setf              ~  defsetf (short + CLHS-correct long form), define-setf-expander,
                     get-setf-expansion, define-modify-macro register, but
                     compile-time only (no runtime defsetf in eval).  setf (the
                     type place) and setf (values ...) expand correctly via
                     compile.lisp's SETF macro (commit f03d9f1).
~400+ CL functions implemented
```

### What's Missing for Quicklisp

```
[✓] Runtime compile (source → bytecode → interpret): SHIPPED — production
    `eval`/`load` default to mvm-eval (compile to MVM bytecode + mvm-interpret)
    as of d3434e6 (WS3 flip, 2026-07-03).  Post-flip full ANSI: 17321/17318
    vs tree-walker 17311 (net positive).  MODUS_NO_MVM_EVAL=1 = rollback.
    Compile-caching (~20x for repeated forms) serves load/asdf patterns.
    bytecode→native at runtime (the JIT) is WS4.
[ ] compile-file → FASL
[ ] Full numeric tower (arbitrary bignums, ratios, full floats, complex)
[ ] Setf machinery (defsetf, define-setf-expander)
[✓] Everything else
```

### Self-hosting (WS3): FINISHED — the tree-walker is DELETED

There is ONE evaluator.  Production `eval`/`load` compile the form to MVM
bytecode via the self-hosted compiler and run it through `mvm-interpret`
(mvm-eval).  The tree-walker (`%eval-in-env`) is GONE from the repository —
deleted after every consumer was ported: the x64-Linux gate image, the
generic/gauntlet image, the bare-metal x64 runner (build-x64.lisp), the
Linux/AArch64 runner (build-aarch64-linux.lisp, verified natively on a
Pi 5), and the bare-metal AArch64 runner (build-aarch64-ansi.lisp).  The
deletion was census-gated: an instrumented build measured ZERO walker
fallback invocations across the full ANSI corpus and the asdf gauntlet.
An interp-closure shape mvm-eval cannot compile now SIGNALS an honest error
(*e2ic-fallback-count* is the diagnostic; nonzero = new capability gap).
E2SMOKE (the in-image compile→interpret self-test) passes at boot on
x64-Linux, bare x64, aarch64-Linux (native Pi 5), and bare aarch64.
Structural rules learned during the retirement: no `(eval …)` in
kernel-main/boot init paths; never define a duplicate defun name in
shared image source; when a crash marker flips with unrelated edits,
check the build-time SKIP/WARN list for garbage-execution paths (the
:li-func offset-0 class) before theorizing.  Follow-ups live in the task
list (aa64 bignum×GC poison band; aa64 safepoint-deadline port; the
compile-ash root fix = the bare-metal full-sweep blocker; GO-out-of-
unwind-protect-cleanup NLX).

## WS4 — the runtime JIT (bytecode→native at runtime): LANDED + FLIPPED ON

The self-hosted MVM compiler now JITs mvm-eval forms to native x86-64 at runtime
(translate-mvm-to-x64 → mmap exec page → call-relocation → %jit-call), and it is
the **DEFAULT** for the shipping `build-generic-cli` image (`*jit-on*` defaults
T; rollback = `MODUS_NO_JIT=1`).  Flip-clean, validated two ways: the full
64-shard ANSI gate is **reg=0 / gain=+2 / CHUNK-CRASH=0** JIT-on vs JIT-off
(17478 vs 17476), and a JIT-vs-interpret differential harness (422 boundary
forms, `/home/claude/jitdiff`) shows **zero JIT wrong-values**.  Correctness is
preserved by construction: any form the translator can't handle falls back to
mvm-interpret via the `%jit-translate-page` guard, and both backends share the
interp-safe boundary-literal codegen (post #197) so fallbacks are correct too.
Key fixes en route: call-relocation untag (5b866fa), out-of-module GC-trampoline
+ genarith slow-path (a3ea500/88e7519), bignum-safe `emit-u64` (88e7519 — the
`(ldb (byte 32 32) bignum)` high-word extract was broken by limitation #8; now
`(logand …)` + `(ash (floor V 2^31) -1)`).  Next: port the JIT to aarch64; then
back to Quicklisp.

### Hot-function JIT: a runtime DEFUN goes native on its own (2026-10-14)

`*jit-hot-only*` decides per TOPLEVEL FORM, and a DEFUN runs once, so a DEFUN
from `load` of a source file, a `--script`, `eval` or the REPL stayed an
interpreter trampoline forever unless something called `jit-eager`.  (ASDF
loads were already native: `compile-file` and the FASL cache build them.)  Now
each DEFUN's trampoline counts: after `*jit-hot-calls*` calls (NIL = 64, 0 =
off) or 10 ms spent interpreted, its module is built -- after its
still-interpreted callees, so the calls link straight to native code -- with
`jit-eager`'s own `%jit-build-module`.  Only calls that reach the trampoline
count; a self-call inside the function's bytecode does not, and there is no
on-stack replacement, so a single long call finishes interpreted and the NEXT
call is native.  Measured on x64: a script's helper loop 20.5 s -> 66 ms;
natrium loaded with `load`: 50 x SHA-256(4K) 84 s -> 2.0 s, 50 x HMAC 200 s ->
0.6 s; load time unchanged.  `test/hot-jit.lisp` (20 checks, x64 + aarch64).

**x64 LINKAGE STUBS came with it**, because a native caller BAKED its callee's
address: with DEFUNs going native by default, redefining a hot function would
have been invisible to its already-native callers.  A native call to a runtime
DEFUN now goes through a per-name 16-byte stub (`jmp [rip+2]` + target word)
that every (re)definition retargets -- aarch64's linkage cells, without a
translator change.  `test/redefine-native-callers.lisp`, which x64 had FAILED
since it was written, passes; the stubs survive save-and-die.

### Redefining an IMAGE function reaches the image's own callers (2026-10-14)

Image functions call each other with a direct CALL / BL, so a runtime DEFUN or
`(setf fdefinition)` of one used to reach only late-bound callers (REPL,
FUNCALL, JIT code) -- a fix typed at a board's REPL did nothing to the driver
code calling it.  Now every image function has a **16-byte CALL PAD** in front
of it: direct calls land on the pad and fall through, while the function OBJECT
(`#'NAME`, the symbol-function table) is the address 16 bytes on.  A name's
first redefinition rewrites its pad into a jump to the name's late-binding
entry (x64: its linkage stub; aarch64: its `#'NAME` thunk), so every direct
caller sees the new definition, interpreted or native, and a caller holding the
OLD object still runs the old code (advice works; so does putting it back).
Cost: nothing per call until redefined; +378 KB native on x64; startup
unchanged.  `test/redefine-kernel-callers.lisp` (x64 + aarch64; main fails 5).

Three things that are easy to get wrong:
- **PRE-PACKED &REST.**  A kernel caller of an `&rest`/`&key` function with no
  `&optional` conses the rest list itself and passes nargs = 255; only the
  callee knows how many required arguments precede the list.  The translator
  writes that count into the pad (`*fn-prepack-req*`, cross.lisp) and such
  pads go through `%KREST-0..3`, which are compiled with the same shape.  Six
  functions take more than 3 (MERGE, ENCODE-UNIVERSAL-TIME, ...): redefining
  one leaves its kernel callers early-bound and prints a note.  Without this,
  `trivial-gray-streams`' CLOSE wrapper broke LOAD (md5/salza2 on the ladder).
- **A saved core does not carry kernel code**, so the restore sequence in
  `build-cli-common` calls `%KERNEL-REDIRECTS-REAPPLY` -- not
  `%CORE-POST-RESTORE`, which net/hosted-ssh.lisp REPLACES by last-defun-wins
  (it also drops save-image's `MODUS_NO_RUNTIME_JIT` check: pre-existing).
- **Bare boards have pads too (2026-12-30).**  Bare i386 and arm32 redirect
  through their native tier (`mvm/jit-pads.lisp`); where the code is PAGED (the
  i386 cores, the Palm) the pager patches a page's pads again each time it reads
  it, from a list the tier publishes -- two heads and a 16-bit selector, because
  `(setf (mem-ref a :u32) v)` is two stores there and the pager can run between
  them.  The 68k Mac needs no tier (`mvm/mac68k-redefine.lisp`): its pad is one
  word, a redirected one is `TRAP #1`, and a disk read puts the pads' own words
  back while it runs, since a floppy's blocks are unpacked against that code.  A
  bare image with neither (the Nokia, the browser's) keeps the old behaviour.
  `scripts/bare-redefine.py BOARD IMAGE [--core]` checks i386 and arm32 in QEMU.
- **Kernel names are NOT CL-USER names any more (2026-10-29).**  Internals
  are homed in `MODUS-INT` (SB-INT's role); the public API is re-exported from
  `MODUS` (SB-EXT's role), which CL-USER uses.  A CL-USER `(defun fe-sq ...)`
  defines CL-USER's own FE-SQ (keyed `COMMON-LISP-USER::FE-SQ`) and the kernel
  keeps calling its own; to fix the kernel's function from a REPL, redefine
  `modus-int::fe-sq`, which reaches its kernel callers as before.  A CL symbol
  (`(setf (fdefinition 'close) …)`) is the kernel's own and still redirects.
  Calling an internal from CL-USER takes the prefix: `(modus-int::%gc-read64 …)`;
  a bare `(%gc-read64 …)` there is an UNDEFINED-FUNCTION, as in CL.  (Phase B's
  transitional fallback, which made it read the kernel's function, is deleted;
  tests, scripts and docs say `modus-int::`.)  `test/kernel-shadow.lisp`.
- **The runtime is package MODUS.RUNTIME** (`mvm/prelude.lisp`, `mvm/cl-*.lisp`;
  builder packages step 3).  It uses MODUS-INT; the names the two share are
  homed in MODUS-INT and listed in `mvm/kernel-packages.lisp`.  If a build
  fails on CROSS-PACKAGE-CALL / -GLOBAL, QUOTE-SPLIT or FUNCTION-COLLISION
  between them, add the name to `%MODUS-INT-RUNTIME-EXPORTS`.  A
  FUNCTION-COLLISION is the dangerous one: a seam whose default and override
  are in different packages is two functions, and the default's callers never
  see the override.
- **Kernel GLOBALS are not CL-USER globals either.**  The build lists every
  name its source defines with DEFVAR / DEFPARAMETER / DEFCONSTANT
  (`*kernel-global-names*`, 1021 in the x64 CLI); a symbol of a non-kernel
  package with one of those names gets its own cell, keyed `PKG::NAME`.  So a
  script's `(defvar *ha-rsize* :mine)` no longer overwrites the kernel's, and
  setting a kernel variable from CL-USER takes the prefix:
  `(setq modus-int::*tar-block-size* 512)`.  MODUS exports the JIT's settings
  (`*jit-on*`, `*jit-hot-only*`, `*jit-hot-calls*`), so those stay bare.
  Unlike a function, a missed caller does not fail -- it quietly sets its own
  variable -- so the census came first: `*kernel-global-shadow-p*` NIL shares
  cells again and counts each such reference in `*kernel-global-shadow-hits*`.
  `test/kernel-global-shadow.lisp`.

### `check-compiler-warns` baselines are CURRENT (2026-10-30)

`build-generic-cli` reports `implicit-global=12 implicit-global-setq=8
unresolved-function=0`, exactly its baselines in `mvm/build-checks.lisp`, whose
comment names every instance.  It used to report 81 / 31 / 55 against stale
baselines, so a genuine new instance was invisible.  The cleanup that fixed it:
forward references to a global the blob defines later are not reported
(`*BLOB-GLOBAL-NAMES*`), `scan-defuns` skips comments and strings
(`%CODE-MASK`) instead of harvesting `#'FIB` out of a comment, and an unescaped
`"OPTIMISE"` in a docstring that was compiling as a variable read is fixed.
**A count above baseline now means a new instance: read it, do not bump it.**

## The architecture ladder — does every back end still run code?

```bash
scripts/arch-ladder-gate.sh                 # every arch, every rung
scripts/arch-ladder-gate.sh riscv64 68k     # just these
ARCH_LADDER_JOBS=16 scripts/arch-ladder-gate.sh
```

All 304 cells take about three minutes: the compiler is loaded once, into an
SBCL core every cell builds from (`ARCH_LADDER_CORE`), and the answer is polled
for, up to `ARCH_LADDER_DEADLINE` seconds (90). `scripts/acceptance-gate.sh`
runs it; while nothing did, r19 failed on every architecture unseen.

Boots a real image per (architecture, rung) in QEMU and reads the answer back
out of guest memory over QMP `pmemsave`. No UART driver, no interrupt controller, no boot
work: just what QEMU needs to load the image and start it. **An architecture
passes only when every rung returns the right VALUE**; "the image wrote
something" is not a pass.

Rungs live in `test/arch-rungs/`, each with a header saying what it isolates
and, where one was found through it, which bug. Add a rung by dropping a file
there that defines `probe`; the gate wraps it.

Two properties worth preserving if you touch this:

- **The gate proves it can fail, AND THAT THE CONTROL ANSWERED.** It first runs
  one rung with a deliberately wrong expected value and requires
  `arch-ladder.py` to exit **3** — meaning the image BUILT, it RAN, and the
  comparison rejected the value. Any other non-zero exit makes it refuse the
  ladder. Accepting "non-zero" was wrong and was **measured wrong**: a bad
  `sb-posix:chmod` broke `check-source-parses` for every target, and the gate
  printed *"positive control failed as required — the gate can fail"* above 14
  BUILD-FAILs, certifying a harness in which nothing compiled. This whole area
  exists because "all 9 architectures compile and produce correct output
  (factorial 3628800) in QEMU" stood in the README for months while five of
  those images had no serial output path to print with.
- **A NEGATIVE CONTROL MUST BREAK SOMETHING THAT IS ACTUALLY LOAD-BEARING.**
  The first attempt at testing the above appended a broken form to the END of
  `test/arch-ladder-build.lisp` — and the gate reported a clean 14/14, because
  `load-as-source` has already written the image by the time it reads that far.
  Inject the break AFTER `(in-package :modus.mvm)`, i.e. before the work, or the
  control is measuring nothing. Verified both ways: broken build -> `arch-ladder.py`
  1 (not 3), gate 2 with the reason named, `hosted-ladder.py` 2; healthy tree ->
  riscv64 14/14 with the control answering WRONG.
- **The probe address must stay clear of the heap.** i386's was
  `+i386-cons-base+` exactly, so any allocating rung wrote an object header
  over the answer. See the table in `scripts/arch-ladder.py`.

When a rung fails, `--keep` leaves the built image and payload behind, and
`scripts/arch-ladder.py` documents the per-arch QEMU machine choices (ppc64
needs `powernv`, not `pseries`; 68k needs `virt`, not `an5206`).

### The HOSTED ladder — the same rungs, seconds per cell

```bash
scripts/hosted-ladder.py riscv32            # one port, all 15 rungs
scripts/hosted-ladder.py --all
HOSTED_LADDER_JOBS=12 scripts/hosted-ladder.py 68k
```

**CELLS RUN IN PARALLEL** (default: half the cores).  A cell was always
independent — own temp dir, own output path, own emulator — so the only
sequential thing was the loop.  Six ports x 15 rungs takes minutes.

A hosted image has a console, so the oracle is four bytes on stdout rather than
a QMP read of guest memory: ~35 s per cell against ~6 min, and no machine to
boot. Same two rules — `--expect` is mandatory and a deliberately-wrong control
runs first — because they are what makes either harness evidence.

Six ports are in it: `riscv64`, `riscv32`, `arm32`, `ppc64`, `ppc32`, `68k` —
every one whose build script takes a SOURCE FILE. The hosted x64/aarch64/i386 images come from the CLI
lineage and bake a whole runtime, so grading them this way would measure
something else; they have `./modus` and the ANSI gate.

**`qemu-*-static` REJECTS A NON-EXECUTABLE FILE SILENTLY** — exit 1, nothing on
stderr, indistinguishable from "file not found". `build-image` writes mode 644,
so a freshly built hosted image does not run until it is chmod'd; the harness
does it so no caller can hit it. Same class as the i386 `binfmt_misc` trap.

**AND THE CHMOD THAT CLOSES IT CANNOT BE SPELLED `sb-posix:chmod`.**
`check-source-parses` READS all 201 first-party files before any build, and that
symbol does not exist until the sb-posix contrib is required — which a load-time
`(require :sb-posix)` does too late. The qualified name therefore fails the parse
sweep and kills builds *for unrelated targets*. Use
`(funcall (find-symbol "CHMOD" "SB-POSIX") out #o755)`.

### AN UNMAPPED ZERO PAGE IS AN ORACLE — three PowerPC r0-as-base bugs

**R0 IS NOT A BASE REGISTER ON POWERPC.**  In a D-form load or store, `rA=0`
means the LITERAL VALUE ZERO, not the contents of r0.  So

    addi r0, obj, -9        ; r0 = obj - tag-object
    lwz  r3, 0(r0)          ; reads ABSOLUTE ADDRESS 0

Three sites in `translate-ppc.lisp` did exactly that, in every PowerPC image ever
built:

| site | effect |
|---|---|
| `:obj-subtag` | read address 0 instead of the object header, so EVERY subtag dispatch (including `%prim-aref`'s u8-vector check) branched on whatever was at 0 |
| `:setcar` | STORED to absolute address 0 |
| `:setcdr` | STORED to absolute address 4 (or 8 on ppc64) |

**Bare ppc32 loads at address 0 with RAM from 0**, so the stray stores landed on
the image's own first words and the stray load read them back.  Nothing faulted.
The HOSTED port has nothing mapped at zero, so it is an immediate SIGSEGV —
which is how this was found.  *That* is the argument for hosted ports as a
correctness instrument and not merely a convenience: the unmapped zero page is an
oracle bare metal cannot provide.

**AND THE LADDER COULD NOT HAVE CAUGHT THE STORE HALF AT ALL.**  For fourteen
rungs across eight architectures, NOTHING MUTATED A CONS — `r08-cons` is
`(let ((l (cons 40 2))) (+ (car l) (cdr l)))`, which only reads.  `r15-cons-mutate`
now exercises `:setcar`/`:setcdr`, and passes on all eight bare targets and all
six hosted ones.  The generalisable lesson is **a rung per
OPCODE PAIR, not per data type**: "cons" looked covered because allocation and
reading were.

The fix puts the address in a real scratch register, and which one is not
arbitrary — `:setcar`/`:setcdr` use scratch1 because their VALUE operand comes
from `vreg-or-scratch` with scratch2 as its fallback and so can never BE
scratch1; `:obj-subtag` uses scratch2 because both its operands are
scratch1-or-a-vreg, and the address is dead after the load, which is what lets
the tag-shift reuse scratch2.

### RV32: one RISC-V back end, two widths

`*riscv-64-bit*` (PPC's model) selects the width and `install-riscv32-translator`
clears it; every width-dependent value is DERIVED — `rv-word-size`, `rv-granule`
(a word PAIR, so tags 1 and 2 stay exact), `rv-word-shift`, `rv-index-shift`,
`rv-mask24-shift`, `rv-mask26-shift`, and `rv-shamt` as the backstop.

**Three RV32 facts that are not "narrower", each of which was a bug first:**
- **`SLLI`'s shamt field is FIVE bits.** A shamt of 40 sets bit 25, which is
  funct7 — so it is not a wrong shift, it is a reserved instruction. This is why
  the mask-to-24-bits idiom needs `rv-mask24-shift` and not a constant.
- **`AMOSWAP.D` does not exist**; funct3 is the ACCESS WIDTH, so emitting 011 on
  RV32 is illegal rather than merely wide.
- **`#x80000000` is an ordinary RV32 value outside signed-32**, so `rv-emit-li`'s
  64-bit shift-and-add chain would run and build what the register cannot hold.
  It now re-reads every immediate as signed-32 when the width is 32.

`mul26hi` is the one arm that needs an extra instruction rather than a different
constant: two 26-bit operands make a 52-bit product, so RV32 brings the high
half down with `MULHU`. (ppc32's equivalent uses `mullw` and silently truncates
— a real defect there, out of scope here.)

**Found while porting, and NOT an RV32 bug:** `+WIDTH-TLS-BIT+` was unmasked in
RISC-V's `op-load`/`op-store`. Widths 4..7 are 0..3 plus "per-thread window
slot", and an unmatched `CASE` emits NOTHING — so a window-marked store was a
silent no-op. i386 and aarch64 mask it; RISC-V now does too.

**RV64's alloc start is `#x2000` now** (it was `#x200`, on top of the argc
slot); RV32's is `#x20000`, above the staged argv.  Both are clear of the fixed
low block (metadata `#x40`, globals `#x80`, MV `#x90..#x138`, argc `#x200`,
handler frames `#x400..#xC2F`, per-CPU mode `#xFF8`).

### Hosted RISC-V has a collector (both widths)

`rv-emit-gc-collector` in `translate-riscv.lisp`: a native Cheney collector,
one routine for RV32 and RV64, emitted once after the translated code and
called from every hosted `:gc-check` through `auipc`/`jalr t1`.  Before it, a
hosted RISC-V image died (`EBREAK`, `a7=#xF0`) the moment its first semispace
filled.  Four design points, each measured:

- **Roots**: the saved register file (the stack scan starts AT the save frame),
  the stack, and the WHOLE low convention block `[#x10000000, heap+alloc-start)`
  -- globals, symbol tables, MV values, jmpbuf and every handler frame -- so a
  slot added later is covered by construction.
- **To-space is split by shape**: objects copied UP from `to_start`, conses DOWN
  from `to_end`, so the Cheney scan always knows whether it is at a header or a
  cell, and SKIPS leaf payloads (byte vectors, SAPs, floats).  i386 scans
  to-space word by word and would rewrite a byte pattern that looks like a
  pointer.
- **START and CONS bitmaps** (1 bit / 16 bytes each, in the heap's own mapping
  past the guard, so both bases are compile-time constants).  A tag-9 root is
  accepted only on a START bit, a tag-1 root only on a CONS bit.  Without them a
  stale word in one of RISC-V's 128 never-initialised frame slots pointed at
  what had become a cons whose car is NIL; `#xDEAD0001` read as a header is a
  14.5M-element vector, and the collector copied 58 MB of garbage.  A
  frontier-only bound is NOT enough: surviving conses live ABOVE VA.
- **VL = cons frontier - 1 MB margin**, because `:gc-check` does not know the
  size of the allocation that follows it.  A larger single allocation is the
  same residual every port has.

`test/hosted-rungs/h01-gc-survive.lisp` (`scripts/hosted-ladder.py riscv32
test/hosted-rungs/h01-gc-survive.lisp`) churns 1 GB past a live chain, array and
16384-slot string; with the stack scan deleted it SIGSEGVs on both widths, and
the first (frontier-only) cut failed it after 8 collections.  Hosted-only on
purpose: bare targets have no collector, so it cannot be an arch-ladder rung.

### Hosted 68k and PowerPC have collectors, and their heaps are sized AT STARTUP

`m68k-emit-gc-collector` in `translate-68k.lisp` is arm32's Cheney collector
(kind byte per 16-byte granule, objects up / conses down, all registers +
stack + low block as roots) with one change: **the heap's size is not a
translate-time constant.**  The boot stub picks it when the process starts and
writes the Cheney block at `#x10000040` (`+GC-OFF-*+` offsets); the collector
reads it at entry and COMPUTES the overshoot margin from `space_size`.  The
kind map sits at a FIXED address past the largest heap (`#x1FC00000`, where
arm32's always was) and only its first S/16 bytes are mapped, so the
allocation-site bias stays a constant.  (A first cut stored the bias and margin
at `#x10000F90/F98` -- aarch64's handler-helper slots, read by every CLI
image.  That BSS gap is full: F90/F98 aarch64, FA0/FA8 the global-cell cache,
FB0 static symbols, FB8 the JIT bump word, FC0+ scheduler and atomics.)
One binary runs in 1 MB or 248 MB:

```
qemu-m68k-static ./image                           # half of RAM (sysinfo), capped at 128 MB
qemu-m68k-static ./image --dynamic-space-size 16   # SBCL's flag: MB, or 512KB / 2MB / 1GB
```

Clamped to [1 MB, 248 MB] (everything stays below #x20000000), rounded to
128 KB; the margin is min(1 MB, a quarter of a semispace).  Live data larger
than the heap exits **3** with `modus: heap exhausted (raise
--dynamic-space-size)` on stderr, not a SIGILL.  Before this, `:gc-check` was
`ILLEGAL`: a hosted 68k process could allocate 128 MB in its lifetime, total.

**PowerPC, both widths** (`ppc-emit-gc-collector` in `translate-ppc.lisp`,
stub in `boot-linux-ppc.lisp`) is the same collector and the same startup
sizing, one routine for ppc32 and ppc64 (width from `ppc-word-size`), at the
same fixed kind map; the Cheney block now uses the
`+GC-OFF-*+` 8-byte stride at both widths (ppc32 stores 32-bit values there).
Its `:gc-check` was `tw 31,0,0`, the same lifetime cap.  `:gc-check` reaches
the collector with `BL`: LR is free in a body because every prologue saves it.
Measured: h01 42 at 128/8/1 MB on both widths; 16 collections at the default
size, 1560 (ppc32) / 1724 (ppc64) at 2 MB; the 200,000-cons probe survives at
16 MB and exits 3 at 8 MB.  Hosted ladder 35/35 -> 35/35 + h01 on both;
bare ppc32/ppc64 arch-ladder identical before and after (70/70 with the gate fix).

**ARM32 sizes its heap at startup too** (`emit-linux-arm32-choose-heap-size`),
and it is the only one of the three with a full CL image, so it is where the
CL runtime's footprint can be measured.  The CLI toplevel now accepts SBCL's
runtime options (`--dynamic-space-size`, `--control-stack-size`,
`--tls-limit`, `--end-runtime-options`, `--[no-]merge-core-pages`) instead
of rejecting them; on a fixed-heap port they are accepted and do nothing.

**THE "ARM32 GC BUG" WAS UNZEROED `alloc-obj` -- FIXED.**  With a heap small
enough to collect often, arm32 CL images failed intermittently: boot-form
MEMORY-FAULT-ERRORs, functions vanishing mid-load, and an unmodified
`origin/main` image with only a 24 MB heap constant did the same (2/12 boots).
It was not the collector.  `+op-alloc-obj+` (instances, structs, closures,
conditions) wrote the header and bumped VA without zeroing the slots, so a fresh
object held whatever an earlier collection had left in reused memory until its
slots were filled -- which is also why it was "non-deterministic": the garbage
depended on the run.  Found with `MODUS_ARM32_GC_POISON=1`, which overwrites
each evacuated semispace with an inert value: on ONE tree, 150 rounds of
DEFCLASS / DEFGENERIC / DEFMETHOD / MAKE-INSTANCE in 16 MB failed 22-36 rounds
plain and 0 poisoned -- poisoning makes a STALE pointer worse, so it had to be
uninitialised memory.  Zeroed (as x64/aarch64/i386 always did): 0 failures at
12/16/24 MB, 3 runs each, and the collection counts are now identical across
runs.  68k and ppc had the same gap and zero now too.

**And arm32's `:gc-check-n` / `:gc-check-r` are SIZE-AWARE now** (hosted): they
test VA + size against VL, collect, re-test, and take the exhausted exit if the
object still does not fit.  The unsized check let an allocation bigger than the
margin (min 1 MB, a quarter of a semispace) run into the conses the last
collection copied to the top of the semispace -- cl-ppcre's 1.4 MB tarball
vector in a 16-24 MB heap segfaulted.

**Measured arm32 footprint after all of the above** (fresh FASL cache, 0
errors anywhere; below these the process exits cleanly as heap-exhausted):

| workload | smallest heap |
|---|---|
| boot | 7 MB |
| boot + first use of the SB-* / ASDF surfaces | 12 MB |
| load alexandria, 30 probes | 24 MB |
| load cl-ppcre, 6 probes | 48 MB |

**PowerPC bugs found on the way:**
- **The MD-form encoder stored the 6-bit mask field unrotated**: it is
  `mb[0:4] || mb[5]`.  objdump: `rldicl r3,r4,60,4` assembled as `...,60,2`,
  and `ppc-emit-li`'s 64-bit `rldicr ...,32,31` as `...,32,47`, so every
  ppc64 immediate wider than 32 bits was built wrong.
- **`alloc-array`/`alloc-u8`/`alloc-string` rounded with `andi. #xFFF0`**,
  which zero-extends its immediate: an object of 64 KB or more bumped the
  allocator by its size mod 64 KB, and the next allocations landed inside it.
- **The same private header layout as 68k** (`(subtag << 8) | 9` written,
  byte 1 read as the subtag) -- now `(size << 8) | subtag`.
- **No function-entry alignment at all** -- now 16, as everywhere else.

Verified: `h01-gc-survive` answers 42 at the default size and at 8/2/1 MB
(16 collections at 128 MB, ~1500 at 2 MB); 200,000 live conses (3.2 MB)
survive 4M churned conses at 16 MB and exit 3 at 8 MB and below.  NOT
verified: the RAM/2 branch with RAM below the cap.  qemu-user reports the
host's RAM, so the cap always wins here; a 36 MB machine is the real test.

**Three 68k code-generation bugs found on the way, all in bare images too:**
- **Every MOVEM was MOVEM.W.**  The encoders OR'd MOVE's size code 2 into bit
  6, which is MOVEM's size bit, so it stayed clear.  Every prologue saved
  D4-D7 as their low 16 bits and every epilogue restored them sign-extended:
  any callee-saved value above 32767 was destroyed across any call.  This is
  what r26/r28/r30/r31/r33 were failing on (SIGSEGV) on the hosted ladder.
- **The tail-call epilogue restored A2/A3/A4** (VA/VL/VN), which the prologue
  never saved: every tail call loaded the allocation pointer, limit and NIL
  from the frame below the saved registers.
- **`alloc-obj` wrote `(subtag << 8) | 9` and `obj-subtag` read byte 1** to
  match: a private header layout, so every array and string reported the low
  byte of its LENGTH as its subtag.  Now `(size << 8) | subtag`, like every
  other 32-bit port.
And function entries are 16-aligned now (they were 4-aligned, which tags a
`#'f` at 4/8/12 mod 16 as 7/B/F; r16-funcall passed by layout luck).

Hosted 68k ladder: 28/35 on `origin/main` -> **35/35 + h01**.  Bare 68k
arch-ladder: identical before and after.  (`arch-ladder-gate.sh` used to grade
every rung but r07 against 42, so r35 -- expect 5050 -- "failed" on every
architecture that got it right; it now reads the rung's header like
`hosted-ladder.py` does.)

## Build Commands

All builds: `sbcl --script <build-script>`

### The 68k FULL CL image runs (`mvm/build-68k-cli.lisp`) — the first big-endian CL

`sbcl --dynamic-space-size 12288 --script mvm/build-68k-cli.lisp` (output
`MODUS_CLI_OUT`, default `/tmp/modus-68k-cli`; run with `qemu-m68k-static`;
the native tier is on, `MODUS_68K_JIT=0` builds without it).  It is cut from `build-arm32-cli.lisp`; the arch slots are the Linux/m68k
facts measured with `qemu -strace`: `exit_group` 247, `clock_gettime` 260,
`getdents64` 220, `stat64` 195 / `fstat64` 197 with `st_size` low word at +44 and
`st_mtime` at +68.  Bringing it up found five defects that every big-endian or
68k image had and nothing had executed before:

- **The INTERPRETER assembled `mem-ref` little-endian** (`mvm/interp.lisp`'s
  `mem-read`/`mem-write`), and so did the in-image compiler's `:u32` split: an
  interpreted `(setf (mem-ref a :u32) #x12345678)` wrote `78 56 34 12`.
  `*TARGET-BIG-ENDIAN-P*` is a host special -- the image inherits its NIL
  default (the DDC rule) -- so byte order is now also the folded
  `+TARGET-BIG-ENDIAN+`, injected with the fixnum widths
  (`target.lisp`'s constant preamble).  **A `setq` of the special from the build
  script does not reach the image's compiler; a folded constant does.**  It is
  **0 or 1, never NIL/T**: the constant table cannot tell a NIL-valued constant
  from an absent one, so a NIL constant silently compiles as an (unbound)
  global read -- measured, it was an implicit-global warning on every x64 build.
  Code compiled without the preamble (runtime-cl-macros) asks
  `%TARGET-BIG-ENDIAN-P` (prelude) instead.
- **`*features*` said `:LITTLE-ENDIAN`** on every big-endian CLI
  (`runtime-cl-macros.lisp` assumed every consumer was little-endian).
- **Function entries were 12 mod 16 in memory.**  translate-68k pads entries to
  16 relative to its BUFFER; the entry `BRA.L` in `cross.lisp` did not pad the
  buffer's start, and the CL image's larger boot stub left it at 12.  So every
  `#'NAME` tagged as `#x...F` -- **the forwarding tag** -- and the first
  collection read the car of a cons holding one as a forwarding pointer.
  `*GF-STUB-CLOSURES*` became a pointer into code, after which every
  `FUNCTIONP` (so every `DOLIST`, every printed list of two) signalled
  `TYPE-ERROR #<?0>`.  The jump now pads with NOPs to a 16-byte VIRTUAL
  boundary, as RISC-V's does.  Found by watching the 24 registrations go in as
  `#x...CF` with gdb, then the one collection.
- `obj-subtag` must answer 0 for a non-object (GENERIC-ADD asks it of fixnums),
  and the float group (`fsqrt`, `fround32`, `alloc-f32`, `f32-load/store`) was
  missing; the long-branch forms (`BRA.L`/`BSR.L`/`Bcc.L`) replace 16-bit
  displacements, which a 42 MB image overflows.
- **Not 68k at all: the deferred surfaces' keywords had no names.**
  `*deferred-surfaces-source*` is outside `*all-runtime-source*` so the defun
  scanner does not mine it, and so `scan-symbol-names` never saw `:GENERA`,
  `:SB-THREAD` &c.: eleven features printed as `:||` on arm32 too.  It is now
  scanned for names only.

- **`*%DIRENT-BUF-ADDR*` was a fixed `#x1DD00000`**, inside the heap on the
  32-bit layouts (68k and arm32 heaps reach `#x1F800000`): every `DIRECTORY`
  wrote dirents over live objects.  68k and arm32 now use `#x10003000` in the
  low block.  (i386 calls syscall 217 there -- `pivot_root` -- so its
  `DIRECTORY` returns nothing rather than corrupting; separate bug, open.)

**The "breaks after its SECOND collection" bug was three defects, all fixed.**
Every one bites only once a collection has reused memory, which is why the
first collection always looked clean and why gdb verifiers of the heap after
each collection found nothing:

1. **The low-block root range ran into to-space.**  The collector scans
   `[#x10000000, min(from_start, to_start))` as roots and took `to_start` from
   A2 -- but the stack roots have already copied objects by then, so A2 is the
   to-space FREE pointer.  At every collection whose to-space is the LOW
   semispace (the 2nd, 4th ...) the range covered the objects just copied and
   scanned their payloads as conservative roots: a bytecode word that happened
   to spell a live from-space cons (`13 04 02 01`) was "forwarded" in place,
   and the interpreter then decoded garbage -- `fsqrt` on a fixnum, a register
   index of 31.  translate-ppc had the identical bug (r19); translate-arm32
   uses the constant `heap + alloc-start` and never did.  Caught by a
   conditional breakpoint on the collector's SCAN entry, `*(int*)$a0 == word`,
   which reported the caller: the low-block loop, A5 inside the vector.
2. **alloc-array / alloc-u8 / alloc-string did not zero** (68k and ppc), so
   the bignum kernel's `(make-array n)` digit vectors read leftovers and
   `(ash #xFF 24)` came back with junk low bits -- odd words in conses, which
   the collector reads as forwarding pointers.  `MODUS_68K_GC_POISON=1` cannot
   show this class: poison is not zero.
3. **The big-endian `:u32` access was not split.**  A promoting width is read
   as two `:u16` halves so a word >= 2^30 becomes a bignum, not a wrapped
   value; the split was skipped on big-endian instead of having its offsets
   swapped, and in the interpreter `%WORD->VAL` then shifted the bignum's
   POINTER into a register.

**And one PowerPC defect the zeroing exposed:** the three sites computed their
size with `addi r0,r0,15`, which is `li r0,15` (ADDI reads `rA = 0` as the
literal zero), so every byte vector, string and array had size 0 and VA was
never bumped past it.  The new zero loop counted -1 and ran off the heap.

**HOW TO DEBUG A PLACEMENT-SENSITIVE CORRUPTION HERE:** set `*jit-hot-calls*`
to 0 and `MODUS_FASL=0`.  Both consult the clock, so gdb's slowdown moves every
collection and the failure moves with it.  With both off, the bignum loop in
the ANSI-free reproducer (`(logior (ash b0 24) ...)` over a byte sweep) failed
deterministically at `--dynamic-space-size 56MB`.  And **use a private
`MODUS_FASL_DIR` for every 68k test**: the shared cache replays FASLs recorded
by earlier, broken binaries (its key covers compiler and runtime source, not
the translator), which produced one entire false lead here.

Measured after all four: alexandria and cl-ppcre load with 0 probe errors; the
16 MB boot runs the churn script through 68 collections (arm32's count, exact).

### Soft-float 68k (68LC040 / 68EC0x0): `MODUS_68K_SOFT_FLOAT=1`

`MODUS_68K_SOFT_FLOAT=1 sbcl --dynamic-space-size 12288 --script
mvm/build-68k-cli.lisp` builds an image with **no FPU instructions**: disassembled,
its code holds 0 (the hard-float image, 1125).  `+TARGET-SOFT-FLOAT+` (folded, 0/1,
injected with the width constants, so the image's own compiler does the same) makes
the compiler lower `%FLOAT-ADD/-SUB/-MUL/-DIV`, `%FSQRT`, `%FROUND32`,
`%FLOAT-FROM-INT`, `%FLOAT-TO-INT`, `%F32-LOAD/-STORE` and both float-arith folds to
calls into `mvm/softfloat.lisp`, and turns the FP-register tree paths off; the 68k
translator records any FPU op that still arrives as a gap (ILLEGAL) instead of
emitting it.

`mvm/softfloat.lisp` is IEEE binary64, round-to-nearest-even, subnormals, signed
zeros, infinities, in **fixnum-only Lisp**: 13-bit limbs in a 10-limb vector, no
bignum, no variable `ASH` -- on this tower checked arithmetic WRAPS, so a bignum
intermediate would be wrong, not just slow.  `sbcl --script
test/softfloat-sbcl.lisp N` checks it bit-for-bit against SBCL with every
intermediate asserted inside the 30-bit fixnum range: 400,000 cases x 10 ops, 0
failures.  On the image: a float battery (arithmetic, printing, reading, exp/log/
trig, FORMAT, decode) is line-for-line identical to the FPU image on qemu's 68040;
alexandria and cl-ppcre load with identical probe results; an interpreted float
loop costs 1.6x the FPU one.

**QEMU HAS NO FPU-LESS 68020+ MODEL** (7.2: m68020..m68060 and `any` all execute
F-line FPU opcodes), so "no FPU instructions" is checked two ways: statically by
disassembly, and DYNAMICALLY with `qemu-m68k-static -d in_asm -D /dev/stderr`, which
logs every block the CPU translates -- count mnemonics starting with `f`.  Soft image:
**0** over the float battery and the alexandria / cl-ppcre / ieee-floats loads; the
hard image's same runs execute 480 / 63, so the instrument answers both ways.  A
3000-op random battery (+ - * / sqrt, single<->double, subnormals, inputs as
literals so the reader is in the loop, results compared as INTEGER-DECODE-FLOAT
against SBCL) is 3000/3000 on the soft image, the hard image and x64.  SBCL's own
reader misrounds some subnormals (`1e-39`, `-2.5d-310`, `1.4e-45` -> 0.0); modus is
right there, so check a disagreement exactly before believing SBCL.

### Soft-float i386 (Pentium / PII / PIII, 486, 386): `MODUS_I386_SOFT_FLOAT=1`

The SAME lowering as 68k (`build-i386-cli.lisp` sets `*CLI-SOFT-FLOAT*`; the i386
translator records any float opcode that still arrives, `fcmp` included, as a gap
and INT3s).  Why it matters on x86: the hard image's floats are **SSE2**, i.e.
Pentium 4+, so the soft image is what runs on a Pentium-class machine, not just
on an FPU-less one.  **QEMU's `-cpu 486`, `pentium` and `pentium2` TRAP SSE2**
(SIGILL; `pentium3` does NOT, it executes them), so this one is tested for real:
the soft image runs under `-cpu 486`, the hard one dies at its first float op with
`ILLEGAL-INSTRUCTION-ERROR`.  x87 still executes on those models (no FPU-less x86
model), so `test/run-i386-fpu-scan.sh` (in_asm, count `f*` / `xmm` mnemonics)
covers it: soft 0.  Under `-cpu 486`: the 3000-op battery 3000/3000 vs SBCL, the
float battery identical to the hard image and x64, alexandria / cl-ppcre /
ieee-floats with probe results identical to the hard image.  A div+sqrt-heavy
interpreted loop costs 2.8x.  Bare-metal i386 is unaffected (it writes CR4, which
a 386/486 does not have, and emits no float code).

### x87 i386 (486DX, Pentium .. Pentium III): `MODUS_I386_FP=x87`

Hardware floats with no SSE2, **bit-exact against SSE2**, at SSE2's speed (a
div+sqrt loop: SSE2 14.1 s, x87 14.0 s, soft-float 40.1 s under qemu).  How
x87 is made exact (translate-i386, `I386-TRANSLATE-X87-FLOAT`):
- the boot stub loads control word `#x027F` -- 53-bit PRECISION, nearest-even,
  exceptions masked.  Linux starts a process at `#x037F` (64-bit), under which
  `1 + (2^-53 + 2^-105)` double-rounds to 1.0 -- that is the canary;
- the x87 still has a 15-bit exponent, so a double-DENORMAL result rounds twice.
  Only `*` and `/` can make one inexactly (a denormal sum of doubles is exact;
  sqrt never lands there), so those scale an operand by 2^-15360 and the result
  by 2^+15360 (FSCALE): the x87's denormal threshold then IS the double's, and
  the one rounding is at the right bit (JVM strictfp's trick);
- float->integer swaps in a round-toward-zero control word around FISTP (FISTTP
  is SSE3); `fcmp` is FUCOMPP + FNSTSW + SAHF (UCOMISD's flags; FUCOMIP is P6).
Tested under `-cpu pentium` (SSE2 traps there): the 3000-op battery 3000/3000,
`test/float-denormal-gen.lisp`'s 2000 denormal * and / 2000/2000, libraries
identical; 0 SSE instructions executed.  **The negative control is a build knob**:
`MODUS_I386_X87_NOSCALE=1` drops the scaling and fails EXACTLY the 17 cases exact
rational arithmetic predicts.  QEMU does model precision control (checked with
the canary under both control words), but it is QEMU, not silicon.  The default
SSE2 image is unchanged: identical code apart from `%CORE-BUILD-ID`.

**FIXED (was open): single-float vectors on 30-bit towers.**  Three defects, the
first found here:
- the lane helpers (`%F32-BITS-REF/-SET-NARROW`, softfloat's lane load/store) read
  bytes with `%U8-REF`, whose bounds check counts the vector's length in LANES, so
  byte 4I+k of lane I >= 1 signalled `(INTEGER 0 3)`.  They use
  `%U8-REF-UNCHECKED` / `%U8-SET-UNCHECKED` (compiler intrinsics, no check) and
  check the LANE index themselves (`%F32-LANE-CHECK`, the compiled check's error);
- they wrote lanes LITTLE-endian while the 68k's native `FMOVE.S` reads them in CPU
  order, so a stored 3.0 read back 2.3e-41.  `%F32-LANE-BYTE` follows
  `+TARGET-BIG-ENDIAN+` (68k and ppc32);
- on EVERY target, `:FP-LANE-STORE` / `:FP-LANE-LOAD` (the unboxed FP-tree paths
  for a declared or `make-array`-inferred single-float vector) had NO bounds check:
  on x64 `(setf (aref v 4) 1.0)` and `(setf (aref v -1) 1.0)` on a 4-lane vector
  silently wrote outside it.  `%LANE-INDEX-CHECK-BEGIN/-END` wrap both now.
  **That check costs 40-50% on a lane-bound loop** (x64, JIT'd saxpy / 3-tap /
  dot over 4096 lanes: main 37/66/19 ms, checked 56/93/29), the same price every
  other checked array path pays.  The opt-out is the standard one, and it now
  WORKS LOCALLY: `(declare (optimize (safety 0)))` in a function body, LET, LET*
  or LOCALLY compiles that form at safety 0 (`%BODY-SAFETY`, compiler.lisp) --
  before, only a global DECLAIM was read, so mill's per-function
  `(optimize (speed 3) (safety 0))` did nothing.  Measured: local safety 0 is
  back at main's speed; the default and an explicit `(safety 1)` still check;
  the declaration does not leak past its form.  The wrappers that bind
  `*COMPILE-SAFETY*` DECLARE it special: the image's own compiler does not
  otherwise know it is, and `check-let-of-unregistered-special` (build-checks)
  failed the UEFI build on exactly that.
And `INTEGER-DECODE-FLOAT` / `DECODE-FLOAT` of a SINGLE returned the boxed double
payload's 53-bit decoding (`7e30` -> `(6217249165672448 50 1)`, SBCL
`(11580529 79 1)`), and `FLOAT-PRECISION` of a subnormal said 24.

Debugging recipe that worked: `qemu-m68k-static -g PORT` + `gdb-multiarch`
(`file` the image first, never `set architecture`), a breakpoint on
`%SIGNAL-TYPE-ERROR`, and a frame walk over A6 (`[fp]` = previous fp, `[fp+4]`
= return address) mapped through `MODUS_SYMMAP`.  The symbol map can be off for
late functions -- confirm an address against its `linkw`.

### Build taxonomy — clean images vs ANSI gate runners

Two kinds of build:

- **Clean images (what ships)** — a plain Modus kernel/REPL/SSH/CLI, no test
  corpus baked in.  These are the shipping artifacts: `build-generic-cli`
  (the `modus` CLI, SBCL-faithful flags + `--load`/`--eval`), `build-x64-repl`,
  `build-x64-ssh`, `build-uefi-repl`, the `build-aarch64-*`/`build-rpi-*`/
  `build-pizero2w-*`/`build-i386-*` images, etc.  (25 of the 29 build scripts.)
- **The conformance gate bakes nothing (2026-10-23).**  `scripts/acceptance-gate.sh
  BASE FIX` builds every image at both refs (`scripts/build-matrix.sh`; a build
  that breaks fails the gate), boots the web image, and runs the upstream
  ansi-test suite (pinned, 21,676 tests) on both refs' plain x64 CLI with
  `scripts/ansi-sweep.sh`, comparing pass sets by test name and re-running lost
  tests to separate flakes.  It also runs two fast DDCs at both refs alongside
  the rest (2026-10-30): the UEFI x64 image (`test/run-uefi-ddc.sh`) and a
  Linux/AArch64 image from the same source (`test/run-aarch64-ddc.sh`, SBCL's
  `test/ddc-aarch64-host.lisp` against `modus-sh --compile-aarch64`).  FIX
  fails if the self-hosted compiler's output differs from SBCL's, unless BASE
  fails too.  Both caught the runtime split's backquote re-homing.  The four corpus-baking runners it replaced
  (`build-x64-linux`, `build-x64`, `build-aarch64-linux`, `build-aarch64-ansi`
  and their `build-ansi-common.lisp`) are retired.
- **The gate stays under half an hour** (user rule, 2026-10-29), so it sweeps
  x64 only.  The other five hosted CLIs (aarch64, i386, arm32, riscv32,
  riscv64) take 1-2 hours each under qemu-user, interpreting everything the
  suite loads, and run in the SECONDARY suite `scripts/allarch-ansi.sh
  [WORKDIR] [ARCH...]`: builds each from this tree, sweeps them in parallel,
  one line per port, exit 0 only if all pass.  Run it before merging anything
  that touches a translator, the runtime or the compiler.  A port moves into
  the gate when a JIT brings its sweep under the budget.  All six CLIs were
  21681/21681 on 2026-10-29 (cee4ad26).  Bare-metal conformance still has no
  runner.

### QEMU AArch64 (virt machine, E1000) — the CL image
```bash
./scripts/run.sh aarch64-cl-repl "(+ 1 2)"     # REPL (build-aarch64.lisp)
./scripts/run.sh aarch64-ssh "(+ 1 2)"         # SSH from boot (cell aarch64/bare/qemu/cl-ssh)
# Threads + the isolated server (sessions on cores 1-3):
MODUS_SSH_ISOLATED=1 MODUS_RPI_THREADS=1 MODUS_NET_BUILD=1 MODUS_SSH_BUILD=1 MODUS_NET_NOAUTO=1 \
  sbcl --dynamic-space-size 12288 --script mvm/build-aarch64.lisp
qemu-system-aarch64 -machine virt -cpu cortex-a57 -smp 4 -m 1024 -nographic -no-reboot \
  -kernel /tmp/modus-aarch64-cl-repl.bin \
  -device 'e1000,netdev=net0,romfile=,rombar=0' -netdev 'user,id=net0,hostfwd=tcp::2222-:22'
# then at the prompt: (run-net-pipeline) (ssh-boot)
```
**There is no second Lisp any more.**  Every bare-metal image runs the CL
stack; the mini-Lisp (`mvm/repl-source.lisp`) images were ported or archived
2026-10-28 — docs/mini-lisp-archive.md maps each one to its replacement and
names the tag (`mini-lisp-final`) that still holds them.

### QEMU RPi 3B / real Pi boards (DWC2 USB host, CDC Ethernet)
```bash
./scripts/run.sh rpi-cl-repl "(+ 1 2)"                 # serial REPL (build-rpi-cl-repl.lisp)
./scripts/run.sh rpi-cl-repl "(progn (modus-int::led-init) (modus-int::led-on))"   # GPIO: net/bcm2835-gpio.lisp
# The board image (U-Boot chainload, USB NIC, HDMI + USB keyboard console, SSH):
MODUS_RPI_THREADS=1 MODUS_NET_BUILD=1 MODUS_SSH_BUILD=1 MODUS_NET_NOAUTO=1 MODUS_RPI_CHAINLOAD=1 \
  sbcl --dynamic-space-size 12288 --script mvm/build-rpi-cl-repl.lisp
```

**ISOLATED SSH ON THE CL IMAGE (`MODUS_SSH_ISOLATED=1`, needs
`MODUS_RPI_THREADS=1` + an SSH build; `net/isolated-cl.lisp`).**  The CL-image
port of `isolated-net.lisp`, on bare-threads instead of the cooperative actor
scheduler: the MAIN thread is the net domain and the only code that touches
the NIC or TCP; each accepted connection gets a worker thread that runs the
whole SSH protocol and crypto; bytes cross only by copy over
`modus:make-channel` (`(:data v)`/`(:close)` to a session, `(:send conn v)`/
`(:eval conn s)`/`(:close conn)` to the net domain).  Commands are EVALUATED in
the net domain, because a worker may not intern or `setq` a global.  Test:
`(ssh-boot)` under `-M raspi3b -device usb-net`, then 4 overlapping sessions
each get their own answer and all exit 0.  Two server-wide words had to become
per-session: SSH-PEER-CLOSED-P's flag (ssh-ipc+0x60458 -> ssh+0x3FC8) and
SSH-MESSAGE-LOOP's "session over" flag (`(conn-ssh 3)`+0x700 -> ssh+0x3FCC) --
with either one shared, the first client to hang up ended every other session.
Still shared, by design: the ephemeral key slot and the line-edit buffer.
`ssh.lisp` now answers CHANNEL_EOF (exit-status 0, EOF, CLOSE): before, every
`echo EXPR | ssh` session on every image held open until the client timed out.

**AND ON QEMU VIRT (2026-10-28): threads, SSH and the isolated server on the
E1000.**  `build-aarch64.lisp` takes `MODUS_SSH_BUILD=1` now (the synchronous
server, as on the PC images: `(run-net-pipeline)` then `(ssh-boot)`), and
`MODUS_RPI_THREADS=1` (+ `MODUS_SSH_ISOLATED=1`) under `-smp 4 -m 1024`.  Two
board facts differ from the Pi and live in `net/bare-threads-virt.lisp`: the
image runs at **EL1** (the Pi's at EL2), so the core stub, register snapshot and
TLB flush name EL1 registers (`test/rpi-smp/virt-*.s`); and a core starts by
**PSCI CPU_ON over HVC** at a PHYSICAL address, MMU off.  The boot side is
`*AARCH64-FIXPOINT-THREADS*`: VA `0x10200000..0x1FFFFFFF` -> DRAM at PA
`+0x50000000` (not `+0x40000000`, which would alias the E1000's identity-mapped
DMA at PA `0x502xxxxx`), BARs at `0x30000000`, L2[64] left DRAM for the GC
bitmaps, the window zeroed with TPIDR_EL0 = 0, and vector entry 4 indexing its
handler slots by TPIDR_EL0 so a worker's fault longjmps to ITS handler-case.
Measured: every `test/rpi-smp/slots.lisp` check passes on virt (STW walks 0
bad under 10 region-0 collections, sibling chains 40/40, sleep 300 ms,
specials/intern on threads).  Each isolated session makes its OWN ephemeral
X25519 key on its own core (`SSH-EPH-BASE`, ssh+0x3F80) instead of the net
domain refreshing one server-wide key after every exchange.  Isolated SSH on
virt: 4 overlapping sessions + 2 sequential, 18 of 18 answered over 3 runs,
~77 s a run including boot.

**`USB-KEEPALIVE` WAS 99.9% OF EVERY CL IMAGE'S CRYPTO but the Pi's.**  ssh.lisp's
stock keepalive (for a USB GADGET whose host would drop the link) is 100 x
(IO-DELAY = 5000 console-register reads + a NIC poll that DROPS what it reads)
per call, 8 calls per X25519 ladder; under QEMU each register read is a trap.
Only the Pi build stubbed it.  virt's X25519 went **27 s -> 32 ms** with the stub
on every SSH build; the PC images' recorded ~50-60 s connections are probably
the same cost (not re-measured).  **OPEN: INTERPRETED code on several threads at
once is ~8x slower each** (an interpreted 3M-add loop: ~190 ms alone, ~1700 ms
with three, on virt and on the Pi image under raspi3b, ~450 runtime-lock
acquisitions); native code scales (20 x X25519: ~300 ms alone and with three).

### Running i386 (hosted Linux/i386 — the REAL CL image)

`mvm/build-i386-cli.lisp` is the hosted Modus CLI on 32 bits, built from the
**same** shared assembly (`mvm/build-cli-common.lisp`) as x64's `./modus` and
the aarch64 CLI: CL bridge, in-image MVM compiler + `mvm-eval`, RTEST,
tar/`install-tarball`, the hosted socket/storage/HTTP layer, the ASDF and
`:GENERA` surfaces, and the SBCL-faithful toplevel (`--eval`/`--load`/
`--script`/`--quit`, `~/.modusrc`, REPL).

```bash
./scripts/run-i386.sh build              # build the image
./scripts/run-i386.sh eval '(+ 1 2)'     # evaluate one form and exit
./scripts/run-i386.sh repl               # interactive REPL on stdin
./scripts/run-i386.sh exec ARGS...       # arbitrary invocation
./scripts/run-ladder-i386.sh <img> <tag> # the 22-library ladder (the gate; test/ladder/)
```

**32-bit ELFs need `qemu-i386-static` — binfmt_misc is NOT registered here, so
running the binary directly does not fail loudly, it silently fails to exec.**
That cost hours once; the run scripts wrap it so it cannot happen again.

Build knobs (env; full list at the top of `mvm/build-i386-cli.lisp`):
`MODUS_I386_OUT` is production; `MODUS_I386_GC=0`, `MODUS_I386_BMP=0`,
`MODUS_I386_VL=<bytes>`, `MODUS_I386_GCSTRESS=<bytes>`,
`MODUS_I386_NO_CHECKED=1` are dev/triage only. `GCSTRESS` makes the collector
recollect at a fixed interval — a copying collector's corruption appears at the
SECOND collection, so this is what makes survival tests cheap.

i386 has a **native Cheney collector** (`i386-emit-gc-trampoline` in
`translate-i386.lisp`), the third arch arm after x64 and aarch64, **on by
default**, with BOTH conservative-root bitmaps (object-start + cons-kind) on;
the boot stub mmaps them because `gc.lisp`'s `%gc-bitmap-init` allocates through
a trap i386 does not implement. It is gated on `*i386-linux-mode*`: bare-metal
i386 has no GC metadata or bitmaps and keeps `int $0x31`.

The arena mmap is `+linux-i386-heap-size+` = two 256 MB semispaces **plus a
16 MB `+linux-i386-gc-guard+`**. That guard is not optional and it is not an
i386 invention — it is x64's `+linux-x64-gc-guard+` (c9c6278), which the i386
port originally omitted. **`:gc-check` tests `VA < VL` BEFORE an allocation
whose size it does not know**, so the alloc that follows a passing check
overshoots VL by up to that object's whole size. In the FIRST semispace the
overshoot lands in the (mapped) second semispace and is harmless (copy_object's
read pointer trails its write pointer by a constant, so a straddling object
still copies correctly); in the SECOND semispace `from_end` sat only
`+linux-i386-heap-alloc-start+` = **512 bytes** below the end of the mapping, so
once a process reached generation 2 any allocation bigger than 512 bytes that
tripped the check ran off the mmap and SIGSEGV'd inside its own initialising
stores. That was ladder defect **B3** — 16 of the 22 libraries. Residual, and
identical on x64: a SINGLE allocation larger than the guard still overruns; the
real cure is a size-aware `:gc-check`, a shared-compiler change.
`boot-linux-aarch64.lisp` still has the un-guarded shape (heap 0x38000000,
midpoint 0x1C000000 → the same 512-byte margin) and is a live suspect there.

**The i386 arch slots** — everything this wrapper is allowed to contain — are
`exit` = syscall 1 (int 0x80 numbering); the i386 file-I/O syscall numbers and
`stat64`/`fstat64` struct offsets; the argv/envp reader, which walks the copy
the boot stub STAGED into the BSS at `0x10009000` rather than the live initial
stack (4-byte slots, and the kernel stack at `0x40800390` is above the 2^30
ceiling a tagged `mem-ref` address can express); and `*cstr-scratch*` /
`*io-buf-addr*`, which must sit in the `0x10004000..0x10009000` BSS window
because every syscall address travels as a tagged fixnum. i386 has no x64-style
JIT (`*JIT-ON*` is x64-only), but it has a **native tier**: `mvm/jit-i386-native.lisp`.
The image carries `translate-i386.lisp`, and a runtime DEFUN is translated at its
first call, `(compile 'f)` at once, and closure-building top-level forms natively.
It is ON by default in the CLI since 2026-11-24 and in the bare i386 images since 2026-12-22
(`MODUS_I386_JIT=0` builds either off); without it `mvm-eval` interprets
all runtime code. Whatever the tier refuses stays
interpreted, with the reason in `*N386-REFUSED*`. The i386 ANSI sweep with it on:
2026-11-23, 21653/21681; **2026-11-24, 21681/21681** (dos386 38d896fa, main merged:
the variable-count ASH guard and the 32-bit collector fix cleared all 28 below).
On 2026-11-23 the 28 lost were 20
`OPEN.*` (the `(unsigned-byte 1)`/`(unsigned-byte 2)` generator gives 0..3),
`MISC.461`/`509`/`569` (integer arithmetic at the fixnum/bignum boundary),
`DEFUN.5`-`7` (a DEFUN in a LET with special/optional defaults calls NIL), and
`TRACE.9` and `DOCUMENTATION.NEW-METHOD.1` (native direct calls bypass TRACE).
On the bare PC image the boot stub maps the code area at `#x12000000` (a
sixteenth of the RAM, 256 KB up to all the VA below the stack, ~103 MB) and
the build overrides `%N386-AREA`.  The tier stays off while the image boots to
be saved (`%N386-ALLOWED-P`, SAVECORE); once a core is being built it runs, and
the saved core carries the code area (header +44, copied back at restore) --
`kiln t420` translates every module before the save (17 MB, 1857 modules).
Hosted riscv64 has the same tier, and native threads, since 2026-12-24 (`mvm/jit-riscv-native.lisp`, docs/riscv64.md).
Hosted riscv32 has the tier too (the same file; `MODUS_RV32_JIT=0` builds without it).
Hosted arm32 has its tier (`mvm/jit-arm32-native.lisp`, docs/arm32.md) by default since 2026-12-25
(`MODUS_ARM32_JIT=0` builds without it; the bare arm32 images still ask for it with `=1`).  Hosted ppc32 too
(`mvm/jit-ppc-native.lisp`; `MODUS_PPC_JIT=0` builds without it, the bare Mac asks with `=1`), and hosted 68k
(`mvm/jit-68k-hosted.lisp`; `MODUS_68K_JIT=0` builds without it; the bare Mac keeps `jit-68k.lisp` +
`jit-68k-native.lisp` and asks with `=1`).  Every hosted CLI has a native tier on by default.  In all the 32-bit and riscv64
tiers a toplevel form whose lambdas capture nothing is interpreted, and its lambdas are translated at their first
calls (`*LAZY-FORMS*`, mvm-eval.lisp).

**THE i386 CL IMAGE USED TO DIE AT ITS FIRST COLLECTION — three defects, all
fixed (2026-09-26).**  Any `--script` of ~1300 toplevel forms (each allocates
~135 KB in mvm-eval, so VA reaches VL at the midpoint), or any collection at all
with an early `MODUS_I386_VL`.  Found with CORE DUMPS read by gdb-multiarch —
ptrace is blocked here, but `ulimit -c unlimited` + `gdb -batch -ex core-file`
needs none.
1. **The arena crossed 2^30.**  It was mapped at `0x30000000`, so the second
   semispace was `0x40000000+`; the MVM's value<->word round trip (SHL 1 / SAR 1)
   turns a pointer at or above 2^30 into another address (`0x4029D319` ->
   `0xC029D319`), and everything ran until the first flip moved live data up.
   The arena is now `0x19000000..0x3A000000` (just above our own stack),
   `MAP_FIXED_NOREPLACE`, with a build-time assert of the invariant.
2. **`%GC-COUNT` is a :u64 read of a raw count** and hands back a TAGGED value:
   count 9 read as "an object at address 0", and `%MEXP-MEMO-SYNC`'s EQL on it
   faulted — every i386 image died at its ninth collection.  `%GC-EPOCH`
   (gc.lisp, `:u32`) is the always-a-fixnum "did a GC happen" reader; use it.
3. **The Cheney scan walked to-space WORD BY WORD**, forwarding bytes inside
   byte vectors — MVM bytecode is one — whenever four of them spelled a tagged
   from-space address with a start bit.  That was the long-open
   `MVM: unknown opcode #xNN at PC N` class whose pair "moved with unrelated
   code".  The walk is typed now: cons-kind bit -> two words; else header ->
   leaf payloads skipped, exactly COUNT slots otherwise.
Evidence: a collect-every-8-MB build (`MODUS_I386_VL=8388608
MODUS_I386_GCSTRESS=8388608`) runs the probe file, `test/word-boundary.lisp`
and a 3000-form script through 257 collections, and an interpreted
cons/string/hash-table stress through 6986 with every value intact; the
default build passes that stress 12 of 12 (6 with ASLR off) where the previous
build failed 12 of 12.

**RETIRED (2026-08 convergence):** `MODUS_I386_LAYER=1..5` and the ~1300-line
baked probe suite (`run-i386.sh test/gc/bulk/chain/argv/probe N`, including the
SHA-256 GC-survival gate that needed `net/crypto.lisp` baked in). A shipping
image bakes no test corpus ("Build taxonomy" above), and that suite is precisely
what kept i386 on its own build lineage — which is why the library ladder and
alexandria's own test suite had never run on 32 bits at all. Recover from git
history at `ba693fa`; the replacement gate is the ladder.

### QEMU i386 — the bare-metal CL image (2026-10-24)

```bash
sbcl --dynamic-space-size 12288 --script mvm/build-i386-cl-repl.lisp   # -> /tmp/modus-i386-cl-repl.bin
qemu-system-i386 -kernel /tmp/modus-i386-cl-repl.bin -m 1024 -display none -serial stdio -no-reboot
MODUS_NET_BUILD=1 ...   # + NE2000: -device ne2k_isa,netdev=n0,iobase=0x300,irq=9 -netdev user,id=n0
```

The real CL stack on bare 32-bit x86, reaching its REPL in about two minutes
under QEMU.  What it took, each a measured boot death first: NIL = `#xDEAD0001`
(paging on, a page mapped for NIL's address); the heap above the runtime's
fixed block at `#x10000000` (it ran across the globals and symbol tables); the
handler-case block above the image (`*I386-BARE-HANDLER-BASE*`); the native
Cheney collector on bare metal (`*I386-BARE-GC*`: the boot stub lays out two
240 MB semispaces, both root bitmaps and region 0's block); RDTSC behind the
clock traps (`*I386-BARE-CLOCK*`); and **function entries OR-3 tagged and
16-byte aligned** (`*I386-FN-TAG-3*` / `*I386-FN-ALIGN*`, the boot stub padding
native byte 0 to a 16-byte boundary).  Without the last, a function whose
address happened to end in 1 was taken for a CONS by funcall dispatch — measured
as `(mapcar (lambda (s) (normalize-name s)) names)` => `(NIL NIL)` and a
TYPE-ERROR in DEFSTRUCT's keyword constructor during `%INSTALL-SB-SHIMS`.
Every one of these is gated so the legacy images below stay byte-identical.

**The NE2000 (`MODUS_NET_BUILD=1`) is `net/ne2000.lisp` + `net/arch-i386-cl.lisp`,
spliced AFTER the driver** (it moves the driver's host buffers out of the
image), run by the same QEMU pipeline as x64.  Measured: DHCP, TCP, a byte-exact
HTTP fetch (FNV-1a matches the file), untar, load, `(sha1:sha1-hex "abc")`
correct.  **No `net/32bit-overrides.lisp`**: it truncates 32-bit quantities to
30 bits for the mini-Lisp; the CL runtime promotes `MEM-REF :U32` reads and
writes to bignums.  **A byte vector's payload is NOT at word+7 on i386** — a
4-byte header puts byte 0 at word−5; `tcp-rx-copy`'s literal 7 put every body
12 bytes late (`%U8-DATA-DELTA` now).  Any `(+ (%val->word v) 7)` is that bug
on 32 bits.

**SSH (`MODUS_SSH_BUILD=1`, `(ssh-boot)` at the REPL) works: a real OpenSSH
client gets `= 3` over curve25519 / Ed25519 / ChaCha20-Poly1305, 3-4 s a
connection since W32 M3b (it was ~60 s; x64: ~50 s).  The boot stub maps the
NIC/SSH state it lives in: a 4 MB net block at `#x04000000` and a 4 MB SSH
block at `#x0C000000`, on machines of 32 MB or more.  Three 32-bit facts it took:**
- **crypto-fast's limbs are FIXNUMS IN THE VECTOR'S SLOTS, not raw u32
  words behind a computed address.**  On 30-bit fixnums the 26x26-bit limb
  products are bignums, so a collection inside `fe-mul` moved the arrays under
  a cached address: every bare-i386 X25519 that saw a collection was wrong.
  Taking each address after the last allocation cut that to 4 in 154 but not
  to zero; with `svref` (declared `simple-vector`, local `(safety 0)`) it is
  0 in 300, one source serves every width, and x64 got faster (1.50 -> 0.99 ms
  per X25519).  The old i386 splice, `crypto-32-fast.lisp`, is deleted
  (docs/w32.md M4).  On the 30-bit towers FE-MUL takes a second body in raw 32-bit words
  (`%IF-W32`, W64 pairs, no allocation): bare-i386 X25519 5-6.5 s -> 73 ms,
  arm32 3.9 s -> 55 ms; x64 compiles the generic body, unchanged
  (docs/w32.md M3b).  (Those were at load ~400: at ~130 both take 13-16 ms.)
  FE-SQ has its own W32 body (55 products, -17% / -30% per squaring on
  i386 / arm32, ~1-6% on an X25519).  A LET that keeps raw words declares them
  `(declare (w32-raw ...))`; the compiler rejects one in any other position,
  and SPLITS one live across a possible GC point into two 16-bit fixnums.
  `test/run-w32-gc-live.sh` is the collector check: safe CLIs answer 15,
  `MODUS_W32_UNSAFE_LIVE=1` ones 11 (docs/w32.md "After M3b").
- **A 32-bit TCP sequence number is a bignum** (>= 2^29), so ip.lisp's
  `(eq their-seq expected)` was false for most of them: `EQL` now.
- `*CLI-ARCH*` was `:AARCH64` for this image (machine-type "aarch64", aarch64's
  layout co-init); `:I386` now.  And a `:U64` store is ONE 32-bit store here,
  so the net/SSH texts' 8-byte-stride zero loops are rewritten for i386.

**Reconnects (fixed 2026-11-22).**  A later connection used to close right
after the client's version line.  The cause was the version wait: 50 polls of
one packet each, with no clock, while the NE2000 ring still held the last
connection's tail (the client's final segments, slirp's retransmits).  The
server gave up with an empty buffer 6 ms before the client's version arrived
(an instrumented build printed 51 polls, 0 bytes, peer open).  i386's SSH waits
now also need wall time on the PIT clock (`%BIND-I386-SSH-SEAMS`,
build-cl-repl-common; ssh-x64-cl.lisp's policy): 10 of 10 back-to-back
connections get `= 3`.

Debugging it: `qemu -s -S` + gdb-multiarch with `hbreak` on an address from
`MODUS_SYMMAP`, walking the EBP chain.  A CONDITIONAL hbreak on a hot function
costs a gdb round trip per hit (a 10x slower boot); instead write a code cave
into free RAM from gdb at the kernel entry (`0x100020` — the multiboot ROM
copies the kernel after reset, so patch there, not at `0xfff0`) and patch the
function to jump to it.

### The modern PC matrix: `scripts/pc-matrix.py` (2026-11-20)

```bash
scripts/pcboot.sh /tmp/pc.img CORE.bin        # a disk that boots modus with no DOS
scripts/pc-matrix.py /tmp/pc.img              # 45 cells, about a minute
scripts/pc-matrix.py /tmp/pc.img 't420' 'bochs-*' --keep    # some; transcripts in /dev/shm
```

The 86Box matrix (`scripts/dos386-86box/`) runs real 1990s BIOSes; nothing emulates a
later machine's own firmware (a T420's Lenovo UEFI + CSM, its chipset, its EC), so this
covers what an emulator can after them.  **QEMU**: i440FX and q35; CPUs n270 Atom, Core 2,
Nehalem .. Sandy Bridge (the T420) .. Ice Lake, Athlon .. EPYC-Milan; SeaBIOS booting off
IDE, AHCI, NVMe, virtio, SCSI and a USB stick on UHCI/EHCI/xHCI; 6 MB .. 8 GB; 4 CPUs --
typed on the PS/2 keyboard (QMP send-key) and read out of VGA text memory, a laptop's own
console.  **Bochs** (2.7): its own models, Pentium II .. Tiger Lake and Ryzen, under its own
BIOS -- typed through its VNC server (key events, so its 8042 model is in the loop), read
on COM1.  Every cell must ANSWER seven forms correctly (bignum, double float, 100 x 10000
conses, a hash table), and reports the RAM, semispace and code pool the stub chose.
**It refuses to report unless a control cell, expecting `(+ 1 2)` to be 4, FAILs on that
form**; a disk with its image zeroed fails every cell (QEMU: the guest resets; Bochs: no
prompt).  Bochs's build here has its debugger compiled in and stops at the first
instruction (`-rc` a file holding `c`); it has no headless display but `rfb`, and no rfb
port option (it takes the first free one from 5900, found with `ss`).

Above 4 GB the stub sees what is below the PCI hole: 2 GB on q35, 3 GB on i440FX (32-bit
paging, no PAE).  What none of this exercises: a real CSM's quirks, SMM, an EC-routed
keyboard and USB legacy emulation -- one boot on the real machine.

### QEMU arm32 (virt) — the bare-metal CL image (2026-10-24)

```bash
sbcl --dynamic-space-size 12288 --script mvm/build-arm32-cl-repl.lisp   # -> /tmp/modus-arm32-cl-repl.bin
qemu-system-arm -M virt,highmem=off -cpu cortex-a15 -m 1024 \
    -kernel /tmp/modus-arm32-cl-repl.bin -display none -serial stdio -no-reboot
```

The real CL stack on bare 32-bit ARM, at its REPL after ~7 minutes of TCG
boot.  Measured: `(+ 1 2)`, `(expt 2 100)`, DEFSTRUCT, `(machine-type)` =>
"armv7l", a working clock (482 s of wall time read as 482028331 us), and 960 MB
of churn through 59 collections with a live 2000-element list intact.

**It runs the HOSTED arm32 address picture, built with the MMU, SIZED TO THE RAM
(2026-12-02).**  QEMU virt has RAM only from `#x40000000` (above the 2^29 a
tagged MEM-REF address can express) and PCIe MMIO across `#x10000000..`, so
`boot/boot-arm32-cl.lisp` maps the image at VA `#x10000` in 1 MB sections and
everything else with 4 KB pages carved from the RAM above the image: the low block
and both semispaces at `#x10000000`, the kind map at `#x1FC00000`, the stack below
`#x0F000000`, NIL's page; the PL011 at VA `#x30000000`.  The RAM size is
`MODUS_ARM32_RAM_MB` if the build names one, else the device tree's `/memory`
node (QEMU's shim passes it in r2); the heap span is what is left less a
sixteenth for the kind map, at most 248 MB (`MODUS_ARM32_MAX_HEAP_MB` lowers it).
The image's word 1 is its own length, patched by the build.  The stub's choices
are at VA `#x1000` (`+ARM32-CL-VARS-VA+`).  Too little RAM says so on the UART
("MODUS: not enough memory", or "heap exhausted ... needs more RAM" from the
collector or a sized allocation check -- one shared routine, not one per site)
and stops; it used to need `-m 1024` and die silently.  Measured with
`MODUS_SHAKE=1 MODUS_SMALL_IMAGE=1` (21.6 MB image, 2.1 MB live after boot):
32 MB boots (20 collections), 28/24 MB run out of heap during boot, 22 MB
cannot place the heap.  The two scratch pages are the hosted CLI's
(`#x10001000` / `#x10002000`, in the low block).

**ARMv5 too: `MODUS_ARM32_BOARD=versatilepb` (2026-12-02).**  The same image
for an ARM926 (`qemu-system-arm -M versatilepb -cpu arm926 -m 256`), the
Alcatel phone's CPU class: the ARMv5 translator (`INSTALL-ARM32-TRANSLATOR`,
software divide, no MOVW/MOVT), soft float (`*CLI-SOFT-FLOAT*`, the 68k's and
i386's `mvm/softfloat.lisp`; a float op reaching the translator is a recorded
UDF gap), ARMv5 page-table bits and barriers, RAM at 0 sized from the ATAGs
QEMU passes, and the clock from an SP804 timer (traps #x0310/#x0311,
`*ARM32-CL-CLOCK*`; the Pi reads its BCM2835 system timer the same way).
Boards are `*ARM32-CL-BOARDS*` in `boot/boot-arm32-cl.lisp`.  The batteries
(floats included) answer identically to the virt/VFP image; the clock matches
wall time.  The checked multiply's SMULL obeys ARMv5's RdHi/RdLo/Rm rule.

**A saved core (`scripts/arm32-core.py IMAGE OUT --board B --mb 20`).**  The
harness boots the image under QEMU with a request word at RAM + `#x1040`
(`-device loader`); just before the REPL it collects into the lower semispace
and stops (`%ARM32-CORE-SAVE`), and the harness reads out the low block, the
OBJECT run `[from_start, VA)` and the CONS run `[VL + margin, from_end)` (arm32
copies objects up, conses down) with their kind bytes, checks boot wrote nothing
into the image, and appends them page-aligned with a trailer ("MCOR").  The stub
MAPS the core's own pages in place -- no copy -- as a STATIC span below two fresh
semispaces at B; the collector walks the span every collection by kind byte
(object / cons / skip) and never copies it; stub variable +40 (VA `#x1028`) says
a core was restored and kernel-main goes straight to the REPL.  Save with the
smallest `--mb` that boots: the gap between the runs costs kind bytes.  Measured
(virt and versatilepb): core 1.97 MB (1.55 MB live), prompt with no boot init,
batteries identical to a cold boot, churn correct at 15 MB through 308
collections; RAM floor 18 -> 15 MB.  The boot-only functions
(`*BOOT-TAIL-LAST*`, 604 KB) are translated last, behind the resident routines
(`ARM32-EMIT-RESIDENT-ROUTINES`, `*ARM32-BOOT-TAIL*` -> `IMAGE.tail`); on a core
boot their whole pages back the semispaces' first part: 14 MB boots.  The translator's
`*ARM32-CL-BARE*` mode (`ARM32-SET-CL-BARE-MODE`) is BARE traps over the HOSTED
layout — globals `#x10000A00`, handler block `#x10000000`, and the native
collector with the hosted geometry — so nothing in the collector or the runtime
needed a bare variant.  Bare clock: CNTVCT >> 16 (#x0310) and CNTFRQ >> 16
(#x0311).

**Gaps, from the build's own census** (`arm32 TRANSLATOR GAPS`): exit, the
three syscall traps, signal-handler install and the four JIT/mmap traps are
hosted-only and become an unhandled SWI on bare metal; nothing in boot or the
REPL reaches them.  **The 32-bit lessons from i386 apply here unchanged before
networking or SSH is added**: a byte vector's payload is at word−5, and TCP sequence
numbers are bignums.

### QEMU x64 / i386 PC images (Multiboot) — SSH over E1000 / NE2000
```bash
./scripts/run.sh x64-cl-repl "(+ 1 2)"     # build-x64-cl-repl.lisp
./scripts/run.sh x64-ssh "(* 6 7)"         # cell x64/bare/qemu/cl-ssh (E1000)
./scripts/run.sh i386-cl-repl "(+ 1 2)"    # build-i386-cl-repl.lisp
./scripts/run.sh i386-ssh "(* 6 7)"        # cell i386/bare/qemu/cl-ssh (NE2000 ISA)
```
The SSH cells are the CL image built with `MODUS_NET_BUILD=1 MODUS_SSH_BUILD=1
MODUS_SSH_AUTOSTART=1`: the net pipeline runs, then the synchronous server
(`*ssh-sync-p*`) serves forever from kernel-main.  x64 draws host-key and
ephemeral randomness from RDRAND (`-cpu max` in run.sh; without it the boot
log says `SSH:WEAK-RNG`).

### UEFI x86-64 (OVMF, for real hardware)
```bash
sbcl --dynamic-space-size 12288 --script mvm/build-uefi-cl-repl.lisp   # the CL image
```

**No SEV-SNP mode here any more.**  The UEFI image is for real hardware and OVMF.  The one
SEV-SNP image is the attested builder (`mvm/build-uefi-builder.lisp`), and it runs only under
our own launch firmware, stage 0 (`scripts/stage0-attested-build.sh`, docs/snp-stage0.md):
its PE file is just the container `snp-stage0-blob.py` cuts the kernel out of.  The OVMF
measured-direct-boot route (`MODUS_UEFI_SNP`, the UKI `.inputs` section, VPSBG) is gone after
a0e9422f; why is in docs/attested-release.md.

The UEFI CL image carries `net/pc-console.lisp`: the REPL on COM1 **and** on the
GOP framebuffer, reading the PS/2 keyboard or COM1, whichever has a character
first (every `write-char-serial` reaches the screen through the compiler's
write-char-serial hook, as on the Pi's HDMI console).  On by default for UEFI,
off in the attested builder's SEV-SNP mode (its guest must not touch the PS/2 ports); `MODUS_PC_CONSOLE=1`
puts it in the multiboot `build-x64-cl-repl` image too (VGA text mode), which is
what `scripts/make-grub-usb.sh` boots.  Font and scancode tables are Lisp data
copied to low RAM at #x1B100.. by `%console-init`, not written by the boot stub.

QEMU launch (requires OVMF + mtools):
```bash
./scripts/run-uefi-repl.sh               # interactive (serial)
./scripts/run-uefi-repl.sh "(+ 1 2)"     # eval expression
```

Bootable USB for real hardware (ThinkPad T420 etc.):
```bash
./scripts/make-uefi-usb.sh               # create /tmp/modus-usb.img
sudo dd if=/tmp/modus-usb.img of=/dev/sdX bs=1M status=progress  # write to USB
```

### Bare x64: the runtime JIT, saved cores on UEFI, the clock (2026-11-25)

**The runtime JIT runs on bare x64** with `MODUS_X64_JIT=1` (opt-in): trap `#x0531`'s bare
arm bump-allocates exec pages from `[#x30000000, #x38000000)` (bump word `0x10000FB8`,
reset to the base when out of range; RAM is not zeroed), and the build sets the host-side
`*X64-JIT-CONSTVEC-P*` so the image's collector roots the constant vector -- without it the
in-image co-init's thunk loads dangled at the first collection and every later page was
refused.  Hot DEFUNs promote by count and by time: `fib 25` 10.7 s -> 0.01 s on its second call.

**A clock** (`%PC-TSC-HZ`, the x64 arm of `*CLI-ARCH-OVERRIDE-SOURCE*`): trap `#x0311` answers
0 on bare x64, so the TSC's rate is measured once against PIT channel 2 (Linux's
`pit_calibrate_tsc`; 0 if no PIT answers within ~5 s of TSC).  `GET-INTERNAL-REAL-TIME`,
`%IRT-NS`, `%SLEEP-MS`, and `GET-UNIVERSAL-TIME` / `SET-UNIVERSAL-TIME` (seconds since boot
plus an offset, the boards' shape) run on it.  Not under SEV-SNP (no legacy ports there).

**Saved cores boot from the ESP.**  `SAVE-AND-DIE` writes a RAM-range core at `0x20000000`;
`scripts/uefi-core.py EFI OUT` (CORE_FORMS) builds one under OVMF and reads it out over QMP,
and `scripts/uefi-disk.sh EFI CORE OUT [SECTORS]` writes a GPT disk whose ESP holds
`\EFI\BOOT\BOOTX64.EFI` and `\CORE.BIN`.  The stub reads `\CORE.BIN` before
ExitBootServices (LoadedImage -> SimpleFileSystem -> Open -> AllocatePages(AllocateAddress)
-> Read), falling back to any pages below 4 GB and a move after ExitBootServices; its record
(last step, EFI status, size, source) is printed under the banner and, on GOP, drawn as
blocks a webcam can read.  Three things this took, each a dead core first:
- **The core geometry seams read the raw GC words** (`%GC-READ64`), as hosted x64's do: the
  shared `mem-ref :u64` defaults halved them and a core claimed its heap began at `#x08000800`.
- **`%CORE-READ-ALL` is contiguous here.**  The Pi's follows a split core through a descriptor
  at `0x111F1F20`, which on this layout is INSIDE THE HEAP: any core with more than ~18 MB of
  heap read its later slices from the wrong place and ran bytecode as code.  Found by a QEMU
  gdbstub watchpoint on the arena word (`gdb-multiarch`, no ptrace needed).
- **The JIT arena's RAM is wherever the firmware has it** (`EMIT-UEFI-ARENA-ALLOC` /
  `-REMAP`): before ExitBootServices the stub claims 2 MB pages one at a time
  (AllocateAddress, from below 4 GB down to `0x20000000` + the core's size, never from physical
  `[#x30000000, #x38000000)`), and once its identity map is built points the arena's 64 PDEs at
  them, so every address a core or translator holds is unchanged.  One block would not do: at
  768 MB OVMF's allocations and the 23 MB loaded image leave no 128 MB run above the core.
  Pages it could not claim stay identity-mapped; no remap if the stub's code or stack is in the
  arena's range.  The count is at `#x1B0D8` (`jit pages` under the banner), and
  `%CORE-PRE-RESTORE` tests every arena page before restoring.
- **1024 handler frames** at `0x0FD00000` (`X64-BARE-HSTACK-BASE`, translate-x64; SNP keeps 64
  at `0x10000408`): 64 could not hold a library install's nesting (peak measured: 91).

A network-only x64 image (no SSH) now has `E1000-STATE-BASE` (only the SSH map had it), and
the mutex arena (`0x50000..0x58000`, zeroed by boot-x64 every boot).  Bare x64 has **no
generational GC** (the barrier is emitted in Linux mode only).  `kiln t420 --x64` builds the
T420 desk this way (vessel `src/t420-x64.lisp`).

### Hosted Windows x86-64 (`modus.exe`) — docs/win64.md
```bash
sbcl --dynamic-space-size 4096 --script mvm/build-win64-cli.lisp   # -> modus.exe (PE32+)
WINE_RUN=wine64 test/win64/run-wine.sh modus.exe                    # under Wine
test/win64/run-vm.sh win2022.qcow2 modus.exe                        # real Windows (KVM)
```
The same image as `./modus`, built by `build-generic-cli.lisp` with `*CLI-WIN64*` (every
difference is guarded by it; with it off the Linux image is byte-identical).  Linux syscalls go
through a shim in the boot stub (`boot/boot-win64.lisp`) to kernel32.  REPL, collector and JIT
work, and so do files, IPv4 sockets, native threads, fault recovery and cores; the glass desk runs.
`test/win64/run-vm.sh` runs the same checks in a real Windows Server 2022 guest (KVM).  **The window
and per-CPU bases are TEB TLS slots, not FS/GS** (a user FS base is lost at a context switch on real
Windows; Wine keeps it): with `*X64-WIN-TLS*`, every FS/GS-prefixed access the translator emits is
captured and rewritten by `EMIT-BYTE` (`MODUS.ASM:%SEG-BEGIN`).  A hand-counted byte distance across
such an access must be measured (`X64-TLS-INSN-LENGTH`).  **The boot stub is assembled at emit time**: an
early copy baked the default allocation limit and the collector never ran.  **WinRT is
callable** (`net/win32-winrt.lisp`; slots and IIDs generated from Windows' metadata by
`scripts/gen-winrt-ids.py`, event handlers are native COM objects that ring events), and on it
`net/win32-ble.lisp`, a Bluetooth LE mesh radio in `Bluetooth.swift`'s shape (`W32-BLE-START` /
`-POLL` / `-SEND` / `-STOP`) for chirp.  Any other Windows function is `W32-CALL` (`net/win32-api.lisp`: by name, UTF-16
strings, out cells, structs, floats, COM, recording callbacks; `test/win64/win32-api.lisp`).
natrium's entropy there is `%MODUS-HARDWARE-ENTROPY`
(BCryptGenRandom, `net/win32-entropy.lisp`).

### Pi Zero 2 W (real hardware)
The Zero runs the same board image as above (USB host + a USB NIC, HDMI
console).  The USB-**gadget** SSH image (`net/dwc2-device.lisp`, CDC-ECM over
the OTG port) and the UART bootloader were mini-Lisp images and are ARCHIVED,
not ported — both need the physical board; docs/mini-lisp-archive.md says how
to bring them back.

## Reading an image instead of its build scripts (2026-10-31)

- **`(modus:image-configuration)`** prints what an image is: machine and features;
  the build script, target and source commit; every `MODUS_*` variable the build
  READ with the value it got (unset ones listed as defaults); the emission flags in
  `lib/image-config.lisp`'s `*IMAGE-CONFIGURATION-FLAGS*` for its architecture; and
  live sections (`%CONFIGURATION-SECTIONS` in `lib/configuration.lisp`: the log, the
  I/O core).  `:data t` returns the plist.  The build host records knobs by wrapping
  `posix-getenv` (so a new knob appears without being listed) and writes the record
  into the SOURCE as a placeholder that the host's `build-image` wrapper fills in at
  compile time -- after the script has set its flags -- and the UEFI DDC's dump fills
  in first, so both compilers see one text.  `MODUS_SOURCE_COMMIT` pins the commit
  field (`build-matrix.sh` does, for byte-identity pairs).  Add a flag that decides
  emission to that list; add a subsystem's status function to the sections list.
- **`(modus:kmsg level "TAG" "text")` / `(modus:kmsg-event level "TAG" a b c)` /
  `(modus:kmsg-dump)`** (`lib/bare-log.lisp`, every bare CL image): a ring per
  core, appends that never allocate or lock (safe on the I/O core and in fault
  paths).  On the Pi it is in Device RAM a reset does not clear:
  `(modus:kmsg-dump :boot :previous)` reads the boot that hung.  `kmsg-echo-level`
  mirrors to the console.  Prefer it to serial prints in anything that runs off
  the main thread.

## Running programs on hosted AArch64: Linux and the macOS CLI (2026-12-01)

`UIOP:RUN-PROGRAM` / `LAUNCH-PROGRAM` / `WAIT-PROCESS` and `SB-EXT:RUN-PROGRAM` were
x86-64-only (`net/hosted-process.lisp`).  The hosted AArch64 CLI bakes that file too now,
plus `net/hosted-process-a64.lisp` (the calls whose AArch64 form has another shape),
`net/hosted-process-darwin.lisp` (macOS: Darwin's own process calls) and
`net/hosted-posix-a64.lisp` (the `%SBS-*` SB-POSIX / UIOP floor).  kiln's `bin/test` passes
with the macOS CLI as `LISP`.  Details: docs/macos-hosting.md, "Running programs".

- **The AArch64 syscall remap no longer chains.**  Every entry of
  `*AARCH64-LINUX-SYSCALL-REMAP*` compares the ORIGINAL number (kept in x17), so the order
  of entries does not matter; it used to be a sequential CMP/CSEL where an entry whose FROM
  was an earlier entry's TO re-mapped it, and the process calls could not all be ordered.
  A call whose AArch64 form takes other arguments is written in its x86-64 `*AT` form
  (openat 257, faccessat 269, newfstatat 262, unlinkat 263, ppoll 271), which has the
  AArch64 shape.  NEVER pass an AArch64 number to SYSCALL3/6: if it equals an x86-64 number
  in the table it is remapped -- `%SYS-RMDIR` passed AArch64's unlinkat 35, x86-64's
  nanosleep, and rmdir slept on every AArch64 image (fixed: 263).
- **A native Darwin call is SYSCALL6 with `#x2000000 + N`** (Darwin images only; the trap
  makes it `SVC #0x80` and returns -errno).  Its fork never returns in the child: the child
  runs a syscall program from registers (a worker's stack is MAP_SHARED, and Darwin has no
  usable vfork).  The image `minherit`s its own code before forking, because the host maps
  it VM_INHERIT_NONE.
- **x86-64 is unchanged**: `scripts/fndiff.py` 8610 / 8611 functions identical, the one
  difference being `%IMAGE-BUILD-CONFIGURATION` (the recorded output paths of the two builds).
  hosted-process.lisp gained only a `(declaim (overridable ...))`, which emits nothing.
- **Bare-metal AArch64 images change only in the translator they bake for their JIT**
  (rpi-cl-repl: with B/BL/ADR/ADRP/MOVZ/MOVK/LDR-literal immediates masked, 7664 of 7668
  functions identical; the rest are TRANSLATE-MVM-INSN, the remap table's initialiser, two
  generated name-table fillers, and the two new emitters).  Their own syscalls are emitted
  as before: the remap and the Darwin call are hosted-only.
- **pty support is Linux-only**; on macOS `:pty` signals an error.
- **Linux AArch64 RUNS, in Apple's `container` on the Mac** (a Debian arm64 VM, 2026-12-01):
  the process checks pass (echo, exit codes, `:directory`, stderr, `2>&1`, 1 MB on both pipes,
  launch / wait / terminate, chdir seen by the child, SIGPIPE, 100 spawns, 4 threads x 25),
  and so does kiln's `bin/test` with `LISP` set to the Linux image.  Give the container
  memory (`container run -m 8G ...`): at its 1 GB default, several modus processes at once
  are killed (137).  pty is still unrun there.

## Tagged Value System

All values are tagged 64-bit words with fixnum-shift=1:
- **Fixnum** (tag xxx0): value << 1, 63-bit integers
- **Cons** (tag 0001): pointer to car/cdr pair, 16-byte aligned
- **Object** (tag 1001): pointer to header + data
- **Immediate** (tag 0101): characters, nil, booleans
- **Forward** (tag 1111): GC forwarding pointer

Object header: `[subtag:8][unused:7][element-count:49]`
Key subtags: string=#x10, symbol=#x50, keyword=#x53, closure=#x52, array=#x32, hash-table=#x41

Keywords (`:foo`) are subtag #x53 — distinct from #x50 symbols so KEYWORDP
can identify them without a per-symbol package slot.  SYMBOLP accepts both
#x50 and #x53; KEYWORDP only #x53; SYMBOL-PACKAGE returns the KEYWORD package
for #x53 objects.  How a `:foo` LITERAL is compiled depends on the build:

- **CLI and ANSI builds (`*static-keywords-p*`, docs/static-literals.md phase
  1):** each distinct keyword is a STATIC object in the image constant pool
  (header `#x153`, slot 0 = tagged name hash — no heap pointer, so the
  collector never moves or scans it) loaded with one `:li-const`.  The
  compiler also generates `%SEED-STATIC-KEYWORDS`, which boot calls right
  after `init-keyword-table`; it registers every static keyword in the
  keyword table at #x10000148 so `%INTERN-KEYWORD` (reader, INTERN, runtime
  compile) returns the same object.  A heap copy already in the table when
  seeding runs is reported loudly — it would break EQ.
- **Every other build:** `(li v0 hash; call %INTERN-KEYWORD)` per evaluation,
  resolving to the same heap object via the keyword table.

A quoted INTERNED symbol (`'foo`) in CLI and ANSI builds
(`*static-symbols-p*`, phase 2) compiles to one call,
`%STATIC-SYMBOL-REF idx name-hash pkg-hash`, which loads slot `idx` of the
vector rooted at **#x10000FB0** (a root in EVERY collector, restored in place
by save-image) and fills it once through `%INTERN-SYMBOL-PKG`.  The fill
caches only a symbol whose NAME resolves: cl-packages' INTERN replaces an
early-boot name-less occupant of the symbol table, and a cached placeholder
split CL:LIST in two (`(subtypep 'null 'list)` => NIL).  Hand-emit calls like
this one; `compile-form` on a template bloated the image 50%.
`test/static-symbols.lisp` audits the whole vector.

Reader's `(intern name (find-package "KEYWORD"))` is unified with
compile-keyword: it also routes through %INTERN-KEYWORD and returns the
**same** #x53 object the literal `:foo` in source resolved to.  Round-trip
eq holds: `(eq (read-from-string ":FOO") :foo)` is T.  Regression tests
9701–9706 in `run-clos-diag-tests` lock in the contract.

### mem-ref Semantics (MVM)
- `:u8`, `:u32` loads → result is **tagged** (SHL 1); stores → value is **untagged** (SHR 1)
- `:u64` loads/stores → **raw** bits, no shift
- Address operand is always **untagged** (SHR 1)

### Object Layout
Objects have 8-byte header + 8-byte padding + data. Data starts at raw+16 (not raw+8).
OBJ-REF/OBJ-SET offset formula: `idx*8 + 7` (accounts for tag 9 and 16-byte header).

### String element access (CONFORMANT as of e159986, 2026-06-14)
Strings store char CODES in their slots, but PUBLIC `aref`/`elt`/`row-major-aref`/
`char`/`schar` on a string return a **CHARACTER** (`(aref "abc" 0)` → `#\a`, not 97),
and `(setf (aref s i) ch)` accepts a CHARACTER and stores its code. This is CL-
conformant. Internal code that needs the raw CODE must use `%prim-aref`/`%prim-aset`
(NOT public `aref`). compile-aref wraps string reads in `code-char` (gated by
`%prim-stringp`/`%wrapper-stringp`); compile-aset coerces char→code for string dests.
WARNING: compiled `(code-char X)` is a raw shift-and-tag primop with NO `characterp`
guard — calling it on an already-character double-encodes (garbage). So never
`code-char` a value already read via public `aref`.

### CL Symbol Layout
CL symbols: `(cons *sym-tag* #<array [hash, package, name]>)` where *sym-tag* = 123456789.
`%cl-sym-p` checks `(eql (car x) *sym-tag*)`. Package is array slot 1. Name is slot 2.
See `mvm/cl-packages.lisp` for all accessors.

### CL Package Layout
Packages: `(cons *pkg-tag* #<array-7 [name, nicknames, internal, external, use-list, used-by, shadowing]>)`.

## x86-64 Memory Layout (bare metal)

The kernel image loads at 0x100000 (1MB). Memory regions must not overlap:
- **0x100000**: Kernel image (native code + bytecode + fn table + metadata)
- **0x500000**: Metadata (64 bytes, at image offset 0x400000)
- **0x504000**: Page tables (16KB, identity map for 1GB)
- **0x600000**: Global variable store (alist head pointer, 8 bytes)
- **0x800000**: Stack top (grows downward)
- **0x10000000**: Heap start (R12 alloc pointer)
- **0x1E000000**: Heap limit (R14)

## Linux x64 Memory Layout

ELF loads at 0x400000. Heap via mmap (hint 0x10000000, kernel may place elsewhere).
- **0x400000**: ELF image (code + data)
- **0x400078**: Entry point (boot stub)
- **0x10000040-0x10000068**: GC metadata (BSS, part of ELF LOAD segment)
- **0x10000080**: Global variable alist (BSS)
- **0x10000088**: Symbol intern table (BSS)
- **0x10000090**: MV-count + MV-values (BSS)
- **mmap result**: Heap (R12=alloc ptr, R14=limit)

**Important**: The mmap hint 0x10000000 is NOT honored — Linux typically maps at 0x7fff...
The BSS at 0x10000000 is part of the ELF's LOAD segment (p_memsz >> p_filesz).
GC metadata stores mmap-relative addresses at BSS locations. The GC trampoline reads
these at collection time.

## Garbage Collector

Cheney semi-space copying collector, two semispaces within the mmap'd heap.

### Hosted x64 sizes its heap AT STARTUP: `--dynamic-space-size` (2026-11-24)

`./modus --dynamic-space-size 8GB` (MB by default, or KB / MB / GB, as SBCL takes it):
semispaces of N/2, rounded down to 1 MB, kept within 32 MB .. 24 GB each (the heap at
`0x2000000000`, the JIT arena at `0x3000000000`).  No flag: the build's
`MODUS_X64_MIDPOINT` default, 896 MB semispaces.  `EMIT-LINUX-X64-CHOOSE-HEAP`
(boot-linux-x64.lisp) parses argv before the heap is mapped and lays the heap out with
`X64-HEAP-LAYOUT`'s arithmetic, storing three words the heap tail reads: `0x10000F88`
midpoint, `0x10000F90` data size, `0x10000F98` the cons-kind bitmap's offset from the
start bitmap.  **Nothing compiled depends on the heap size**: the translator adds the kind
offset from `0x10000F98` (`EMIT-X64-ADD-KIND-DELTA`); bare x64 stores its fixed values there.
**`modus.exe` takes the flag too** (2026-11-25): the Windows stub finds it in
`GetCommandLineA`'s string and runs the same parser and layout
(`X64-CHOOSE-HEAP-ITEMS`, shared with the Linux chooser, whose bytes are unchanged);
before, it committed a fixed 896 MB pair and the Windows builder ran out building the
Darwin image.  A saved core restores only under the size it was saved with.
- **The lock arena has its own room past the second semispace's guard**
  (`*X64-LOCK-ARENA-ROOM*`, 64 MB of address space), and as many bytes as it holds stay
  FREE above each of region 0's semispaces (`%RT-ARENA-SLACK`): an evacuating collection
  copies region 0 and the arena into one semispace and looks for its end only when all is
  copied.  Whoever shrinks region 0 keeps those bytes next to it (`%AR-CARVE`), and takes
  the limit `%GC-REGION-SHRINK` sets, which leaves the guard band
  (test/hosted-arena-room.lisp).
- **The stub's length is measured before a build script finishes setting it up**
  (`*X64-NATIVE-CODE-OFFSET*`, build-generic-cli): a stub whose length depends on a
  later setting moves every function entry.  A branch 8 bytes longer made every function
  word end `#xB`, the runtime JIT's tag-3 test took half the kernel for not native, and
  `(make-hash-table :test #'equal)` in a DEFUN made an EQL table -- with ANSI still at
  21681/21681.  build-generic-cli now fails if the stub's length changed.
- **A sized check (`:gc-check-n` / `:gc-check-r`) re-tests after collecting** and calls the
  unit's exhausted routine (`translate-state-exhausted-label`) when the allocation still
  does not fit: "heap exhausted -- an allocation does not fit", exit 137.  It used to go
  ahead, run past the limit into memory the next collection copies over, and corrupt the
  heap silently (the builder building the Darwin CLI in 896 MB).  Hosted only.
- Small heaps: threads fault with 256 MB semispaces (hosted-stw, hosted-many-regions),
  as they did before this, when such a heap took a build-time MODUS_X64_MIDPOINT.

- **GC check**: `CMP R12, R14; JB skip; CALL gc_trampoline` after every allocation
- **Roots**: stack scan (RSP to stack_base) + globals alist + symbol table
- **Copy**: cons cells (16 bytes manual) + objects (REP MOVSQ, size from header)
- **Forwarding**: tag 0xF in from-space, Cheney scan in to-space
- **Init**: lazy — metadata computed from heap_base on first trigger

`scan_word` saves/restores RDX (stack_base) around copy_object calls.

### Generational GC (aarch64 + hosted x64, 2026-10-29) — docs/generational-gc.md

Region 0 on aarch64 and on hosted x86-64 (`./modus`) can be split into an OLD
space plus a young semispace pair.  **Off until something calls `(gc-tenure)`**:
an image that never does behaves exactly as before, apart from the barrier's cost
per heap store (aarch64: 2 instructions; x64: an inline mark, see below).

- **`(gc-tenure)`** turns region 0's survivors into the old space
  (`#x10000CC0/CC8` = old_lo/old_hi, stored <<1).  The old space is SCANNED, never
  copied.  Tenure must write the region's SIZE field, because the collector's swap
  never does.
- **The card table + write barrier.**  Every `setcar`/`setcdr`/`obj-set`/`aset` and
  word `bulk-move`/`bulk-fill` ends in `ADR x9; B entry`, which branches to one
  image-wide subroutine (the JIT gets its own copy).  A minor collection scans
  dirty 512-byte cards only, starting each one at its crossing object.  The words
  are at `#x10000CE0..CF8`, and the vector's root is at `#x10000D88`.  **Raw
  stores ((setf mem-ref), %gc-write64) are NOT barriered.**  `%gc-card-audit`
  finds one that matters.
- **Promotion and the major collection.**  An object below the previous
  collection's survivor mark is promoted into the old area.  A major is
  promote-all, then copy old into young, then re-tenure: two ordinary
  collections driven by a state word in the card vector's meta.  It is requested
  automatically when the old area's room < max(reserve, 2 x survivors).
  `gc-major`, `gc-untenure`, `gc-gen-reserve`, `gc-gen-report` -- these five and
  `gc-tenure` are exported from MODUS (as SB-EXT exports GC), so CL-USER calls
  them bare; the `%gc-*` oracles are `modus-int::`.  **save-image
  untenures first**, so a saved core is single-range.
- **Oracles, each with a control:** `%gc-old-audit` (a TYPED walk of the old
  space; a word count sees leaf payload and lies), `%gc-card-audit`, and
  `test/gc-tenure.lisp` (21 checks; `*gen-control*` `:walk` / `:barrier` must
  FAIL), `test/gc-major-threads.lisp` (40 majors under two interning threads).
- **Two layout rules learned on the board:** promotion and a major's copy stop at the
  meta's CEILING (+72), the lowest I/O staging page (`*CSTR-SCRATCH*` 0x0FE00000) inside
  region 0's span; and **region 0 cannot be carved after tenure** (`%gc-region-shrink`
  errors), so the board tenures after its threads carve the lock arena.
- **The board tenures at boot** (kiln `kz-gen-gc-start`; card arg `GC=plain` skips it): a
  drag's GC pause went from 242 ms (4.9%) to 5-12 ms (0.0%).  Majors (~285 ms) are rare.
- **x64 (`build-generic-cli`) is the same design, words and state machine**, in
  `translate-x64.lisp` ("GENERATIONAL GC").  The barrier is INLINE at each
  store site: slot address, `sub`/`shr`/`cmp` against the area and the card
  COUNT, `jae`, then the byte store.  **The card count is the switch** (0 = off),
  so it must never be non-zero while the card base is 0: `%gc-cards-build` writes
  it last, the collector zeroes it with the base.  The generated boot-table
  fillers (`%INIT-SYM-NAME-AUTO-N`, `%INIT-SFT-AUTO-N`) get no barrier
  (`x64-barrier-exempt-fn-p`; +9 MB otherwise).  Cost: +4.0 MB native (+8%),
  +2-4% CPU on library loads, 1.2x on a loop that only stores (a call per site
  was 1.8x and +7.4 MB).  Collector registers for a region-0 collection: R12 = old
  bump, R14 = survivor mark, meta+80 = promotion bound; the bitmap clears move
  BEFORE the swap (tenure and the major steps change what the swap installs).
  `MODUS_X64_GEN=0` builds without it: same code as before modulo relocation.
  The JIT co-init must agree (`*x64-gen-gc*`), or a JIT page's stores skip the cards.
- **A slot naming a LOCK-ARENA object is young** (x64 and aarch64).  A
  threaded STW collection evacuates the arena only when the runtime lock is free,
  so arena pointers can outlive a collection.  Three rules follow: the card scan
  keeps such a card dirty; a major that did not evacuate leaves every card dirty,
  not clean; and in a major's phase 2 a forward that lands in the from-space (a
  phase-1 promotion) is chased.  Without them,
  `gc-major-threads` showed young pointers on clean cards in 1 run in 4 when audited
  after every major, and a TYPE-ERROR in 1 in 75.  The refresh after a park, safe
  trap or blocking syscall compares region 0's collection COUNT (`fs:0x10005010`),
  not R12's range: after two flips a stale R12 is back in from-space (x64 and
  hosted aarch64; the bare-metal board keeps the range test).
- **x64: a gap as big as the lock arena lies between the young halves** (meta+88, 0
  without an arena), because a collection empties the arena into one of them and compares
  with its end only when all is copied.  A major keeps the area's size, the halves' and
  the gap.  Survivors over half a young half are promoted at once by a second pass (state
  + 8), also with `:promote nil` (test/gc-tenure-arena.lisp).
- **AArch64: no gap and no second pass.**  It compares on every copy, so a collection of a
  tenured region 0 gets half of the young half as to-space, and what does not fit goes to the
  old area at once, whatever its age; the other half of the half only when that is full
  (`EMIT-AARCH64-YOUNG-FULL`).  A major keeps the area's size and the halves'.
- **i386, riscv, arm32: not ported.**  `gc-tenure` refuses loudly there.
- **Tenure without cards (`:cards nil`)** still makes the card vector, so it is old,
  and `gc-untenure` switches the cards on before its major (`*gc-cards-pending*`).

### Per-region GC, stage 1: the metadata block is a REGION CONTROL BLOCK

The GC metadata is no longer global.  `mvm/compiler.lisp` owns the layout:
eight `+GC-OFF-*+` OFFSETS (from/to/size/stack_base/count/saved sp+alloc+limit)
into a 64-byte block, `+GC-REGION-0-BASE+` = `0x10000040`, and
`+GC-REGION-ADDR+` = `0x10000F08`, one word holding the ACTIVE block's raw
address.  `+GC-FROM-START-ADDR+` and friends still exist with their old values;
they now spell "region 0's block, field F", so **no boot descriptor changed**.

**ZERO MEANS REGION 0.** Nothing writes `0x10000F08` until something creates a
second region, so BSS zero-fill (Linux) and unwritten-metadata-reads-as-zero
(bare metal, the same assumption `%gc-bitmap-base` already degrades on) both
answer "region 0".  A single-region image behaves exactly as before.

Region-aware readers: `mvm/gc.lisp` (all field access is `(+ (%gc-region) OFF)`)
and translate-x64's `emit-gc-trampoline` (`emit-load-gc-region` → `[reg+OFF]`).
**NOT region-aware, and commented as such**: translate-aarch64's GC shim,
translate-i386's collector, and translate-x64's page/pinning collector — they
read region 0 unconditionally, which is correct until those targets create a
second region.  Porting is the same edit: load the base once, index off it.

API in `gc.lisp`: `%gc-region-init` (write a block anywhere the caller owns —
BSS, a carved guard band, or an actor struct), `%gc-region-enter` (park the
mutator's alloc ptr/limit in the region you leave, load the one you enter —
exactly `actors.lisp`'s x24/x25 context switch), `%gc-region-shrink`,
`%gc-collect-here` (pull the limit to the pointer so the next `:gc-check`
trips — the real collector, not a side door).  `%gc-meta-scale` DERIVES whether
this target stores metadata raw (x64) or SHL'd (aarch64/i386) by asking which
reading brackets the alloc pointer, so there is no per-target knob.

Soundness is `net/actors.lisp`'s: each actor has a private alloc ptr/limit and
messages are term-serialized, so no actor holds a pointer into another's
region.  **Stage 1 does not enforce that** — a pointer stored from region A
into region B dangles when B is collected.

Acceptance: `./modus --script test/region-gc.lisp` — carves two 16 MB regions
off the top of region 0's semispaces, collects ONE, and checks the other two
are bit-for-bit unchanged (23 checks).  Note the ordinary 200k-allocation
stress collects **zero** times on an 896 MB semispace (measured); use
`%gc-collect-here` or `MODUS_GC_R14` if you mean to exercise the collector.

### Per-region GC, stage 2: the ROOT SET is a property of the region

The collector's stack scan is `[root_sp, stack_base)` and **both ends are
fields of the region being collected** (`+GC-OFF-SAVED-SP+` / `+GC-OFF-STACK-
BASE+`).  Collecting region N examines N's roots and nothing else — no global
stack base, no other region's window.

**`root_sp == 0` MEANS "THIS REGION'S ACTOR IS RUNNING"**, the same zero-is-the-
historic-answer trick stage 1 used, so nothing needed initialising anywhere:

| state | root window low end | who writes it |
|---|---|---|
| running | the LIVE SP at collector entry (x64: RBP, below all twelve pushed registers, so the register file is in the window; aarch64: its shim writes the same value into the field) | the collector entry point |
| parked | the SP the context switch recorded on that actor's OWN stack, where the switch also spilled its registers | `%gc-region-park` |

The two writers can never be live at once — a region is either running or
parked.  `translate-x64`'s trampoline branches on `saved_sp = 0` because it has
RBP in hand and no shim; the Lisp `%gc-collect` just reads the field, which is
correct in both cases.  A parked window is size-capped at
`+GC-MAX-PARKED-WINDOW+` (16 MB) since that low end came from memory rather
than a register; over the cap the window collapses to EMPTY rather than walking
unmapped pages.

New API in `gc.lisp`: `%gc-region-park` (rcb sp), `%gc-region-unpark`,
`%gc-region-parked-p`, `%gc-region-switch` (rcb sp) — park the region you leave
*and* its roots, enter and un-park the one you arrive in.  **The SP is an
ARGUMENT** because no MVM primitive yields the stack pointer as a value on every
target (`:save-ctx` is not implemented on x64 at all); the value already exists
where it is needed, since `actors.lisp`'s `yield` has just written the outgoing
actor's SP to its struct at `+0x08`.  Nothing in `net/actors.lisp` owns a region
yet (all actors bump-allocate inside region 0), so nothing calls it outside the
tests — wiring that up is stage 3.

**NOT partitioned, and it is the one root set stage 2 does not split**:
`%gc-scan-globals` / the trampoline's globals block (globals alist, symbol +
keyword + package intern tables, MV extras).  Any region's actor can store its
own object into a global, so every region scans them; it is a no-op for
anything that does not point into the region being collected, hence
conservative-safe, but it is not per-region.

**The soundness assumption, stated because stage 2 rests on it**: per-region
collection is correct only because no actor can hold a pointer into another
actor's region (`net/actors.lisp` term-serializes every message — copied, never
shared).  **The collector does NOT enforce that and there is no write barrier**;
a pointer stored from region A into region B dangles silently when B is
collected.  `%gc-count-foreign-refs (start end other-start other-size)` is the
debug-mode audit — exact, non-allocating, works in either direction — and
`test/region-gc-roots.lisp` runs it both ways over the real heaps after a real
collection, plus once as a positive control on a span known to hold exactly one
such pointer.  The collector never calls it (it is an O(heap) sweep).

Acceptance: `./modus --script test/region-gc-roots.lisp` (32 checks).  Two
identical chains in region 1: A rooted ONLY from the parked window, B rooted
ONLY from the live stack (which belongs to region 0's actor).  Collect region 1
twice while parked — A survives, B does not; live bytes `16*N+16`, and `32*N+16`
if the live stack had been scanned too.  Then the **negative control in the same
binary**: un-park it, and every expectation inverts (chain C on the live stack
survives, the parked slot is never even rewritten).

`./modus --script test/gc-forced-stress.lisp` (4 checks) is the collector
regression: 20 forced collections, 20,000 live structures, checksum
199990000.

Two traps this cost time on, both pre-existing:
- **`%gc-count` reports HALF the count on x64.** The field is stored raw there
  and `(mem-ref addr :u64)` halves — the defect `gc.lisp`'s word-access block
  documents.  It is right where it is *used* (aarch64/i386 store fields SHL'd,
  so the halving cancels); test code must read it with `%gc-meta-read`.
- **`%gc-collect-here` at an interpreted `--script` toplevel breaks the next
  `(format t …)`** (it re-runs its control string, then signals).  Reproduced on
  an unmodified HEAD build, so it is a property of the mvm-eval toplevel, not of
  per-region GC — but it means a scripted stress measures that instead of the
  collector.  Drive forced collections from compiled in-image code.

### Per-region GC, stage 3: a REGION is a property of an ACTOR

Stage 1 made the heap per-region, stage 2 the roots.  Stage 3 makes a region
something an ACTOR OWNS, which is what PLAN.md's "Stage 3: Per-actor SMP" needs.
Three parts, and **none of them changes a single-region image**:

**1. The active-region word stops being ONE word.**  It is now the CPU-0 entry
of a per-CPU array based at the same address: `+GC-REGION-ADDR+ + 8*cpu_id`, so
a uniprocessor image reads and writes exactly the word it always did, at exactly
the address stages 1 and 2 used.  "Which CPU" is the `:CPU-ID` slot at
`+GC-PERCPU-CPU-ID-OFF+` (=16) that **every** boot descriptor's
`percpu-layout-fn` already allocates — no per-CPU block grows, no
`+*-PERCPU-STRIDE+` moves.  Both readers go through one place: `%GC-REGION-CELL`
in `gc.lisp`, `EMIT-LOAD-GC-REGION` in translate-x64.

**IT IS OFF, on both sides, and that is deliberate**: a per-CPU read is GS: on
x64, FS: on i386, TPIDR_EL1 on aarch64, and **on hosted Linux the GS base is 0**,
so an unguarded `GS:[16]` reads absolute address 16 and takes SIGSEGV.  The Lisp
side branches on `+GC-REGION-PERCPU-ADDR+` (`0x10000FF8`), a BSS word that is
zero in every image ever built — nothing writes it; the native side branches on
the host flag `*X64-GC-REGION-PERCPU*`, default NIL.  Measured, not asserted:
with the flag off `EMIT-LOAD-GC-REGION` and the **whole 826-byte x64 GC
trampoline** are byte-identical to a build of the HEAD source loaded over the
new one in the same image.  Turning it on is two deliberate acts and both must
happen together or the collector and the mutator read different cells —
`build-checks.lisp` CHECK G now ratchets both literals in `gc.lisp`.

**2. An actor names its region by POINTER, in its struct at `+0x68`.**
`ZERO MEANS REGION 0`, so an actor that owns no region is the actor of today and
nothing needs initialising — `SPAWN` does not touch the slot.  `+0x68` and not
the other reserved slot `+0x28` because `+0x28` is inside the save area
`:SAVE-CTX` writes through (it gets `cur+0x08` and stores SP/alloc/limit/V4 at
pa+0x00…0x18, the continuation at pa+0x28 = struct **+0x30**, and on aarch64
obj-alloc/obj-limit at pa+0x68/0x70 = struct **+0x70/+0x78**); struct +0x68 is
pa+0x60, which nothing writes.  `net/actors.lisp` gained `ACTOR-REGION-RAW`,
`ACTOR-REGION-HOP` (YIELD's and RECEIVE's save paths, immediately before
`restore-context`) and `ACTOR-REGION-RESUME` (the idle scheduler and
`ACTOR-EXIT`, where there is no outgoing actor to park).  The SP it parks at is
read back out of `+0x08`, where `SAVE-CONTEXT` has just written it.  **The guard
is the compatibility story**: when neither side of a switch names a region, the
hop makes no call and performs no write.

**A net/-only image does not link `mvm/gc.lisp`**, so those four calls land on
`bare-runtime-stubs.lisp`'s `%UNRESOLVED-FN` (→ NIL) there — measured, the
aarch64 bare actors image goes 4760 unresolved calls / 24 functions → 4771 / 28,
the extra 11 being the 4 new names plus 2 `GENERIC-MULTIPLY` and 5
`NUMERIC-EQUAL-P` from the new helpers' own arithmetic.  Harmless while no actor
owns a region, but **giving an actor a region on bare metal means linking
`mvm/gc.lisp` into that image first.**

**3. The aarch64 and i386 collectors are region-aware.**  Both used to read
region 0's absolute field addresses.  Now: aarch64's native collector and its
Lisp-calling shim both resolve the base once (`A64-LOAD-GC-REGION`), i386's
trampoline resolves it into a BSS scratch dword at entry (it has no register to
spare — EBX/ESI/EDI are collector state, EBP is every loop's cursor, scan_word
clobbers EAX/ECX/EDX) and hoists the three read-only fields out of it.  Both
also grew stage 2's **parked-window branch**, which they never had: `saved_sp==0`
= RUNNING (low end is the live SP), non-zero = PARKED and the window is capped
by SIZE, not by an address.  `%gc-collect`'s old absolute floor (`0x07200000`,
one board's stack guard) is gone for the same reason, replaced by the same size
cap translate-x64 has used since stage 2.

**A COLLECTOR ENTRY POINT THAT WRITES `+0x28` MUST PUT BACK WHAT IT FOUND.**
aarch64's shim is the only one in the tree that writes the field at all
(translate-x64 holds RBP, translate-i386 holds ESP, so both only read it), and
it needs BOTH halves or it is wrong:
- it must not write when the field says PARKED — that value is an actor's own
  recorded SP, and **this case is reachable**, because `%gc-collect-here`
  collects the ACTIVE region and the stage-1/2/3 selftests deliberately make a
  region active *while parked* and collect it from there;
- it must restore the original on the way out — nothing else ever clears the
  field (`%gc-collect` reads it into a local and clamps the local), so a
  conditional write with no restore leaves the first collection's live SP behind
  **forever**, and the second collection scans `[SP-of-the-first, stack_base)`.
  Stacks grow down, so a deeper second collection — the normal case, since GC
  triggers from arbitrary allocation sites at arbitrary depths — gets a window
  starting ABOVE its own live frames and misses all of them, the shim's own
  232-byte register-save area included.

All three variants were **measured on a bare-metal shim-path RPi image under
QEMU** (`*aarch64-gc-native-mcgc*` NIL), with `test/region-gc-depth.lisp`'s
probe (two forced collections of one carved region, the second 200 frames
deeper, a 2000-link chain rooted only by the deep frame's local) and the stage-2
parked test:

| shim behaviour | `saved_sp` after GC #1 | live bytes after the DEEP GC #2 | parked chain A forwarded? | parked slot → new / old space |
|---|---|---|---|---|
| conditional write, no restore | `0x07FFE028` stale | **16** ✗ | 1 ✓ | 1 / 0 ✓ |
| unconditional write (the pre-stage-3 shape) | `0x07FFE028` stale | 32016 ✓ | **0** ✗ | **0 / 1** ✗ |
| **write-if-RUNNING + restore (shipped)** | **0** ✓ | **32016** ✓ | 1 ✓ | 1 / 0 ✓ |

Correct answer for live bytes is `16*2000+16 = 32016`; `16` means the whole
chain was never copied.  The unconditional row also prints `%gc-collect`'s
**`S`** marker (stack-scan skipped): clobbering the parked SP with the live one
inverts the window, so it collapses to empty.  Only the third row is correct on
both axes — reverting the guard is *not* an equivalent fix.

`./modus --script test/region-gc-depth.lisp` (7 checks) is that regression, and
it is portable: it passes on x64 and on the aarch64 NATIVE arm by construction
(neither writes the field), so it is a guard there and the real subject on the
shim path.

Acceptance: `./modus --script test/region-gc-actors.lisp` (53 checks).  Three
actor structs in the carved guard band, in `net/actors.lisp`'s own layout; actor
0's region slot left ZERO and required to resolve to region 0's block; actors 1
and 2 owning carved regions and round-robin switched 1,2,1,2 with a FORCED
collection at each stop while parked on their own 512-byte root windows.  Each
region's own count rises, its chain still walks read back through its parked
slot, live bytes are `16*N+16`, the other region and region 0 are bit-for-bit
unchanged, and `%gc-count-foreign-refs` is 0 in every direction with a POSITIVE
CONTROL (each window holds exactly one pointer) so the oracle can answer
non-zero.

**The carve in all three selftests is now ADAPTIVE** (2 MB regions below a 128 MB
semispace, 16 MB above) for one reason: the bare-metal RPi CL image has 56 MB
semispaces and used to skip — and it is the **only** target whose native
collector can be booted here.  With that, stages 1, 2 AND 3 all RUN on the
region-aware **aarch64 native collector** under `qemu-system-aarch64 -M raspi3b`,
including the brand-new parked-window branch (chain A, rooted only from the
parked window, survives; chain B, rooted only from the live stack, does not).
`(modus-int::%gc-forced-stress 2000 5)` there is `(1 6 2000 1999000 0 5)`.

**`net/cooperative-atomics.lisp` was reconciled, not silently invalidated.**  Its
three checked facts all still hold and for the same reasons — stage 3 added no
yield site, made no scheduler preemptive and installed no signal handler, and no
image runs native threads.  The macros did not become safe either.  The header
now says so, and says the thing that matters: **fact 1 bounds only THIS CPU**, so
per-actor SMP and those macros cannot ship together unchanged.

### Per-region GC, stage 3 ON HOSTED x64: the actors are REAL (7af5212 … 7c25356)

Stage 3 wired `%GC-REGION-SWITCH` into `net/actors.lisp`'s `YIELD` and
`RECEIVE`, and **those call sites had never executed**, because that file is
bare-metal-only and is in no hosted image.  It is now linked into `./modus`, so
on the one target runnable here the mechanism is driven by an actual scheduler
instead of a harness standing in for one.  Four steps, four tests, all on
hosted x86-64:

| test | what it is the first execution of |
|---|---|
| `test/hosted-ctx-switch.lisp` (12) | `+op-save-ctx+` / `+op-restore-ctx+` on x64 |
| `test/hosted-percpu.lisp` (19) | `PERCPU-REF`/`-SET` (`GS:[disp32]`) in a Linux process |
| `test/hosted-actors.lisp` (20) | spawn / yield / send / receive / term serialisation |
| `test/hosted-actor-regions.lisp` (48) | a NON-ZERO actor `+0x68`, i.e. stage 3 for real |

**`translate-x64` DOES implement save-ctx/restore-ctx and always did** — `gc.lisp`
used to claim otherwise; the comment is fixed.  It works unmodified: 200
coroutine round trips, both sides progressing, locals intact.  It saves
RSP/RBX/RBP + a continuation and NOTHING else — not V0-V3/V5-V8, which
aarch64's equivalent pushes — and that is sound only because the compiler keeps
let-bound locals in FRAME SLOTS, on the stack RSP restores.  The test holds a
sentinel fixnum AND a heap cons across every switch to make that a measurement.

**Memory comes from the heap, not from an invented address.**  A hosted process
owns no fixed RAM, so `net/hosted-actors.lisp` derives all twelve address hooks
by `%GC-REGION-SHRINK`ing region 0 by 48 MB — the same carve gc.lisp's selftests
use — and laying the actor table, mailbox pool, staging buffers, per-CPU block
and 64 KB actor stacks out in the freed top of the semispaces.

**Per-CPU storage is `arch_prctl(ARCH_SET_GS)`, syscall 158.**  Not a
plain-memory override: `PERCPU-REF`/`PERCPU-SET` are COMPILER INTRINSICS
(op-name hash dispatch), so no `defun` can shadow them and overriding would mean
editing every percpu call site in the file under test.  The test cross-checks
every slot through `%GC-READ64`, which does not go through GS, so it cannot pass
on a segment base pointing somewhere else.  ***`*X64-GC-REGION-PERCPU*` IS STILL
OFF*** — a GS base is a NECESSARY condition for that flag, not the same
decision.

**Three things the port needed, each an arch fact:**
- **`WRITE-BYTE` HAS TWO INCOMPATIBLE MEANINGS** — a board's ONE-argument console
  byte vs ANSI's `(write-byte byte stream)`.  `net/actors.lisp`'s three progress
  markers now use `WRITE-CHAR-SERIAL` (MVM trap `#x0300`, present on every
  target).  This is the ONLY edit to that file.
- **`SPIN-LOCK`/`SPIN-UNLOCK` MUST BE NO-OPS ON x64**, and not merely because one
  core needs no lock: `net/actors.lisp` hands the RELEASE to `RESTORE-CONTEXT`,
  which aarch64's `+op-restore-ctx+` does (via `*AARCH64-SCHED-LOCK-ADDR*`) and
  **translate-x64's does not** — so a real lock would stay held across every
  switch and the next `SPIN-LOCK` would spin forever.  Open follow-up.
- **`AP-SCHEDULER` is overridden**: the bare-metal one uses trap `#x0400`
  (translate-x64 does not decode it — falls through to a real `INT 0x30`) then
  CLI / STI+HLT.  Hosted, an empty run queue is a DEADLOCK, not an idle CPU, so
  it counts the event and returns; every test asserts the count is 0.

**A NIL-TERMINATED LIST CANNOT BE SENT** by `TERM-SIZE`/`TERM-ENCODE` in a hosted
image.  They open with `(zerop val)`, which spots the end of a list on bare
metal WHERE NIL IS ZERO; hosted, NIL is the immediate `#xDEAD0001`, all three of
`zerop`/`consp`/`numberp` are false, and it falls through to `SOFT-SUBTAG`,
which dereferences it.  Dotted pairs of non-zero fixnums work and exercise the
same cons path.  Fixing the general case changes `net/actors.lisp`'s semantics.

**WHY STEP C (no regions) BEFORE STEP D.**  With every actor in region 0, whose
stack_base is the PROCESS stack base, a collection while an actor runs on a band
stack would scan terabytes of unmapped VA.  Step C therefore ASSERTS region 0
never collects; step D fixes it, because a region's stack_base becomes ITS
ACTOR'S STACK TOP and both the running and the parked window then lie inside one
64 KB stack.  **Step D is not just a heap partition — it is what makes
collecting DURING an actor possible at all.**

**THE ORDERING ARGUMENT, which is a real correctness hazard.**  x64's SAVE-CTX
does not save R12/R14, and that omission is what makes the hop work:
`ACTOR-REGION-HOP` runs after `SAVE-CONTEXT` recorded the outgoing SP and
immediately before `RESTORE-CONTEXT`, so `%GC-REGION-ENTER`'s load of the
arriving region's alloc pointer/limit SURVIVES the restore (which moves only
RSP/RBX/RBP).  Between the two, the CPU is on the OUTGOING actor's stack holding
the ARRIVING region's allocation registers — safe only because nothing in that
window allocates.  On aarch64 the window closes differently (its RESTORE-CTX
reloads x24/x25 from the arriving actor's save area, so struct +0x10/+0x18 and
the region's parked pair must agree there); this is measured on x64 only.

Stage-3-for-real numbers: 2000-cons chain live in each worker's frame across 16
forced collections of its OWN region, 0 walk failures; every message re-checked
and re-sent AFTER a collection of the region it was decoded into; counts
16/16 → 18/17 with region 0 at 0 throughout; the other region bit-for-bit
identical (heap AND control block) across each collection; parked-window live
bytes 32048 = 16*2000 + 3 junk conses; `%GC-COUNT-FOREIGN-REFS` 0 in every
direction with an EXACT synthetic control (one planted pointer → 1) and a REAL
one (each actor's parked window → 2 pointers into its own region).

**KNOWN GAP, x64 parked windows.** `SAVE-CTX` spills RBX (V4) into the actor
STRUCT (+0x20), which is in the band and therefore OUTSIDE the parked window
`[SP, stack_base)`.  A Lisp POINTER left in RBX by a parked actor is restored on
resume but is NOT scanned or forwarded while parked, so it would dangle if its
object moved.  It is not reachable today — `SAVE-CONTEXT` is only ever called
from `YIELD` and `RECEIVE`, whose V4 holds a fixnum — but it is the thing to fix
before an actor can be parked from an arbitrary call site.  aarch64 has the same
shape for x19/x24/x25.

**`net/cooperative-atomics.lisp`'s three facts still hold**, re-checked: no new
yield site (`compile-loop`'s is still the only `(emit-ir :yield)`), no
preemption (hosted safepoint stub still NIL), no new signal handler, and the
hosted scheduler is COOPERATIVE and SINGLE-CORE — its only switch is an explicit
`YIELD`/`RECEIVE`.  Linking a live actor scheduler into the hosted image does
not change that; what would is a second CPU.

The aarch64 CLI is **per-function BIT-IDENTICAL** across this work
(`scripts/fndiff.py`: 4536/4536 identical, native byte delta +0).  Its FILE size
grows 304 bytes, and that is not code: `build-image` embeds the image's own
source text (`embed-source-blob`), and `mvm/gc.lisp`'s corrected comment is 301
chars longer.  **Judge these builds per-function, never by image size.**

### Per-region GC, stage 4: the collector is REENTRANT — the global collection lock is GONE

`%HA-LOCKED-COLLECT-HERE` (0fdb21a) serialized every collection behind one lock
and named three reasons.  All three are answered and the lock is removed; it is
KEPT SWITCHED OFF (`%HA-SET-COLLECT-SERIALIZED`) so a future corruption can be
bisected against the serialized path in the same binary.

**FIRST, WHICH COLLECTOR RUNS WHERE, because it reframes the whole problem.**
The three fixed shared words `0x10000100/0x10000108/0x10000110` belong to
`mvm/gc.lisp`'s **Lisp** `%GC-COLLECT`, which runs on the **aarch64 SHIM path**
and on any target with no native arm.  It is **not** what runs on the target
that has threads: hosted x86-64 — like bare x64 and i386 — collects in a NATIVE
trampoline (`translate-x64`'s `emit-gc-trampoline`) that keeps every
per-collection value in **registers** (R13 free ptr, RBX from_start, RCX
from_end, RDX stack_base, R10 scan ptr), pushed on the collecting thread's own
stack.  It was private per CPU by construction and always was.

| the lock's reason | verdict |
|---|---|
| three fixed shared scratch words | real, but only on the **Lisp** arm.  Now a 32-byte block **per CPU** (`%GC-SCRATCH-CELL`), threaded through the whole collector as an argument `SC` resolved once in `%GC-COLLECT`.  Zero config word = the historic block, so single-threaded images are unchanged. |
| the shared **globals root set** | **not a race between two collectors.**  `%GC-FORWARD-SLOT` rewrites a slot only when its value points into **this** region's from-space, and two regions' from-spaces are disjoint, so two collectors' writes are disjoint.  Full argument (incl. the read side and the separate MUTATOR hazard it does *not* cover) lives in `mvm/gc.lisp`. |
| *(not named by the lock)* the shared **BITMAPS** | **the one live defect.**  See below. |

**THE BITMAP HAZARD THE LOCK WAS SILENTLY COVERING.**  One pair of bitmaps
covers the whole heap at 1 bit / 16-byte granule.  The widest **unLOCKed**
read-modify-write on them is `translate-x64`'s `BTS [base], idx` at 64-bit
operand size, which by the Intel definition touches the **eight-byte unit** at
`base + 8*(idx >> 6)` — eight bitmap bytes = **1024 heap bytes** — and it is on
the allocation fast path.  So two regions whose boundary falls inside such a
unit share a read-modify-write word, and a mutator in one can lose a
collector's survivor bit in the other.  **A lost start bit is not benign**:
`%gc-forward-slot` and `scan_word` both reject a candidate whose granule is not
a recorded start, so the object is silently not forwarded.

Measured on hosted x64 with the invariant's own oracle, **before** the fix:
`old r1-to align mask = 2`, `old r2-to align mask = 2`, `r0 align mask = 2` —
both carved regions' **to-spaces** were 512-aligned, because region 0's
`space_size` was `512 mod 1024` (`+LINUX-X64-HEAP-ALLOC-START+` was `0x200`
against a 1024-aligned midpoint) and the carve derived the to-side by adding it.
Fixed at three layers: the boot constant `0x200 -> 0x400`, `%HA-CARVE` rounding
both bases up to page_base's congruence (with 4 KB of headroom reserved in
`NEW0`), and `%GC-REGION-INIT` **measuring** it into a violation ledger.
**Align against page_base, never against from0** — from0 is whichever semispace
is currently the from-space and it swaps on every collection.

**REMOVING A LOCK IS ONLY TESTED IF THE COLLECTIONS OVERLAP IN TIME**, and
`test/hosted-thread-gc.lisp`'s 39 checks all pass with the lock still in.  So
the trampoline itself counts, with LOCKed instructions, at the true boundaries
of a collection: `lock inc [cur]` / witness if `cur >= 2` at entry, `lock dec`
at the restore label, plus a bounded **in-collection barrier** (`[barrier]` is a
spin budget; a collector alone at entry waits for a second).  Gated `:LINUX`, so
bare-metal x64 emission is byte-identical.

**The negative control is the old lock, in the same binary, on the same
workload** — `test/hosted-thread-gc-concurrent.lisp` (55 checks) runs it twice,
one flag apart:

| | overlap witnesses | barrier meetings | collectors inside at end |
|---|---|---|---|
| concurrent | **48** | **51** | 0 |
| serialized | **0** | **0** | 0 |

A serialized implementation FAILS the concurrent arm.
`test/hosted-thread-gc-stress.lisp` (675 checks) then runs 24 whole two-thread
rounds — 64 messages, a 2000-cons chain live on every actor, a forced collection
per message on both threads: **3120 collections, 1541 witnesses, 1978 barrier
meetings, zero chain-survival failures, zero foreign refs, zero alignment
violations.**

**AND THE HONEST THROUGHPUT ANSWER: on this workload there isn't one.**  The
flag exists so the two paths can be MEASURED, so they were — 12 rounds x 64
messages x 2 threads x 2000-cons chains, barrier off, same binary:

| | wall (3 reps) | overlap witnesses |
|---|---|---|
| concurrent | 3.36 / 3.25 / 3.31 s | 528 / 522 / 517 |
| serialized | 3.21 / 3.45 / 3.25 s | 0 / 0 / 0 |

Indistinguishable, and that is expected rather than disappointing: a forced
collection of a 16 MB region holding ~2000 live conses takes microseconds, so
the run is dominated by message passing and chain walking and the serialized
arm almost never actually blocks.  **Removing the lock bought correctness and
structure, not throughput on this workload** — the throughput case needs
regions large enough that a collection is long compared to the interval between
them.  Do not quote a speedup here; there isn't one to quote.

**Two things the 10x runs found, both mine and not the collector's:**
- **Heap-window uniformity must not be asserted on a hosted target.**
  `%GC-HEAP-WINDOW-UNIFORM-P` measures the precondition of the *Lisp*
  collector's torn-read argument (two 32-bit stores).  Measured over 40 fresh
  processes, region 0 had both semispaces in one 4 GiB window in **26** — the
  ~1.8 GB mmap straddles a boundary about a third of the time under ASLR.  It
  bounds nothing on x64 (the native slot rewrite is one aligned 8-byte store),
  so the test reports it and asserts neither.  The useful conclusion: making the
  **Lisp** collector concurrent on a hosted target needs a 64-bit store, not a
  layout assumption.
- **The message log would have run into the per-CPU block.**  0x800 bytes at
  `band+0x800` = 64 entries, with `PERCPU-DATA-BASE` immediately above; nothing
  bounded the index.  Unreachable at NMSG=48, found while sizing the stress.
  `%HA-LOG-CAP` now bounds both writers.

**EXECUTED, NOT MERELY COMPILED.**  x86-64 cannot run `%GC-COLLECT`, so the Lisp
arm is driven on the one bootable target that can:
`MODUS_RPI_GC_SHIM=1 sbcl --script mvm/build-rpi-cl-repl.lisp` turns the native
aarch64 collector off so every gc-check lands in the shim, which CALLs
`%GC-COLLECT`.  Under `qemu-system-aarch64 -M raspi3b`:
`(modus-int::%gc-forced-stress 2000 5)` → `(1 6 2000 1999000 0 5)` (the value documented
for that image on its *native* arm) and `(modus-int::%gc-forced-stress 500 3)` →
`(6 9 500 124750 0 3)`; violations 0.  Default OFF — the shipping image is
byte-identical.  The per-CPU **addressing** is separately exercised on the
threaded target: thread 1 gets scratch entry 0, thread 2 entry 1, +32 bytes.

`build-checks.lisp` CHECK G now fails the build if `mvm/gc.lisp` still spells
`0x10000108` or `0x10000110` as a literal — verified by reintroducing one.

**AND THE ALIGNMENT LEDGER HAS A POSITIVE CONTROL**, because after the fix it
reads zero everywhere, which means its increment path had never executed — the
same "a check that can only answer 0" trap 0fdb21a caught in its own checksum.
`%HA-ALIGN-CONTROL` initialises a throwaway block five times (aligned, then
from / to / size / all-three nudged by exactly the 512 the shipping carve was
off by) and the test asserts masks `0 / 1 / 2 / 4 / 7` and that
`%GC-REGION-INIT` counted **4 of 5**.

### Threads become USABLE: the shared runtime tables, blocking receive, mutex/condvar, SLEEP

Stage 4 gave hosted x86-64 two real OS threads with independent, concurrent
collections.  What it did NOT give them was the ability to run **Lisp**.  Every
threaded selftest's header says the workload touches "arithmetic, raw memory
access and message passing only — no FORMAT, INTERN, EVAL, or symbol/keyword
literal", and that restriction was the **ceiling**, not an accident.  Four
things, in the order they matter:

**1. THE SHARED TABLES ARE LOCKED, AND THE LOCK ALSO CHOOSES THE HEAP.**  The
globals hash table (`0x10000080`), the symbol / keyword / package intern tables
(`0x10000088` / `0x10000148` / `0x10000170`) and `%MACRO-PKG-*` are one set of
shared mutable structures.  A concurrent `PUTHASH` is not merely a lost entry:
two threads that both miss the same `GETHASH` both allocate a symbol and both
store it, so **`(eq 'foo 'foo)` stops holding across threads**.

`%RT-ENTER` / `%RT-LEAVE` (mvm/prelude.lisp) wrap `SYMBOL-VALUE`,
`SET-SYMBOL-VALUE`, `%INTERN-SYMBOL-PKG`, `%INTERN-KEYWORD` and the three
`%MACRO-PKG-*`.  They are a **gate on one BSS word (`0x10000DB8`) plus two no-op
bodies**; nothing writes the word unless a program declares it is running Lisp
on more than one thread, so every other image — bare metal, the four ANSI gate
runners, the aarch64 and i386 CLIs, an ordinary `./modus` — pays one 32-bit load
and a branch.  The hosted x64 image overrides the two bodies
(net/hosted-sync.lisp) with a **recursive** futex mutex (recursive because
interning reaches globals and `SYMBOL-VALUE` takes the same lock; ownership is
the CPU id, not `gettid`, so `%RT-THREADS-ON` refuses unless per-CPU storage is
on).

**A LOCK ALONE IS HALF THE FIX, and the other half is the hazard mvm/gc.lisp
records as out of scope.**  A Cheney collector scans only what it **copies**, so
a table living in region 0 is never walked into by thread B's collector — and a
symbol B allocated in B's own region, whose only reference is that table, is not
forwarded.  It is garbage the instant B collects.  So the locked section makes
**region 0 the active heap** (`%GC-REGION-ENTER` parks the thread's own
allocation pointer/limit and loads region 0's) and puts the thread back on the
way out; under the lock exactly one thread is in region 0, so its single parked
frontier is not a shared pointer two CPUs read.

***PRECONDITION, MEASURED NOT ASSUMED: region 0 must not collect while this is
in use.***  Its root window ends at the **process** stack base, which is not
where thread 2's roots are.  It is ~840 MB after the carve and the interned
universe is small; `test/hosted-thread-lisp.lisp` requires region 0's collection
count **unchanged**, so a workload that outgrew this FAILS rather than corrupts.
Making region 0 collectable under threads needs a stop-the-world handshake with
per-thread root windows.  **Done, on AArch64 and x86-64** (docs/macos-hosting.md,
"Stop the world"; `test/hosted-stw.lisp`).  Threads park only at an
allocation, never at a loop back-edge: the interpreter holds raw object words
between allocations.  **Except (x86-64 and AArch64, 2026-11):** a JIT-compiled function
with no raw primitive parks at its back-edges too (`*PARK-SAFEPOINTS*`,
`:SAFEPOINT`), or a worker spinning in a non-allocating loop hung every
region-0 collection (`test/stw-spinning-worker.lisp`).

**ORDERING TRAP:** `%RT-LEAVE-LOCKED` must not decrement the depth to zero until
**after** the region is restored.  `%GC-REGION-ENTER` is ordinary compiled Lisp;
anything it touches that the compiler resolved as an implicit global becomes a
`SYMBOL-VALUE` call, which takes this same lock.  At depth 0 that nested acquire
sees itself as the outermost holder, restores the region again and **unlocks** —
and the outer frame then unlocks a mutex the other thread owns.

**2. BLOCKING `RECEIVE`.**  `RECEIVE`'s blocking arm used to release the
scheduler lock and then call the idle loop — but from the instant the lock drops
the actor is claimable by another CPU, and this CPU is still standing on its
stack.  The arm is now `AP-SCHEDULER-BLOCKED`, entered **with the lock held**
(bare-metal behaviour unchanged: it is the two lines `RECEIVE` used to run
inline).  Hosted, it `RESTORE-CONTEXT`s into the thread's own scheduler context,
which moves RSP off the actor's stack and only then releases, because
`+OP-RESTORE-CTX+` zeroes the lock after the stack switch.  `%SCHED-RUN` parks
on a futex; `WAKE-IDLE-AP` — already called by `ACTOR-SPAWN` and
`MAILBOX-ENQUEUE-AND-WAKE`, and previously `0` — is the wake.

**The wake word is a STATE written with XCHG, not a sequence counter.**
Incrementing a sequence is a read-modify-write and this ISA has an unconditional
exchange but no atomic add, so two wakers could write back the same value and a
stale writer could restore exactly the value a not-yet-parked idler is about to
wait on.  Idler `XCHG(wake,0)` **before** looking at the queue; waker
`XCHG(wake,1)` **after** enqueuing.

**3. MUTEX / CONDVAR ON FUTEX(2), WITH NO NEW INSTRUCTION.**  The textbook futex
mutex uses CAS to move 1 → 2 without disturbing 0.  `+OP-ATOMIC-XCHG+` is an
unconditional exchange, so the three-state protocol writes 2 **unconditionally**
and reads what was there; the direction it errs in is a wake nobody needs.  The
condvar avoids an atomic increment by **requiring the associated mutex across
`%COND-SIGNAL`** (as pthreads permits), which makes the sequence counter
ordinary protected code.  **No `LOCK CMPXCHG` was added and none is needed.**
`%MUTEX-LOCK` parks with a 20 ms timeout as a *safety net* — a lost wake would
otherwise be a hang, the one failure mode that tells you nothing —
and `%FUTEX-TIMEOUTS` counts every expiry so "no wake was lost" is asserted.

**4. `SLEEP` WAS `(defun sleep (n) nil)`.**  It is now a restarting
`nanosleep(2)`; restarting is not optional, because this image installs signal
handlers and a non-restarting SLEEP would sometimes do nothing at all.

**MEMORY:** one 8 KB `mmap` (the *thread page*) addressed from **one** BSS word
(`0x10000DA8`, with `0x10000DB0` its init lock) — per-CPU timespecs, per-CPU
scheduler contexts, the scheduler globals, and test scratch.  Not the carved
actor band (SLEEP must work with no actor system) and not a Lisp global (a
global lives in the very table a second thread must not be mutating).

**A REAL BUG FOUND ON THE WAY: `SPIN-LOCK`'s test-and-TEST-and-set inner loop
was a no-op.**  It spun on `(zerop (mem-ref addr :u64))`, and a `:u64` load hands
the machine word back **as a tagged Lisp value** — so a held lock, raw 1, read
that way is Lisp 0 and `zerop` said UNLOCKED every time.  The acquire
degenerated into an unbounded XCHG hammer.  `:u8` fixes it (a `:u8` load is
tagged on the way out, so the value IS the raw byte; big-endian degrades to
today's behaviour).  Measured with a busy-polling actor on one thread and a
sender on the other: ten sends cost **2.0 s** of extra wall time typically and
**260 s** in the worst run; with the read-only wait, **0.1 s**.

**ACCEPTANCE (all 10-of-10 runs):**

| test | checks | headline numbers |
|---|---|---|
| `test/hosted-thread-lisp.lisp` | 29 | 2 threads x 300 iterations of intern / FORMAT / globals / define-and-call / cons; 12 forced collections each; region 0 at **0** collections; 624 lock acquisitions, 24 contended; 0 futex timeouts |
| `test/hosted-thread-lisp-unsync.lisp` | — | **the negative control**: same workload, gate OFF.  10/10 FAIL — 6 SIGSEGV, 4 TYPE-ERROR aborts, one run dumped the symbol-name table as garbage |
| `test/hosted-blocking-receive.lisp` | 29 | idle window: blocking **wall 1000 ms / CPU 0 ms**, polling **wall 1000 ms / CPU 997 ms** |
| `test/hosted-mutex.lisp` | 18 | negative control 338187 of 600000 survived (**261813 lost**); under the mutex exactly 600000; condvar wait wall 300 ms / thread CPU 0 ms |
| `test/hosted-sleep.lisp` | 13 | sleeping 400 ms -> wall 400 / cpu 0; spinning 400 ms -> wall 400 / cpu 398 |

**CORRECTION (2026-08-23, measured): `test/hosted-thread-lisp.lisp` IS NOT
10-OF-10.  IT IS ABOUT 27 OF 30, AND IT WAS ALREADY.**  Run 30 times in a row
rather than 10, it aborts roughly one time in ten with an unhandled
`PROGRAM-ERROR` out of `%TL-SELFTEST` (occasionally a SIGSEGV) — **before it
prints a single section header**, so the failure is inside the two-thread
workload and not in the reporting.  When that happens the process becomes an
**unreapable zombie**: the main thread dies through a path that ends only the
thread, thread 2 is still parked in `futex_wait` and nothing wakes it, so the
leader stays `Z` with one live task and any pipe reading its output never sees
EOF.  A harness that runs this test through a pipe therefore HANGS rather than
reports.

**It is pre-existing, and that is measured, not assumed.**  The same 30 runs
against the binary built from `166fa1b` — the commit before the socket work —
score **27 of 30 with the identical signature**, against **27 of 30** for the
binary after it.  The socket work is not implicated (this test never opens a
socket) and neither is anything else recent; the "all 10-of-10" line above was
written from ten-run samples, which is simply too few to see a 1-in-10 event
reliably.  **Two things to fix, and they are different bugs:** the
`PROGRAM-ERROR` itself, and the teardown that leaves thread 2 parked forever
when the main thread aborts.

**THE TEARDOWN BUG IS FIXED (2026-08-23).  IT WAS `exit` WHERE `exit_group` WAS
MEANT, IN THREE PLACES, AND IT WAS NEVER ABOUT THIS TEST.**  On x86-64 syscall
**60 is `exit`** — it ends only the CALLING THREAD — and **`exit_group` is 231**
(93 vs 94 on the AArch64 generic ABI, 1 vs 252 on i386).  Every comment in the
tree asserted the opposite.  In a single-threaded image the two are
indistinguishable, which is exactly why it stood: `./modus` had no second thread
until this campaign.

The load-bearing one was **not** `sys-exit` but the **SIGSEGV/SIGBUS/SIGFPE/
SIGILL stub** that `translate-x64.lisp` emits for TRAP `#x0520`: its
"no handler-case is active" arm ended with `mov eax,60; syscall`.  So ANY
threaded modus program that faults on ANY thread with nothing armed to catch it
left the group leader an unreapable `Z`, its sibling parked in `futex_wait` with
nobody left to wake it, and every pipe reading its output blocked forever.  The
observable failure was not a crash report but an infinite hang — the one mode
that tells you nothing.  Fixed in the x64 stub (231) and the identical aarch64
stub (94), plus `sys-exit`/`halt` in all three CLI arch slots.

**NOT changed, because it is correct:** the clone child's own epilogue in the
`#x0531` stub (`call rbx; xor edi,edi; mov eax,60; syscall`).  A worker thread
that finishes SHOULD end only itself.

**MEASURED, same binary, same workload.**  Before: failures were `rc=124`
(the harness timeout — a hang).  After: **every** failure is `rc=139`, a clean
immediate process death, and 50 consecutive runs produced **no hang at all**.
`test/run-thread-exit.sh` is the regression, and it asserts only that every run
TERMINATES — deliberately not that every run passes, because the second bug is
still open.

**THE SECOND BUG IS NOT FIXED, AND IT IS THE CONCURRENT FORCED COLLECTION.**
**— FIXED, and it was not the collection: see THE PER-THREAD WINDOW below.  The
standing suspects named at the end of this section were right.  Kept as written
because the bisect that localised it is the reason the fix was findable.**
Localised by varying only `*gcevery*` from the script, which needs no rebuild:

| arm | forced collections | result |
|---|---|---|
| `(modus-int::%tl-selftest 0 300 100000)` | none — `since` never reaches the threshold | **60 of 60 clean** |
| `(modus-int::%tl-selftest 0 300 25)` | 12 per thread (the shipping test) | **54 of 60** |
| `(modus-int::%tl-selftest 0 50 25)` | 2 per thread | 25 of 25 clean |

Remove the collections and the failure disappears entirely.  The fault itself is
a **corrupted control transfer on the MAIN thread**: with a temporary dump wired
into the stub's exit arm (`MODUS_FAULT_DUMP=1`; ptrace is blocked on the dev box
at Yama `ptrace_scope=2`, so there is no gdb and no strace), all four captured
faults show `RSP` on the PROCESS stack and a jump either to address **0** or to
an address **inside that same stack**, with `si_addr = RIP` — a fetch fault on a
return address or handler frame that is no longer valid.  `RAX` reads
`0xffffffffffffff24` in every one, which is tagged `-110` = `-ETIMEDOUT`, i.e.
the thread had just come back from a timed-out futex park.

**Serializing the collections does NOT fix it**, and that is the useful negative:
with `(modus-int::%ha-set-collect-serialized 1)` — the flag that exists in-tree for exactly
this bisect — the rate is unchanged at **54 of 60**.  So this is not two
collectors overlapping with each other; it is what a collection does with
respect to the OTHER thread's Lisp work.  The standing suspects are the two
pieces of shared BSS named below that are neither tables nor per-thread: the
**multiple-value return buffer at `0x10000090`** and the **handler-frame stack at
`0x10000400`** (one depth counter, one frame array, one armed-frame slot at
`0x10000180`) — a stale or half-written frame restored by a pop is precisely a
jump to a dead stack address.  (The serialized arm additionally reintroduces a
hang of its own, unexplained, on a path that is not the shipping default.)

**WHAT IS STILL SERIALIZED, AND WHY.  — The two pieces of shared BSS named
here are PER-THREAD NOW (see THE PER-THREAD WINDOW below); the whole-iteration
critical section in `test/hosted-thread-lisp.lisp` has NOT been narrowed, so
this paragraph still describes that test.**  `test/hosted-thread-lisp.lisp` holds the
runtime lock across the whole **Lisp-level** work of an iteration, not just the
table calls.  Per-call locking is enough for the **tables**, but FORMAT and the
printer also touch two pieces of shared BSS that are neither tables nor
per-thread: **the multiple-value return buffer at `0x10000090`** (one buffer for
every CPU) and **the handler-frame stack at `0x10000400`** (one depth counter,
one frame array).  Making those per-thread means moving addresses the *compiler*
bakes into every emitted `MULTIPLE-VALUE-BIND` and every function epilogue on
four back-ends — its own campaign, and the next real obstacle.  The consing and
the forced collections **are** genuinely concurrent.

**Runtime EVAL / `compile` on a second thread was NOT attempted.**  "Defining a
function" here means registering a fresh name in the shared symbol-function
table and calling back through it — the table hazard, not the compiler's own
globals.

### THE PER-THREAD WINDOW: the MV buffer and the handler-frame stack stop being one copy per process

**THIS CLOSES BOTH OPEN THREAD DEFECTS ABOVE, AND THEY WERE ONE DEFECT.**  The
"second bug" (a fault during a concurrent forced collection, 54 of 60) and the
residual hang were the same thing: **the handler-frame stack**.  Three pieces of
the low BSS are state of the RUNNING COMPUTATION held one copy per PROCESS:

| slot | what | failure mode under two threads |
|---|---|---|
| `0x10000090` / `0x10000098..0x10000138` | MV count + up to 21 extras | a wrong ANSWER — the producer stores in its epilogue, the consumer reads at the call site |
| `0x10000150` | dynamic nargs | an `&rest` callee reads the other thread's caller's count |
| `0x10000180..0x1019F`, `0x10000400..0xC0F`, `0x10000C10..0xC2F` | armed handler frame, frame stack + depth, longjmp scratch | a wrong JUMP — A arms, B arms over it, A's next unwind restores B's frame and lands **on B's stack** |

That last row is exactly the captured fault signature: `RSP` on the process
stack, a jump either to **0** or to an address **inside that same stack**.

**THE MECHANISM IS A SEGMENT BASE, NOT A NEW ADDRESS.**  The compiler marks a
`LOAD`/`STORE` whose address is provably a window slot — a new **width bit**
(`+WIDTH-TLS-BIT+`; widths 4..7 are widths 0..3 plus "this is a window slot"),
chosen over a new opcode because the address is already in a register by then,
so the whole change is one prefix byte at one instruction rather than a new
opcode number across four translators, an interpreter and the assembler.
`translate-x64` turns the mark into an **FS override**.  The raw-asm sites carry
the same prefix: SETJMP, LONGJMP, `__handler_push`/`__handler_pop`, the
SIGSEGV/SIGBUS/SIGFPE/SIGILL stub, SET/GET-NARGS, and both GC trampolines'
MV-extras root scan.

**WHY FS, AND WHY NOTHING NEEDS INITIALISING.**  GS is already the per-CPU
segment (`PERCPU-REF/-SET`), and the two must not fight.  A fresh Linux process
has **FS base 0**, so `FS:[0x10000180]` *is* `[0x10000180]` — same word, same
address, one byte longer.  A mode word would have had to be written before the
first `MULTIPLE-VALUE-BIND`, and the first `MULTIPLE-VALUE-BIND` happens during
boot.  A worker issues one `arch_prctl(ARCH_SET_FS, block - 0x10000000)` as its
first act.  The self slot at `0x10000C30` holds **the base, not the block**, for
the same reason: the main thread's is BSS zero and correct.

**WHAT IS DELIBERATELY OUT OF THE WINDOW, because a wrong answer is silent:**
`0x10000148` (keyword table), `0x10000158` (intern counter), `0x10000160/68`
(code bounds), `0x10000170` (package table), `0x10000080/88` (globals alist,
symbol table) sit inside the same address range and are process-global — a
per-thread copy of the code bounds reads zero and breaks `FUNCTIONP` on thread
2.  The window is an explicit **SET** of slots, not a range.
`+CLOSURE-ENV-ADDR+` is out too: on x86-64 the closure environment is **R13**.

**EVERY OTHER IMAGE IS UNCHANGED BY CONSTRUCTION.**  Compiler flag off = the bit
is never emitted; back-end flag off = no prefix and widths 4..7 mask to 0..3;
aarch64/i386/interp mask unconditionally.  Only `build-generic-cli` sets both.
The one hand-computed length in the tree — SETJMP's `lea rax,[rip+N]`, which
counts bytes to the end of its own trap block — is **15 not 14** when the window
is on.

**MEASURED, `test/hosted-thread-lisp.lisp`, 100 runs each, same harness
(`test/classify-thread-lisp.sh`):**

| | pass | clean death | ran-but-failed | HANG |
|---|---|---|---|---|
| `c187941` (before) | 91 | 6 | 1 | **2** |
| after | **100** | 0 | 0 | **0** |

**ACCEPTANCE:** `test/hosted-mv-handler.lisp`, 24 of 24 — two threads, 400
iterations each, a forced collection every 25, per iteration a TRUNCATE each
thread reconstructs, a three-value return checked in full, an unwind through
`handler-case`, a NESTED unwind whose inner handler itself unwinds, and a
three-value return ACROSS an armed `handler-case`.  Both barrier timeouts 0.
**And the fix removed must fail:** `test/hosted-mv-handler-unsync.lisp` is the
same binary and workload with MODE 1 (thread 2 skips `%TLS-INSTALL`) — **3 of 3
died rc=139**.

**THAT CONTROL IS PROBABILISTIC, NOT DETERMINISTIC — CORRECTED 2026-08-23.**
The damage is a race between two threads over one window, so a run in which
they never interleave badly comes back CLEAN.  Independently measured over 12
runs: **11 detected the missing fix, 1 survived**.  (A later 12-run batch on
the N-regions binary scored 12 of 12; same coin, different toss.)  A single
clean run of this control is therefore not evidence that the fix is
unnecessary.  Read the RATE over at least a dozen runs, never one result.  The
"3 of 3" above is a sample too small to have shown this and should be read that
way.

**BOUNDARY, stated:** the compiler baked *into* the image keeps `*TLS-WINDOW*`
nil, so a function compiled by the RUNTIME JIT emits absolute window accesses.
Identical on the main thread (base 0), wrong on a worker.  Runtime EVAL on a
second thread was never attempted anyway.

### N threads, and spawn takes a CLOSURE

`%SPAWN-THREAD` took a **raw native entry address**, and
`net/hosted-actors-post.lisp` had one stack, one thread block and one TID word —
**exactly two OS threads**, and a body that had to be a zero-argument top-level
`DEFUN`.  A closure could not be a thread body, so a thread could carry **no
state of its own**.

Now a table of **16** threads, each with its own stack, per-thread window (FS),
per-CPU block (GS), TID word, and a **Lisp closure** as its body.
`%MAKE-NATIVE-THREAD` takes a function and returns a handle;
`%NATIVE-THREAD-ALIVE-P` / `%JOIN-NATIVE-THREAD` read the TID word **the kernel
clears** on exit, not a flag the thread set about itself.

**How a closure reaches a thread that cannot be passed an argument:** the clone
stub enters the child with a bare `call rbx` on a fresh stack.  So the child is
always the same zero-argument **trampoline**, and what varies is a **slot
number** it picks up from the table.  Spawning is serialised by a lock and a
handshake — publish slot, spawn, wait for the child's ack — so "which slot am
I?" has one answer while any child is reading it.  The child acks **before**
running the body: the ack means "I have read my slot".

**Order inside the trampoline is load-bearing:** the per-thread window FIRST
(the clone stub starts the child on the window its spawner prepared; with none
prepared the thread's values and handler frames are the spawner's until this
returns), then per-CPU block and CPU id, then the closure.

The 16 per-CPU blocks and the thread table live in the thread page, grown 8 KB →
336 KB; nothing at a lower offset moved.  The actor band only ever had room for
two per-CPU blocks.

**ACCEPTANCE:** `test/hosted-many-threads.lisp`, 12 of 12 — eight threads, eight
closures over eight different captured values, all eight through a spin-budget
barrier with **0 timeouts**, each summing its OWN K 200000 times and required to
produce exactly `K*200000`, and all eight gettids / CPU ids / window bases
pairwise distinct and none the driver's.

**THE NEXT THING IN THE WAY, and it is not the thread layer:** a thread that
**allocates** needs a **GC region** of its own, and `%HA-CARVE` produces exactly
**two** out of region 0.  So 16 threads get everything except a region, and the
eight-thread body is fixnum arithmetic, raw memory and syscalls.  Carving N
regions is a change to the carve.  Until then a thread-per-client server can
have its threads but not its conses.

### Sixteen regions, one per thread — a thread that can cons

`%HA-CARVE` now produces **one region per thread slot** (`%HA-MAX-REGIONS` = 16),
each with its own semispace pair, its own 64-byte control block at band
`+0xA000 + 64i`, its own root window bounded by **that thread's** stack, and its
own collection count.  `%HA-FIT-REGIONS` decides how many the heap affords —
sixteen at 896 MB semispaces, **never fewer than two**, so an image that only
ever afforded the historic pair carves the historic pair at the historic
addresses and `*HA-R1-FROM*` / `*HA-R2-FROM*` still name them.  `%THR-MAX-THREADS`
is now *defined as* `%HA-MAX-REGIONS`, so a slot without a region cannot exist.

**A thread gets its heap exactly when it can have one.**  The spawner
initialises the slot's region before the clone (it is the side that knows the
stack it just mapped, and the only side that may compute the metadata scale);
the trampoline adopts it *after* stamping its CPU id, because which
active-region cell it writes comes from that stamp.  All of it is gated on
per-CPU active-region storage being ON — with the mode word off, every
`%GC-SET-REGION` writes one shared word.  Mode off ⇒ no region ⇒ this layer
behaves exactly as it did.

**ACCEPTANCE:** `test/hosted-many-regions.lisp`, **106 checks**.  Eight threads,
eight heaps, twelve forced collections each, all eight inside one barrier at
once; each block's own count 0 → 12 (eight counters, not one); worker *i* holds
400+7*i* links and must walk back **its own** answer, so eight different
numbers; with the workers gone the driver collects its own region twice and
every worker's heap **and** control block is bit-for-bit identical across it,
with the checksum asserted **non-zero** first and all eight asserted
**distinct**; `%GC-COUNT-FOREIGN-REFS` over all **56 ordered pairs** = 0 with a
positive control of 1; region 0 collected **0** times; 85 collector entries
while another collector was already inside.

**Two defects the test found, both real.**  (1) The per-thread record was 64
bytes and the heap fields did not fit — a region control block written at
`rec+0x40` landed on the *next* record's STATE word, so eight threads came back
on slots 1,3,5,…,15 and four of the audited regions were never initialised.
Records are 128 bytes now.  (2) Eight identical chains give eight **identical**
checksums: `%GC-SUM-RANGE` folds to 24 bits and the regions are 16 MB = 2^24
apart, so the only thing that differs between two live heaps is exactly what it
masks away.  "Region B is unchanged" would have held if B held C's data.

### The sb-thread / sb-bsd-sockets surface, and two compiler bugs it exposed

`net/sb-thread-shim.lisp` and `net/sb-sys-shim.lisp` are the **SBCL
compatibility surface** glass asks modus for — `SB-THREAD`, `SB-BSD-SOCKETS`,
`SB-POSIX`, `SB-SYS`, `SB-ALIEN`, and `SB-EXT` (which **did not exist** in this
image: measured, `(find-package "SB-EXT")` ⇒ NIL, while glass says
`sb-ext:posix-getenv` 34 times).  Both are **evaluated at boot from a baked
source string**, like `net/genera-compat.lisp` and for one more reason: these
packages exist ON THE HOST AND ARE LOCKED, so merely *reading*
`sb-thread::threadp` host-side is a package-lock violation.  `MODUS_NO_SB=1`
skips both.  The features pushed are `:SB-THREAD` and `:SB-BSD-SOCKETS` and
**not** `:SBCL`.

**ACCEPTANCE:** `test/hosted-sb-thread.lisp` (44 checks) and
`test/hosted-sb-sockets.lisp` (52 checks).

**THE JIT DID NOT KNOW ABOUT THE PER-THREAD WINDOW.**  The runtime co-init set
`*X64-TLS-WINDOW*` (the translator half) and **not** `*TLS-WINDOW*` (the
compiler half, which is what *sets* the width bit).  So every JIT-compiled
`MULTIPLE-VALUE-BIND`, `HANDLER-CASE` and `UNWIND-PROTECT` reached the MAIN
thread's window from whatever thread it ran on.  Measured before the fix: a
JIT-compiled thread body whose whole content was `(handler-case 222 (error (c)
-1))` died with an MVM CALL-IND through a non-callable target, while
MULTIPLE-VALUE-BIND and LOOP in the same position were fine — the shape of a
shared **handler-frame stack**.  One `setq` in `mvm/build-cli-common.lisp`.

**`SYSCALL3` FROM JIT-COMPILED CODE RETURNS THE SYSCALL NUMBER** when a global
read is in the same function.  Measured, no shim involved:

```
(defvar *a* <an address>)
(defun f3 () (syscall3 39 *a* 0 0))            => 39      ; NOT the pid
(defun f4 (x) (syscall3 39 x 0 0))             => 804095  ; correct
(defun f2 () (let ((a *a*)) (syscall3 49 41 a 16))) => 49
(defun f1 (fd a len) (syscall3 49 fd a len))   => -9 (EBADF), correct
```

The syscall IS issued; the RESULT is wrong, and a non-negative wrong result is
indistinguishable from success to a caller checking for `-errno`.  That is how a
`socket-bind` that appeared to succeed left a socket bound to nothing.
**FIXED 2026-10-21 (3a15e60) — it was the INTERPRETER, not the JIT.**  Any
INTERPRETED SYSCALL3/SYSCALL6 (a toplevel form; a DEFUN from a LOADed file until
the hot JIT compiles it; script DEFUNs are JIT'd eagerly, hence "intermittent")
returned its own number: the interpreter's syscall arms sat after the
FRAME-ALLOC no-op range `[#x100, #x8000)`, which swallowed traps #x0502/#x0503/
#x050B.  Fixing that exposed COMPILE-SYSCALL6 loading arguments into V4..V6
without saving them (the interpreter keeps REGS there); it saves them now.
*(2026-09-27 note, kept: these four shapes then returned the right pid on
multi-arch — they were JIT'd, so they never reached the interpreter.)*  Routed around: the shim issues no syscalls at all, and
`net/hosted-sockets-post.lisp` gained an AOT `%SBS-*` floor it calls instead.

**`(LISTEN stream)` ON A DRAINED SOCKET ANSWERED T** — fixed, via a
`%FD-INPUT-READY-P` seam whose conservative default lives where `LISTEN` can see
it (`mvm/cl-fileio.lisp`) and whose real zero-millisecond `poll(2)` lives where
`poll` can be called (`net/hosted-sockets-post.lisp`).

**THE CEILING, MEASURED.**  8 threads x 20 000 locked increments through the AOT
primitives is EXACT, five batches running, slots and regions reused correctly.
The same 8 threads at 2000 iterations **through runtime-JIT-compiled code**
fault NON-DETERMINISTICALLY inside the MVM (`LONGJMP with no active
handler-case`, `unknown opcode #x4 at PC N`).  Region 0 collected **zero** times
in every such run, so it is not the documented region-0-from-a-worker-stack
hazard; not thread count (4 threads faults too), not slot reuse, not the futex
primitives.  It is bounded to **calling a runtime-JIT-compiled function from a
worker thread, at a rate**, and it is the ceiling that stands between the shim
and running glass.

### GLASS'S OWN RFB SERVER RUNS ON MODUS AND SHAKES HANDS WITH A REAL VNC CLIENT

Four things, in the order they were found, and one wall.

**THE SHIM WAS PORTABLE-SHAPED IN ITS ARGUMENTS AND SHIM-SHAPED IN ITS
INITARGS.**  `net/sb-sys-shim.lisp`'s socket class named its slots `sock-type` /
`sock-protocol` — correctly, because `:type` is also a DEFCLASS slot option —
and then named its INITARGS after the slots.  An initarg is not the slot's name
and is not ours to choose: `sb-bsd-sockets` spells it `:TYPE`, and glass writes
`(make-instance 'sb-bsd-sockets:inet-socket :type :stream :protocol :tcp)` five
times.  Every one died at the first socket a real program opened.  The slots keep
their names; the initargs are now `:TYPE` and `:PROTOCOL`.

**AND THE DESCRIPTOR IS OPENED AT MAKE-INSTANCE, WHERE SBCL OPENS IT.**  The
first draft opened it lazily and argued nothing in glass depended on the earlier
point.  True of glass, false of the surface: `socket-file-descriptor` on a fresh
socket answered NIL here and a descriptor under SBCL, one accessor call away.
A shim has to be portable-shaped in WHEN, too, wherever that is observable.

**FIND THE GAPS ALL AT ONCE OR PAY A BUILD EACH.**  The shim is baked into the
image, so discovering gaps by running glass costs one rebuild per gap and only
ever finds the gaps on the path the first client takes.
`test/run-glass-shim-audit.sh` asks the WHOLE surface in one run, in the shape
glass writes it (every probe is a transcription of a named call site), with
**SBCL run first and required to score 100%** so a wrong probe is reported as a
harness bug rather than a modus gap.  It went **22 ok / 20 GAPS -> 42 ok / 0
GAPS** across two builds instead of twenty.

**THE FILE-STREAM STAGING PAGE WAS ONE PAGE FOR THE WHOLE PROCESS, AND THAT IS
SILENT DATA CORRUPTION.**  `mvm/cl-fileio.lisp` stages every raw read and write
through `*IO-BUF-ADDR*`: `%FS-WRITE-BYTE` stores the byte there and then issues
`write(2)` from it, so two threads writing to two DIFFERENT descriptors send
each other's bytes.  **Measured: 327 680 bytes** — one RFB raw rectangle at 1280
wide with glass's default banding — **written by one thread and read by another
came back with 73 933 bytes wrong**, while the identical transfer on one thread
was byte-perfect, and nothing signalled.  Fixed by making the page a SEAM
(`%FS-IO-PAGE` in cl-fileio, historic behaviour) overridden per-CPU in
`net/hosted-sync.lisp` by last-defun-wins — the same seam `%SOCK-IO-BUF` already
uses, at +0x2000 in the per-CPU block.  It defers to the old page unless per-CPU
mode is on, so a single-threaded `./modus` maps nothing new.  After it: 48 KB
across two threads in **1 ms, zero bytes wrong**.

**WHAT NOW RUNS.**  `test/run-glass-serve.sh` stands up GLASS:SERVE — glass's
own `src/rfb.lisp`, loaded from the glass tree, on glass's own TCP-LISTEN, with
glass's per-client reader AND sender threads — and points `test/glass-rfb-client.py`
(Python, not modus, generating its own expected image) at it.  **The handshake
completes end to end**: ProtocolVersion, security type None, SecurityResult,
ClientInit/ServerInit with all ten pixel-format fields checked against glass's
values (note `big-endian-flag` **0**, where modus's own minimal server in
`test/rfb-static.lisp` says 1 — two different legal wires, two clients) and the
desktop name.  17 client-side checks pass.

> **SUPERSEDED — the frame arrives.** This wall fell to per-thread dynamic
> binding; see the dynbind section below (`EMIT-DYNBIND-ROOT-SCAN`,
> `run-glass-serve.sh` 5 of 5 with 0 pixels differing). The diagnosis in this
> section is kept because the *ingredients-pass-in-isolation* measurements are
> still true and still useful — what was wrong was the conclusion that the
> nesting mattered. Do not restart from here.

**THE WALL: THE FRAME NEVER ARRIVES.**  With `:WAKE NIL` the sender polls
forever and delivers nothing; with a real WAKE the server process **dies
outright, with no condition and no output**, immediately after the client is
counted in.  Every ingredient passes in isolation, measured this round:

* `RFB-SENDER-LOOP` itself, on a worker, producing a correct **4112-byte** Raw
  update that a peer reads back;
* a worker writing 4112 bytes to the SAME stream the main thread is parked
  reading — 0 wrong;
* timed `CONDITION-WAIT` on a worker, **200/200**;
* `WITH-MUTEX` / `WITH-RECURSIVE-LOCK` acquired on a worker, including one the
  main thread used first, and contended both ways;
* a struct slot written by main AFTER a worker is already polling it — seen;
* `FORMAT` on a worker, to `*error-output*` and to `t`;
* a blocking `READ-BYTE` on main not starving a worker.

What is left is the runtime-JIT concurrency ceiling named in the section above:
glass is LOADED AT RUNTIME, so `rfb-sender-loop` is JIT-compiled, and it is
called from a worker thread at 60 Hz.  `test/run-glass-serve.sh` is the thing
that will notice when that lifts.

**— WRONG ON BOTH COUNTS, AND MEASURED WRONG.  IT WAS TWO DEFECTS AND NEITHER
WAS THE JIT.  See THE FRAME IS DESCRIBED below.**

**TWO INSTRUMENTS THAT LIE, AND COST HOURS BEFORE THEY WERE CAUGHT.**

* **`GET-INTERNAL-REAL-TIME` IS A CALL COUNTER, NOT A CLOCK.**  It returns 1, 2,
  3 on successive calls and is unmoved by a real `(sleep 3)`.  So every "busy
  wait until N ms have passed" written against it returns after N CALLS — which
  made a worker thread look BLOCKED when it had simply not been given a
  microsecond.  `GET-UNIVERSAL-TIME` is correct; `SLEEP` is correct (verified
  against wall time: `(sleep 5)` costs 5 s of real time and no user time).
  glass uses `get-internal-real-time` as a real unit throughout `rfb.lisp`.
  **FIXED (243b265) — it is clock_gettime(CLOCK_MONOTONIC) now; see THE CLOCKS
  ARE CLOCKS below.**
* **`#'NAME` RESOLVES LATE.**  Saving `#'f` and then redefining `f` gives you
  the NEW `f`, so the classic diagnostic wrapper calls itself until the stack
  dies.  Replace outright when instrumenting; do not wrap.

### THE FRAME IS DESCRIBED: the empty update was a LOOP bug, not a thread bug

**THE SERVER WAS SENDING FOUR BYTES THAT MEANT "ZERO RECTANGLES FOLLOW".**  Read
off the wire with a permissive Python client that dumps whatever arrives instead
of asserting: `00 00 00 00` — a FramebufferUpdate header with `n-rects = 0`.  The
client then waited forever for pixels the server had already decided not to
describe, which is what "the frame never arrives" was.

The cause is in **this repository's LOOP**, and it is CLHS 6.1.3: COLLECT,
APPEND and NCONC are ONE accumulation category, and this LOOP gave them one
accumulator EACH, returning whichever was declared first.

    (loop for k in '(1 2 3) if (evenp k) collect k else nconc (list k k))
      => (2)          here (before)        => (1 1 2 3 3)   SBCL

That is glass's `BAND-RECTS` verbatim: rectangles short enough to need no
banding took the COLLECT arm and were described; rectangles TALL enough to need
banding took the NCONC arm and were **dropped**.  A 96-row framebuffer banded at
`*MAX-BAND-ROWS*` = 64 came out as NIL.  Fixed in 6a9a72a by making the three
kinds share one variable AND one representation (all three accumulate reversed —
`REVAPPEND` for APPEND, which copies; `NRECONC` for NCONC, which may destroy —
and ride COLLECT's existing closing NREVERSE).

**AFTER IT**, on the wire, from `test/run-glass-serve.sh`'s own server: two
rectangles, `(0 0 128 64)` and `(0 64 128 32)`, 49180 bytes, pixels matching the
image the Python client generates for itself.  The 96-row screen in that test
was chosen on purpose — a 64-row one would have needed no banding and passed
this whole time.

**AND THE SERVER STOPPED DYING.**  Before: `SIMPLE-ERROR | MVM LONGJMP (TRAP
#x0511) with no active handler-case`, process gone.  After: server side PASS, 8
checks, 0 failed, listener closed, fd probe unchanged.

### AND THE SECOND DEFECT, BISECTED: IT IS NOT THE JIT

The client still does not get the whole frame: the transfer stops at **32785
bytes**, three bytes into the SECOND rectangle's header.
`test/run-glass-send-worker.sh` is that stop with the RFB session removed — one
socket, one worker, one `GLASS:SEND-RECTS`, and a Python peer that computes
49180 itself and checks every pixel.  Four arms differing ONLY by which wrappers
`RFB-SENDER-LOOP` puts around the call:

| arm | wrappers | result |
|---|---|---|
| plain | none | 49180 bytes delivered |
| tx | `(let ((glass::*tx* (list 0))) …)` | 49180 bytes delivered |
| lock | `(glass::with-fb-locked (fb) …)` | 49180 bytes delivered |
| **both** | the two, **nested**, as the sender loop nests them | **32785, then the process dies** |

So the STOP is not the socket, not the encoder (`WRITE-RECT-RAW`'s output for
both bands is byte-perfect written to a FILE from the same worker), not the
thread, not the concurrent reader (measured with the main thread parked in
`READ-BYTE` on that stream and without — no difference), and not either wrapper
alone.

**THE THREE COMPLETING ARMS ARE NOT CLEAN, AND THIS TABLE SAID THEY WERE.**
They deliver every byte, but on SOME MACHINES exactly one pixel arrives as
`0x000000`.  This was first written up as "every pixel correct" on the strength
of a handful of runs on one box — a sample reported as a property, and it sent
two people at the wrong target.  What is actually established:

* index **2591** = (31,20) on one machine, in all three completing arms;
  **2528** = (96,19) on another, in an earlier run.  **The index MOVES between
  environments**, so it is not a fixed structural offset — not an encoder or a
  buffer boundary.
* the value is **ZERO both times**, and zero is what `MAKE-FRAMEBUFFER` fills
  with, so it reads as **one lost STORE**, not one wrong value.
* it does **not** reproduce on the second machine at all: 14 consecutive clean
  runs of the shipping binary, plus 3 more built with `MODUS_GC_R14=33554432`
  so collections fire constantly — and that binary was verified **byte-identical**
  to a fresh build of the same commit, so the tree is reproducible and the
  variation is environmental, not a build difference.
* **`MODUS_GC_R14` IS A BUILD-TIME KNOB, NOT A RUNTIME ONE** (`build-generic-cli.lisp`
  reads it with `posix-getenv` while building).  Setting it on the command line
  of `./modus` does nothing and silently looks like "no collections happened".

`test/glass-send-worker.lisp` now grades the FRAMEBUFFER through glass's own
`FB-GET`, before the port is announced and again after serving, because a
client reporting a bad pixel cannot tell a store lost while PAINTING from a
byte lost on the WIRE.  **`FB-SELFCHECK` is the line to read**: non-zero before
serving = the paint lost it; `bad=0` before with the client still seeing a zero
= the encode or the transport lost it.  The client also counts every bad pixel
now, groups them into runs and prints stream byte offsets, so "one lost store"
and "a corrupted region" stop being indistinguishable.

**AND IT IS NOT THE JIT.**  The whole family reproduces IDENTICALLY under
`MODUS_NO_JIT=1` — three runs each, same failure, same place.  So
`%JIT-ENTRY-FOR`'s per-region `(%gc-count)` re-bake stamp and the unlocked
`*jit-page-cache*` are **not what is in the way**, whatever else may be wrong
with them.  Both were standing hypotheses; both are dead.

**WHAT THE EVIDENCE POINTS AT INSTEAD — the RUNTIME-LOCK REGION HOP.**  Not
proven, and stated as a lead rather than a finding:

* A hot loop reading its source array from a GLOBAL (so every iteration is a
  `SYMBOL-VALUE`, which takes the runtime lock and hops the active region to
  region 0) hands a worker back a `(unsigned-byte 8)` array whose element 0 is
  the CHARACTER `#\V`.  The **identical** loop with the array hoisted into a
  local — no hop — is correct on two successive workers.  Same binary, same run
  length, one difference.
* A run of that shape left a file in the working tree literally named
  `#<?STALE-FORWARDED-191>`: a global whose value was a pathname STRING came
  back, on a worker, as a stale forwarding pointer, and `WITH-OPEN-FILE` created
  a file named after the printed representation of the wreck.
* The mechanism that would explain it is already named in this file: `%RT-ENTER`
  parks the caller's frontier and loads REGION 0's from its control block, but
  the MAIN thread allocates in region 0 **from registers, without the lock**, so
  the block's frontier is stale by however much main has consed since its last
  hop.  "Two threads in region 0 with one parked allocation frontier between
  them" is exactly what `%RT-LEAVE-LOCKED`'s own docstring says the lock exists
  to prevent — and the lock does not cover main's ordinary allocation, because
  region 0 IS main's heap.
* Region 0's collection count is **0** throughout, so this is not the documented
  "region 0 must not collect from a worker stack" hazard.

The obvious shape of a fix is to stop region 0 being two things at once: either
give the main thread a region of its own so region 0 is only ever the
lock-protected shared heap, or give each CPU its own non-collecting slice of
region 0 for locked-section allocation so no two threads ever share a frontier.
Both are carve changes and neither was attempted.

### — AND THAT LEAD IS REFUTED.  DO NOT CHANGE THE CARVE.

It was the most substantial thing anyone had, and it is wrong.  Three
measurements, on a reproducer that fails **8 of 8**:

* **THE HOP ALONE IS HARMLESS.**  A worker taking the runtime lock 200 000
  times — hopping into region 0 and back — while the main thread conses
  continuously **outside** the lock: chain intact, 0 corrupted walks, rc=0.
  If loading a stale parked frontier were the defect, this is the shape that
  would show it.
* **THE POSITIVE CONTROL DOES NOT FIX IT.**  Wrapping the main thread's
  allocation in `%RT-ENTER`/`%RT-LEAVE` by hand — so no thread can be in
  region 0 while main advances it, which is exactly what the proposed carve
  would buy — leaves the failure **6 of 6, unchanged**.  The control was
  verified to be real: `%RT-ENTER` is fbound and moves the lock's acquisition
  counter at `0x10000DE0` by one.
* **THE MAIN THREAD IS NOT INVOLVED AT ALL.**  With `MAIN_ROUNDS=0` — main
  allocates nothing whatever after spawning — the failure reproduces
  identically.  A two-thread heap race that survives one thread doing nothing
  is not a two-thread heap race.

The staleness *precondition* is real but narrow, and was measured rather than
assumed: over a loop with no explicit global read, region 0's parked frontier
moved **19 201 920 bytes** while the loop's own conses account for 3 200 000 —
the evaluator itself hops constantly, so the block is republished far more
often than the mechanism needs.  (`GET-ALLOC-PTR` reads **0** from evaluated
code and cannot be used as the live frontier in a script; the control block's
`+0x30` field is what to read.)

**WHAT IT ACTUALLY IS, narrowed to one operation.**
`test/run-worker-intern.sh` is self-bisecting — four arms, one loop, one
worker thread, differing only in the loop body:

| arm | what it does | result |
|---|---|---|
| cons | conses | clean 3/3 |
| format | `FORMAT NIL` — allocates strings | clean 3/3 |
| intern-same | INTERNs ONE name repeatedly — takes the lock, searches the shared table | clean 3/3 |
| **intern-fresh** | INTERNs a NEW name each time — takes the lock AND **adds** to the table | **clean 0/3**, `MVM LONGJMP (TRAP #x0511) with no active handler-case` |

So it is not consing on a worker, not allocating on a worker, not taking the
runtime lock on a worker, and not searching the shared tables from one.  What
is left is **adding** to them.  The signature is the glass sender's, exactly.

**AND IT IS LAYOUT-SENSITIVE, WHICH IS NOW A PROPERTY OF THIS WHOLE CLASS
RATHER THAN A SURPRISE.**  Whether a given arm dies moves with the LENGTH of
the interned names and with whether the loop body reads a global:
`(format nil "XR-~D" i)` with a literal prefix passes 5/5 where
`(format nil "~a~D" *pfx* i)` with the same prefix in a global fails 4/4.  A
single clean run of any of these means "not reproduced in this shape", never
"correct" — the same lesson the pixel-2591 story taught, and the reason the
runner defaults to three runs per arm and reports a rate.

### THE ROOT CAUSE, MEASURED: a worker's INTERN puts the symbol in the WRONG REGION

`%RT-ENTER` exists so that the shared runtime tables and everything reachable
from them live in **region 0** — that is the whole argument of "A LOCK ALONE IS
HALF THE FIX" above, and it is why the locked section hops the heap at all.

**IT DOES NOT.**  `test/run-worker-xregion.sh` asks where the objects actually
are, with `%GC-WORD-OF` for the addresses and `%GC-COUNT-FOREIGN-REFS` for the
audit, at collection count 0 so nothing has had a chance to dangle yet:

| arm | last object | its name | foreign refs, region 0's live span -> the worker's region |
|---|---|---|---|
| strings (control) | the worker's region | — | **0** |
| **intern** | **the worker's region** | **the worker's region** | **508** (516 on another run) |

So it is not merely the NAME STRING computed before the call, which was the
obvious suspect: **the symbol object itself** is allocated in the worker's
region, and region 0's tables then point at it.  That is the forbidden
direction of the one rule per-region collection rests on, created once per
fresh intern, and nothing enforces it.

**AND IT IS FATAL RATHER THAN UNTIDY, WITH A CONTROL.**  Those pointers are not
on the worker's stack, so the worker's own collector never updates them.  Force
ONE collection of the worker's region after interning and the process takes
**SIGSEGV, 3 of 3**.  The identical shape — same loop, same length, same strings,
same forced collection, differing only in that the results are KEPT rather than
INTERNED — survives **3 of 3**, with every object correctly moving
(`721EE898A769 -> 721F205FF9E9`) and its re-lookup still `EQ`.

That is why `intern-fresh` in `test/run-worker-intern.sh` dies and the other
three arms do not, why it is layout-sensitive (it bites when the worker's region
happens to collect), and why the glass sender dies with the same
`MVM LONGJMP (TRAP #x0511)` signature: glass interns while it serves.

**THE FIX IS A DESIGN QUESTION, NOT A PATCH**, which is why none was attempted:
intern in the owning region and accept that the tables are then per-region; or
COPY the name into region 0 and allocate the symbol there, which means the
locked section must own the allocation rather than merely hop the frontier; or
make the tables' region explicit and give every shared-table write a barrier.
The audit is the acceptance test for whichever is chosen —
`test/run-worker-xregion.sh` goes green when a worker's fresh intern stops
leaving a pointer behind.

### — AND IT NAMED THE WRONG INTERN.  THERE ARE TWO, AND THEY FAIL DIFFERENTLY

The section above, and the whole per-actor-store design drawn against it, say
`%INTERN-SYMBOL-PKG` is the operation that allocates a worker's fresh symbol in
the worker's region.  **It is not, and it never was on this tree.**
`%INTERN-SYMBOL-PKG` is wrapped in `%RT-ENTER`/`%RT-LEAVE`, and `%RT-ENTER`'s
whole job is to make **region 0** the active heap for the duration — so a fresh
symbol interned through it *on a worker* is allocated in region 0, beside the
table at `0x10000088` that registers it, and leaves **no** region-0 -> worker
pointer.  Measured three ways: the symbol's machine word lands below the carve
in region 0's span while a `CONS` made on the same worker two lines earlier
lands in the worker's region; `%GC-COUNT-FOREIGN-REFS` is unchanged across 8 and
across 20 fresh interns; and `(%RT-ENTER)` on a worker really does move
`(%GC-REGION)` to `0x10000040` and back.

**THE OPERATION AT FAULT IS `CL:INTERN`** (`mvm/cl-packages.lisp`), which is
under no lock at all.  Its create-new-symbol branch allocates the CL symbol
(`%MAKE-CL-SYMBOL`), its name string and the package symtab entry in the
**calling thread's** region and then links all three into structures that live
in region 0 — the shared intern table **and** the package object's own internal
symtab (`%PKG-SET-INTERNAL` of a `%SYMTAB-ADD`).  Both red tests take that path
and neither takes the other one: `test/hosted-worker-intern.lisp`'s fatal
`intern-fresh` arm calls `CL:INTERN`, and `test/hosted-term-xregion.lisp`'s
symbol case reaches it through `TERM-DECODE-STEP`'s tag-6 arm.

`test/run-intern-layers.sh` is the instrument — three arms, one loop, one
worker, one process each, the audit and the spans and the direction identical
between them, with the shared table's COUNT as the odometer so an arm cannot
score zero by quietly interning nothing:

| arm | body | clean | audit |
|---|---|---|---|
| `str` | K strings | **10 / 10** | 0 |
| `low` | K fresh `%INTERN-SYMBOL-PKG` | **5 / 10** | **0** on every run that completes |
| `cl` | K fresh `CL:INTERN` | **0 / 8** | **+44** at K=20, every run, process never dies |

**SO THERE ARE TWO DEFECTS AND ONLY ONE OF THEM IS THE DOCUMENTED ONE.**

* **D1, `CL:INTERN`'s cross-region pointers** — deterministic (8 of 8), linear
  in K (+36 at K=20, +296 at K=200 on the probe this grew out of), and the
  process never dies: it reports the number and exits on the check.  This is
  the `29` `test/hosted-term-xregion.lisp` reports.
* **D2, the low-level intern is lethal at about one run in two, and the
  cross-region mechanism does not explain it** — `low` dies 5 times in 10 with
  `MVM LONGJMP (TRAP #x0511) with no active handler-case`, the campaign's
  headline signature, *while its audit reads zero on every run that survives*.
  `str` at 10 of 10 rules out "any loop on a worker dies".  What `low` does and
  `str` does not is take the runtime lock and hop the active region; that is a
  **suspect, not a finding**.

**D2 IS WHY THE OBVIOUS FIX IS NOT AVAILABLE.**  The obvious fix for D1 is the
remedy this tree already applies to `%INTERN-SYMBOL-PKG`: wrap `CL:INTERN` in
`%RT-ENTER`/`%RT-LEAVE` so the symbol, its name and the symtab cons are
allocated in region 0 beside the tables that point at them.  Bracketing a
`CL:INTERN` call site by hand — no rebuild, the definition untouched —
reproduces the signature **at K=1, deterministically**, and a sub-bisect inside
the create path put the death at the first `GETHASH`/`PUTHASH` on the shared
table rather than at the allocation (`%MAKE-CL-SYMBOL` and
`%CL-SYM-SET-PACKAGE` both complete).  **That sub-bisect is NOT reliable and is
recorded as a lead only**: the same operations in a slightly different function
shape pass 3 of 3, which is this campaign's documented layout-sensitivity, and
a single run of any of these means "not reproduced in this shape".

**WHAT IS THEREFORE STILL OPEN**, restated so the next attempt starts from the
right place: the acceptance criterion is unchanged and correct (`region 0 ->
worker` 29 -> 0), but the code to change is `CL:INTERN`, not
`%INTERN-SYMBOL-PKG`; and D2 has to be understood first, because every proposed
remedy for D1 — hop the region, delegate to an owner, or keep a per-actor store
— runs on the same worker-side machinery that is killing `low` half the time
today.  **A fix for D1 validated on a substrate that fails 5 in 10 cannot be
told from luck.**

### D2 IS NOT THE COMPILATION MODE, AND IT IS NOT THE INTERN: MAIN ALLOCATES OVER A WORKER'S OBJECTS IN REGION 0

**FIRST, THE HYPOTHESIS THAT WAS LEFT STANDING IS DEAD.**  The section above
ends by naming ONE unmeasured difference between the red `low` arm and the
green `test/hosted-thread-lisp.lisp`: the green one's loop is AOT-compiled
inside the image (`%TL-SELFTEST`) while the red one's is runtime-compiled
`--script` code.  It could not be settled from a binary that did not contain
the loop, so `net/hosted-intern-probe.lisp` puts it there — `%IP-WORKER`, a
line-for-line copy of `test/hosted-intern-layers.lisp`'s worker, baked into the
blob — and `test/hosted-intern-aot.lisp` runs EITHER that copy OR an identical
script-side copy, in one process shape, from one binary, chosen by an
environment variable.  Everything the loop is called from is runtime-compiled
in both; the only thing that moves is where the loop was compiled.

**BOTH FAIL.**  `test/run-intern-aot.sh`, 10 runs per cell, survived / died /
hung classified separately:

| mode | arm | survived | died | hung |
|---|---|---|---|---|
| aot | str | **10** | 0 | 0 |
| aot | low | **0** | 9 | **1** |
| aot | cl | 0 | 10 | 0 |
| rt | str | **10** | 0 | 0 |
| rt | low | **3** | 7 | 0 |
| rt | cl | 0 | 10 | 0 |

AOT is not better; on this sample it is worse, which is within this campaign's
documented layout-sensitivity and should not be read as "AOT is worse".  The
`cl` cells are the audit's positive control and answer **+43 (aot) / +44 (rt)**
in the forbidden direction, so the instrument is live in both modes and a zero
from `low` is a real zero.  **The compilation mode is not the variable, and
glass being LOADed at runtime is therefore not what stops the frame.**

**SECOND, THE STATEMENT IS NOT ABOUT INTERNING.**  `test/run-intern-shape.sh`
removes one thing at a time from the red arm — same worker, same K, same
`%INTERN-SYMBOL-PKG` call, one named difference each, 10 runs per arm:

| arm | what it is | survived | died | hung |
|---|---|---|---|---|
| `bare` | the loop and NOTHING else — no audit, no count, no returned list | **3** | 7 | 0 |
| `count` | bare + the shared table's COUNT | 0 | 10 | 0 |
| `audit` | count + the O(heap) foreign-ref sweep (today's `low`) | 0 | 10 | 0 |
| `list` | bare, returning a list consed in the worker's region | 0 | 8 | 2 |
| `outer` | bare, with ONE `%RT-ENTER`/`%RT-LEAVE` around the whole loop | 0 | 8 | 2 |
| **`main`** | **the same loop on the MAIN thread** | **10** | 0 | 0 |
| `str` | K strings on the worker — the allocation control | **10** | 0 | 0 |

So it is not the audit, not the table count, not the returned list and not lock
granularity — and it is not `%INTERN-SYMBOL-PKG`, because the identical loop on
the MAIN thread is 10 of 10.  What `bare` does that `main` and `str` do not is
**allocate in REGION 0 from a thread that is not region 0's owner.**

**THIRD, MEASURED IN ADDRESSES: MAIN WRITES OVER WHAT THE WORKER ALLOCATED.**
`test/hosted-region0-frontier.lisp` has the worker allocate TWO marked conses
in one function microseconds apart, differing in exactly one thing — `hot` under
the runtime lock (so, region 0, which is also main's heap and which main
bump-allocates from its REGISTERS, outside the lock) and `own` outside it (the
worker's own region, which nothing else touches).  Both hold `123456789 .
987654321`; the driver reads both back after the join.
`test/run-region0-frontier.sh`, 20 runs:

|  | |
|---|---|
| runs that reported | 17 of 20 (3 died before they could, 0 hung) |
| the worker's **region 0** cons came back CHANGED | **5 of 17** |
| the CONTROL — its **own-region** cons changed | **0 of 17** |
| both changed (would mean the worker, not the region) | 0 of 17 |
| the worker's fresh symbol landed inside the span main allocated during the worker's life | **17 of 17** |

First corrupted example: `hot @ 132208071466369  car 45  cdr 84`.  Same worker,
same function, same instant, one region apart.

**AND THE STALENESS SUB-HYPOTHESIS IS REFUTED IN THE SAME FILE, WHICH IS WHY
THAT FILE IS THE INSTRUMENT AND NOT AN ARGUMENT.**  The obvious mechanism —
"region 0's parked frontier is BEHIND main's live one, so a worker allocates
underneath main" — is **wrong as stated**: probed atomically inside one compiled
function (everything passed in as arguments, because an implicit global here is
a `SYMBOL-VALUE`, which takes the lock, which REPUBLISHES the field and
manufactures a false answer), main's live frontier and region 0's parked
frontier are **49 bytes apart** — one cons — and stay so.  mvm-eval hops so
often that the field is essentially always current.  *A first version of this
file read the two in successive TOPLEVEL forms and measured a megabyte of gap
that was purely the evaluator's own allocation in between; that number said
nothing and is the reason the probe is a compiled function now.*

What is left is the narrower and worse thing: the two are in step **at hop
boundaries only**.  While a worker holds the lock and bump-allocates region 0
from the parked field, main is NOT in the lock and keeps bump-allocating region
0 **from its own registers**, which the worker's advance never touches; and
main's next hop parks its register value back over the worker's advance.  Two
mutators, one region, two copies of one frontier.  That is exactly what
`%RT-LEAVE-LOCKED`'s docstring says the lock exists to prevent, and the lock
does not cover main's ordinary allocation because region 0 IS main's heap.

**AND IT EXPLAINS THE GREEN TEST, WHICH NOTHING ELSE DID.**  `%TL-SELFTEST`
puts the MAIN thread in a carved region of its own — `(%gc-region-enter rcb2)`
before it spawns — so region 0 there is **nobody's mutator heap**, its frontier
is only ever moved by lock holders, and there is no second copy.  100 of 100.
Everything red in this campaign runs main in region 0; everything green does
not.

**WHY THIS IS NOT THE LEAD "— AND THAT LEAD IS REFUTED" ALREADY KILLED.**  All
three refutations there are about the HOP, which allocates nothing in region 0:
200 000 lock acquisitions on a worker are clean, 20 hops with no intern are 6 of
6 clean, and `MAIN_ROUNDS=0` still fails.  That last one is the important
distinction — **"main's loop does not cons" is not "main does not allocate"**:
main is still evaluating the script, and mvm-eval allocates in region 0 on every
form.  The claim here is about a worker that ALLOCATES in region 0, which none
of those three shapes does.

**WHAT IS NOT ESTABLISHED, STATED PLAINLY.**  (1) No fix was attempted or
measured.  (2) The corrupted-cons rate (5 of 17) and the `bare` death rate (7 of
10) are consistent with one mechanism but were not shown to be the same event —
nothing here traces a specific death to a specific overwrite.  (3) The obvious
remedy shape is the one the green test already embodies — stop region 0 being
two things at once, by giving the main thread a region of its own so region 0 is
only ever the lock-protected shared heap.  **CLAUDE.md warns "DO NOT CHANGE THE
CARVE" against the refuted lead; that warning was earned against a DIFFERENT
claim and this one has not been tested, so it is a candidate and not a plan.**

### SHAPE A ("MAIN LEAVES REGION 0") IS DEAD AT ITS GATE — probed, not built

The candidate above was gated before building: hop main into slot 0's carved
region — the region the carve has always reserved for it ("SLOT 0 IS THE MAIN
THREAD'S AND ITS REGION IS SPARE", net/hosted-actors.lisp) — mid-script, and
measure what actually happens.  `test/hosted-mainhop-probe.lisp` /
`test/run-mainhop-probe.sh`.  Every number below is 10 of 10 or 5 of 5,
deterministic; the control arm (`MAINHOP_CONTROL=1`, identical script, hop and
forced collection skipped) survives 5 of 5 with every publication row at **+0**,
so each instrument answers both ways.

**THE PARTS THAT WORK, measured (P1/P2, 15 of 15 each):** post-hop, a cons
lands in main's region; a fresh `%INTERN-SYMBOL-PKG` symbol STILL lands in
region 0 (the lock hop keeps routing shared allocations); FORMAT works; and
region 0's frontier is **exactly still** under compiled lock-free work — the
literal gate question "does main allocate region 0 outside the lock after the
hop" is answered **zero**.  One region, one frontier: that half of shape A is
sound.

**WHAT KILLS IT: region-0-resident structures point into main's region, and
main's region cannot collect without stranding them.**  Three witnesses, one
mechanism:

1. **Publication is pervasive and is mostly the READER (P3).**  region 0 ->
   main's-region references, re-counted after each kind of evaluated toplevel
   form: DEFUN +12, heap-valued DEFVAR/SETQ +13, heap-string global +15, even a
   bare FORMAT form +14, one CL:INTERN +18 — ~12–18 per toplevel form
   REGARDLESS of kind, i.e. it is the evaluation/read machinery itself (every
   fresh source symbol goes through `CL:INTERN`, the D1 defect, now committed
   by MAIN), not an enumerable set of user-visible sites.  Control: all rows
   +0.
2. **One FORCED collection of main's region dangles a DEFVAR'd heap value
   immediately (P4, 15 of 15).**  `(setq *l* (list 10 20 30 40))` then one
   `%ha-collect-here`: the argument-passed chain survives (conservative stack
   root), the list read back through the globals table is garbage
   (100 -> a different junk word every run).  The post-hop DEFUN and the
   CL:INTERN'd symbol happened to survive in 15 of 15 — do not lean on that;
   the DEFVAR is the proof.
3. **The FIRST natural collection of main's region kills the whole script
   (P5, 15 of 15), even when the allocating loop is compiled.**  ~48 MB of
   `make-string` inside one compiled function -> main's 16 MB region collects
   -> death in the LOAD machinery (`load-read-error-stops-load` /
   `load-toplevel-form-swallowed`, TYPE-ERROR): the load loop
   (`%load-from-stream`, mvm/cl-eval.lisp) reads and evals on main, and
   the pre-hop stream/table structures in region 0 hold pointers into main's
   region that the collection never fixes — `EMIT-GC-TRAMPOLINE` scans the
   fixed tables' ROOT SLOTS and Cheney-walks only the collecting region's
   to-space, so region-0 INTERNALS are never walked (confirmed by reading
   translate-x64.lisp:5445ff against the observed deaths).

**THE CONTROL IS WHAT MAKES THE MECHANISM CLAIM TIGHT.**  In the control run
the SAME ~48 MB workload made region 0 itself collect naturally, once, with
main inside it — **and evaluated code survived**, because when region 0
collects, the tables are INSIDE the collecting region and the whole graph is
forwarded consistently.  Same workload, same collector, same code — the only
difference is whether the dangles cross a region boundary.  (Region 0 at probe
start: 654 MB semispace, 302 MB live — so region 0's own natural collections
are a real, occasionally-taken path today, at least under compiled code.)

**CONSEQUENCE.**  Shape A as "main enters its own region at bringup" cannot
carry an evaluator: any script that allocates ~16 MB after bringup dies at
main's first collection, and loading glass evaluates far more than that.  It
would pass the small reproducers and die at `run-glass-serve.sh`.  The honest
alternatives, in order of what is now known: **shape B** — one frontier IN
MEMORY for region 0, bumped by main and lock-holders alike (touches allocation
codegen on the hottest path, but requires none of the above to be solved) — or
shape A plus walking/repairing region-0 internals on every other region's
collection, which is a collector redesign.  The D1 story is unchanged and
shape-independent: `CL:INTERN` publishes caller-region objects into region-0
tables from ANY thread, and the probe measured it doing so from main at
~12–18 refs per evaluated form the moment main is not in region 0.

### B-LITE LANDED (b372b57): locked sections allocate in an IMMORTAL ARENA, and CL:INTERN joins them — the collision and D1 are dead

**THE DESIGN, sized before building.**  Full shape B (region 0's frontier in
memory, bumped by everyone) would touch >=49 R12 frontier sites + 13 gc-check
emissions in translate-x64, 11 interpreter alloc sites, and eventually the
aarch64 twin — the hottest path, gated.  **B-LITE** costs one file:
`%RT-THREADS-ON` carves a **32 MB arena** off the top of region 0's semispace
(`%GC-REGION-SHRINK` — the same gesture `%HA-CARVE` makes — plus a parked-limit
clamp for the main-not-in-region-0 shape), and each CPU gets a **1 MB slice**:
a 64-byte block whose `+0x30/+0x38` the existing `%GC-REGION-ENTER` parks and
loads, entered at outermost `%RT-ENTER`, refilled from the arena under the
mutex when headroom < 64 KB, persisted per-CPU by the ordinary leave-side park.
A locked section touches region 0's frontier NEVER; main's registers and every
worker's slice advance with no coordination.  **The arena is OUTSIDE the
collector's bounds** — the trampoline reads from/to/size from the region block
at collection time, so no collection ever evacuates or overwrites it: IMMORTAL,
no re-carve, no epoch, nothing to go stale.  Cost of immortality, measured: 128
bytes per fresh locked intern (percall, K=20 — the only shape that survives
measuring pre-fix; K>=100 in one hold died 14 of 14) -> ~260K fresh interns per
process.  Exhaustion falls back to the old path COUNTED (arena words `+0x18`).
Default-off: no bringup, no gate, no arena, byte-for-byte.

**AND `CL:INTERN` RUNS UNDER THE LOCK, WITH THE NAME COPIED THERE**
(mvm/cl-packages.lisp): a signal-safe wrapper hoists the arg-count check,
package resolution and the string designator BEFORE the lock (a longjmp out of
a held lock leaves it held), and the locked body's create branch `COPY-SEQ`s
the caller-region name — stored uncopied it left ~2 region-0 -> worker refs
per fresh intern (+41 at K=20 with the lock alone).  Found/inherited paths
stay copy-free (immortal-arena burn per lookup would be wrong).  Plus
mvm-eval: the eval/JIT **caches are not populated off-main**
(`%MVM-ON-MAIN-THREAD-P`) and `*MVM-LAST-MV*` is cleared as soon as latched at
all three seams.

**MEASURED, final binary, all rates:** frontier probe **0/20** corrupted with
20/20 reporting (pre-fix control on the same probe: 2/8 corrupted + 2 dead);
intern-layers str/low/cl **10/10 each**; worker-intern cons/format/intern-same/
**intern-fresh 5/5 each**; shape arms bare/count/audit/list/outer/main/str
**10/10 each, 0 hangs**; worker-xregion both arms PASS;
`test/run-term-xregion.sh` string/symbol **0 refs, 3/3 each**;
`test/run-intern-collect.sh` — **the SIGSEGV subject as a standing test**: K
fresh CL:INTERNs on a worker then TWO forced collections of its own region,
every symbol EQ after both — **10/10**.  Full bar green including
classify-thread-lisp 100/0/0.

**DECOMPOSITIONS THE ACCEPTANCE FORCED, each now in a test:**
* **The historic xregion "29" was 2 real + 27 pollution.**  Measured on the
  pre-fix binary: symbol case alone = **2** (the symbol + its name — exactly
  the create path's stores); the other 27 were the STRING case's worker result
  crossing the region boundary BY POINTER through the join box, counted by the
  next worker's audit over its reused span (the sweep covers garbage).
  `run-term-xregion.sh` runs one case per process; its `joinshare` case
  DEMONSTRATES the join-by-pointer residual on purpose and doubles as the
  audit's in-vivo positive control.  **Thread return values crossing regions
  by pointer is a real, named, open residual.**
* **The last +1 was the interpreter's MV hand-off global** — `*MVM-LAST-MV*`
  holds the most recent 2-valued call's `(count . secondaries)` cons from
  whichever thread ran; on a worker that is a worker-region cons in a
  region-0-reachable global.  Verified exactly: clearing that ONE word took
  the audit 1 -> 0.  It is the per-thread-window campaign's explicitly
  deferred interpreter state; the tests that audit interning measure, REPORT
  and clear it, in that order.
* **Audits must sweep the arena** — `il-fwd`/`xr-fwd`/worker-xregion's sweep
  now cover `[%RT-ARENA-BASE, %RT-ARENA-ALLOC)` too, or the fix would have
  gone green by moving objects out of the swept span.

**OPEN REGRESSION, LEFT VISIBLE — the shim audit's 327680-byte two-thread
transfer probe dies on arena binaries** (TYPE-ERROR escaping an ARMED
handler-case — the wrecked-condition shape), in the audit's exact shape only.
Discriminated hard, all rated: pre-arena binary **5/5 PASS**, arena binaries
**0/5**, a carve-disabled build **3/3 PASS**, slice-path-disabled-at-runtime
(after real bringup — the first attempt disabled before `%RT-THREADS-ON` ran
and the carve re-armed it, a trap for the next person) **3/3 PASS**, so the
shrink is exonerated and it is the SLICE PATH ENGAGED.  Every reduction fails
to reproduce the discriminant: sequential spawn stress 3/3 clean, minimal
spawn+sockets+transfer shapes die on the PRE-FIX binary too (and three
"passing" single runs of those reductions were all small-sample lies —
re-rated to 0/3).  Slice/lock state reads sane at the death point.  Mechanism
NOT identified; the ingredients in the audit's shape are prior thread spawns +
sockets + an evaluated reader closure + a big concurrent transfer in one
process.

> **SUPERSEDED — the partition was honest and the wall has since fallen.** The
> `both` arm was never a distinct failure mode: the byte count could not see a
> corrupted counter, and the real defect was a worker's special binding
> publishing its value into region 0's globals table. Fixed by per-thread
> dynamic binding, below. The partition recorded here was correct at the time
> and is why the search moved to the right place.

**AND THE WALL IN FRONT OF GLASS IS UNMOVED, WHICH IS THE HONEST PARTITION:**
`run-glass-send-worker.sh` plain/tx/lock deliver **49180/49180** and `both`
still stops at **32785** with `MVM LONGJMP (TRAP #x0511)` — byte-identical to
the pre-fix record.  The collision was real and is fixed; it was never that
wall.  glass-load 13/13, rfb-static PASS, glass-fb md5-identical;
`run-glass-serve.sh` still times out on the client (downstream of the `both`
wall).  The next campaign starts at the `both` arm: the nested
`*tx*`-special-binding + `with-fb-locked` pair on a worker.

### THE `both` WALL IS DOWN: A WORKER'S SPECIAL IS BOUND IN ITS OWN STORAGE (51ef582)

**IT WAS THE SHALLOW BINDING, AND THE PROOF WAS A BETWEEN-ARM CONTROL.**  Modus
shallow-binds specials (`compile-let-with-specials`): save the global cell into
a lexical, `set-symbol-value` the new value, restore in an unwind-protect.  So
on a worker `(let ((glass::*tx* (list 0))) …)` conses **in the worker's region**
and then writes that cons into the globals table, which lives in **region 0**.
That is the forbidden direction; the worker's collector is copying, so the cons
is moved or reclaimed and the region-0 slot is never updated — the cell is
re-issued as fresh allocation while `*tx*` still names it and its CAR comes back
a `CHARACTER`.  `txfr` (`*tx*` = a fresh cons) went `FR[pre]=0 → FR[post]=1`
while `bothnilfr` (`*tx*` = NIL — nothing to publish) stayed 0, with the same
nesting, the same recursive lock and the same 17 collections of the worker's
region between them.

**THE FIX IS THE GENERAL ONE, and three cheaper shapes are dead.**  A thread's
dynamic binding now lives in **that thread's own storage** — what SBCL does with
per-symbol TLS indices — and never enters the region-0 globals table.  Rejected,
with reasons, so they are not re-proposed: *keeping the value alive in the
binding's stack record* (it stops being collected but the copying collector
still MOVES it and nothing updates the region-0 slot — a use-after-free traded
for a stale pointer); *copying the value on publish*, the `CL:INTERN` arena
route (interning copies a STRING whose identity nobody holds, but a special can
be bound to any object and **`EQ` is observable** — `*tx*` must be the same cons
`TX+` increments); *evaluating the initform in the arena* (fixes
`(let ((*x* (list 0))))` and not `(let ((*x* some-existing-worker-object)))`,
i.e. passes the test and leaves the general case broken).

**WHERE IT LIVES, AND WHY NOT WHERE THE PLAN SAID.**  Each thread's 4 KB
per-thread window block: `blk+0xC50` next-free entry, `blk+0xC58` depth stored
**tagged** (the collector untags with one SHR, exactly like the MV count),
`blk+0xC60` onward 58 entries of `[key][value]`.  ***THE STANDING CLAIM THAT
"`0xC38..0xFFF` ARE UNCLAIMED" IS FALSE AS AN ADDRESS RANGE*** — it is true only
of window OFFSETS.  `0x10000DA8` (thread page), `0x10000DB8` (the RT gate),
`0x10000DF0/DF8` (socket page), `0x10000E00…` (MCGC config), `0x10000F08` (GC
region) and `0x10000FF8` (per-CPU mode) all live in it and are process-global;
claiming them as window offsets would have given every worker a private copy of
the collector's own configuration.  So the entries are addressed **absolutely**
from the thread's own base (`%DYNB-BLOCK`, via the existing self slot at
`0x10000C30`) and **no window offset was added at all** — a worker's block bytes
`0xC50..0xFFF` are private memory nothing else addresses.

**A RAW PER-THREAD WORD IS NOT A GC ROOT**, and that is the half of this that
cannot be skipped.  The precise root set is the fixed list in
`EMIT-GC-TRAMPOLINE`, so `translate-x64` grew `EMIT-DYNBIND-ROOT-SCAN`: exactly
DEPTH value words, reached through `EMIT-TLS-BASE` just as the MV-extras loop
is — the collector runs on the thread that hit its own limit, so the stack it
walks is that thread's.  Emitted into both the copying trampoline and the
pinning collector's twin, gated on `*X64-TLS-WINDOW*` so every other image is
byte-identical.  Without it this would be the first rejected shape with the
staleness merely moved, and `test/hosted-dynbind.lisp`'s `*bit-survive*` is the
check that catches exactly that.

**DEFAULT-OFF BY CONSTRUCTION.**  The gate is `(mem-ref #x10000DB8 :u32)` — the
**same word `%RT-ENTER` already tests** — so a single-threaded `./modus`, every
bare-metal image and every ANSI gate runner pays one 32-bit load and a branch on
the read path and reaches the identical code.  **The MAIN thread of an armed
image is unarmed too** (its FS base is 0, so `%DYNB-BLOCK` answers 0 and it
shallow-binds exactly as before), and that is correct rather than a gap: main
*is* region 0's mutator, so a binding main publishes creates no cross-region
pointer.

**FOUR PLACES, NOT ONE.**  `compile-let-with-specials` emits `%DYNBIND` /
`%DYNUNBIND` instead of `SET-SYMBOL-VALUE` at its three sites; **`cl-packages`'s
`SYMBOL-VALUE` override needed the same three lines as prelude's**, because it
is the one that actually runs in any image with a package system
(last-defun-wins) and editing only prelude would have been dead code in
`./modus`; `SET-SYMBOL-VALUE` hits this thread's binding first so a `SETQ`
inside a `LET` cannot go round the back; `PROGV` is the sixth entry point and
takes the same pair.  `%TLS-INSTALL` empties the stack before arming, because
blocks are reused when thread slots are.

**`%DYNUNBIND` TRUNCATES, IT DOES NOT POP**, and the difference is load-bearing:
a `LET*` of two specials evaluates its inits INSIDE the unwind-protect, so a
throw out of the second leaves the first bound and the second not while the
cleanup still runs BOTH restores — and the restores run in binding order, not
reverse.  Truncating to the entry whose key matches is right in both cases,
because by the time a cleanup runs every inner binding has already been popped
by its own.  Overflow at 58 nested specials is an honest `ERROR`, not a silent
shallow bind: a shallow bind there is the publication this exists to prevent
*and* would desynchronise the stack.

**MEASURED, all rates, on one build:**

| | |
|---|---|
| `run-glass-tx-cell.sh txfr` | **`FR[post]` 1 → 0**, 3 of 3, spans non-vacuous (r0span 109 MB, wspan 16.7 MB, wgc **17**), grade monotone 0/4/32784/49180/49180 |
| `run-glass-tx-cell.sh bothnilfr` | `FR[post]` 0, 3 of 3 — the between-arm control still answers 0 |
| **`run-glass-tx-cell.sh both`** | **5 of 5 delivered 49180/49180, 0 of 5 overwritten** (was 0 of 5, stopping at 32785 with `MVM LONGJMP (TRAP #x0511)`) |
| `run-glass-send-worker.sh both` | 49180/49180, `FB-SELFCHECK bad=0` before *and* after |
| **`run-glass-serve.sh`** | **5 of 5** — a real Python VNC client, **0 pixels differing** from the image it generates itself, 2 rectangles, 12288 distinct values |
| `run-glass-serve.sh 3` | **4 of 4**, three concurrent clients, each byte-perfect |

**AND A LANGUAGE TEST, BECAUSE "NO FOREIGN REFS" IS NOT "CORRECT".**  A
mechanism that dropped every worker-side binding on the floor would score zero
foreign refs and pass `txfr` perfectly.  `test/hosted-dynbind.lisp` asks the
CL questions — `EQ` exact, restore, shadow/unshadow, `SETQ` inside a binding not
leaking past it, non-local exit, `LET*` inits seeing earlier bindings, a special
this thread never bound still reading the process-wide value, `PROGV`, and
survival of the bound object across this thread's own collections — as one
bitmask, run on MAIN and on a WORKER so a difference between them is a failure
rather than a story.  **3 of 3 clean (8191/8191) on the fix; 3 of 3 FAIL on a
control binary built from `0634eb5`, at exactly one bit** — 8191 − 7167 = 1024 =
`*bit-survive*`, the bound object not surviving the worker's own region
collections.  Deterministic, one bit, both directions: that is what a positive
control looks like.

**FULL BAR GREEN**, every count exact: thread-lisp 29, sb-thread 44, sb-sockets
52, mv-handler 24, many-threads 12, many-regions 106, threads 18, mutex 18,
sleep 13, blocking-receive 29, actors 20, actor-regions 48, percpu 19,
ctx-switch 12, spinlock 11, thread-gc 39, thread-gc-concurrent 55,
thread-regions 36, thread-actors 38, region-gc 23, region-gc-roots 32,
region-gc-depth 7, region-gc-actors 53, gc-forced-stress 4, term-roundtrip 27,
socket-server 33, glass-load 13/13, rfb-static PASS, `glass/fb` md5
`b021d08a2b47fa871d8c0735a0141f6a`, **classify-thread-lisp 100 pass / 0
clean-death / 0 hang of 100**.

**TWO THINGS THE CONTROL BUILD SETTLED THAT WOULD OTHERWISE HAVE BEEN BLAMED ON
THIS CHANGE**, both re-run on a `0634eb5` worktree build:
* `build-checks`'s `implicit-global-setq = 124 (baseline 123)` and
  `unresolved-function = 45 (baseline 40)` are **identical at `0634eb5`** — the
  baselines in `build-checks.lisp` are stale, and this change adds none.
* the shim audit's known arena regression is **unchanged**: `rc=1` after 25 ok
  on **3 of 3 runs of each binary**.  Its SBCL reference half is still
  `42 ok / 0 gaps`.

**STILL OPEN, STATED:** `SET-SYMBOL-VALUE` of a special this thread has NOT
bound still writes the shared table with a caller-supplied value — a different
operation with its own cross-region story, untouched here; `BOUNDP` walks the
table, so a special bound only per-thread reads as unbound on that thread; the
58-binding ceiling; and `kiln modus-rfb PORT` was not run.

### THE MAIN THREAD'S BINDINGS ARE ITS OWN TOO (2026-11-27)

"The MAIN thread of an armed image is unarmed too ... and that is correct"
(above) was right for the collector and wrong for CL: main bound shallowly in
the globals pair, so every other thread read main's bindings --
`(let ((*x* :main)) (join-thread (make-thread (lambda () *x*))))` answered
`:MAIN` (SBCL: the global), and secp256k1-fast's per-call scratch specials made
main and a worker share scratch.  Main now has a binding stack of its own in a
worker block's layout, x86-64 hosted only: 24 KB of BSS at `#x10020000`, its
segment delta in `#x10000D60` (low byte a flag).  mvm/prelude.lisp THE MAIN
THREAD'S BINDING STACK has the design; the shape:

- **Log mode** (no thread yet): main binds shallowly as before, and every
  LET / PROGV also pushes `[key][replaced value]`, inline at fixed addresses
  (compiler `%MLOG-PUSH-FORM`).  **`%RT-THREADS-ON` turns the log into deep
  bindings** (`%DYNB-MAIN-ARM`), so a binding main already holds when the first
  thread starts -- the LET around MAKE-THREAD, LOAD's `*PACKAGE*` -- is main's.
- **Deep mode**: main pushes and pops like a worker (inline fixed-address paths
  in `%DYNBIND` / `%DYNUNBIND`).  Reads and SETQs keep the inline cell path when
  main's FILTER byte for the key is zero: `%EMIT-SHALLOW-THREAD-GATE` takes the
  key, so that byte's address is a constant.
- The collector scans main's entries in both modes (`EMIT-MAIN-DYNB-SEG`).
- LOAD's `*PACKAGE*` / `*READTABLE*` are a real LET now (they were setq/restore).
- Other targets leave `#x10000D60` zero: main binds shallowly, as before.

`test/run-thread-bindings.sh` holds it against SBCL line for line.  Cost on
the x64 CLI: a single-threaded LET of 3 specials +30% (the log), reads
unchanged; after a thread has run main's LET is ~2x what it was (a worker's is
~7x); image +0.8 MB.

**Hosted AArch64 too (2026-11-27)**, at the same `#x10020000` (x86-64's was
`#x10010000`, AArch64 main's handler-frame stack, until 2026-12-23).  The block
is a LAYOUT key, `:MAIN-DYNB` (hosted-layout-env.lisp `ENABLE-LAYOUT-THREADS`, only where
the region is not moved: no conv delta, not PC-relative, not Darwin -- those
keep main's shallow binding), so every literal of it is
`(%LAYOUT :MAIN-DYNB #x10020000 OFF)` in runtime source (`%LAYOUT` takes a
literal offset now; x86-64 has no such key and takes the default, so the build
checks it: fixed-addresses.lisp CHECK H4) and `%MAIN-DYNB-BASE` in the
compiler; x86-64 compiles the same addresses.  The image's compiler learns the key right after
init-all-globals (`*CLI-EARLY-LAYOUT-SOURCE*`), BEFORE the JIT co-init sets the
whole layout: a LET compiled at runtime inlines the log push at that address.
Roots: `EMIT-AARCH64-DYNBIND-ROOT-SCAN` (delta 0 = main: the block #x10000D60
names) and `EMIT-AARCH64-WINDOW-ROOT-SCAN` (another thread's window that is
the low block).  `test/main-dynb-gc.lisp` churns region 0 under main's
bindings in both modes: with the AArch64 scan left out its deep section dies
4 of 4.  `run-thread-bindings.sh WRAPPER` passes on the aarch64 CLI (it drops
that CLI's pre-existing `WARNING: undefined function: %...` stderr lines).
Cost under qemu-aarch64 (TCG; relative only): single-threaded 3-special LET
+10%, after a thread +25%, reads unchanged, a worker's LET unchanged.

### MODUS:MAKE-CHANNEL — messages between threads that cost the shared heap nothing (2026-10-14)

`modus:share` (and `join-thread`'s result) copies into the runtime lock arena —
~8.9 KB per 1000-char string — and that arena is reclaimed only by a
STOP-THE-WORLD collection of region 0, so passing messages that way stops every
thread every few thousand messages.  `net/modus-channel.lisp` (baked after the
thread shim): one shared byte ring per channel, made once; `channel-send`
encodes in the SENDER's heap and copies BYTES in (not objects, so the guard has
nothing to refuse), `channel-receive` decodes fresh in the RECEIVER's heap.
Plain data only (numbers, chars, strings, symbols by name, lists, simple and u8
vectors, hash tables); anything else signals in the sender.  `:modus-channel`
on `*features*`.  Measured: 20 000 x 1 KB worker -> main, 0 arena bytes, 0
region-0 collections, ~95 us/message (`modus:share`: 3 stop-the-world
collections for the same).  `test/hosted-channel.lisp` (56 checks, x64 +
aarch64).  It surfaced a TYPEP bug: a general vector matched EVERY
non-character element type, `(vector (unsigned-byte 8))` included — fixed
(CLHS upgrade rule), with `make-sequence` of `(vector single-float)` now packed.

### THE COOPERATIVE ATOMICS ARE SMP-SAFE — except %ATOMIC-CAS, which is not

`net/cooperative-atomics.lisp`'s `%ATOMIC-CAS` / `%ATOMIC-INCF` / `%ATOMIC-DECF`
were plain read-modify-writes whose entire atomicity argument was "nothing
preempts a running actor".  Native threads falsified that, and the file is **not
inert**: `mvm/build-cli-common.lisp` bakes it as `*GENERA-COMPAT-TEXT*` and
`%INSTALL-GENERA-COMPAT` evaluates it at boot in **every CLI image**, so a
portable threading library that finds `:GENERA` in `*FEATURES*` — which is the
whole point of advertising it — lands on these.

**INCF AND DECF NOW TAKE A TTAS SPINLOCK ON `+OP-ATOMIC-XCHG+`, GATED ON
`%RT-THREADS-LIVE-P`.**  Not a mutex: `%MUTEX-LOCK` is inside the
`(and (eq *cli-arch* :x64) (not *cli-bare-metal*))` group, and bare metal must
not be a special case.  Not a call to `SPIN-LOCK` either, and that is the one
non-obvious choice — `SPIN-LOCK` is overridden to `(defun spin-lock (addr) nil)`
in `arch-x86`, `arch-aarch64`, `arch-raspi3b`, `arch-arm32*`, `arch-rpi-cl` and
`32bit-overrides`, so which definition wins is a per-build load-order question
and a lock that silently degrades to a no-op is the failure mode this campaign
keeps paying for.  The gate is the *threads* predicate, not a hosted test:
`%RT-THREADS-LIVE-P` is in `mvm/prelude.lisp`, outside the hosted-only group, so
bare-metal SMP arms the same word and these flip by themselves.

**`%ATOMIC-CAS` IS DELIBERATELY UNTOUCHED AND STILL UNSAFE.**  It is blocked on
an INSTRUCTION — `XCHG` is an *unconditional* exchange, and no back-end has a
compare-exchange.  It could have been wrapped in the same spinlock and would
then be internally correct, **for callers that route every mutation of the place
through these macros** — which is precisely the assumption a CAS exists to avoid
needing.  A lock-based CAS passes a lock-based test suite and lies to the first
caller that mixes it with a plain `SETF`.  Its FALSIFIED marker stands.

**THE UNARMED PATH IS UNCHANGED, AND THE PROOF IS STRONGER THAN "SAME CODE
EMITTED".**  This file is never compiled at build time — `read-file-text` puts
it in the image as TEXT — so a control build from the parent commit and the
product build have a **byte-identical native code section**: same md5
(`afafea96902714063b8a6da1b910f54e`), `scripts/fndiff.py` **5034/5034 functions
identical, TOTAL DELTA +0**.  The whole change is 96 592 bytes of embedded
source string.  Within that string the gate-off branch is character-for-
character the old macro body; an unarmed image pays one load of `#x10000DB8`
and a branch, exactly what `%RT-ENTER` and `%DYNBIND` already cost it.  It is
**not** byte-identical *emission* for the operation itself — a runtime gate
cannot be — and saying so would be an overstatement.

**THE LOCK IS `#x10000FE0`, WITH AN ACQUISITION COUNTER AT `#x10000FE8`**, both
in the BSS gap `mvm/compiler.lisp` and `boot/boot-rpi-cl.lisp` both document as
free (nothing between the per-region table `F08..F88`, SMP-INIT's three
scheduler-lock words `FC0/FC8/FD0`, and the per-CPU mode word `FF8`), and
neither is a per-thread window slot (`%TLS-WINDOW-OFFSET-P` covers `090..138`,
`150`, `180..19F`, `400..C0F`, `C10..C37` only).  **It must not be the scheduler
lock**: `+OP-RESTORE-CTX+` zeroes `#x10000FC0` on every context switch.  The
counter is bumped inside the critical section by the armed path only, which
makes it a **two-way oracle** rather than a statistic — gate off it must not
move at all, gate on it must move by *exactly* the operation count.

**A LANDMINE FOR WHOEVER BRINGS UP BARE-METAL SMP: ZERO THE LOCK WORD FIRST.**
Hosted, that word is BSS and the kernel zero-fills it.  On bare metal the
`#x1000xxxx` window is ordinary RAM and `build-rpi-cl-repl.lisp`'s prologue
zeroes an *enumerated list* that does not include it.  Uninitialised RAM holding
a non-zero byte IS A HELD LOCK — the first `%ATOMIC-INCF` after bringup hangs.
`mvm/build-pizero2w-actors.lisp` already carries "Clear TCP send lock —
uninitialized RAM deadlocks spin-lock" for exactly this.  `%ATOMICS-LOCK-ADDR`
is a one-defun seam so a target with a different free-metadata map can move it.

**ACCEPTANCE — `test/hosted-atomics.lisp` (31 checks) + `test/run-atomics.sh`,
four threads, 20 000 operations each, TWO negative controls that fail
differently:**

| arm | result |
|---|---|
| INCF protected | exactly **80000**, acquisitions exactly 80000 |
| DECF protected | exactly **0** from 80000, acquisitions exactly 80000 |
| MIXED (+3 then −2 per iteration, so neither operation alone gives the answer) | exactly **80000**, acquisitions exactly 160000 |
| **in-process control** — the same four threads, the read-modify-write written out (character-for-character the old expansion) | lost **50 804 – 59 985** of 80000 |
| **`MODUS_ATOMICS_MODE=unsync`** — the REAL MACRO, same binary, gate cleared: one BSS word apart | lost **47 534 – 58 304** of 80000 |
| rates over 10 runs each | protected exact **10 of 10**; control lost updates **10 of 10**; 0 unclean exits |

The unarmed half is asserted with a **sentinel, not a zero**: 1000 unarmed INCFs
+ 400 unarmed DECFs must leave a planted non-zero value in the lock word intact
and the acquisition counter at 0.  A zero-vs-zero check could not tell "the gate
bypassed the lock" from "the lock was taken every time".

**NOT EXECUTED, stated rather than implied: there is no bare-metal arm.**  QEMU
`-smp 4` would give a bare-metal image four vCPUs, but PSCI `CPU_ON` is still
never called and `WAKE-IDLE-AP` is still `(defun wake-idle-ap () 0)`, so modus
runs on one of them, the gate reads 0, and the unarmed path is what executes —
there is nothing to race.  A bare-metal arm becomes runnable the day a second
core does, and it is the same test.

### DELEGATION TO A SERVICE ACTOR — what was measured before building it

The chosen fix is that allocating mutations of the shared tables are performed
by ONE owner — a dedicated service actor holding the whole interlocked set
(symbols, keywords, packages, macro tables) in its own region — which every
other thread, main included, reaches by message.  Four things were measured
first.  **Two of them are blocking, so no machinery was written.**

**1. WHICH OPERATIONS ACTUALLY HAVE TO DELEGATE.**  The seam wraps eight
operations; they are not alike:

| operation | allocates & stores? | verdict |
|---|---|---|
| `SYMBOL-VALUE` | no — `GETHASH` only | **must NOT delegate.** Still needs the LOCK: `PUTHASH` rehashes and a reader mid-rehash sees neither table |
| `%MACRO-PKG-GET` | no — lookup | must not delegate; lock only |
| `%INTERN-SYMBOL-PKG` | **yes** — allocates the symbol, stores it | **delegate** |
| `%INTERN-KEYWORD` | **yes** — same, and it is HOT (every `:foo` literal) | **delegate** |
| `%MACRO-PKG-REM` | yes — rebuilds the alist | delegate |
| `SET-SYMBOL-VALUE` | stores a **CALLER-SUPPLIED** value | **delegation does not fix it** |
| `%MACRO-PKG-PUT` | stores a **CALLER-SUPPLIED** closure | **delegation does not fix it** |

That last row is the one to face.  Delegation fixes operations whose
allocation is INTRINSIC — interning builds the symbol itself, so performing it
on the owner puts it in the owner's region.  It does nothing for operations
that store an object the CALLER already made: `(setf (symbol-value 'x) obj)`
puts a pointer to the caller's `obj` in the owner's table no matter which
thread performs the store.  Those need the value promoted (copied into the
owner's region) or the reference accepted and the invariant weakened.  Deciding
that is part of the design, not an implementation detail.

**2. THE INVERTED POINTER DIRECTION IS ALREADY FATAL TODAY.**  After this change
every thread holds references INTO the owner's region, so that region must
never collect while anyone runs.  Measured: **region 0 collects** under ordinary
pressure (count 0 → 1).  And when it does, in evaluated code, the toplevel form
running at the time is DESTROYED — one probe printed its banner twice with the
count reading 0 and then 1, i.e. the form was re-executed across the collection,
and was then swallowed.  So "the owner's region must not collect" is not a new
requirement to be designed in; it is an existing hazard this design would make
LOAD-BEARING for every thread at once.  A forced `%GC-COLLECT-HERE` on that
region is survivable; a natural one under allocation pressure is not.

**3. THE ROUND TRIP COSTS 7.8 MILLISECONDS, AND THAT IS NOT DELEGATION'S FAULT.**
A two-thread handoff — post, wake the owner, wait, be woken — measured with
`SB-THREAD`'s own mutex and condvar:

    cross-thread round trip   7 745 000 ns  = 7 745 us   -> 2 per 60 Hz frame
    direct fresh INTERN         119 472 ns  =   119 us   -> 139 per frame
    FORMAT NIL alone             61 902 ns  =    62 us

**It is not the condvar timeout**: flat at 8466 / 7848 / 7881 us for timeouts of
1 s, 20 ms and 2 ms.  Shortening the timeout by 500x changed nothing, so the
waiter is not sitting out a timeout.  `WITH-MUTEX` takes the no-timeout path,
`%MUTEX-LOCK`, which this tree documents as parking "with a 20ms timeout so a
lost wake would be a re-check rather than a hang" — and a mean of ~7.8 ms is
what you get when a large fraction of acquisitions take that 20 ms recovery.
**That points at LOST WAKEUPS in the mutex handoff**, which would be a defect
worth fixing whatever happens to delegation — glass's own `WAKE-SIGNAL` /
`WAKE-WAIT` is this exact path, at 60 Hz, against a 16 666 us budget.

So the cost of delegation cannot be honestly measured until the handoff is
fixed: any number taken now measures the lost wake, not the design.  **That is
the finding, reported with numbers rather than worked around** — and it is not
a reason to substitute main for the service actor, which would inherit the same
handoff.

**4. THE OWNER MUST TAKE THE DIRECT PATH.**  A caller that IS the owner must not
post to itself; with a service actor this is a cheap identity test at the top of
the seam (`am I the owner? then call the -1 body directly`) rather than the
delicate case it would have been with main as owner.

**AND THE SPLIT-OWNER TRAP IS REAL AND ALREADY AUDITABLE.**  Interning touches
packages, keywords ARE a package, and the macro table is keyed per package — so
symbols/keywords/packages/macros must share ONE owner, or the very same
cross-region pointer reappears between two service actors.
`test/run-worker-xregion.sh` is the instrument that would catch it: point its
audit at the two owners' regions in both directions and require zero.

### WHAT GLASS ACTUALLY INTERNS WHILE SERVING — the gate, measured

The design question was empirical: fresh interns are the only ones that are
fatal (`intern-same` is clean 3/3), so a 7.8 ms delegated round trip only
matters if fresh interns happen at frame rate.

**They do not.  They are a WARM-UP COST and they stop.**  The symbol table
(`0x10000088`) and keyword table (`0x10000148`) each grow by exactly one per
FRESH intern and not at all for a found one, so sampling their COUNT is a
fresh-intern odometer that touches nothing on the hot path — no redefinition,
no instrumentation of the seam.  A sampler thread using only primitives (no
FORMAT, no keyword literals, so it cannot intern and cannot pollute what it
measures) over a real `run-glass-serve.sh` session:

| | symbols | keywords |
|---|---|---|
| after `:glass` loads | 4070 | 439 |
| +25 ms | 4072 | 439 |
| +131 ms | 4078 | 439 |
| +233 ms | 4088 | 441 |
| **+334 ms** | **4091** | **441** |
| +437 ms … +5751 ms (47 more samples) | 4091 | 441 |

**21 fresh symbols and 2 fresh keywords for the whole serve phase**, the last
of them at 334 ms, and then **47 consecutive samples with zero growth** while a
client was connected and the sender loop was running.  So delegation would cost
21 round trips ONCE — about 164 ms at today's broken handoff — and **nothing per
frame**.  The design is affordable as it stands.

*Honest bound on that:* the sampler thread itself stopped after 5.75 s (58
samples where 1200 were asked for), so what is established is "flat for 5.4 s of
active serving", not for the whole session.  At 60 Hz that is still ~324 frames
with no fresh intern.

**`#x10000C80` IS NOT A FRESH-INTERN COUNTER.**  It looks like one — incremented
at the top of `%INTERN-SYMBOL-PKG-1`, decremented on the found path — but the
FRESH path decrements too (line 1926).  It is a re-entrancy DEPTH counter and
nets to zero.  Use the table counts.

### TERM-ENCODE SENDS SYMBOLS AND STRINGS BY POINTER — demonstrated

The copy-not-share invariant that lets actors have separate regions is supposed
to be `TERM-ENCODE`'s job.  It dispatches on exactly five shapes — NIL, cons,
fixnum, array (`#x32`), bignum (`#x30`) — and everything else falls off the end
into `;; Unknown object type — encode as fixnum`, which writes the object's own
tagged pointer and labels it tag 1.

Demonstrated rather than read (`test/hosted-term-encode-syms.lisp`), with a CONS
as the positive control:

    A SYMBOL   tag=1  9 bytes  payload=70D86CFE9509  symbol's own word=70D86CFE9509
    A STRING   tag=1  9 bytes
    A CONS     tag=2  19 bytes   <- the control: this one really is serialised

The payload IS the pointer, exactly.  **So cross-actor messages already carry
cross-region references today**, for two of the most ordinary payload types —
the same violation class that is fatal for a worker's fresh intern, sitting in
the message path.

**AND THE DECODER ALREADY HAS THE RIGHT MECHANISM, UNUSED.**  `TERM-DECODE-STEP`
has a **tag 3** arm that reads a length and bytes and calls `MAKE-STRING` — a
copy, allocated in the RECEIVER's region, which is exactly right.  It is DEAD
CODE, because the encoder never emits tag 3.  The asymmetry is the bug: the fix
for strings is to make the encoder use the arm the decoder already has, and the
fix for symbols is the same shape one level up — **encode the NAME, and let the
receiver INTERN it on its own thread, into its own namespace, in its own
region**, so the symbol and the table that points at it are co-located by
construction and the audit stays at zero without a barrier or a delegation.

Tag 1's decode arm just reads the raw word back and returns it, so today the
receiver gets the sender's pointer verbatim — no copy, no intern.

**A NOTE FOR WHOEVER BUILDS IT:** the receiver's namespace then grows with
whatever names arrive.  Bounded and fine for actor-to-actor traffic; for names
taken off the WIRE from an untrusted peer it is unbounded growth driven by a
remote party.  glass reads a protocol with fixed message types and interns
nothing from it (its 21 fresh interns are all warm-up, and they stop), so
nothing here does it today.

### THE SERIALISER COPIES WHAT IT SENDS (3cb7590) — and the decode arm that never existed

**`STRING-SET` WAS DEFINED NOWHERE IN THE TREE.**

    (fboundp 'string-set)        =>  NIL
    grep -rn "defun string-set"  =>  nothing, anywhere
    grep -rn "(string-set "      =>  net/actors.lisp:709, and NOWHERE else

`TERM-DECODE-STEP`'s tag-3 arm — read a length, read the bytes, rebuild the
string in the RECEIVER's region — filled it with that.  So the arm was dead in
**two** senses at once: nothing ever emitted tag 3, and it could not have worked
if anything had.  `(MAKE-STRING 5)` returns `"     "`, so a decode through it
gives the right LENGTH and no content — which is exactly what came back the
first time the encoder emitted tag 3, and the whole reason that attempt
(9f1a577) was reverted in 6a578a3.  `(SETF (AREF s i) (CODE-CHAR …))` exists;
that is the repair, at all three sites.

**NOW: symbols by NAME at tag 6, strings by VALUE at tag 3**, so the receiver
INTERNS on its own thread, in its own region — the symbol and the table that
points at it co-located by construction, no barrier and no delegation.

**AND THE TEST ASSERTS THE DECODED VALUE, WHICH IS THE WHOLE LESSON.**
`test/hosted-term-encode-syms.lisp` checks the TAG and the BYTE COUNT, and it
**passed an encoder that destroyed every payload it touched**.  A serialiser
test that does not round-trip is not a serialiser test.
`test/hosted-term-roundtrip.lisp` is 27 checks of `(equal (rt "hello") "hello")`
and `(eq (rt sym) (intern "…"))` through the **real staging buffer** after
`%HA-ACTORS-BRINGUP` — not a private `%MMAP-SHARED-PAGE`, which is what faulted
on CONS and sent a whole diagnostic down the wrong hole.  Every decoded value
must also be a COPY and not the sender's object, with a CONS as positive
control: if a cons ever comes back `EQ`, nothing is being serialised.

**AND THROUGH THE REAL MAILBOX — the gap that let it ship green.**  All four
actor tests in the bar exercise `TERM-ENCODE`/`TERM-DECODE` and send **only
fixnums and conses**, so a serialiser that wrecked every string and symbol went
past twenty-plus green tests without a murmur.  `SEND`/`RECEIVE` is a different
path from calling the encoder directly — `SEND` decides for itself whether a
value needs serialising and picks the buffer.

***THE MAILBOX SECTION SENDS TO SELF*** — one actor, one region — so its `EQ`
check would pass even if the decoder returned the sender's pointer.  The
cross-region half is `test/hosted-term-xregion.lisp`, below.

### LOCAL SYMBOL TABLES: the lookup chain is free, the TABLE is not

Tested before building, because the proposal was that standard CL packages
might already give it.  **Half of it do.**

**THE LOOKUP CHAIN ALREADY WORKS, EXACTLY AS SPECIFIED.**  With
`(defpackage "ACTOR-LOCAL" (:use "COMMON-LISP"))`:

    (eq (intern "CAR" "ACTOR-LOCAL") (intern "CAR" "COMMON-LISP"))  =>  T
    (package-name (symbol-package (intern "CAR" "ACTOR-LOCAL")))    =>  "COMMON-LISP"
    (fboundp (intern "CAR" "ACTOR-LOCAL"))                          =>  T

So an inherited name resolves to *the* shared symbol, its function cell is
found, and nothing is allocated — the "must not orphan shared symbols"
requirement is already met by the package system.  Measured on a WORKER, that
path leaves **`region 0 -> worker = 0`**.

**BUT A PACKAGE IS NOT A TABLE.**  `%INTERN-SYMBOL-PKG` has exactly ONE store —
the table at `0x10000088`, in region 0 — keyed by a COMPOSITE of name-hash and
pkg-hash.  Adding a package adds a key prefix, not a table:

    fresh name in ACTOR-LOCAL   -> shared table 1944 -> 1945   (grew by 1)
    fresh name in CL-USER       -> shared table 1945 -> 1946   (grew by 1)

and on a worker, 40 fresh names interned into the actor-local package leave
**`region 0 -> worker = 56`**.  Non-zero, for the same reason as before: the
symbol is in the worker's region and the table registering it is in region 0.

**SO: reuse the chain, replace the store.**  Local copies of symbols need a
genuinely PER-REGION intern table — the lookup order (own table, then inherited
tables read-only, then create locally) is already implemented and correct; what
has to change is that step three writes into a table that lives in the actor's
own region rather than into `0x10000088`.  A per-actor PACKAGE gets none of that
on its own.

**KEYWORDS ARE A SEPARATE STORE ALREADY** — `0x10000148`, not `0x10000088` — so
they need the same treatment separately, and `:foo` literals are the hot path
(`compile-keyword` emits an intern for every one).  Whether per-actor keyword
tables are acceptable is NOT yet measured; the serialised-boundary argument says
yes and that is reasoning, not evidence.

### THE PER-ACTOR INTERN STORE — feasible, designed, NOT BUILT

***READ THE CORRECTION FIRST*** — "AND IT NAMED THE WRONG INTERN" above.  This
section is a design for `%INTERN-SYMBOL-PKG`, and `%INTERN-SYMBOL-PKG` is
**not** the function that leaves the forbidden pointer: measured, it allocates
in region 0 and its audit is 0.  `CL:INTERN` is.  The shape below (default-off,
a raw per-thread slot, own table then shared read-only then create locally) is
still the right shape, but it has to be applied one layer up, where the store
is not one hash table but a hash table **and** every package's own symtab — and
there is a rooting question this section never asked: **a raw per-thread word is
not a GC root.**  The collector's precise root set is the fixed list in
`translate-x64`'s `EMIT-GC-TRAMPOLINE` (globals, symbol, keyword, package, MV
extras); a local table living in the worker's region and rooted only from a
word in the thread page would be collected out from under its owner at that
thread's first collection.  The per-thread WINDOW (FS, `%TLS-WINDOW-OFFSET-P`)
is the one per-thread store the collector can already address — `emit-tls-base`
+ offset, exactly as the MV-extras loop does — and offsets `0xC38..0xFFF` of the
window block are unclaimed.  Neither has been built.

Where the local table can live, checked rather than assumed: the per-thread
RECORD at `%THR-REC i` is 128 bytes with only `+0x00..+0x30` used, and
`%THR-PERCPU-BASE` hands out a 16 KB block per CPU at `+0x14000 + cpu*0x4000`.
Either gives a RAW per-thread word — which is the requirement, because the slot
must not be reachable from region 0, so a Lisp global cannot hold it.

**THE DESIGN POINT THAT MAKES IT SAFE IS DEFAULT-OFF.**  `%INTERN-SYMBOL-PKG` is
the hottest function in the runtime — every symbol literal, and via
`%INTERN-KEYWORD` every `:foo` — so the shape must be:

    (let ((local (%local-symtab)))          ; 0 unless this thread opted in
      (if (zerop local)
          <EXACTLY TODAY'S PATH, byte for byte>
          <own table, then shared read-only, then create locally>))

With no thread opting in, behaviour is today's by construction, so the bar
cannot move — rather than by testing that it did not.  The local path then does:
`GETHASH` in the local table; miss -> `%RT-ENTER` + `GETHASH` the shared table +
`%RT-LEAVE` (read-only, no allocation); miss -> allocate the symbol and
`PUTHASH` it into the LOCAL table **without hopping**, so both land in this
thread's region.

**THE HAZARD IS STEP THREE, AND IT IS NOT THE TABLE.**  Creating a symbol is not
one `PUTHASH`: `%INTERN-SYMBOL-PKG-1` also resolves the home package out of
`0x10000170`, fills slot 1, seeds slot 2, and re-reads the table root because
`%ALLOC-SYM3` can collect.  Duplicating that is where the bugs will be, and the
package object it stores in slot 1 is itself a REGION-0 object — a
`worker -> region 0` pointer, which is the expected direction and fine, but it
means "the symbol is entirely local" is false in detail and should not be
claimed without an audit.

**KEYWORDS ARE A SECOND, SEPARATE STORE** (`0x10000148`) on the hot path, and
whether per-actor keywords are acceptable is still REASONING, not evidence — see
above.  The test that would settle it: two actors each with `:foo`, one sending
it to the other, and the receiver's `:foo` must be `EQ` to its own with the
audit still at zero.

### THE CROSS-REGION AUDIT: strings are clean, SYMBOLS ARE NOT

Sender = the main thread (region 0).  Receiver = a worker thread, which owns its
own region (checked, not assumed).  The worker decodes, then
`%GC-COUNT-FOREIGN-REFS` runs both ways:

| payload | region 0 -> worker | worker -> region 0 |
|---|---|---|
| a string | **0** | 133 |
| a symbol | **29** | 137 |

**THE TWO DIRECTIONS ARE NOT THE SAME REQUIREMENT**, and demanding zero both
ways was this file's first mistake here — the backward number is ~150 for a
worker that has merely started up.  `region 0 -> worker` MUST be zero: those
pointers are not on the worker's stack, so its collector never updates them and
they dangle the moment its region collects — the mechanism behind
`test/run-worker-intern.sh`'s SIGSEGV.  `worker -> region 0` is EXPECTED
non-zero and violates nothing today: every symbol and global a worker touches is
a region-0 object.  What it does mean is that **region 0 must never collect out
from under a live worker**, which this tree relies on, does not enforce, and no
test exercises.

**AND THE CO-LOCATION ARGUMENT WAS WRONG.**  "The receiver interns, so the
symbol and the table that points at it are co-located by construction" — the
receiver does intern, and the symbol IS in the receiver's region, but the intern
table is the SHARED one at `0x10000088`, which lives in **region 0**.  So the
forbidden pointer is not avoided, only MOVED: region 0's table now points at the
RECEIVER's symbol instead of the sender's.  Serialising was still necessary —
the string is 0 where before the fix it shipped a raw pointer — but **it is not
sufficient for symbols**, and delegating fresh interns to the region's owner is
therefore load-bearing rather than an optimisation.  That `29` going to `0` is
its acceptance criterion.

*(A dedicated positive control that interned 400 fresh symbols on the worker was
tried and removed: it takes the process down, because that is precisely the
defect, so it could never report. The string and symbol cases are the control —
same audit, same spans, same direction, answering 0 and 29.)*

**STILL BY POINTER:** anything that is not NIL / cons / fixnum / string / symbol
/ array / bignum still falls into `;; Unknown object type — encode as fixnum`.
Narrowing that arm further without a demonstration of what lands in it would be
guessing; it remains a soundness hole for any type nobody has looked at.

**A CLAIM THAT WAS RETRACTED HERE, kept because the retraction is the lesson.**
This section once said `MEM-REF` halves on read at `:u8`/`:u32` — 104 back as
52, 5 back as 2 — and instructed the next reader to use `%GC-WRITE64` instead.
**False.**  Re-measured across every context that differed (fresh mmap page
before the band exists, the same page after, the staging buffer; `:u8` `:u32`
`:u64`; inside a `DEFUN` and at toplevel in a `LET`; reads inline in `FORMAT`
arguments and hoisted into locals): **all ten round-trip exactly**, and a second
machine could not reproduce it either.  The bogus readout came from a probe that
ALSO died on `STRING-SET` and re-executed its toplevel form, on a binary that no
longer exists.  One unexplained measurement, generalised into a rule and written
down as an instruction for someone else — the exact failure the rest of this
file exists to prevent.  **A single reading that cannot be reproduced in a
second shape is not a finding.**

**A TRAP THIS COST A CYCLE ON: `SYS-EXIT` FROM INSIDE A NESTED `LET*`/`IF` IN A
`--script` DOES NOT TAKE EFFECT.**  The process ran to the end of the file and
exited **0** while the verdict line above it said FAIL — and every runner reads
the code, not the prose.  Put the exit at TOPLEVEL; the other tests in this tree
already do.

### THE CLOCKS ARE CLOCKS (243b265)

`GET-INTERNAL-REAL-TIME` bound `T` — `(let ((t (handler-case (syscall3 201 …))))`
— so `(integerp t)` asked whether TRUE is an integer, said no, and took the
call-counter branch on every call regardless of the syscall.  And syscall 201 is
`time(2)`, whole SECONDS, reported as if it were the thousandths
`INTERNAL-TIME-UNITS-PER-SECOND` promised; on the AArch64 generic ABI 201 is
`listen(2)`.  `GET-INTERNAL-RUN-TIME` was `(defun get-internal-run-time () 0)`,
which made every `(- after before)` zero.

Both now go through a seam — `%IRT-NS` / `%IRUN-NS`, defined at 0 in
`mvm/cl-fileio.lisp` ("this target has no clock") and overridden by
last-defun-wins in `net/hosted-sync.lisp`, which is where `clock_gettime(2)` can
be called at all because it owns the **per-CPU** timespec scratch (a shared
timespec is two threads writing one buffer).  Real time is CLOCK_MONOTONIC, run
time is CLOCK_PROCESS_CPUTIME_ID.  The unit is converted in ONE place
(`%NS-TO-ITU`) so the clock and `INTERNAL-TIME-UNITS-PER-SECOND` cannot drift
apart again, and the default is now 1000000 — which is what
`build-x64-linux`, `build-x64`, `build-aarch64`, `build-aarch64-linux`,
`build-x64-cl-repl` and `build-rpi-cl-repl` all already SETQ'd it to.  The CLI
was the odd one out at 1000.

Measured on the built binary: `(sleep 2)` moves it 2000122 units = 2.000122 s;
two back-to-back calls differ by 11 units; run time over a busy loop 10786
units, over `(sleep 1)` 30 units.

**A TRAP FOR THE NEXT INSTRUMENTER: `(%GC-COUNT)` IS NOT A COUNT ON x64.**  The
field is stored raw there and `mem-ref :u64` halves it, so a count of 1 reads
back as a value whose bit pattern is a CONS tag and prints as garbage.  That
looked exactly like heap corruption after a forced collection and cost a
detour.  Read it with `%GC-META-READ`, or `(modus-int::%gc-read64 (+ (modus-int::%gc-region) #x20))`.
This is already written down under "Two traps this cost time on"; it is written
down again here because it was still walked into.

**THE HARNESSES, ALL RE-RUNNABLE, ALL SBCL-REFERENCED WHERE THAT MEANS
ANYTHING.**

    test/run-glass-load.sh        :glass loads — 13 of 13 files (its 8 + cram's 5),
                                  file list read out of glass.asd/cram.asd, each
                                  file's witness the LAST thing it defines
                                  (because modus's LOAD swallows a form that dies)
    test/run-glass-shim-audit.sh  the whole SB-* surface — 42 ok / 0 gaps
    test/run-glass-serve.sh       glass's RFB server vs a real Python VNC client
                                  (handshake passes; the frame does not arrive)
    test/run-intern-aot.sh        AOT versus runtime-compiled, same loop, same
                                  binary — the A/B that killed the last standing
                                  hypothesis.  Needs net/hosted-intern-probe.lisp
                                  baked in; every `aot' cell says SKIP if it is not
    test/run-intern-shape.sh      one difference at a time off the red arm; `main'
                                  10/10 against `bare' 3/10 is what moves the
                                  statement off INTERN and onto REGION 0
    test/run-region0-frontier.sh  the overwrite itself, in addresses, with the
                                  control INSIDE the run: two marked conses from
                                  one worker, one region apart

### THE CARVE TOOK MEMORY THAT WAS STILL IN USE — and all eight glass files load

`%HA-CARVE` takes the top ~272 MB of region 0's 896 MB semispaces for the actor
band and the sixteen per-thread regions, then **zeroes four ranges inside what
it took**.  It never asked whether anything was living there.

At boot nothing is: every selftest in `net/hosted-actors.lisp` calls
`%HA-PERCPU-INIT` on its first line, so every measurement this layer has ever
taken was taken from a nearly fresh heap.  **A REAL PROGRAM DOES NOT CARVE AT
BOOT.**  The carve is reached from `%HA-BASE` ← `%SYNC-CELL-CTL` ← the FIRST
`sb-thread:make-mutex` a program executes, and a program asks for its first lock
whenever it happens to want one.  glass wants one at
`(defvar *session-clipboard-lock* (%clip-make-lock))` — `src/clipboard.lisp`,
the fourth file — by which point loading cram's five files and glass's first
three has pushed the allocation frontier **past the carve point**.  Measured,
not inferred: with the fix in place that load reports
`*ha-carve-collections*` = **1**, which is the count of times the frontier was
found above `from0 + new0`.

**THE ZEROING WAS NEVER THE BUG, AND AN EARLIER ROUND FIXED THE WRONG HALF.**
The comment at `+0xC000` in that file records the first face of this: a non-zero
word at `%SYNC-CELL-CTL`'s spin lock, left over from region 0's from-space, hung
the first `MAKE-MUTEX` at a full core — and the answer was to zero that range
too.  That cures the hang by *widening the damage*.  All four `%HA-ZERO` ranges
were writing over live objects.

**WHAT IT LOOKED LIKE, so the shape is recognisable next time.**  The keyword
`:NAME` came back with a wrecked header, so `SYMBOLP` said NIL, so the compiler's
terminal arm reported `WARN: cannot compile #<?>, using nil` **on the next form
read** — a literal silently replaced by NIL — and the `TYPE-ERROR` that followed
carried a condition object whose own type-name slot was garbage, so
`%CONDITION-P` rejected it, so `handler-case` matched no clause (**including a
`T` clause**) and it escaped to LOAD's swallow as
`!! UNHANDLED-ESCAPE load-toplevel-form-swallowed: #(#<?111> NIL)`.

**THAT ESCAPE IS NOT A CONDITION-SYSTEM BUG.**  Two independent findings, both
measured.  (1) The signal is raised while the **toplevel form is being
COMPILED**, before the `handler-case` in it has been armed — so there is no
frame to catch it and `(handler-case (eval '…) (t (c) …))` fails identically.
(2) Where a runtime signal *is* involved, the condition's type-name is a wrecked
pointer, so every `(typep *current-condition* 'X)` is NIL by construction.
`handler-case` was doing exactly what it was told.  In the same image
`(handler-case (error "boom") (t (c) :CAUGHT))` and `(handler-case (car 5) …)`
both catch, and `*CATCH-ACTIVE*` is NIL.

**IT IS NOT A MISSED GC ROOT, AND THE MEASUREMENT THAT SETTLES IT IS `%GC-COUNT`
= 0.**  `(%gc-count)` reads **0** at boot, after each of cram's five files, after
each of glass's first three, and immediately before the failing call.  A
forwarding pointer can only be written by `copy_object`, which only runs during
a collection, and no collection had run.  The low-nibble-#xF headers are real
forwarding words — they are the tracks of the **first** collection, which the
shrink itself provokes by moving the limit below the frontier — but they are
downstream of the carve, not the cause of it.  The missed reference is not one
`scan_word` forgot: it is every object above the new boundary, which the shrink
put **outside the region** while the band overwrote it.

**THE FIX: `%HA-CARVE-ROOM`.**  Ask, before committing, whether the live
frontier (`GET-ALLOC-PTR`) is at or below the carve point.  If it is not,
**collect region 0 once** — a Cheney collection compacts the live set to the
bottom of the new from-space, which is exactly the shape that makes the top
spare again, and it is the region's ordinary collector rather than a side door —
then re-read and re-ask.  Still over (a program with >620 MB genuinely live) is
an honest **0**, the same answer a heap too small to carve from already gets: a
refusal is a mutex the caller cannot have, a silent carve is a heap the caller
cannot trust.  `*HA-CARVE-COLLECTIONS*` and `*HA-CARVE-REFUSALS*` are counts, so
"it happened and nobody noticed" is distinguishable from "it never happened".
`%HA-CARVE-NEW0` is split out and used by **both** sides, so the address the
check guards cannot drift from the address the carve uses.  The collection FLIPS
the semispaces, so `%HA-CARVE` re-reads `from0`/`to0`/`size0` after it.

Degrades to the historic behaviour by construction: a `VA` of 0, or one outside
`[from0, from0+size0)`, means this is not a live Cheney region (bare metal, an
uninitialised image) and the check abstains.

**RESULT: ALL EIGHT FILES OF THE `:glass` SYSTEM LOAD ON MODUS** — packages,
record, framebuffer, clipboard, perf, socket, rfb, zrle, over cram's five — from
a plain `./modus --script`, with no early-carve workaround and
`refusals=0`.  It was four before.

**AND THE NEXT WALL, NAMED:** `GLASS:SERVE-ONE` gets as far as opening its
socket and dies in the shim, not in glass —
`SIMPLE-ERROR | make-instance: invalid initarg ~S ARGS=(TYPE)`.  `sb-bsd-sockets`
makes an `INET-SOCKET` with `:TYPE` and `:PROTOCOL`; `net/sb-sys-shim.lisp`'s
class does not take them.  That is a shim gap with a name, which is a different
kind of problem from the one this section is about.

**RESIDUAL, STATED RATHER THAN HIDDEN.**  The forced collection happens while an
interpreted/JIT'd **toplevel form is executing**, and that form then re-runs part
of itself: the eight-file load prints `>> packages … >> clipboard` and then
`>> packages` again, because the `DOLIST` restarted.  Harmless here (the forms
are idempotent `DEFUN`s and the load completes correctly) and pre-existing — it
is the same shape as the documented "`%GC-COLLECT-HERE` at an interpreted
`--script` toplevel breaks the next `(format t …)`" — but the carve is now a
place that *reaches* it, so it is on the critical path and it was not before.
`(modus-int::%gc-count)` read from an interpreted toplevel after such a collection also
misbehaves.  Both are the same unfixed defect and both are one level below this
one.

### The socket layer becomes usable by a SERVER: unbounded transfers, per-CPU buffers, poll(2)

The campaign is threads -> sockets -> glass.  `net/hosted-sockets.lisp` already
had connect/listen/accept/send/recv, connected UDP and a DNS resolver on
`syscall3`; what it did not have was anything a server could stand on.

**THREE DEFECTS, NONE OF WHICH NEEDED A THREAD TO BE WRONG.**

1. **A transfer was capped at one page, silently.** `SOCKET-SEND` copied LEN
   bytes into `*IO-BUF-ADDR*` — a 4096-byte page — and issued one `write(2)`.
   A LEN above 4096 wrote past the buffer.  Nothing named the limit, so nothing
   could respect it.  `%SOCK-IO-CAP` names it and the transfer loop CHUNKS
   against it, so a transfer is bounded by nothing whatever the buffer's size.
   **Glass's `write-rect-raw` issues ONE `write-sequence` of 327 680 bytes at
   1280 wide with default banding, and 4 096 000 with `*max-band-rows*` NIL.**
2. **A short write lost the tail of the message.** `write(2)` on a socket takes
   fewer bytes than offered whenever the send queue fills — exactly what a large
   framebuffer update does.  The old code returned that short count and every
   caller in the tree ignored it.  The loop now advances by what `write(2)`
   actually took.
3. **`SOCKET-LISTEN` bound `0.0.0.0` by default.**  Now `SOCKET-LISTEN` is
   127.0.0.1 and `SOCKET-LISTEN-ON` takes an address — **a different function
   name, so serving the network appears in a diff and cannot be arrived at by
   leaving an argument off.**  Nothing in the image calls either
   (`grep -rn "socket-listen" net/ mvm/ lib/ boot/` outside the socket files
   returns nothing): loading opens no socket, the CLI opens no socket, there is
   no autostart and no environment variable.

**PER-*CPU* BUFFERS, NOT PER-*CONNECTION* ONES, and the reason is what makes the
fix small.**  The bounce buffer's LIVE RANGE IS ONE SYSCALL — bytes in, one
`read(2)`/`write(2)`, bytes out, nothing retained.  So the only thing that can
overlap it is ANOTHER CPU, never a second connection on the same CPU: there is
no preemption and no signal that re-enters Lisp, so a thread is inside exactly
one socket call at a time.  Partition by what can actually overlap.  A
per-connection buffer would additionally be an allocation per fd with an
ownership question attached.  Same answer `%THR-TS` gives for timespecs and
`%GC-SCRATCH-CELL` for the collector's per-collection state.

`net/hosted-sockets-post.lisp` (x64-hosted only, baked after
`net/hosted-sync.lisp`, overriding the three seam functions by last-defun-wins)
maps ONE 1 MB anonymous page from two BSS words — **0x10000DF0 / 0x10000DF8, the
last two free words below the MCGC config block at 0x10000E00** — holding
per-CPU sockaddr scratch, per-CPU pollfd arrays, the server control block and
16 x 64 KB of staging.  **SIZE IS NOT THE FIX**: the chunking loop would be
equally correct at 64 bytes.  It also ends a hazard that was never about
threads — the old buffer WAS `mvm/cl-fileio.lisp`'s file-I/O page, so reading a
file during a socket transfer corrupted one of them on ONE CPU.

**poll(2), AND THE REASON IS NOT PREFERENCE.**  A thread per connection is NOT
AVAILABLE: `net/hosted-actors-post.lisp` has one stack, one thread block and one
TID word, so the image runs exactly two OS threads and a thread-per-connection
server would serve ONE client.  `select` has the kernel rewrite its fd_sets, so
the set is rebuilt every pass anyway.  `epoll` wins at thousands of fds and
loses here — a kernel object with a lifetime, and an edge-triggered mode whose
failure is "a socket you did not fully drain goes quiet forever".  **`poll` is
syscall 7 with THREE arguments, so it rides the existing `syscall3` trap: no new
opcode, no `syscall6`, no translator change on any back-end.**  Each CPU polls a
DISJOINT fd set, so the loops need no lock between them; a write that fills the
send queue waits on POLLOUT through a RESERVED pollfd entry so it never disturbs
the loop's own set.

**MEASURED** (`test/run-socket-server.sh`, 4 concurrent connections x 1 MiB,
client = PYTHON, 10 of 10):

| | |
|---|---|
| accepted / retired / held at once | 4 / 4 / 4 |
| CPU 0 | 2 097 152 bytes over 88 read events |
| CPU 1 | 2 097 152 bytes over 105 read events |
| max handlers inside at once | **2** |
| overlap witnesses / handoffs | **135 / 135** |
| wrong-CPU services, accept/poll/echo errors | 0 |
| fd probe before / after | 4 / 4 |

**THE WITNESS CAN ANSWER BOTH WAYS** — the trap 0fdb21a caught in its own
checksum.  `MODUS_SK_NCPU=1` on the same workload gives max-inside **1**,
overlap **0**, handoffs **0**, and the test ASSERTS those on that arm (10 of 10).

**THE NEGATIVE CONTROL is `MODUS_SK_SHARED=1`** — every CPU back on the one
process-global page, same binary, same workload.  **10 of 10 FAIL**, all four
connections each time, with CROSS-CONNECTION CONTAMINATION (connection 0
receives connection 1's/2's/3's pattern byte).  **And note what that means: the
server's OWN checks still pass in the control, because the server counts bytes
and not contents.  Only the external client sees it.  That is the argument for
having one that is not modus.**

**A MODUS STREAM ALREADY WORKS OVER A SOCKET FD**, which is the finding that
matters most for glass (it does 100% of its RFB I/O through Lisp streams).
`mvm/cl-fileio.lisp`'s `%MAKE-FILE-STREAM-FULL fd dir element-type` takes a RAW
FD; pointed at a socket it does `write-byte`, `write-sequence` of 8192,
`force-output`, `read-byte`, `read-sequence` and `close` verbatim.

**BUG FOUND, NOT FIXED: `(listen stream)` returns T on a DRAINED socket** while
`poll(2)` on the same fd correctly reports 0 ready.  `LISTEN` cannot be used as
a readiness test.  Small, isolated, and wrong regardless of glass.

**THE GAP MAP IS `docs/rfb-socket-gap-map.md`, and its headline is that SOCKETS
ARE NOT WHAT STANDS BETWEEN MODUS AND GLASS.**  Glass is thread-per-client TIMES
TWO (a reader parked in `read-byte` and a sender parked on a waitqueue, per
connection; `make-thread` appears 99 times), and modus has ONE spare thread
whose spawn takes a raw native entry address rather than a closure — so the
literal shim serves ZERO clients.  The synchronisation half of `sb-thread` is
largely already there (futex mutex + condvar); `sb-alien` is two libc functions
that are both syscalls; `sb-posix` production use is 12 sites all in one file.
Proposed next rung is NOT "port glass": load `glass/fb` — which depends on
nothing and already carries `#-sb-thread` arms — with no sockets and no threads.

### Conservative-root validation collector (x64, landed ace1544 + 810a975)

The Cheney collector is now hardened by an **object-start bitmap** (1 bit /
16-byte granule, MAP_ANON zero-filled, config words at 0x10000E00..; built in
`boot-linux-x64.lisp`, maintained in `translate-x64.lisp`).  Every allocation
site sets its start-bit (cons/`:alloc-obj`/array/string/float/sap — and since
`:alloc-obj` is the universal object allocator, that also covers closures,
bignums, ratios, hash-tables).  `scan_word` REJECTS any root candidate whose
tag-stripped address is not a recorded object start; `copy_object` then runs
only on real starts.

This kills the catastrophic corruption class: a conservative stack word
aliasing a from-space address used to make `copy_object` stamp a forwarding
pointer over MID-OBJECT data (the header-less cons path had no validation).
Provably safe — Modus has no interior pointers and fixnums (low bit 0) can't
alias tags 1/9, so a candidate pointing at a non-start is *guaranteed* a false
positive.  This is NOT pin-in-place: everything still copies; the gate only
filters ambiguous roots.  (Pinning would additionally cover a raw scratch word
exactly aliasing a live object's BASE — a narrow, non-corrupting case; deferred
pending a decision on whether it's worth the page-pool allocator.)

**Point (c)** (810a975): after the semispace swap, `REP STOSB`-clears the
reclaimed from-space's bitmap sub-range (byte-exact; the per-semispace bitmap
boundary at space_size/128 isn't 8-aligned).  Without it the bitmap saturated
and the gate decayed to a no-op over many GCs — still corrupting long runs.
Payoff: the asdf gauntlet went from a form-49 saturation-corruption stop (a
FALSE `UNDEFINED-FUNCTION` on `define-package UIOP/PATHNAME`) to a CLEAN
form-98 completion (the 2 remaining fails are real NOT-IMPLEMENTED gaps like
`with-upgradability`, not GC).  Verified **net +134 ANSI / 0 real regressions**
— the apparent −210 was a 600s shard-timeout truncation in the alloc-heavy
printer/format cluster; sub-sharding that range at 900s recovered reg=0.
**Judge GC ANSI by SUB-SHARDED comm-diff, never a single coarse shard.**
Build knobs: `*mcgc-collector-enabled*` / `*mcgc-bitmap-enabled*` (default
`:follow-gc`, tied to `*x64-gc-enabled*`).  Known cost: the per-alloc BTS
sequence slows alloc-heavy code (optimizable follow-up).

Functions are NOP-aligned to avoid addresses ending in 0x1 (cons tag collision
with closure-aware funcall dispatch). See `*x64-native-code-offset*`.

### i386 allocation zero-init (#259) — DONE, and it fixed nothing (measured)

`*i386-alloc-fill*` (default `:zero`) now fills every word an i386 allocator
does not otherwise write, at 8 sites: cons tail (+8/+12), `:alloc-cons` (all
four words), `:alloc-obj` payload + alignment tail, `:alloc-array`,
`:alloc-u8`, `:sap-new` tail, and the double-float granule's 3 tail words.
`:alloc-string` content stays UNFILLED behind `*i386-fill-strings*`, mirroring
translate-x64's deliberate exclusion.  The gap was real and bigger than x64's:
16-byte alignment is a FOUR-word granule at 32 bits, so half of every cons was
uninitialised, and `copy_object`'s cons arm copies 8 bytes while advancing the
free pointer by 16 — the stale pair rides into to-space at every collection.

**The false-root payoff hypothesis is DISPROVED, with numbers.**  A diagnostic
build (`*i386-gc-instrument*`, default off — scan_word counters + a 32-byte
binary `write(2,…)` per collection) measured **15.7% of every word the
collector sweeps was allocator-uninitialised** (4,106,804 of 26,089,717 at GC
25 of an alexandria load).  Making them inert moved the conservative-root
population by **0.06%**: in-range candidates 3,686,693 → 3,684,417, copies
3,654,082 → 3,652,347 (same tree, same workload, same GC index).  Structural
reason: i386 already gates every candidate on the object-start AND cons-kind
bitmaps plus a size sanity guard, so a surviving false root can only copy a
REAL, correctly-typed object — **retention, never corruption**.  Note the
start-bit gate is nearly a no-op in a cons-dense 32-bit heap (it rejected 512
of 3.69M); the cons-kind gate did 63× more work (32,099 rejects).  Do not
re-derive this: it is hardening, priced at +6.0% image (41,388,856 →
43,865,800) and +0.50% aggregate wall over 18 ladder libraries.

Same-run control (both arms built from one tree, ladders run CONCURRENTLY,
22/22 terminated): base clean 7/22, ok 65, err 39, missing 8 → zero clean
**8/22**, ok 48, err 33, missing 31.  The whole ok/missing swing is ONE
library: `alexandria-ql` exit-139 at `P1.curry`.  That outcome is a coin flip
for a FIXED binary — base segfaulted there standalone and completed in the
ladder, and the pre-change baseline recorded base itself at exit-139 — so
treat ±1 clean and ±20 probes on alexandria as harness noise, not signal.
Real per-lib deltas: `parse-float-ql` 1 ok → 2 ok (now clean), `cl-base64-ql`
0 ok → 1 ok; every other library bit-identical.

The `MVM: unknown opcode` class **SURVIVES** and is NOT a GC/stale-reference
class: named-readtables fails 10 top-level forms with the *same* (opcode, PC)
pair in BOTH arms — deterministic.  That is the "called a non-function" shape
documented at `mvm/compiler.lisp` ~8057 (a fixnum used as a code address).
`named-readtables-ql` (~430s) is a far cheaper repro than `alexandria-ql`
(~19min, exit 139 at `P1.curry`).

### i386 CONVENTION-SLOT ADDRESS DIVERGENCE (#260/#261) — two bugs, both FIXED

Chasing the unknown-opcode turned up a distinct, higher-impact class: a
convention slot that ONE side of a contract addresses differently on i386.
There are three such slots (`nargs`, `cenv`, `mv-count`) and the rule that
separates them is **who reads it**:

- `cenv` — reached from shared CL source only through the `(%get-cenv)`
  PRIMITIVE, so each translator may keep its own slot.  Always correct.
- `nargs` (#260) — genuinely per-target (x64/aarch64 park it at `#x10000150`;
  translate-i386 has no spare physical register and uses globals+0x0C).  Only
  `:set-nargs`/`:get-nargs` touch it — but `%MACRO-EXPANDER-SHIM` /
  `%INTERP-MACRO-SHIM` read the raw literal `#x10000150`, a word i386 never
  writes.  `(= nargs 2)` was never true, so **every**
  `(funcall (macro-function 'X) form env)` — and therefore MACROEXPAND, which
  funcalls MACRO-FUNCTION's result — signalled PROGRAM-ERROR on 32 bits while
  MACROEXPAND-1 (dispatches via `%RAW-MACRO-EXPANDER`) worked.  Fix: use the
  `(%get-nargs)` primitive.
- `mv-count` (#261) — NOT per-target.  `mvm/compiler.lisp` bakes
  `+mv-count-addr+` (`#x10000090`) into every MULTIPLE-VALUE-BIND /
  MULTIPLE-VALUE-LIST / VALUES / NTH-VALUE expansion, and shared CL source
  (prelude, cl-eval, cl-clos, gc) reads the same literal.  translate-i386
  relocated it with its private block, so the ONE writer (`:set-mv-count`)
  pointed at an address with ZERO readers: every function epilogue's
  "I returned exactly one value" reset was DISCARDED while `(values a b c)`
  still stored 3, leaving the count monotonically stale-high.  Fix: bind
  `*mvcount-addr*` to `modus.mvm::+mv-count-addr+`, never relocate it.

30-SECOND REPRODUCERS (they beat a 430 s ladder run — use them first):

```
./modus --eval "(print (multiple-value-list (typep 1 'integer)))"
   (T)    x64/aarch64        (T T)  i386 pre-#261   ; also (concatenate …), (coerce …)
(defmacro mm (x) (list 'quote x))
(funcall (macro-function 'mm) '(mm 1) nil)
   works  x64/aarch64        PROGRAM-ERROR  i386 pre-#260
```

x64/aarch64 CLI images are BYTE-IDENTICAL across #261 (translator-only).
#260 touches `cl-eval.lisp`, so it moves x64 codegen (37,960,175 →
37,960,551) and was gated on the 64-shard ANSI run: CTL 17522 / FIX 17519,
CHUNK-CRASH 0 and FILE-WEDGE 30 on both, and all 3 deltas cleared on a
deterministic single-process recheck (`read-byte` 24167/24168 pass in both;
`times` 14486 is 1-in-5 flaky in BOTH arms) — **net regression 0**.

**MERGE STATUS — #261 YES, #260 NOT YET.**  The i386 ladder separates them
cleanly (attribution build = MV-count fix alone):

- #261 alone is ladder-neutral on the libraries #260 disturbs
  (bordeaux-threads / iterate / puri: identical probe values and EXIT=0), with
  ONE measured exception — `cl-base64` `P1.enc` goes `YWJj` → `(ERR
  TYPE-ERROR)`.  A correct MV count changes what a MULTIPLE-VALUE-BIND sees,
  so this reads as a newly-EXPOSED downstream gap rather than a defect in the
  fix, but it is unchased and should be treated as an open follow-up.
- #260 converts **4 of 22 ladder libraries** (bordeaux-threads, cl-base64,
  iterate, puri) from EXIT=0 to **EXIT=139**, by unlocking a macro path i386
  could never previously execute.  Root cause of that SIGSEGV is NOT FOUND.
  The obvious candidate was disproved by experiment: `%MACRO-EXPANDER-SHIM`
  really did read `(car (%get-cenv))` after `(setq *%mexp-trace* …)`, and on
  i386 cenv is a GLOBAL SLOT (globals+0x10) that any call clobbers — a genuine
  latent hazard, fixed by hoisting both slot reads into a LET* — but the
  crashes persist with the hoist in place (puri merely fails ~2 minutes
  earlier).  Do not merge #260 until that is chased.

RULE the cenv work established anyway: **nargs and cenv are BOTH
call-clobbered convention slots on at least one target.**  Read them into
locals as the first thing a shim body does; never re-read one after a call.
x64/aarch64 hide this because cenv is R13 and comes back intact.

WHEN COMPARING i386 TO x64, REMEMBER x64 DEFAULTS TO **JIT ON** AND i386 IS
PURE-INTERPRET (`build-cli-common.lisp` "NAMED DIVERGENCE").  A bare x64-vs-i386
diff confounds the two.  Rebuild the control with `MODUS_NO_JIT=1` before
concluding "i386-specific" — it is a 4-minute build and it settled the
unknown-opcode question in one run.

### The `MVM: unknown opcode` class is STILL OPEN — what it is NOT

Neither #260 nor #261 fixes it (10 failures before and after; the (opcode, PC)
pair merely MOVES).  Measured facts, so nobody re-derives them:

- i386-only.  x64 passes all 10 forms **with AND without the JIT**.
- The 10 forms are exactly named-readtables' 10 `define-api` forms.  A
  standalone harness (no `install-tarball`) reproduces 2 of them —
  `make-readtable` and `ensure-readtable`, the only two whose DEFUN
  lambda-list has an `&optional` spec **with a supplied-p variable**.
- NOT the macro body: deleting the entire `#-sbcl (progn (check-type …))`
  block from `define-api` still fails.
- NOT the emitted form: `load`ing the x64-produced macroexpansion of
  `make-readtable` VERBATIM on i386 succeeds.
- NOT reproducible by hand: `(progn (declaim (ftype …)) (locally (defun f
  (&optional (x nil xp) &key k) …)))` evaluated the same way passes on i386.
- Ruled out individually: `parse-body`, `parse-ordinary-lambda-list` (both
  byte-identical to x64 on the failing lambda lists), the dotted-destructuring
  LOOP, the FLET parameter shadowing a boxed macro parameter, the inner
  ASSERTs, the docstring, `destructuring-bind`, `constantp`.
- Substituting a plain `(name)` lambda-list into the SAME macro makes it pass.
- The error always comes from `mvm-interpret`'s `otherwise` arm, i.e.
  `op-call-ind` took its `(integerp target)` branch and set PC to a bogus small
  integer.  Observed pairs across builds: 4/956, 196/945, 6/5018, 31/5019,
  7/5018 — the pair moves with unrelated code, which fits "a stale or foreign
  in-module bytecode OFFSET reached operator position", not a corrupted opcode
  stream.  Next step is to instrument that branch with the target value and the
  module identity rather than to keep bisecting source shapes.

### BARE x64 COLLECTED OBJECTS AS THE WRONG TYPE — the cons-kind reject was OFF (2026-10-01)

Every multi-collection library load on the bare x64 CL image (alexandria, over
the network or from a tarball placed in RAM, under UEFI or multiboot alike)
failed about 3 in 4 — `TYPE-ERROR NIL` / `READER-ERROR` mid-file or
`REPL-DIED: <unprintable>` — moving between identical runs; cl-base64 (two
collections) passed; hosted x64 passed 8/8 **but collects ONCE in that load**
(its 896 MB semispace was sized to avoid collecting).  The cause was
`*ws5-force-no-kindcheck*` T on bare x64 (build-cl-repl-common): the scan_word
cons-kind cross-check that stops a conservative word aliasing a live object's
base with a cons tag from being copied as a cons (forwarding word over the
header) was disabled on the argument that its bitmap address is a Linux layout
constant — but the SET side still wrote that address, which on this layout is
free RAM.  A/B, identical source, 4 instances per arm: reject OFF 1/4;
interrupts masked + reject OFF 1/4; reject ON 4/4 then 8/8, five collections
each.  Now ON (`MODUS_X64_KINDCHECK=0` for the A/B); boot-x64 zeroes the GC
metadata + both bitmaps (real DRAM is not zero); `*mcgc-kindbitmap-delta*` is
a defvar SET from boot-linux-x64's layout (the `MODUS_X64_MIDPOINT` knob
scales it) instead of a constant asserted against it; the x64 kernel epilogue
prints `REPL-DIED: <cond>` instead of halting silently.  Also found: the UEFI
stub wrote its framebuffer words and font at 0x600100/0x601000 — inside the CL
image's native code (USER-HOMEDIR-PATHNAME) — now 0x1B000..; and the net fetch
buffer/body copy were GENERIC arrays (8 bytes per byte: a 4 MB cap = 32 MB,
past the 16 MB alloc guard) — now `(unsigned-byte 8)` vectors.
**`%GC-FORCE` (lib/save-image.lisp) HAD THE SAME `:u64`-COUNT TRAP**: after an odd
number of collections its `before` was an immediate and the save forced
collections forever (17/s) — `%gc-epoch` now.  Any `(mem-ref <count-word> :u64)`
on x64 is this bug.  **SAVE-AND-DIE works on bare x64** (core at 0x20000000, `-m 1024`;
`test/run-uefi-core.sh`, docs/save-and-die.md) and `kiln image` builds the
attestable image + core (modus-lisp/kiln).  Lesson re-learned: a hosted
"pass" says nothing about a collector path the hosted heap never takes.

### DDC RULE: a host-set compiler flag is OFF in the self-host unless its compile config sets it (2026-10-06)

The UEFI DDC failed at every commit since the 2026-10-01 merges (SBCL image
61,440 bytes longer than modus-sh's; first body diff at a symbol literal: SBCL
`%STATIC-SYMBOL-REF` slot load, modus-sh `LI hash / CALL %INTERN-SYMBOL-PKG`).
`*static-symbols-p*` / `*static-keywords-p*` are set by a host-side `setf` in
build-cli-common that every SBCL build runs and no in-image compile sees
(defvar defaults never run — limitation 7).  Third instance of the pattern after
`*mcgc-kind-bitmap-enabled*` and `*ws5-force-no-kindcheck*`.  **Every
emission-affecting flag the host sets must ALSO be set in build-modus-selfhost's
`--compile` and `--compile-uefi` configuration blocks**; when adding one, add it
there, and run `kiln image x64-uefi --ddc` before merging.  Triage recipe that
found it in 20 minutes: run the DDC at three commits concurrently in worktrees;
`cmp` the pair; the first diff past the preamble JMP is a call displacement, so
scan for the first difference WIDER than 8 bytes and disassemble both sides there.

### THE UEFI DDC WAS DEAD FROM 2026-10-13 TO 2026-10-29 — four defects, none of them in the comparison

`modus-sh` (build-modus-selfhost) did not BOOT, so test/run-uefi-ddc.sh could not
even start its in-image compile.  Fixed on m68k-gc; the DDC is a byte-identical
FIXPOINT again (UEFI image md5 `0f5380c2…`, reproducible run to run).  In the order
they were peeled off, each found from a core dump (ptrace is blocked here; patch
`#xCC` over the first byte of ERROR in a COPY of the binary and read the core):
1. **Stack overflow at boot** (65bc8ab2, 10-15): the hash-table core tested
   `(eq strcmp? :equalp)` first, and in an image WITHOUT static keywords (modus-sh;
   only the CLI builds set `*static-keywords-p*`) `:equalp` is a call to
   %INTERN-KEYWORD, whose own table lookup comes back to the same test -- 44,900
   frames.  Every such test in prelude now rules out NIL and T first.
2. **`*LINUX-X64-R14-OFFSET*` NIL** (fcb5a4a2, 10-13): the stub emitter compares
   it, and modus-sh's KERNEL-MAIN measured the stub before the defvar thunks ran.
   Set it (as a LITERAL -- the constant is MODUS-INT's, and naming it from the
   MODUS.ASM co-init text is a cross-package global the build rejects) after
   INIT-ALL-GLOBALS.
3. **`+LINUX-X64-GC-MIDPOINT+` NIL in modus-sh**: modus's image reader drops SBCL
   package prefixes, so the defconstant's `#+sbcl (sb-ext:posix-getenv …)` arrived
   as MODUS-INT::POSIX-GETENV, the host EVAL that folds a defconstant failed, and
   the form was SKIPPED (`SKIP form#… boot/boot-linux-x64.lisp:44` in the build
   log).  A host-only POSIX-GETENV shim in those packages lets it fold.
4. **The DDC rule again** (a host-set flag the in-image compile never sees):
   `*WRITE-CHAR-SERIAL-HOOK*` (the PC console mirrors COM1 to the screen) was not
   set by `--compile-uefi`, so modus-sh inlined 223 raw serial writes where SBCL
   called %CONSOLE-WRITE-CHAR -- 512 bytes longer.  Set when the source defines it.
All four are on pristine main (4d1a94b5 overflows at boot exactly as above, and
with only these fixes applied gives the same 512-byte divergence).  **A `SKIP form` line in a self-host build log is a constant or
function the image does not have** -- read the build log before the binary.

### AWS NITRO ENCLAVES — the hosted route (2026-10-06, docs/nitro-enclaves.md)

**RAN FOR REAL 2026-10-07 — VERDICT PASS** on an m5.xlarge in us-east-2, non-debug
enclave: alexandria from the measured ramdisk, `(alexandria:iota 3)` over vsock,
and an NSM attestation document that `verify-attestation.py` passes on chain,
signature, **PCR0/1/2 = the EIF's offline PCRs**, nonce and user_data
(`test/nitro/records/`).  Four enclave-only lessons, in docs/nitro-enclaves.md
"The first real run": the app ramdisk needs `rootfs/` (+dev proc sys run tmp)
with `cmd`/`env` at its root; `/cmd` is one argv entry per line; the NSM
response iovec must offer 0x3000 or the device answers with length 0; the
document payload is an indefinite-length CBOR map.  `test/nitro/aws-launch.sh`
launches the host (`ON_DEMAND=1`; spot was reclaimed mid-install).
**AND SSH INTO IT IS ATTESTED (same day):** `net/hosted-ssh.lisp` runs
net/ssh.lisp over a Linux stream (TCP or vsock; fresh getrandom host key),
the EIF serves `(ssh-serve-vsock 22)`, `test/nitro/vsock-proxy.py` bridges the
parent, and `test/nitro/attested-ssh-client.sh` PASSES against the real
enclave: handshake key == attested key, PCR0/1/2 == the EIF's.  Bare builds
unchanged except ssh.lisp's wait is the `SSH-WAIT-DATA` seam (UEFI SSH PASS).
**AND THE ENCLAVE BOOTS FROM A SAVED CORE IN 2.7 s** (same day): save-and-die
ported to hosted x64 (fixed heap `0x2000000000`, JIT arena `0x3000000000`, bump
word `0x10000FB8`; four arch slots in lib/save-image-x64.lisp — metadata
scale, alloc-start 0x400, cons-bitmap delta).  **`*X64-NATIVE-CODE-OFFSET*`
IS COMPUTED FROM THE STUB NOW** (`linux-x64-native-code-offset`, 695): it was
pinned at 397 in six scripts and a grown stub under the pin SIGSEGVs at boot
with RIP = RSP = 0.  Never pin it again.

`kiln image nitro --with=…` builds `modus.eif` from AWS's boot blobs + the hosted
static ELF + deterministic cpio ramdisks (no Docker, no nitro-cli; PCRs identical
across builds).  In the image: `lib/cbor.lisp` (RFC 8949 subset, byte-identical
to cbor2), `net/nsm-attest.lisp` (`/dev/nsm` ioctl `#xC0200A00`,
`nsm-attestation-document`, `(:NO-NSM -2)` here), AF_VSOCK in hosted sockets,
and `vsock-repl` (one form per line) — measured over vsock loopback, 4/4 forms.
`test/nitro/verify-attestation.py` chains to AWS's root (`aws-nitro-root.pem`)
and binds a host key like the SNP verifier; `fake-nsm.py` is the stand-in NSM.
**Nothing has run inside an enclave yet.**  Two runtime-code traps hit while
writing it: a `syscall3` in evaluated code returned its syscall NUMBER, and
`%mmap-shared-page` echoed its argument — both vanish in the baked image, so
test hosted syscall modules on a rebuilt CLI, not via `--load`.

### Crash triage: it's almost never the GC — default elsewhere

The collector is hardened (fuzz-closed layout-dependence, conservative-root
object-start + cons-kind validation, guard band, zero-init alloc).  When a
new change crashes, do **not** conclude "GC fragility / out of scope" — that
verdict has been wrong every time it's been reached.  Bisect to the real
cause, which is almost always one of:
- **A subtag collision** — a new object subtag reusing one already assigned
  in `runtime/tags.lisp` (e.g. single-float at `#x61` == `+subtag-mvm-module+`:
  the collector scanned the float's raw IEEE bit-slots as mvm-module pointers
  → corrupted a live fn → `RIP=0xDEAD1004`).  **ALWAYS check `runtime/tags.lisp`
  before claiming a free subtag.**  See [[reference_float_subtag_collision]].
- **MVM caller-save clobber** — a live reg-COPY destroyed across an added call
  (see [[reference_mvm_caller_save_bug]]).
- **A missing `:gc-check` before `:alloc-obj`** (see [[reference_make_closure_gc_check]]),
  or a real logic bug in the new code.

Method that works:
1. **Reproduce deterministically.** A crash that reproduces every run is NOT a
   GC race.  NOTE (corrected 2026-07-09): the generic binary does NOT run
   GC-off — R14 sits 16MB below the mmap end (the guard band), so long runs
   DO collect (the gauntlet crosses it).  For a faster repro lower the
   trigger with `MODUS_GC_R14=<small>` (e.g. 262144).
2. **`RIP=0xDEADxxxx` as the program counter** = a corrupted/NIL FUNCTION
   pointer was *called* (control transfer), not a data deref — i.e. heap
   corruption of a live fn/closure, which is exactly what scanning raw
   non-pointer slots (float bits, etc.) as pointers produces.
3. **Bisect the trigger**: calls-only-no-alloc → isolates caller-save; same
   object at a different subtag value → isolates a subtag collision; etc.
   A subagent reporting "GC fragility, out of scope" should be sent back to
   bisect to determinism first.

The image (especially fixpoint-ssh with networking) can grow past 0x400000. The fn table
at the end of the image must not overlap the globals or stack. Build scripts assert this.

## MVM Compiler — Source-Quality Guardrails

- **`check-parses` at build time**: Every build reads first-party sources through `mvm-text` (lib/load-mvm.lisp), which calls `modus.mvm::check-parses` on the file before reading it. A paren mismatch in `%format-impl` once hid behind the lenient in-build reader for weeks, presenting as a fake "late cond branch miscompilation". `check-parses` fails fast with the specific file and error so this can't recur silently. If you write a new build script, read sources with `mvm-text`.
- **Never call `CL:GENSYM` in `mvm/compiler.lisp` — use `%MVM-GENSYM`** (task #251).
  The compiler's expanders bake names into the image, so `CL:GENSYM` made the
  emitted binary a function of `CL:*GENSYM-COUNTER*` — i.e. of HOST state, not
  of source.  `expand-cl-loop`'s `(gensym "NAT")` name reaches the image (99 of
  them in `build-generic-cli`), so bumping the host counter by ONE — loading a
  host-only utility that gensyms, adding a `defclass` to a build script,
  printing through a new stream class so PCL computes a dfun — changed **435
  bytes** of the 37 MB binary with no semantic difference.  `%MVM-GENSYM` draws
  from `*mvm-gensym-counter*`, which the compiler owns and `mvm-compile-all`
  resets, so names depend only on the forms compiled and their order.  Two
  points that are easy to get wrong if you touch it: (a) names are
  `PREFIX%<digits>`, and the `%` is load-bearing — this compiler resolves
  variables by NAME HASH, so an uninterned `Z1` **is** the corpus's `Z1`;
  `CL:GENSYM` only escaped that because the host counter was already in the
  tens of thousands.  (b) In-image runtime eval still uses `CL:GENSYM`
  (image state, emits no bytes); a compile-scoped counter would reset per form
  and hand two forms the same name.  `check-no-host-gensym` (CHECK F in
  build-checks.lisp) ratchets this at exactly one sanctioned call.
  **Reproducibility is testable: build, perturb something host-only, rebuild,
  `cmp`.** Verified byte-identical under bare `(gensym)` calls, a
  `defclass`/`defmethod`/PCL-dfun battery, a different build directory, 2000
  fresh interns + hash-table iteration + `*random-state*`, `LC_ALL`/`TZ`/clean
  env, and checks-on vs checks-off.
- **`compile-call` warns on list-headed non-lambda fn**: The old fallback silently emitted `CALL-INDIRECT` on whatever the "function expression" evaluated to, which routed every downstream cond clause through T/NIL indirection for the `~( ~)` paren bug. Now any `((test) body)`-shaped fn (other than `(lambda …)` or `(setf NAME)`) prints `;; WARN compile-call: …` to stderr with the source location. The code still emits the indirect call so ANSI tests that deliberately construct bad callables keep compiling.
- **`check-global-inits` at build time (#243)**: `mvm/build-checks.lisp` (host-only, loaded by `lib/load-mvm.lisp`, never baked) encapsulates `build-image` and audits the assembled blob **per build script** for globals whose initialisation never runs in *that* image — Active Limitation #7 below. Two checks: `ORPHANED-INITFORM` (non-NIL defvar initform in an image whose `kernel-main` never reaches `init-all-globals`, with no reachable assignment) and `ORPHANED-INITIALISER` (an `INIT-*`/`%INIT-*` defun that sets a global but is unreachable from `kernel-main` — the #242 shape, where the initialiser was correct and simply not called by 3 of 10 build scripts). It fails the build and names the variable. Every build prints a one-line summary. Known-unfixed instances live in `*GLOBAL-CHECK-BASELINE*` (printed, never fatal) so new ones still fail; knobs `MODUS_GLOBAL_CHECK=0|warn|force|dump`. Blobs over 8 MB (only the 4 ANSI gate runners) are skipped by default — the re-read costs ~20 min there.

- **Fixed runtime addresses are REGISTERED, not claimed in comments** (`mvm/fixed-addresses.lisp`, CHECK H; how-to in `docs/fixed-addresses.md`).  Every low-block word, per-thread window slot (`+0x5600`, `+0x5610..`), per-port extension word (`#x1001FF00`, `#x10021FF0`, `#x100009D0`, `#x10026000`, `#x10005600`), thread-table offset (`+0xC0/+0xC8`) and bare-board region is a `DEFINE-FIXED-WORD` with its size, its memory maps (`:x64-hosted` ... `:68k-bare`, groups `:low-block`/`:threads`/...), its space (`:global`/`:window`/`:block`) and its owner.  The build fails, naming both owners, when two entries overlap in one map; when a translator constant drifts from its entry; when a window word falls outside its worker block; and (the ratchet) when code uses a `#x1000xxxx`-`#x1002xxxx` literal or a `(+ (%tls-self-base) #xOFF)`-shaped offset that no entry covers -- `mvm/fixed-address-allowlist.lisp` may only shrink.  **Before claiming a word, register it; `MODUS_FIXED_ADDR_CHECK=report` prints every map.**  Host-only, never baked, byte-neutral.  Deliberate overlaps are `:shares` + `:reason` and are printed on every build (the near-miss list is in the doc).

## MVM Compiler — Active Limitations

**RE-VERIFIED 2026-10-28** with `test/limitations.lisp`, which runs each one as
a probe twice: BAKED into an image (`MODUS_EXTRA_SOURCE=test/limitations.lisp`,
the build-time compiler) and at RUNTIME (`./modus --script`, mvm-eval + JIT).
Measured on the x64 CLI (both ways) and the bare aarch64 virt CL image (baked).
Most of the list below had been fixed without the list being updated.

| # | limitation | now |
|---|---|---|
| 1 | last-defun-wins | **STILL TRUE INSIDE AN IMAGE**: two DEFUNs of one name in baked source both resolve to the last, and a `#'NAME` taken between them is the last one too (the image is linked statically).  At RUNTIME it is CL: an old function object keeps its old code, as in SBCL.  **But it is no longer silent (2026-10-29):** a redefinition is a build error unless the file holding the default says `(declaim (overridable NAME))` -- see "Redefinition is declared" below. |
| 2 | variable-index ASET as a non-last form | fixed (both ways) |
| 3 | symbol identity per package | CL-correct, not a limitation |
| 4 | YIELD at every loop back-edge | a description, not a defect (SEV+WFE on aarch64 bare metal; `MODUS_YIELD_NOP=1` for NOP) |
| 5 | conses corrupted across actor context switches | mini-Lisp actor images only; not re-tested (no CL image runs `net/actors.lisp` on bare metal) |
| 6 | funcall tag collision | resolved (OR-3) |
| 7 | defvar initforms not run at boot | fixed in every CL image: `(defvar *x* 42)` is 42, a NIL initform binds NIL |
| 8 | constant small `ash` of a bignum | fixed: `(ash (ash 1 200) -1)` and `-200` correct |
| 8a | `(ash most-positive-fixnum 1)` wrapping | fixed: promotes to the bignum |
| 8b | variable-count `bignum-ash` | fixed |
| 8c | negative overflow in checked `*` / `+` | fixed: `(* most-negative-fixnum 2)` = -2^63 |

### Redefinition is declared (builder packages step 1, 2026-10-29)

Every image's DEFUNs live in one namespace and the last wins, so a platform
seam (`%SYS-OPEN-RDONLY` in cl-fileio, replaced per arch by cli-toplevel's
text; `E1000-SEND` replaced by every NIC driver) looks exactly like an
accident.  Now they differ: the file that holds the DEFAULT says
`(declaim (overridable NAME ...))` directly above it, and any other
redefinition fails the build, naming both source lines.
`MODUS_REDEF_CHECK=warn` reports instead; `0` says nothing.  The declaration
emits nothing (a toplevel DECLAIM), and SBCL is told it is a declaration at the
top of compiler.lisp.  Every build log reports locations as `FILE:LINE`; text a
build script appends without a file of its own reads `after:FILE:LINE`.

Measured with `MODUS_DEFUN_INVENTORY=FILE` (every DEFUN an image compiles,
written host-side) over all 31 matrix images: 92 definitions no image ever
reached were deleted (prelude's minimal FORMAT/INTERN/TYPEP/REDUCE under the
cl-*.lisp versions, crypto.lisp's field arithmetic under crypto-fast, ...), and
186 seams were declared.  Two were bugs: `%FORM-MENTIONS-P` was defined twice
with different signatures, so `%INFERRED-SINGLE-LOCAL-P`'s guard never fired
(now `%FORM-MENTIONS-ANY-P`); and `build-uefi-cl-repl` had never run ANY build
check, because loading `lib/load-mvm.lisp` twice replaced the `BUILD-IMAGE`
wrapper (it re-installs itself now).  A dead-looking definition in a file the
SBCL host also loads (compiler, translators, boot, x64-asm) is NOT dead: it can
be the host compiler's own.

**DEFVAR proclaims its variable special (2026-10-30), as in CL.**  The compiler
used to make a LET dynamic only for the CLHS-standard variables or under a
`(declare (special ...))`, so a LET of any other DEFVAR'd name -- a kernel
global from user code, or one of the kernel's own -- bound it lexically and
callees read the old value.  Now every DEFVAR / DEFPARAMETER / DECLAIM SPECIAL
in the image is proclaimed before any of it compiles, and at runtime a LET of a
kernel global (`(let ((modus-int::*x* ...)) ...)`) or of a script's own DEFVAR
binds dynamically.  `test/defvar-special.lisp`; build check C now fails only a
LET of an earmuffed name nothing proclaims but other code reads as a global.

Not in the old list and still worth knowing: an undeclared free variable is
treated as a global (CL would make it special and warn; the same answer, but the
boot-time `WARN: implicit global` lines are that), and `(eq #'f #'f)` is NIL at
runtime (SBCL: T; CLHS does not require it).

**Frame size is per function (2026-10-07).**  FRAME-ENTER is TRAP
`#x8000 | units<<8 | nparams`: the function's highest addressed frame slot + 1
(never below its parameter count; >= 128 for a function with the `#x0530`
&rest copy or a run-time frame index), in units of 8 slots.  Every back end,
the interpreter and `web/mvm.js` size the frame from it; the unsized form
(code < `#x100`) keeps each port's old fixed frame.  The ceiling is **256
slots**: frame slots are the imm8 operand of OBJ-REF/OBJ-SET on VFP, and
`%IR-FRAME-ENTER-CODES` errors past it (`*let-binding-limit*` is 248).  The
old fixed frames were smaller than the 120-binding guard suggested on two
ports: i386's 296 bytes held 57 slots, aarch64's 1024 held 121.

**CALL-ARGUMENTS-LIMIT is MOST-POSITIVE-FIXNUM (2026-10-24).**  A call passes
at most 120 arguments positionally (`+APPLY-SPREAD-MAX+`); past that it passes
120 and then ONE more word, the LIST of the rest, with nargs **254**
(`+REST-TAIL-NARGS+`; 255 is the pre-packed sentinel).  The `&rest` prologue
seeds its list with that tail (slot 120); a function with no `&rest` fails its
arity check ("more than 120"), which is right since LAMBDA-PARAMETERS-LIMIT is
120.  COMPILE-CALL / COMPILE-FUNCALL route a call with more than 120 argument
forms through APPLY (emitted directly, the copy stopped at 121 words and the
rest list read garbage -- inside a compiled function, silently).  The `#x0530`
copy is capped at **121** on every back end, and it was 32 on i386, riscv,
ppc, 68k and arm32 -- a 33..120-argument `&rest` call there built its list
from uncopied slots.  Two frames were too small for 121 slots: i386 and arm32
gave a frame SIZED to 128 the UNSIZED form's bytes (296 / 512), and 128 is the
floor of every `#x0530` function -- on i386 every `&rest` call of ~31+
arguments was wrong.  **Runtime-compiler paths must spell these as literals**
(`120`, `254`): a DEFCONSTANT has no value in the image's own compiler, and
`+APPLY-SPREAD-MAX+` there read NIL and killed boot.  Tests:
`test/call-arguments-limit.lisp` (`CALL_LIMIT_REPS=2` on i386),
`test/arch-rungs/r35-rest-hundred.lisp`.

## Known Bugs

### Mutable Closures — Global Cell Limitation (RESOLVED)

This is FIXED (verified 2026-06-13, probes 9740-9744). `compile-let`/`compile-let*`
now allocate each captured+mutated variable's cell as a **local `let`-binding**
`%CELL-V = (cons init nil)` — fresh per `let` execution — and `compile-lambda`
captures the cons pointer by value into the closure env. There is no global-cell
fallback path left in compiler.lisp. Multiple closures from the same source lambda
get independent accumulators; `(mapcar #'(lambda (x) (push x acc)) items)` and
two-counters-from-one-`make-counter` both work.

(Historical: the old scheme used `setq`-based global cells `%CELL-varname` shared
across closures from one source lambda. Replaced by the let-binding scheme in an
undocumented prior commit; the map-into cluster fails that were blamed on this are
actually `cl-sequences.lisp` fill-pointer / bit-vector-store bugs.)

**The "context-sensitive residual" hypothesis was WRONG (disproven 2026-06-15,
fixed in 3c034b8).**  The warn cluster's 8/19 was NEVER a cell-capture bug.
Driving the real compiler in SBCL on both the standalone form and the 2-sibling
chunk shape shows the handler closure captures `%CELL-WARNED` CORRECTLY in both
(`captured=(%CELL-WARNED)`, `env-has-cell=T` both).  The actual defect was a
RUNTIME handler-bind state leak crossing the harness's per-file forks: an
escaping handler (return-from/throw/muffle — the throw-from-handler probes
9523/9526) skips both `%signal-condition`'s skip/walk-depth restore AND
`%with-handler-bind`'s frame pop; the leaked frame keeps `*handler-bind-stack*`
non-null, which blocks `%heal-handler-bind-skip` (it only rewinds skip on a NULL
stack), so elevated skip silently inhibits the next signal's leading handler
frames.  A custom probe escaping a handler in the PARENT process poisons every
subsequently-forked ANSI file → warn.1 (the FIRST warn test) fails on an
apparently-clean slate.  The runtime-data tell: failures were the LEADING block
(warn.1-11) with later tests passing — the opposite of a cascade, and warn.3
PRINTED instead of muffling (handler never ran).  Fix: `%reset-signal-state` at
each `run-test`/`run-test-mv` boundary (per-test isolation).  Gate: warn 8->18,
conditions band +23, zero regressions, 9xxx probes bit-identical.  The proper
escape-safe pop in `%with-handler-bind` is now LANDED (279f2cc, 2026-06-27):
once 9525 was fixed (7a56022, NLX threads through unwind-protect cleanups) the
pop could be wrapped in `unwind-protect` (lexical-save + setq-restore; do NOT
dynamically rebind the special).  The stack now always drains, so
`%heal-handler-bind-skip` rewinds the leaked skip at the next fresh signal and
REAL programs are fixed too — not just the harness.  Gate +1, 0 condition-
chapter regressions, CHUNK-CRASH 15->0.  `%reset-signal-state`/`%heal` remain
as defense-in-depth.  STILL latent: `%push-restarts` (restart-bind) has the
identical bare-setq leak; the one-line unwind-protect fix is correct but gated
-4 pure layout churn with no corpus gain, so deferred until layout-neutral.

### Vector-literal symbol elements (FIXED)

The earlier docs claimed `#(...)` literals containing symbols caused a SIGSEGV
inside lambda bodies that contained nested-let-with-mutation. That was wrong;
nothing crashed. The actual bug was a silent value-corruption in compile-form's
vector-literal path:

  ((and (vectorp form) (not (stringp form)))
   (compile-form `(let ((arr (make-array ,n)))
                    ,@(loop for i from 0 below n
                            collect `(aset arr ,i ,(aref form i)))
                    arr) env dest))

The `,(aref form i)` pasted SBCL-side element values directly into the
expansion. For symbol elements (e.g. `#(A B A C)`), each element became a
bare token `A`, `B`, etc., which compile-form then resolved as a variable
reference — `(symbol-value 'A)` → NIL. So vector literals containing symbols
silently became vectors of NILs. NSUBSTITUTE/SUBSTITUTE/FIND on such vectors
trivially failed because the elements never matched the search items.

Fix: compile-form delegates literal vectors to `compile-quote`, which emits
proper element loads (`%INTERN-SYMBOL` for symbols, fixnum loads for ints,
etc.) and `:obj-set` into the freshly allocated array. See `mvm/compiler.lisp`
~line 1444. Regression: `ansi-tests.lisp` deftests 3091/3092.

### "Layout shift broke an unrelated test" — it almost never did

This verdict has been wrong every time it's been reached.  Adding/resizing a
function does NOT flip unrelated tests on x64 Linux: the OR-3 fn-tagging +
SIGSEGV handler + NIL=#xDEAD0001 fixes closed that class, and a fuzz sweep
(`MODUS_FUZZ_FUNCALL_NOPS=64`, ~50K perturbation sites) over 8000 tests
produced **zero diff** vs baseline.  When a change appears to break something
unrelated, the cause is a real semantic regression — bisect to it.  Almost
always one of: an auto-extracted runtime macro now shadowing a validating
runtime function (the mvm-eval-CLOS make-instance case), a missing rewrite, a
name collision (last-defun-wins), a subtag collision, or a missing gc-check.

If you still suspect layout, the fuzz knob settles it in one build: set
`MODUS_FUZZ_FUNCALL_NOPS=4`, rebuild, rerun the same range.  Bit-identical
results ⇒ not layout; go find the semantic bug.  (Do this before, not after,
spending hours on a "fragility" theory.)

## Actor System

Cooperative scheduling on single core (SMP stubs exist, multi-core not yet active).

- **Actor 1**: Primordial (kernel-main → idle yield loop)
- **Actor 2**: Net-domain (owns all hardware: NIC polling, TCP/IP, ARP)
- **Actor 3+**: SSH handler actors (one per connection)

Per-actor heaps: 4MB each (`actor-heap-base + (id-1) << 22`).
Communication: mailbox messages via `send`/`try-receive`. Messages serialized through staging buffers.

Key globals for translator:
- `*aarch64-sched-lock-addr*`: Set to lock address for RESTORE-CONTEXT unlock. nil = no actor support.
- `*aarch64-serial-base/width/tx-poll*`: UART configuration per board.

## Pi Zero 2 W Hardware Notes

- **BCM2710A1** (Cortex-A53, 512MB, same as BCM2837 in RPi 3B)
- **USB**: Single micro-USB OTG, DWC2 in device/gadget mode
- **UART**: Mini UART at 0x3F215040 (not PL011), 32-bit stores, ALT5 on GPIO14/15
- **CDC-ECM**: Static IP 10.0.0.2, host 10.0.0.1, MAC 02:00:00:00:00:01
- **GPIO17**: Connected to RST pad for reset. Reset: `pinctrl set 17 op dl; sleep 0.3; pinctrl set 17 ip pn` (MUST set back to input-no-pull or default pull-down holds Pi in reset)
- **USB boot**: Requires OTP fuse programmed once via `scripts/fuse-pizero2w.sh`
- **Crypto**: Pre-compute Ed25519 host key + X25519 ephemeral at boot (saves ~10s per connection). USB keep-alive polling during crypto prevents NETDEV WATCHDOG timeout.
- **Host NAT**: `boot-pizero2w.sh` sets up iptables MASQUERADE for Pi internet access

## Networking Architecture

Shared source files between QEMU virt (E1000) and RPi (DWC2 CDC-ECM):
- `ip.lisp`, `crypto.lisp`, `ssh.lisp`, `http.lisp`, `http-client.lisp`

The net stack reaches the NIC through **`MODUS.NET`'s interface** (`net/nic.lisp`):
`nic-send`, `nic-receive`, `nic-rx-buf`, `nic-probe`, `nic-read-reg`.  Each image binds it to its
driver at boot with `(setf (fdefinition 'modus.net:nic-send) #'…)` --
`%BIND-NIC-SEAMS`, generated by `build-cl-repl-common.lisp` and called right
after `init-all-globals`.  A seam (`%DEFINE-SEAM`) calls through a cell, so the
rebinding reaches ahead-of-time callers on every target.  The NE2000, E1000 and
virtio drivers are packages `MODUS.NET.NE2000` / `.E1000` / `.VIRTIO` (they
`:use` MODUS-INT for the board hooks and printers it exports to drivers); the
x64 image's `nic-probe` probes virtio and rebinds the interface to whichever
NIC answered.  The boards' USB NICs still implement it as the MODUS-INT
`e1000-*` functions.  The kernel's packages beyond MODUS-INT are
listed once, in `mvm/kernel-packages.lisp`, which the build host and every
image both read.

Per-platform adapters provide: `e1000-state-base`, `ssh-ipc-base`, allocation primitives (`make-array`, `aref`, `aset`), and actor address hooks.

Source load order matters — later files override earlier defuns:
```
arch-* → [actors] → NIC driver → ip → crypto → ssh → http → http-client →
[actors-net-overrides] → [isolated-cl]
```

## Testing

```bash
# QEMU SSH test
echo '(+ 1 2)' | ssh -p 2222 test@localhost   # → 3

# Pi Zero 2 W SSH test
ssh -o StrictHostKeyChecking=no -o ConnectTimeout=30 test@10.0.0.2
```

SSH credentials: username `test`, any password accepted (no real auth).

### Socket / server tests — AND THE RULE THEY OBEY

```bash
# THE SERVER, against a client that is NOT modus (Python).  4 concurrent
# connections x 1 MiB, two serving threads, byte-for-byte comparison.
test/run-socket-server.sh ./modus /tmp/modus-socket-test 4 1048576 16384

# THE POSITIVE CONTROL for the concurrency witness: one serving CPU.
# max-inside must be 1, overlap 0, handoffs 0 — and the test asserts it.
MODUS_SK_NCPU=1 test/run-socket-server.sh ./modus /tmp/mst1 4 1048576 16384

# THE NEGATIVE CONTROL: every CPU back on the one shared page.  MUST FAIL.
MODUS_SK_SHARED=1 test/run-socket-server.sh ./modus /tmp/mstc 4 1048576 16384

# MODUS-TO-MODUS: the same server, a modus client, plus one 96 KB transfer in
# a SINGLE socket-send-from against a 64 KB staging buffer.
test/run-socket-modus.sh ./modus /tmp/modus-socket-modus 4 16 8192
```

**EVERY ONE OF THESE BINDS 127.0.0.1 AND AN EPHEMERAL PORT, AND NOTHING IS LEFT
LISTENING.**  The modus side calls `SOCKET-LISTEN-ON` with `(%SOCK-LOOPBACK)`
written out in full and has no other spelling available to it; the port is
`bind(0)` + `getsockname`, so no script picks a number and none can collide with
a desktop (5900-5920 or otherwise).  The server holds a **deadline** it checks
once per poll timeout, so a run whose client never arrives still ends by itself
and still closes its listener; `timeout` bounds the process as a second line of
defence; and each harness **verifies with `ss` that the port is no longer
listening** and fails the run if it is.

## Development Hosts

### modulator (Pi Zero 2 W — USB gadget for T420)
Connected to the T420 via USB, presenting as composite device: HID keyboard + mass storage + CDC ACM serial.

- **SSH**: `ssh modus@modulator`
- **Type at T420 console**: `ssh modus@modulator 'echo "(expr)" | sudo python3 ~/type.py'`
- **Force reboot T420**: `ssh modus@modulator 'sudo python3 ~/force-reboot.py'` (Ctrl+Alt+Delete — only works if BIOS/OS handles it)
- **Deploy image**: copy an image to `modus@modulator:/home/modus/modus.img` (T420 boots from this via mass storage gadget).  The i386 diag-SSH build that used to produce it (`build-i386-diag-ssh.lisp`) was removed 2026-10-09.
- **Gadget setup**: `~/setup-gadget.sh` (creates `/dev/hidg0` + mass storage backed by `~/modus.img`)
- **Boot helper**: `~/boot-helper.py` (sends ESC periodically to help T420 boot menu)
- **Note**: `(reboot)` from the Modus REPL may fail — if so, retry or physically power-cycle the T420

### modus-pi (Raspberry Pi — webcam + monitoring)
Has a USB webcam pointed at the T420 screen for remote VGA capture.

- **SSH**: `ssh modus@modus-pi`
- **Capture T420 screen**: `rpi-webcam.sh` (runs on this host, SSHes to modus-pi, captures frame, SCPs back `image.jpg`)
- **View screenshot**: Read `image.jpg` in working directory after capture
