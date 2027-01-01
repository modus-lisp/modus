# save-and-die: heap snapshots for Modus

Written 2026-09-06.  Status: **landed for the hosted Linux/AArch64 CLI**; **hosted x86-64 since 2026-10-07** (docs/nitro-enclaves.md "The core rides in the EIF" has the four x64 arch slots and the pinned-offset trap)
(a6085d2) **and for the bare-metal Pi image, validated under QEMU raspi3b**
(fa9fa1e).  The remaining loose ends are the real board (the RAM-core
round-trip), at the bottom.  **Hosted x86-64 landed 2026-10-01**, see
[x86-64](#x86-64).

## Why

SBCL bakes Quicklisp into its core with `save-lisp-and-die`.  Modus had no
heap snapshot, so every boot re-compiled the quicklisp client from source
through `mvm-eval` — on the Pi Zero 2 W that reload, not the hardware, is the
hour (see the SBCL reference numbers: the same `ql:quickload sha1` is 144 ms
on an A76 and 362 ms under QEMU TCG).  The `MODUS_BAKE_QL` attempt to compile
the client natively into the image hit the build-vs-runtime divergence thirteen
times in thirteen rounds; a snapshot sidesteps that whole class because it
carries *runtime state*, whatever produced it.

Measured, hosted aarch64 under `qemu-aarch64-static` (TCG):

| step | time |
|---|---|
| fresh boot to `--eval` | 15.9 s |
| **restored** boot to `--eval` | **0.24 s** |
| load quicklisp client + `(quicklisp:setup)` from source | 5 m 14 s, once |
| from the 46 MB core: restore + `(ql:quickload "sha1")` + `sha1-hex "abc"` | **4 s** (digest correct) |

## The model

After a full Cheney collection every live object sits in ONE contiguous range
`[from_start, alloc-ptr)` of the first semispace.  The only pointers into that
range from outside it are the collector's fixed roots in the metadata window,
plus the object-start and cons-kind bitmap bits that validate conservative
roots.  So a snapshot is: a header, the metadata window, the live range, and
the JIT arena (which holds the bitmaps too).  Restore is the same reads in the
same order into the same addresses.

"Same addresses" is the whole design.  Two fixed mappings make the core
relocation-free, so nothing is rewritten on the way in — and EQ hash tables
keyed on addresses, JIT'd code with absolute targets, and every interior
pointer stay valid as they are:

- **Heap** at `+linux-aarch64-fixed-heap-base+` = `0x2000000000`, asked for
  with `MAP_FIXED_NOREPLACE`.  If the kernel returns anything else the stub
  falls back to the historical hint mmap, and a later `--core` refuses with
  `heap base differs` instead of guessing.
- **JIT arena**: one 512 MB `PROT_RWX | MAP_NORESERVE` mapping at
  `0x3000000000`.  The `%mmap-exec-page` trap (`#x0531`) bump-allocates from
  it — the shape bare metal already had — with the bump word at `0x10000F58`.
  Bump word 0 (no arena) is the old `mmap(NULL)` path.  Because the GC bitmaps
  are reserved through the same trap, they are the arena's first 16 MB and
  travel with it; JIT pages follow.

`lib/save-image.lisp` is the shared code; the arch slots are the stub
(`boot/boot-linux-aarch64.lisp`), the trap arm (`translate-aarch64.lisp`), and
`%core-open-path-at` (aarch64 needs `openat`).

## Core file layout

All header words are written with `(setf (mem-ref … :u64))` and read back with
`mem-ref`, so they round-trip through the same `value<<1` convention; the
window, heap and arena bytes go through `read(2)`/`write(2)` and never pass
through a Lisp word (a tagged pointer would lose its low bit).

| offset | word |
|---|---|
| 0 | magic `20261007` |
| 8 | `from_start` (must equal this process's) |
| 16 | `to_start` |
| 24 | `space_size` (must equal) |
| 32 | `free` — the alloc pointer at save |
| 40 | window length (4096) |
| 48 | bitmap slice length (0 when an arena is present) |
| 56 | bitmap slice byte offset |
| 64 | arena base (0 = none) |
| 72 | arena bump |
| 80 | the saving process's `0x10000000` (its slide; `image-segments.sh` reads it) |
| 88 / 96 | old layout `[lo, hi)` — what a slid restore relocates |
| 104 | JIT arena data pages low end (0 = none) |
| 112 / 120 | extra range address / length (the Pi's sync-cell arena; 0 / 0 = none) |
| 128 | build id of the writing binary (0 = unchecked) |
| 192 | metadata window `0x10000000..0x10001000` (`%core-header-bytes`) |
| +4096 | heap `[from_start, free)` |
| … | bitmap slices (arena-less saves only) |
| … | arena `[base, bump)` |

## What is restored, and what deliberately is not

In place, from the window: the collector's fixed roots — globals alist
`0x80`, symbol table `0x88`, keyword table `0x148`, package-by-hash `0x170`,
the JIT constant-vector root `0xF10` — and `gc_count` at `0x60`.  Everything
else in the window is **per-process** and is read to a staging page instead:
`stack_base` / `saved_rsp`, the native handler-frame triple at `0x180..`,
`nargs`, the argv copies at `0x200..`, the bitmap config words at `0xE00..`,
the GC stats.  After the reads, `set-alloc-ptr` to the saved `free`, the bump
word is set (raw: `(ash bump -1)`), and `%jit-icache-flush` runs over the
arena.  `%core-post-restore` reinstalls signal handlers — `sigaction` is per
process.

Not carried, by design: the stack (restore happens on a fresh one, before any
boot init), open file descriptors other than 0/1/2, sockets, and anything the
kernel maps per process.  A saving run must therefore be quiescent, with no other
thread running (that is an error): call `save-and-die` from a toplevel `--eval`,
not from inside a handler or a `with-open-file`.

## Usage

    modus --eval '(load "quicklisp/setup.lisp")' --eval '(save-and-die "ql.core")'
    modus --core ql.core --eval '(ql:quickload "sha1")' …

`--core` must be `argv[1]`: `kernel-main` tests it before `init-symbol-table`
(the snapshot carries every table boot would build) and reads the path through
the raw `argv[2]` pointer the stub stored at heap-base+32 — the restore path
touches no global, no string and no stream, because none exists yet.  Anywhere
else on the command line `--core` reports itself and exits rather than run
un-restored.  `%save-image` returns the live heap byte count and does not
exit; `save-and-die` does.

The rig: `/home/claude/cabfs/core/t1.sh` (trivial save/restore) and `t2.sh`
(the quicklisp client, from the Genera-aware copy under `boardstage/qlfiles`
— the host's `~/quicklisp/quicklisp/impl.lisp` has no Genera block).

## Things that will bite

- **A core is bound to the image that wrote it.**  Function addresses in the
  heap are absolute into the image; only the magic and heap geometry are
  checked today.  Restoring a core into a different build is undefined.  TODO:
  bake a build hash into both and refuse on mismatch.
- **`mem-ref :u64` halves what it loads and doubles what it stores.**  Raw
  words (the bump pointer, the argv pointers) are read as `(* 2 …)` and written
  as `(ash v -1)`; both are even by construction.
- **Anything allocated by the restore code before the heap read is gone
  after it.**  Every value the restore holds is a fixnum in its own frame, and
  the header scratch sits below `from_start` (heap-base+256), which is never
  live.
- **The stub order matters:** the arena block clobbers `x0` and must come
  after `MOV x22, x0` captures the heap base.  Getting that wrong pointed the
  heap registers at the arena and died on a NULL `car` — `gdb-multiarch` on
  `qemu-aarch64-static -g` read it off x22 in one shot.
- **The RAM copy MUST be bit-exact (bare metal).**  `mem-ref :u64` type-puns
  the tagged word: a fixnum loads>>1 / stores<<1, a pointer keeps its low tag
  bits.  A `:u64` word-copy therefore loses the low bit of every tagged
  pointer and corrupts the whole heap.  Copy two `:u32` halves instead (the
  load's `<<1` and store's `>>1` cancel, exact, and no `>=2^62` word is ever
  materialised so it never conses); use `%gc-read64`/`%gc-write64` for the raw
  cursor word.  The header round-trips regardless because it is written and
  read through the same `mem-ref` on both sides.
- **Publish the alloc pointer before ANYTHING conses (bare metal).**
  `%core-close` prints `CORE-END=` via `print-dec`, which allocates; if that
  runs before `(set-alloc-ptr free)`, the alloc pointer is still the fresh
  boot's (heap base) and the string lands on the just-restored globals table,
  so the next global read faults in `%gv-cell`.  Symptom that pinned it:
  offline the core's bucket vector was intact, but the LIVE restored heap had
  fresh objects sitting exactly where the vector should be.  On bare metal a
  fault is a silent spin, not a SIGSEGV — attach `gdb-multiarch` AFTER the
  `!!FAULT` line prints and dump memory from the spinning guest.

## The real quicklisp client from a core, on the board (2026-09-07)

With both compiler fixes in the image, a core produced under QEMU from the
chainload binary carrying the cabinet filesystem, a populated `/ql/` (the
`qlall.tar` quicklisp home: client sources, dist metadata, `alexandria.tgz`)
and the **whole quicklisp client loaded** restored on the Pi Zero 2 W:
`CORE-RESTORED`, `(length (ql-dist:all-dists))` = 1 in 11 s,
`(quicklisp:setup)` → 1 enabled dist in 65 s — the client is live on silicon
with no network and no recompile.  Producing that core took 58 min of QEMU
(everything interpreted); a core can then be restored, edited at the REPL
and re-saved in ~3 min.

What `ql:quickload` of an *uninstalled* release costs on the board: the
client's own pure-Lisp deflate + minitar + compile, all interpreted (the bare
aarch64 JIT translates nothing).  Hosted aarch64 under TCG with the archive
on the host filesystem did not finish in 40 min; a 30 min form timeout on the
A53 was therefore never enough, and PC-sampling the QEMU gdbstub showed the
interpreter computing, not spinning.  The SBCL answer applies: install and
load the library into the core under QEMU, so `quickload` on the board finds
the release installed and the system loaded and returns in seconds.

Traps met on the way, each worth an hour: `qlall.tar` shipped a stale
`prelude.lisp` whose `*quicklisp-home*` was a HOST path (0 dists → setup
tried `install-dist` from the network → `RESOLVE-NAME`, hosted-only);
the serial printer garbles `simple-base-string`s, so check cabinet names by
char code; the 64 MB kernel TFTP can die mid-transfer on the RTL8153
(`Rx: failed to receive: -5`) — kill the runner and relaunch; and
`get-internal-real-time` was a Linux syscall on bare metal (fixed, below).
`scripts/netboot-core2.py` waits for the REPL prompt per form instead of a
fixed delay.

**Bare-metal clock (9b1f84d).**  `ansi-bridge.lisp`'s
`get-internal-real-time`/`get-universal-time` issue a Linux syscall inside a
`handler-case` meant to catch the bare-metal case; an SVC with no OS is a
synchronous exception, so the fallback never runs and the board spins
silently (ESR `0x56000000`).  The aarch64 bare override now uses CNTVCT
(`(rdtsc)`/`(cntfrq)`, milliseconds) and `%timer-universal-time`.

## Found on the way (items 1 and 2 FIXED on 2026-09-06)

**Resolution.**  Item 1 (the FLET/LABELS default-capture) is fixed in
307b253 (`%flet-functions-capture-vars-p` now also scans lambda-list
defaults; acceptance gate NET=0).  Item 2 turned out to be a second, unrelated
bug, fixed in 3c6023f: `compile-characterp` emitted `:and #xFF; :cmp 5`, and
under `mvm-interpret` — which stores every result as a VALUE — an object
pointer's masked low byte (`…9`, the object tag nibble) became a fake object
pointer that `:cmp`'s `integerp` dereferenced (SIGSEGV → bare SIMPLE-ERROR).
Only JIT-off, i.e. all of bare metal; it broke quicklisp's `acase` → `etypecase`
with a `character` clause.  Now `((x & #xFF) ^ 5) == 0` via `:xor` + `:test`
stays in the word domain.  With both fixes the `http.lisp` walk defines all 89
forms with no failures.  Rule: never hand a word-domain intermediate to a
value-domain op under the interpreter.  The original notes follow.

1. **Compiler bug, every arch, JIT on or off:** a `labels`/`flet` local
   function whose `&optional`/`&key` *default* references an enclosing lexical
   returns NIL:

       (defun r3 (v) (labels ((f (&optional (i v)) i)) (f)))   ; => NIL, want 7

   A bare `lambda` with the same lambda list is fine.  Quicklisp's
   `next-line-pos` and `process-header` (http.lisp) are exactly this shape.
2. **JIT-off only, hosted aarch64:** loading `http.lisp` forms 67 and 69
   (those two defuns) signals `SIMPLE-ERROR NIL` at *definition* time under
   the interpreter; JIT-on loads them.  Hand-written reductions pass, so it
   needs the real `acase` forms — `/home/claude/cabfs/core/probe-http.lisp`
   walks the file and names the failing form.  Bare metal runs the
   interpreter for everything the JIT declines, so this one matters for the
   board.
3. ~~x64 `./modus` has no fixed heap yet.~~  Done (2026-10-01), see
   [x86-64](#x86-64) below.
4. The core path is read from the live `argv[2]`, so it has no 63-byte limit,
   but `--core` must be first.

## Bare x86-64 (UEFI and multiboot), 2026-10-01

The same core source now rides the x64 CL image (`*cli-arch-override-source*`
in build-cl-repl-common splices `*cl-repl-rpi-core-source*` for `:x64` too),
with the RAM slot at **0x20000000** -- above the heap (0x10000000..0x1E000000)
and the MCGC metadata, inside the stub's 4 GB identity map, so the guest needs
`-m 1024` or more.  The x64 bare JIT is off, so there is no code arena to carry.
`SAVE-AND-DIE` on bare ends in `(halt)`: the shared version's `(sys-exit 0)` is
a compiler intrinsic whose defun is dead, and the machine used to fall back into
the REPL after `CORE-END`.

The rig is `test/run-uefi-core.sh IMAGE.efi OUT.core [--load=NAME ...]
[--probe=FORM --expect=TEXT]`: boot with a QMP socket, `ql:quickload` each NAME
from a tarball directory served to the guest (`TARS=`, default `tmp/tars`),
`save-and-die`, read `CORE-END=` off serial, `pmemsave` the range, then boot the
same image with `-device loader,file=OUT.core,addr=0x20000000` and require
`CORE-RESTORED` (and no `E2SMOKE`, which would mean boot init ran) before the
probe answers.  `scripts/run-uefi-cl.sh` grew `QMP=`, `LOADER=file@addr`,
`GDB=port`, `KERNEL=1` (multiboot image via `-kernel`), `FORM_WAIT=` and
`KEEP=1` for it.  A 143 MB core (alexandria live) restores and
`(alexandria:iota 3)` answers `(0 1 2)` from the restored image with no reload.

What stood in the way, in the order found, all fixed:

* **the HTTP response buffer was 32 KB** (`%net-resp-cap`, baked); the fetch
  reported the full length and zero-filled the rest -- the documented
  truncation trap, met again.  The CL image builds take `MODUS_NET_BUFSZ`
  (kiln uses 4 MB).
* **the response and the body copy were GENERIC arrays** -- 8 bytes per byte,
  so a 4 MB cap is a 32 MB allocation, twice the 16 MB alloc-overshoot guard
  band, and the first big fetch ran the heap off its semispace (every later
  form met wrecked objects).  Both are `(unsigned-byte 8)` vectors now.
* **the collector's cons-kind reject was OFF on bare x64**, and that is what
  made every multi-collection library load intermittently fatal; see
  docs/snp-guest.md and the note in build-cl-repl-common.
* **`%gc-force` read the collection count with a `:u64` load**, which on x64
  hands the raw word back as a tagged value; after an ODD number of natural
  collections `before` is an immediate, `(> after before)` is never true, and
  the save forced collections forever (17 a second, measured by sampling the
  collector's registers over a gdbstub).  It had worked whenever the count
  happened to be even.  `%gc-epoch` is the fixnum reader; same trap as
  `%gc-count`.

## The Pi rig, scripted (2026-10-01)

`test/run-rpi-core.sh kernel8.img OUT.core [--load=NAME ...] [--probe=FORM
--expect=TEXT]` is runbook 6c as one command: QEMU raspi3b with the mini-UART
on the SECOND `-serial` (a unix socket), each `TARS/<name>.tar` placed in RAM by
`-device loader` at `0x30000000 + 16 MB * k` (QEMU has 1 GB; the board never
sees these), `test/rpi-core-driver.py` waits for the banner sending nothing,
installs each tarball with `install-tarball-from-bytes` over `ramv`, runs the
probe, `save-and-die`s and reads `CORE-END=` with a terminator (an END ADDRESS
or a BYTE COUNT -- both have been seen -- normalised to an address); the core
is dumped over the gdbstub, must be over 1 MB, and the same kernel is booted
again with `-device loader,file=OUT.core,addr=0x18000000` and must print
`CORE-RESTORED` before its banner and answer the probe.  `kiln image zero2w`
wraps it (modus-lisp/kiln).

## The board

**★ VALIDATED ON REAL SILICON (Pi Zero 2 W, 2026-09-06):** produced a core
under QEMU from the exact chainload board binary (trampoline at 0x80000 jumps
to the image at 0x300000; the board build talks to the mini-UART, which
qemu-system-aarch64 `-M raspi3b` maps to its SECOND `-serial`), then netbooted
kernel+core to the board (U-Boot `tftpboot 0x18000000 ql.core; tftpboot
0x300000 kernel; go 0x300000`, scripts/netboot-core.py).  The board printed
`MODUS-CL` then `CORE-RESTORED` (restore before boot init -- no E2SMOKE, no
reload) and evaluated the restored CLOS surface: `(dist2 *p*)`=>25,
`(px *p*)`=>3, and dispatch on a NEW instance of the restored class
`(dist2 (make-instance 'pt :x 6 :y 8))`=>100.

**★★ REAL LIBRARY ON REAL SILICON (2026-09-06):** alexandria installed from
its tarball (the exact `alexandria.tar` the board loads over its own network,
placed in RAM under QEMU at 0x1A000000 and fed to `install-tarball-from-bytes`)
into a 6.4 MB core, netbooted to the board.  The board printed `CORE-RESTORED`
and alexandria was live with NO reinstall: `(find-package "ALEXANDRIA")`=>1,
`(alexandria:flatten '(1 (2 (3 4)) 5))`=>(1 2 3 4 5), `(alexandria:iota 6)`=>
(0 1 2 3 4 5).  The install itself took 325 s interpreted under TCG; from the
core it is seconds.  This is the "quickload in seconds" payoff via the tarball
path (ql:quickload's own client is still blocked by the http.lisp compiler bug
below).

**Validated under QEMU `-M raspi3b` (fa9fa1e):** a core carrying a defvar, a
defun, a defclass with accessors, a defmethod, a macro and an instance
restores in ~2 s (vs ~30 s normal boot) and every form evaluates correctly at
the REPL, including method dispatch on a NEW instance of the restored class
(5^2+12^2 = 169).  Two bare-metal bugs were fixed getting there — see
"Things that will bite".  What remains is the RAM-core round-trip on real
silicon.

The bare-metal Pi image already has both fixed regions the model needs —
that is why this design was chosen over relocation:

| region | address |
|---|---|
| image (chainload) | `0x300000`, ~64 MB |
| stack top (down) | `0x08000000` |
| heap | `0x09000000 .. 0x10000000` (two 56 MB semispaces) |
| metadata window | `0x10000000 .. 0x10001000` |
| JIT bump word / region | `0x13FFFFF0` / `0x14000000 .. 0x18000000` |
| **free** | `0x18000000 .. 0x1C000000` (DRAM is 448 MiB) |

Plan, in order:

1. **Deliver the core with the kernel** — DONE in the image.  No filesystem
   exists at restore time, so the core is a second TFTP file: `tftpboot
   0x18000000 ql.core` before `tftpboot 0x300000 modus.img; go 0x300000`.  The
   board build reads from that address instead of `read(2)`; the arch slots
   (`%core-open-in`/`%core-read-all`/`%core-copy-words`, `%core-requested-p`
   on the magic at `0x18000000`) are in build-cl-repl-common.lisp.

   **THE OPEN PROBLEM: getting the core OFF the board as a file to TFTP back.**
   `save-and-die` writes the core to `0x18000000` in RAM and halts; there is
   no gdbstub on real silicon to dump it (that is how QEMU validation cheats).
   Candidate: after `%save-image` writes `[0x18000000, end)`, DON'T halt —
   stream that RAM range to modus-pi over the board's own TCP/HTTP stack (a
   POST, or a raw send), and modus-pi saves it as `ql.core`.  Then netboot
   again with it.  A "dump a RAM range over the network" form is the one new
   piece; the send path is the same one `net-install-and-call` fetches over.
2. **Save on the board's geometry.**  A core must match the image that
   restores it, so the saving run is the *board image* itself: boot, load the
   client from the tarball path (the one command that already works on
   hardware), `save-and-die` to serial or to the cabinet.  Serial at the mini
   UART's rate is too slow for ~10 MB; the cabinet on the SD card, or the
   USB/CDC network, is the channel.  Alternative if that proves slow: run the
   board image under QEMU `raspi3b` (same geometry, same image) and save there
   — QEMU can write the file; the core is then bit-identical to what the board
   would produce, minus hardware state we do not carry anyway.
3. **Hardware re-init after restore.**  The saved heap holds driver state
   (DWC2, CDC-ECM, the cabinet's device layer) from the saving process.  The
   restore path must re-run the hardware bring-up that `kernel-main` does after
   the snapshot point, or the snapshot point must be *before* it.  Simplest:
   snapshot before net-up, restore, then run net-up as usual.
4. **Cache maintenance** is already in the model: `%jit-icache-flush` over
   the arena after the copy, and the DRAM the core lands in was written by
   U-Boot with the MMU on (see the `go` cache-inheritance note).
5. Then the goal: `ql:quickload` on the Zero 2 W in seconds, from a core, with
   the client's compile paid once.

Order of work: (2) via QEMU `raspi3b` first — it validates the bare-metal
restore path with a gdbstub on hand — then (1) on the board.

## x86-64

Landed 2026-10-01 for the hosted x64 CLI (`./modus`).  Same model, three
differences:

- **Stub** (`boot/boot-linux-x64.lisp`): the JIT arena (1 GB of VA,
  `MAP_NORESERVE`) at `0x3000000000`, bump word `0x10000F58` set only when the
  kernel returned exactly that base; then the heap at `0x2000000000` with
  `MAP_FIXED_NOREPLACE`, falling back to the historical hinted mapping on an
  error return.  The block is padded to 144 bytes = 9×16 so the fn-entry
  alignment (`*x64-native-code-offset*` mod 16) is unchanged; the offsets were
  bumped by 144 anyway (397 → 541, 351 → 495).
- **Trap** (`translate-x64.lisp`, `#x0531`): `lock xadd` on the bump word
  (workers JIT too), RCX (V5) preserved; bump word 0 keeps `mmap(NULL)`.
- **Geometry**: x64's stub stores the GC control block and the MCGC config
  words RAW, so the shared `mem-ref :u64` reads halve them.  `save-image.lisp`
  reads geometry through `%core-from-start` / `%core-page-base` /
  `%core-bitmap-base` / `%core-cons-bitmap-base` / `%core-heap-base` seams
  (defaults = the old reads); `build-generic-cli.lisp`'s
  `*cli-arch-override-source*` replaces them with `%gc-read64`.  The GC bitmaps
  are inside the heap mapping here, not the arena, so the explicit bitmap
  slices carry them.  `%core-restore-window` is a seam too: x64's JIT
  constant-vector root is `0x10000F00`, inside the run the shared sequence
  stages, and must land in place.

The core magic moved to 20261001 with the new header words (extra range,
build id), and again to 20261007 when that merged with the macOS/iOS slide
words (the header grew to 192 bytes; extra range at 112/120, build id at 128;
a core carrying an extra range is refused at a non-zero slide), so cores
written before (aarch64 hosted, the Pi) must be re-made; the restore refuses
them as "not a Modus core file" rather than misreading them.

Measured on the 128-core x64 host (no emulation):

| step | time |
|---|---|
| toy core (2 JIT'd fns), restore + run | 0.03 s, 10 MB core |
| Quicklisp + alexandria core: restore + `ql:quickload :split-sequence` + use | 1.1 s, 25 MB core |
| operandi: `ql:quickload :operandi` + `jit-eager` (7004 modules) + save | 310 s, once; 291 MB core |
| operandi ACP server from the core: startup + `initialize` | **4.2 s** (whole ACP drive 55 s, was 410 s) |

What else a core has to carry on x64, found by building that operandi core:

- **Threads, by leaving them out** (2026-12-28).  The first thread carves a band
  and the threads' regions off region 0 and switches the process over (thread
  page, per-CPU base, mode word, gate, lock arena).  Cores used to carry the band
  and region 0's shrunk size, and with them the flag that says threads are up; the
  rest was missing, so the first thread of the restored process ran on the main
  thread's heap without a lock, and corrupted it.  Now a core holds only region 0:
  the collection of the save empties the lock arena into it, and the restored
  process starts as one that never made a thread (`%core-adopt-geometry` in
  `net/hosted-sync.lisp`).  The core is 16 MB smaller, and restores at any
  `--dynamic-space-size` its live heap fits.  Thread objects of ended threads keep
  their results.  With another thread still running, `save-and-die` signals an
  error; so it does off the main thread.  Coroutines (`net/hosted-coroutines.lisp`)
  and actors are not carried.  `test/run-save-after-threads.sh`.
- **Sync cells.**  A mutex object holds its cell's raw address, and the cell
  arena was a random `mmap`; it now comes from the exec arena (`%sync-cell`),
  which is fixed and saved.
- **Both hosted arches.**  Hosted aarch64 bakes the same thread code, so the
  thread part above lives in `net/hosted-sync.lisp` and serves both.  Its GC
  bitmaps are in the exec arena and travel in the core, so a save clears the dead
  threads' bits.
- **The binary.**  A core holds raw addresses into the text of the binary that
  wrote it, so header word 12 carries a per-build id (`%core-build-id`,
  spliced by `build-cli-common.lisp`); a different binary refuses the core
  ("written by a different modus binary") instead of jumping into the wrong
  code.
- **Not carried, and fine:** the thread page (slot 0x10000DA8) and the lock
  arena root (0x10000D98) are window words, staged, so a restored process maps
  fresh ones on first use; GS base is set when actors start, after restore.

Known unrelated: sqlite-pure's cl-sqlite compat returns `:BUSY` for
`PRAGMA journal_mode = WAL` on a brand-new database on modus (fresh process
too, no core involved); an existing WAL database is fine.

