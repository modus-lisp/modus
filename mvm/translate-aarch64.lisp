;;;; translate-aarch64.lisp - MVM Bytecode → AArch64 Native Code Translator
;;;;
;;;; Translates MVM virtual instructions into AArch64 (ARM64) machine code.
;;;; Includes a self-contained AArch64 instruction encoder and the main
;;;; translation loop that walks decoded MVM bytecode and emits native
;;;; 32-bit instruction words.
;;;;
;;;; AArch64 register mapping (from target.lisp):
;;;;   V0 → x0, V1 → x1, V2 → x2, V3 → x3    (args)
;;;;   V4 → x19, V5 → x20, V6 → x21, V7 → x22  (callee-saved)
;;;;   V8 → x23, V9-V15 → stack spill
;;;;   VR → x0   (return, aliases V0)
;;;;   VA → x24  (alloc pointer)
;;;;   VL → x25  (alloc limit)
;;;;   VN → x26  (NIL)
;;;;   VSP → sp  (stack pointer)
;;;;   VFP → x29 (frame pointer)
;;;;
;;;; Scratch registers:
;;;;   x16 (IP0) - intra-procedure scratch 0
;;;;   x17 (IP1) - intra-procedure scratch 1
;;;;   x30 (LR)  - link register
;;;;
;;;; ============================================================
;;;; RAW-ADDR-AUDIT — grep this token to find every site below where
;;;; a raw native byte address (untagged, no Lisp value tag) is
;;;; produced or consumed in a way that could surprise the runtime.
;;;; The hazards split into two categories:
;;;;
;;;;   (1) Untrusted callable.  Most prominently +op-call-ind+ — the
;;;;       BLR target is whatever Vd holds, which could be NIL (raw
;;;;       0), a fixnum, or arbitrary user data.  The fix here is a
;;;;       TBNZ+CBZ filter in front of BLR; future range-check (task
;;;;       #46) would complete it.
;;;;
;;;;   (2) Raw/Lisp boundary mismatch.  Memory slots written natively
;;;;       (raw bytes) but read via (mem-ref :u64) from Lisp — or
;;;;       vice versa — must agree on tagging.  (mem-ref :u64) treats
;;;;       the loaded 64-bit word as a Lisp value, and Lisp fixnums
;;;;       are stored SHL'd by 1 in registers, so any raw address the
;;;;       native side deposits at a slot the Lisp side later reads
;;;;       must be SHL'd at write time and ASR'd at the next native
;;;;       read.  The GC trampoline (emit-aarch64-handler-helpers)
;;;;       has the canonical example at slots 0x10000068/70/78; the
;;;;       handler-state slots at 0x10000180/188/190 are *not* read
;;;;       from Lisp and use the simpler raw-only convention.
;;;;
;;;; If you add a new boundary-crosser, follow these conventions and
;;;; leave a "RAW-ADDR-AUDIT:" comment so it can be re-found later.
;;;; ============================================================

(in-package :modus.mvm)

;;; ============================================================
;;; Configurable UART Base Address
;;; ============================================================

(defvar *aarch64-serial-base* nil
  "Base address of the UART for AArch64 serial-out.
   If nil (default), build-image uses the boot descriptor's :serial-base,
   falling back to 0x09000000 (QEMU virt PL011).
   Set explicitly to override: 0x3F215040 for BCM2837 mini UART,
   0x3F201000 for BCM2837 PL011, 0x1F00030000 for Raspberry Pi 5.")

(defvar *aarch64-serial-width* 0
  "Store width for serial write: 0=byte (strb, PL011), 2=word (str, mini UART).
   BCM2835 mini UART requires 32-bit stores to AUX_MU_IO register.")

;; THE SERIAL RING (dmesg).  NIL, or the address of a ring every bare-metal serial byte is
;; also written to: +0 a byte count (u32, running on across boots), the data at +16, 64 KB,
;; byte N at +16 + (N mod 65536).  The rest of the header is the image's (%SERIAL-RING-BOOT,
;; DMESG).  Set by the Pi CL images only, so every other image's trap 0x0300 is unchanged.
;; Bytes from two cores at once may overwrite one another: a log, not a channel.
(defvar *aarch64-serial-ring* nil)

(defvar *aarch64-serial-rx-poll* '(#x18 4 :tbnz)
  "(OFFSET BIT POLARITY) for the serial RX ready-poll, mirroring
   *AARCH64-SERIAL-TX-POLL*.  Default is PL011: poll UARTFR at 0x18 and keep
   waiting while RXFE (bit 4) is SET, i.e. :TBNZ.

   THIS EXISTS BECAUSE RX WAS HARDCODED WHILE TX WAS PARAMETERIZED, which made
   the Pi Zero 2 W — whose ONLY console is the BCM2835 mini UART — able to
   PRINT but never READ.  That asymmetry is invisible under QEMU raspi3b,
   whose console is a PL011, so it passes every emulated test and fails on the
   real hardware the push gate targets.

   Mini UART (BCM2835 AUX): AUX_MU_LSR_REG is at 0x14 and bit 0 is
   `data ready', so keep waiting while it is CLEAR => '(#x14 0 :tbz).
   Compare the TX side, which already uses '(#x14 5 :tbz) (bit 5 =
   transmitter empty) in build-pizero2w-*.

   The flag register is read at width 2 (32-bit), matching the TX poll — the
   AUX registers require 32-bit access, and a PL011 UARTFR read is
   width-agnostic for bit 4.")

(defvar *aarch64-serial-tx-poll* nil
  "TX-ready poll config: nil (no poll) or (offset bit polarity).
   offset = byte offset from serial base to status register.
   bit = bit number to test.
   polarity = :tbz (wait while clear) or :tbnz (wait while set).
   Mini UART: '(#x14 5 :tbz) — LSR at base+0x14, bit 5 = TX empty, wait while clear.
   PL011:     '(#x18 5 :tbnz) — UARTFR at base+0x18, bit 5 = TXFF, wait while set.")

(defvar *aarch64-sched-lock-addr* nil
  "Scheduler lock address for RESTORE-CONTEXT unlock. Nil = skip (no actors).
   Set to the sched-lock-addr value for actor builds (e.g. #x41200200 for QEMU virt,
   #x02000200 for RPi). Non-actor builds get zero overhead.")

(defvar *aarch64-setup-irq-enable* nil
  "When non-nil, TRAP #x0320 (setup-irq) emits GICv2 + virtual timer init.
   Set to t for QEMU virt standalone builds. Nil for fixpoint (no GIC access).")

(defvar *aarch64-yield-nop* nil
  "When non-nil, YIELD emits NOP instead of SEV+WFE. Required for QEMU raspi3b
   where WFE halts the CPU with no wake event (no GIC to generate events).")

(defvar *aarch64-translate-into-buf* nil
  "When non-nil, an a64-buffer that translate-mvm-to-aarch64 should APPEND
   into (instead of creating a fresh one).  Used by assemble-kernel-image
   to unify the boot preamble and translated code in a single buffer with
   shared labels and one fixup pass.  When set, the translator skips
   a64-resolve-fixups so the caller can resolve once after all emit.
   Bound by translate-module-to-native via its :into-buf keyword.")

(defvar *aarch64-translated-start-idx* nil
  "Buffer position (instruction units) where the current translation began
   within *aarch64-translate-into-buf*.  Subtract from a64-current-index
   to get offsets RELATIVE to translated-start (so the fn-addr patcher
   and any other downstream consumer of native-byte-offset arithmetic
   keeps working regardless of buffer prefix).")

(defvar *aarch64-handler-push-label* nil
  "Label-id (integer) for the per-fork handler-stack push helper.  Bound
   by assemble-kernel-image around the unified-buffer translate call so
   that trap emitters and boot's IRQ vectors can BL to one shared helper.
   Nil outside that dynamic extent — emit-aarch64-handler-helpers is a
   no-op when nil so non-unified callers don't pay the cost.")

(defvar *aarch64-handler-pop-label* nil
  "Label-id (integer) for the per-fork handler-stack pop helper.  See
   *aarch64-handler-push-label*.")

(defvar *aarch64-tramp-trace* nil
  "Diagnostic hook: when non-NIL, a function of one fixnum called at each
   section of emit-aarch64-native-gc-trampoline.  NIL on the host and in every
   image that does not set it; the fixpoint's Gen0 points it at a serial
   printer to localise an in-image failure inside the emitter (#252).")
(defun a64-tramp-mark (n)
  (when *aarch64-tramp-trace* (funcall *aarch64-tramp-trace* n)))
(defvar *aarch64-gc-trampoline-label* nil
  "Label-id (integer) for the GC trampoline.  Bound by
   assemble-kernel-image around the unified-buffer translate call so
   that +op-gc-check+ can BL into one shared trampoline instead of
   trapping with BRK #1 (which has no recovery path on AArch64
   bare metal).  Nil outside that dynamic extent — the gc-check
   translator falls back to legacy BRK behaviour when unbound.")

(defvar *aarch64-stack-align-16* nil
  "When T, emit :push/:pop as a 16-byte aligned pair
   (SUB SP, #16 ; STR Xs, [SP])/(LDR Xd, [SP] ; ADD SP, #16) instead of
   the bare-metal STR Xs, [SP, #-8]! / LDR Xd, [SP], #8 single-word form.
   Linux EL0 enforces SP-alignment via SCTLR_EL1.SA0; any SP-relative
   load/store with an unaligned SP base traps SIGBUS BUS_ADRALN.  The
   Linux/AArch64 build script enables this; bare-metal builds leave it
   NIL to preserve the existing 8-byte stack discipline (the handler
   frame layout in fork-file etc. assumes single-word push offsets).")

(defvar *aarch64-linux-mode* nil
  "When T, AArch64 traps that have an OS dependency (serial write 0x0300,
   sys-exit 0x0500) switch to Linux syscall implementations
   (write(2) to fd=1; exit(2) with status).  NIL is bare-metal (UART
   MMIO, infinite WFI loop).")

(defvar *aarch64-no-call-pad* nil
  "NIL (the default -- NIL so a self-hosted compiler, whose non-NIL defvar
   inits may not run, agrees with the host): emit a 16-byte call pad before every image function (see the pad in
   TRANSLATE-MVM-TO-AARCH64): direct calls enter there, function objects
   16 bytes on, and a run-time redefinition patches the pad.")

(defvar *aarch64-fn-align-offset* 0
  "Bytes of pre-native-code wrapper between load-addr and the first
   instruction of native code at runtime.  Bare-metal puts native code
   directly at load-addr+native_image_offset (offset=0 here).  Linux
   ELF wraps prepend 120 bytes of ehdr+phdr before the LOAD bytes —
   so set this to 120 in the Linux/AArch64 build script so the
   function-entry alignment loop lands runtime VAs on 16-byte
   boundaries (needed for OR-3 fn-pointer tagging).")

(defvar *aarch64-gc-collect-bytecode-offset* nil
  "Bytecode-offset of %gc-collect in the kernel image, computed in
   cross.lisp by scanning the function table.  Used by the GC
   trampoline emit (in emit-aarch64-handler-helpers) to plant a
   fn-addr-patched MOVZ+MOVK+BLR sequence that calls the compiled
   collector at runtime.")

(defvar *aarch64-genadd-bytecode-offset* nil
  "Bytecode-offset of GENERIC-ADD in the kernel image, computed in
   cross.lisp by scanning the function table (same wiring as
   *aarch64-gc-collect-bytecode-offset*).  Used by +op-add-checked+'s
   overflow slow path to call the Lisp bignum-promotion routine via a
   fn-addr-patched MOVZ+MOVK+BLR.  NIL when the image has no
   GENERIC-ADD — +op-add-checked+ then degrades to a plain wrapping
   ADD (the pre-overflow-promotion behavior).")

(defvar *aarch64-genmul-bytecode-offset* nil
  "Companion to *aarch64-genadd-bytecode-offset* for GENERIC-MULTIPLY /
   +op-mul-checked+.")

(defvar *aarch64-gensub-bytecode-offset* nil
  "Companion to *aarch64-genadd-bytecode-offset* for GENERIC-SUBTRACT /
   +op-sub-checked+.")

(defvar *aarch64-li-const-patches* nil
  "List of (native-byte-offset . pool-index) recorded by +op-li-const+
   translation.  Each entry says: at NATIVE-BYTE-OFFSET (relative to
   the start of translated code) there is a MOVZ + MOVK + MOVK + MOVK
   quad whose imm16 fields must be patched with the 64-bit tagged
   constant-pool address of pool slot POOL-INDEX.  Applied by
   cross.lisp's apply-li-const-patches once the image layout is final
   (mirrors x64's *x64-li-const-patches* MOVABS-immediate scheme).

   #282 CONSTVEC: under *aarch64-jit-constvec-p* an entry may instead carry a
   NEGATIVE byte offset, which is not a patch site at all — it records the
   index so %jit-constvec-need can size the constant vector.  Exactly x64's
   convention; %jit-patch-consts-aarch64 and the R-CONST-BAKED gate both skip
   negative entries.")

(defun %a64-jit-genarith-entry (name)
  "JIT-mode fallback target for a checked-arith overflow slow path — the
   aarch64 port of translate-x64.lisp's %X64-JIT-GENARITH-ENTRY.  Resolve a
   main-image runtime helper (GENERIC-ADD / GENERIC-SUBTRACT /
   GENERIC-MULTIPLY) to its UNTAGGED native entry, or NIL if unavailable.

   WHY IT IS NEEDED, measured on bare-metal QEMU virt 2026-08-31.  The three
   overflow slow paths are gated on *AARCH64-GEN{ADD,SUB,MUL}-BYTECODE-OFFSET*,
   which cross.lisp sets during IMAGE ASSEMBLY.  A single-form runtime-JIT
   module has no such offset (nothing sets it at runtime — Limitation 7's
   sibling), so every arm fell through to its `plain (possibly wrapping)'
   comment and fixnum overflow SILENTLY WRAPPED instead of promoting:

       (- (* 4611686018427387903 2) 9223372036854775805)
         interpreted => 1                    (correct)
         JIT'd       => -9223372036854775807 (the product wrapped to -2)

   x64 hit exactly this and fixed it here; aarch64 never got the port, and it
   stayed invisible while the aarch64 JIT was translating nothing.  Note the
   image-assembly path could not be reused even with an offset: it records a
   patch site in *AARCH64-FN-ADDR-PATCHES*, which APPLY-AARCH64-FN-ADDR-PATCHES
   fixes up at assembly time and the runtime JIT never runs.  The helper lives
   at a FIXED main-image code address that the collector never moves, so baking
   it as an absolute LOAD-IMM64 + BLR target is safe with no relocation.

   Tag-checked: a RUNTIME-defined GENERIC-MULTIPLY would be a heap closure
   (tag 9) in memory with no execute permission, so require +tag-function+ (3)
   exactly as the out-of-module CALL relocation does."
  (handler-case
      (let ((fn (%mvm-resolve-runtime-fn name)))
        (if fn
            (let ((w (%val->word fn)))
              (if (and (integerp w) (> w 3) (eql (logand w 15) 3))
                  (- w 3)
                  nil))
            nil))
    (t (c) (let ((%ignore c)) %ignore) nil)))

(defvar *aarch64-jit-constvec-root* #x10000FD0
  "#282: fixed metadata word holding the tagged JIT constant VECTOR, the
   aarch64 sibling of *x64-jit-constvec-root*.  Emitted li-const loads read the
   pool object THROUGH this root, so a collection that moves the object — even
   one that fires while the JIT'd thunk is still running — is transparent: the
   collector forwards the vector and rewrites this word in place.

   NOT #x10000F00 (x64's slot).  On bare-metal RPi that address is
   +rpi-cl-dtb-ptr-slot+, the firmware device-tree pointer the boot preamble
   stores before kernel-main runs; the same translator serves both aarch64
   targets, so the root has to be free on BOTH.

   AND NOT #x10000F10, where it was until threads came to AArch64: that is
   CPU 1's cell in the per-CPU active-region table (+GC-REGION-ADDR+ #x10000F08
   + 8*cpu, sixteen cells to #x10000F88).  The first worker to adopt its region
   wrote its control block's address over the JIT's constant vector, and the
   next JIT-compiled QUOTE read garbage (measured: sb-thread:make-thread's
   'SLOT came back as 0).  #x10000FD0 is clear of the table, the scheduler lock
   at FC0 and the random seed at FD8.  Grep #x10000[EF].. before claiming any
   other word in this range.")

(defvar *aarch64-jit-constvec-p* nil
  "#282: enable the constant-VECTOR indirection for JIT-mode li-const.  NIL at
   image-build time so whole-image codegen is byte-identical (the baked
   MOVZ/MOVK quad + apply-li-const-patches).  Set to T at runtime by
   %jit-boot-init (Limitation #7 — a defvar initform would never run in-image).")

(defvar *aarch64-li-constvec-max* -1
  "#282: highest constant-vector index emitted during the current JIT
   translation, so the driver can size the vector to cover indices that come
   from *constant-table* rather than the quote pool.  See %jit-sync-constvec's
   TWO BOUNDS note — sizing by *e2-const-count* alone reads past the end.")

(defvar *aarch64-fn-addr-patches* nil
  "List of (native-byte-offset . target-bytecode-offset) recorded by
   +op-fn-addr+ translation.  Each entry says: at NATIVE-BYTE-OFFSET in
   the translator's output buffer, there is a MOVZ + MOVK pair whose
   imm16 fields need to be patched with the low and high 16 bits of
   the runtime address of the function whose bytecode entry is at
   TARGET-BYTECODE-OFFSET.  The patch is applied by cross.lisp's
   `apply-aarch64-fn-addr-patches` after image assembly, when the
   native-image-offset is known.

   This replaces the original ADR (±1 MB PC-relative) emit with an
   absolute 32-bit address load.  Image-wide function references
   become layout-shift-stable, eliminating the ADR-truncation class
   of fragility bugs on AArch64 ANSI builds.")

(defvar *aarch64-jit-mode* nil
  "WS4 aarch64 Stage 3.  Non-nil only inside the runtime-JIT driver around a
   translate-mvm-to-aarch64 call.  Under it, op-call to a SYNTHETIC runtime
   offset (>= #x40000000 — a function NOT in this module, resolved by NAME via
   the rt-table) emits a RELOCATABLE call (ADRP + LDR x16 through the callee's
   linkage cell, or a MOVZ/MOVK quad → x16 when cells are off; then BLR x16)
   and records the patch site in *aarch64-call-relocs*, instead of the
   SVC #x0511 undefined-call trap.  Nil at image-build time → whole-image
   codegen unchanged (byte-identical to pre-Stage-3).")

(defvar *aarch64-call-reloc-nargs* nil
  "#306 BRIDGE: alist (call-site-byte-off . nargs) parallel to *aarch64-call-relocs*.")
(defvar *aarch64-last-set-nargs* nil
  "The most recent :set-nargs immediate seen by the translator (JIT mode).")
(defvar *aarch64-call-relocs* nil
  "WS4 aarch64 Stage 3.  List of (call-site-native-byte-offset . synthetic-mvm-
   offset) collected during a JIT translation.  At JIT time the driver resolves
   synthetic-offset → name (rt-table) → raw native address (%mvm-resolve-
   runtime-fn, untagged), then rewrites the address-load instructions at that
   offset (%JIT-PATCH-CALL-SITE).  Bound freshly to nil per JIT translation;
   empty for any hazard-free (rt-empty) module, so flag-off / hazard-free translation is byte-identical.")

(defvar *a64-jit-page-reject* nil
  "#307: set by the translator when a RUNTIME-JIT page cannot be built (today:
   a handler-case/SETJMP op with no handler-stack helper labels).  The caller
   (%jit-translate-page-1-aarch64) binds this to NIL, and returns NIL for an
   INTERPRET FALLBACK if it comes back set.

   WHY A FLAG AND NOT AN ERROR: this rejection used to `error', relying on the
   handler-case in %jit-translate-page to degrade it to a fallback.  That is
   circular — the very condition being reported is that handler frames are
   unreliable in this configuration — and it was observed ESCAPING to toplevel
   and killing `ql:quickload' on hosted aarch64 (2026-09-04, native Pi 5,
   reproduced at BOTH heap sizes).  A flag cannot be swallowed and cannot
   escape.")

(defvar *aarch64-fn-addr-relocs* nil
  "WS4 aarch64 Stage 4.  List of (movz-quad-native-byte-offset . synthetic-mvm-
   offset) for OUT-OF-MODULE #'NAME value-loads (op-fn-addr to a synthetic
   runtime offset) collected during a JIT translation.  Under *aarch64-jit-mode*
   op-fn-addr to a synthetic offset emits a full MOVZ/MOVK quad placeholder
   (instead of the sentinel-0 the whole-image path uses) and records the site
   here; the JIT driver patches it with the fn's TAGGED native word
   (%val->word fn — a value load keeps the +tag-function+ tag, NOT word-3).
   Nil at image build → whole-image codegen unchanged.")

(defvar *aarch64-fn-addr-local-relocs* nil
  "WS5 aarch64 JIT: list of (movz-quad-native-byte-offset . in-module-mvm-offset)
   for IN-MODULE #'fn / closure fn-addr value-loads collected during a JIT
   translation.  The whole-image path answers an in-module op-fn-addr by pushing
   the site onto *aarch64-fn-addr-patches* and emitting a 2-instruction
   MOVZ/MOVK pair, which `apply-aarch64-fn-addr-patches` fills in AFTER image
   assembly.  The runtime JIT never runs that patcher — the module's final
   address isn't known until its exec page is mmap'd — so under
   *aarch64-jit-mode* those sites used to load a literal 0.  Every closure
   built by JIT'd code therefore got fn-addr slot 0 = 0, and funcall's
   call-indirect on it took the bad-callable trap (surfacing as PROGRAM-ERROR
   with the closure body never entered).  Under *aarch64-jit-mode* an in-module
   fn-addr now emits a FULL MOVZ/MOVK quad (the exec-page base is a 64-bit
   runtime address; 32 bits are not enough) and records the site here; the JIT
   driver patches it with (page-base + fn-native-offset) OR +tag-function+.
   Nil at image build → whole-image codegen unchanged.")

(defvar *aarch64-force-absolute-inmodule-calls* nil
  "WS4-AA64 long-range calls: when non-nil, the +op-call+ label case emits an
   ABSOLUTE call (MOVZ/MOVK x16, target-VA; BLR x16) with a build-time patch
   instead of a range-limited `BL label`.  Absolute calls have UNLIMITED reach,
   so a baked image larger than BL's +/-128MB horizon (the ~200MB GC-on ANSI
   gate) links with no branch-range overflow, no veneer islands, and no
   offset-shift fixpoint.  ONLY set by the ANSI-gate build (build-aarch64-
   linux.lisp); OFF everywhere else (CLI, bare-metal, x64) so their in-module
   calls stay `BL` and their output is byte-identical.  BLR (not BR) preserves
   the call/return contract: BLR sets x30 exactly as BL did, and the target VA
   is a raw code address (no +tag-function+ — this is a direct control-transfer,
   not a functionp-visible value load).  The gate is a test tool, so the ~4-
   words-per-call size cost is irrelevant.")

(defvar *aarch64-inmodule-call-patches* nil
  "Companion to *aarch64-force-absolute-inmodule-calls*: list of
   (movz-abs-word-index . target-label-id) recorded at each absolute in-module
   call site.  cross.lisp::apply-aarch64-inmodule-call-patches resolves each
   label to its final word-index, computes the raw target VA (base-va +
   4*label-word), and writes it into the 4 MOVZ/MOVK imm16 fields at
   movz-abs-word-index.  The index is an ABSOLUTE unified-buffer word-index
   (buffer word W → raw byte 4W → VA base+4W), so no translated-start
   bookkeeping is needed.  Nil between builds and when the flag is off.")

(defvar *aarch64-gc-bitmap-enabled* nil
  "WS4-AA64 #160: when non-nil, every heap ALLOCATION opcode emits an inline
   object-start-bit SET for the object it creates (raw base in x24, pre-bump).
   The bit records that this 16-byte granule is a REAL object start; gc.lisp's
   %gc-forward-slot / %gc-scan-copied then REFUSE to %gc-copy-object any
   conservative root whose tag-stripped address is not a recorded start — so a
   false root (a bignum limb / scratch word that merely looks like a from-space
   cons/object pointer) can no longer stamp a forwarding pointer over
   mid-object data.  This is the aarch64 port of the x64 MCGC scan_word
   validation (ace1544/810a975), adapted to the Lisp-side collector.  Default
   nil = no SET emitted = byte-identical to pre-#160 (bare-metal, gate, x64).")

;;; emit-aarch64-gc-set-bit / -mark-start / -mark-cons are defined BELOW the
;;; +a64-x*+ register block and the +cc-*+ condition codes (after +cc-al+),
;;; NOT here next to their gating defvar.  The MVM compiler folds defconstants
;;; POSITIONALLY: a use compiled before the defconstant becomes a global read,
;;; and defconstant initforms never run in-image (Limitation #7) → NIL → the
;;; a64-* encoder's (ash NIL k) → infinite BIGNUM-ASH recursion at runtime-JIT
;;; translate time.  Same class as the +a64-x28+ gc-check bug (2026-08-25).
;;; Moving the DEFUNS later is call-site-safe: calls resolve by the final fn
;;; table, only constants are position-sensitive.

(defvar *aarch64-code-base-patch-offset* nil
  "Byte offset of the MOVZ that loads code_base in the boot stub's
   emit-aarch64-code-bounds-init block.  Patched at link time by
   cross.lisp::apply-aarch64-code-bounds-patches once the runtime
   code_base / code_end addresses are known.  Same encoding shape
   as *aarch64-fn-addr-patches* — MOVZ at offset, MOVK at offset+4 —
   together they materialise a 32-bit address into x16.  Nil between
   builds.  Without this slot wired up, functionp (cl-eval.lisp:1747)
   falls through to its characterp fallback for any fn-addr whose
   low byte is 0x05 and misclassifies it as a non-function.")

(defvar *aarch64-code-end-patch-offset* nil
  "Companion to *aarch64-code-base-patch-offset* for code_end.")

;;; ---- #307: the handler-stack helpers, reachable from a RUNTIME-JIT page ----
;;;
;;; The push/pop helpers (emit-aarch64-handler-helpers) live in the main image
;;; and the AOT translator reaches them by LABEL.  A runtime-JIT page is an
;;; mmap'd (or bump-allocated) page emitted long after the image was linked; it
;;; has no labels, so the #x0510/#x0511/#x0512 arms used to emit NO frame
;;; push/pop at all and the page had to be rejected (see *a64-jit-page-reject*)
;;; -- which made every function containing an unwind-protect, a handler-case or
;;; a dynamic binding INTERPRET, for a measured ~4000x on the hosted aarch64 CLI.
;;;
;;; The fix is the GC trampoline's precedent, one level of indirection further:
;;; the boot stub records each helper's absolute VA into a fixed convention slot
;;; (emit-aarch64-handler-va-init below, patched post-link by cross.lisp), and a
;;; JIT page calls it with `ADD x16,x18,#off; LDR x16,[x16]; BLR x16'.  The
;;; helpers are position-independent -- they name only absolute convention
;;; addresses (0x10000180 and the 0x10010000 frame stack), touch only x9..x13,
;;; and RET -- so calling one from a foreign page is exactly the same call the
;;; image makes to itself.  ONE implementation of the frame logic, both arms.
(defconstant +a64-handler-push-va-slot+ #x10000F90
  "Convention slot holding the absolute VA of the handler-stack PUSH helper.
   In the documented BSS gap: the per-region table ends at 0x10000F88 and the
   hosted scheduler lock starts at 0x10000FC0.  Zero (the BSS default) means
   `this image did not wire the helpers up', and the JIT then rejects the page
   rather than BLR-ing through a null.")

(defconstant +a64-handler-pop-va-slot+ #x10000F98
  "Companion to +a64-handler-push-va-slot+ for the POP helper.")

(defvar *aarch64-handler-push-va-patch-offset* nil
  "Byte offset (in raw-bytes, pre-ELF-wrap) of the MOVZ that materialises the
   PUSH helper's VA in emit-aarch64-handler-va-init.  MOVZ at offset (lo16),
   MOVK at offset+4 (hi16 lsl 16) -- the same convention the fn-addr, code-
   bounds and x28 patchers use.  Filled in by cross.lisp once
   a64-resolve-fixups has given the helper labels their word indices.  Nil
   between builds.")

(defvar *aarch64-handler-pop-va-patch-offset* nil
  "Companion to *aarch64-handler-push-va-patch-offset* for the POP helper.")

(defvar *aarch64-jit-handler-va-slots-p* nil
  "RUNTIME flag (Limitation 7: set by the image's JIT init, never by a build-
   time setf) asserting that this image's boot stub populated
   +a64-handler-push-va-slot+/+a64-handler-pop-va-slot+.  Only then may a
   JIT page call the handler helpers indirectly; otherwise the #x0510 arm
   rejects the page and the form interprets, which is correct if slow.")

(defvar *aarch64-x28-load-patch-offset* nil
  "Byte offset (in raw-bytes, pre-ELF-wrap) of the MOVZ that loads the
   native-MCGC trampoline VA into x28 in emit-linux-aarch64-entry.  Only
   emitted when *aarch64-gc-native-mcgc* is set: the boot stub materialises
   the trampoline's absolute VA into the reserved call register x28 so each
   gc-check fire site is a single range-unlimited `BLR x28` (the ~200MB gate
   image overflows BL's +/-128MB imm26 reach to a tail trampoline).  Patched
   at link time by cross.lisp::apply-aarch64-x28-trampoline-patch once the
   trampoline label's word-index is known — MOVZ at offset (lo16), MOVK at
   offset+4 (hi16 lsl 16), no function tag (BLR takes a raw address).  Nil
   between builds and when native MCGC is off.")

(defvar *aarch64-gc-trampoline-call-via-bl* nil
  "Call the NATIVE MCGC trampoline with a short-range BL instead of `BLR x28`.

   The BLR-x28 convention requires the boot stub to materialise the trampoline's
   absolute VA into x28 (see *aarch64-x28-load-patch-offset*), and that load is
   emitted ONLY by emit-linux-aarch64-entry — i.e. only on the Linux/hosted
   entry.  A BARE-METAL entry (boot-rpi-cl.lisp) never touches x28, so setting
   *aarch64-gc-native-mcgc* there ALONE turns every gc-check into a `BLR x28`
   through whatever the mutator happened to leave in x28: a wild indirect call.
   MEASURED 2026-08-20 — the RPi image branched off into space on its first
   collection and re-entered at the image start (the serial log shows the boot
   banner twice) with ZERO logged exceptions, because control never reached the
   EL2 vectors, so it read as a spontaneous reset rather than a bad call.

   BL's +/-128MB imm26 reach is the ONLY reason x28 exists: the ~200MB ANSI-gate
   image overflows it.  A bare-metal RPi image is ~57MB, so a plain BL reaches
   the tail trampoline comfortably and needs no boot-stub cooperation at all.
   The trampoline itself is agnostic: it saves the caller's x28 to frame slot 224
   and restores it, so it does not care whether x28 held the trampoline VA.

   Set this together with *aarch64-gc-native-mcgc* on bare-metal aarch64 targets.
   Defaults NIL, so hosted/gate emission is byte-identical.")

;;; ============================================================
;;; AArch64 Physical Register Numbers
;;; ============================================================

(defconstant +a64-x0+   0)
(defconstant +a64-x1+   1)
(defconstant +a64-x2+   2)
(defconstant +a64-x3+   3)
(defconstant +a64-x4+   4)   ; AAPCS caller-saved
(defconstant +a64-x5+   5)   ; AAPCS caller-saved
(defconstant +a64-x6+   6)   ; AAPCS caller-saved
(defconstant +a64-x7+   7)   ; AAPCS caller-saved
(defconstant +a64-x8+   8)   ; AAPCS indirect-result reg
(defconstant +a64-x9+   9)   ; AAPCS caller-saved temp
(defconstant +a64-x10+ 10)   ; AAPCS caller-saved temp
(defconstant +a64-x11+ 11)   ; AAPCS caller-saved temp
(defconstant +a64-x12+ 12)   ; AAPCS caller-saved temp
(defconstant +a64-x13+ 13)   ; AAPCS caller-saved temp
(defconstant +a64-x14+ 14)   ; AAPCS caller-saved temp
(defconstant +a64-x15+ 15)   ; AAPCS caller-saved temp
(defconstant +a64-x16+ 16)   ; IP0 scratch
(defconstant +a64-x17+ 17)   ; IP1 scratch
(defconstant +a64-x18+ 18)   ; platform reg: convention base where *a64-x18-base*; never on Darwin (its kernel zeroes it)
(defconstant +a64-x19+ 19)
(defconstant +a64-x20+ 20)
(defconstant +a64-x21+ 21)
(defconstant +a64-x22+ 22)
(defconstant +a64-x23+ 23)
(defconstant +a64-x24+ 24)   ; VA alloc pointer
(defconstant +a64-x25+ 25)   ; VL alloc limit
(defconstant +a64-x26+ 26)   ; VN nil
(defconstant +a64-x27+ 27)   ; CENV — closure-env (mirrors x64 R13).  Callee-
                             ; saved by AAPCS; not touched by handler-stack
                             ; PUSH/POP helpers (those clobber x9..x13 only).
(defconstant +a64-x28+ 28)   ; free scratch (unused by Modus codegen); GC
                             ; obj-bitmap base inside the trampoline; on
                             ; bare-metal JIT builds, holds the GC-trampoline
                             ; VA (loaded once in the boot entry stub) so
                             ; JIT'd gc-checks can BLR x28 across the >128MB
                             ; BL-range gap.  Defined HERE, before every use:
                             ; the MVM compiler folds constants positionally,
                             ; and a use compiled before the defconstant
                             ; becomes an uninitialized-global read (NIL).
(defconstant +a64-x29+ 29)   ; FP
(defconstant +a64-x30+ 30)   ; LR
(defconstant +a64-sp+  31)   ; SP (context-dependent encoding with XZR)
(defconstant +a64-xzr+ 31)   ; Zero register (same encoding as SP)

;;; ============================================================
;;; Virtual → Physical Register Mapping
;;; ============================================================

(defparameter *a64-vreg-to-phys*
  (let ((map (make-array 23 :initial-element nil)))
    ;; GPR arguments
    (setf (aref map +vreg-v0+) +a64-x0+)
    (setf (aref map +vreg-v1+) +a64-x1+)
    (setf (aref map +vreg-v2+) +a64-x2+)
    (setf (aref map +vreg-v3+) +a64-x3+)
    ;; Callee-saved
    (setf (aref map +vreg-v4+) +a64-x19+)
    (setf (aref map +vreg-v5+) +a64-x20+)
    (setf (aref map +vreg-v6+) +a64-x21+)
    (setf (aref map +vreg-v7+) +a64-x22+)
    (setf (aref map +vreg-v8+) +a64-x23+)
    ;; V9/V10 → x6/x7: LOCAL REGISTERS (2026-09-18).  x6/x7 held nothing in
    ;; this translator (their only prior appearance was the GC trampoline's
    ;; own save/restore), so they are made callee-saved BY MODUS CONVENTION:
    ;; every prologue saves them at [sp,#64] and every epilogue restores them
    ;; (the save area had 16 free bytes), SAVE-CTX/RESTORE-CTX push/pop them,
    ;; SETJMP parks them in their old spill slots and the landing reloads
    ;; them, and syscall traps never touch them (x0-x5, x8).  The compiler's
    ;; register promotion binds a function's hottest locals/params to them
    ;; (see %promote-locals-p) so temps keep V4-V8; on x64 V9/V10 stay spill
    ;; slots, so the same bytecode is correct there (just unpromoted).
    (setf (aref map +vreg-v9+)  +a64-x6+)
    (setf (aref map +vreg-v10+) +a64-x7+)
    ;; V11-V13 → x4/x5/x8: three more local registers.  AAPCS scratch, used
    ;; by this translator only inside the syscall/exit/signal trap arms,
    ;; which now save and restore them (a64-local-scratch-trap-p).
    (setf (aref map +vreg-v11+) +a64-x4+)
    (setf (aref map +vreg-v12+) +a64-x5+)
    (setf (aref map +vreg-v13+) +a64-x8+)
    ;; V14-V15 spill (nil)
    ;; Special registers
    (setf (aref map +vreg-vr+)  +a64-x0+)    ; return = x0
    (setf (aref map +vreg-va+)  +a64-x24+)   ; alloc pointer
    (setf (aref map +vreg-vl+)  +a64-x25+)   ; alloc limit
    (setf (aref map +vreg-vn+)  +a64-x26+)   ; NIL
    (setf (aref map +vreg-vsp+) +a64-sp+)    ; stack pointer
    (setf (aref map +vreg-vfp+) +a64-x29+)   ; frame pointer
    map))

(defun a64-phys-reg (vreg)
  "Map a virtual register to its AArch64 physical register number.
   Returns NIL for spilled registers (V9-V15)."
  (when (< vreg (length *a64-vreg-to-phys*))
    (aref *a64-vreg-to-phys* vreg)))

(defun a64-spill-offset (vreg)
  "Return the frame-relative offset for a spilled virtual register.
   Spill slots begin at [FP, #-64] and grow downward.
   Returns NIL for non-spilled registers."
  (when (and (>= vreg +vreg-v14+) (<= vreg +vreg-v15+))
    (* (- vreg +vreg-v9+) -8)))

(defun a64-resolve-reg (vreg scratch)
  "Resolve VREG to a physical register. If it spills, load it into
   SCRATCH from the spill slot and return SCRATCH."
  (or (a64-phys-reg vreg) scratch))

;;; ============================================================
;;; AArch64 Native Code Buffer
;;; ============================================================
;;;
;;; Native code is emitted as a vector of 32-bit instruction words.
;;; Branch fixups are resolved in a second pass.

(defstruct a64-buffer
  ;; 16M entries × 4 bytes = 64 MB native code initial capacity.
  ;; Bare-metal ANSI-test needs ~30 MB; Linux/AArch64 adds ~50%
  ;; overhead per :push (2 insns vs 1 for SP alignment) plus larger
  ;; syscall traps.  The WS3 production-mvm-eval ANSI image (in-image
  ;; mvm.lisp ISA + interp + compiler + mvm-eval) blows past 64 MB —
  ;; a64-emit doubles the array on demand (same fix class as the
  ;; 96 MB x64 code-buffer overflow found landing WS3 on x64).
  ;; (UNSIGNED-BYTE 32): 4 bytes an instruction.  A generic vector is 8 -- 128 MB
  ;; here, 256 once doubled -- and a builder running this translator has one
  ;; fixed 896 MB semispace to hold that and the whole compile.
  (code (make-array 16777216 :element-type '(unsigned-byte 32)))
  (labels (make-hash-table :test 'eql))
  ;; Branch fixups, flat: a list of simple-vectors, the newest first, each holding
  ;; INDEX LABEL-ID TYPE triples; FIXUP-FILL is the slots used in the newest.  A
  ;; (LIST INDEX LABEL-ID TYPE) per fixup was four conses, 64 bytes: a CLI image has
  ;; ~2.5 M fixups, 160 MB, more than the instructions they patch.  Chunks start
  ;; small (a JIT page has a few) and double, so growing never copies.
  (fixups nil)
  (fixup-fill 0)
  (position 0))

(defun a64-emit (buf word)
  "Emit a single 32-bit instruction word, doubling the code array on
   overflow (the fixed 16M-entry array silently capped the WS3 mvm-eval
   ANSI image at exactly 2^24 instructions: the tail emits — including
   the GC trampoline that defines the gc-check BL target label — were
   lost, and a64-resolve-fixups failed with `undefined label 3`)."
  (let ((pos (a64-buffer-position buf))
        (code (a64-buffer-code buf)))
    (when (>= pos (length code))
      ;; STALE-LOCAL HAZARD (in-image only): (make-array ...) can collect, and a
      ;; copying GC MOVES the old code array -- but CODE still points into
      ;; from-space, so (replace new code) would copy abandoned memory and every
      ;; instruction emitted so far would be silently lost.  Re-read the slot
      ;; AFTER the allocation.  Harmless under SBCL (precise GC fixes locals up).
      ;; Half again, not twice: the old and new arrays are live together while it
      ;; copies, and a CLI's 19.7 M words in a doubled 32 M were 128 MB (now 96).
      (let ((new (make-array (+ (length code) (ash (length code) -1)) :element-type '(unsigned-byte 32))))
        (setq code (a64-buffer-code buf))
        (replace new code)
        (setf (a64-buffer-code buf) new)
        (setf code new)))
    (setf (aref code pos) (logand word #xFFFFFFFF))
    (setf (a64-buffer-position buf) (+ pos 1))))

(defun a64-current-index (buf)
  "Return the current instruction index (next emission slot)."
  (a64-buffer-position buf))

(defun a64-set-label (buf label-id)
  "Record the current position as the target of LABEL-ID."
  ;; A label is a basic-block boundary: control can arrive here from anywhere,
  ;; so nothing the block-local frame-slot cache believes survives it.  Putting
  ;; the flush HERE rather than at the call sites is what makes the list of
  ;; boundaries complete -- every label in the translator goes through here.
  (a64-slot-cache-flush)
  (setf (gethash label-id (a64-buffer-labels buf))
        (a64-buffer-position buf)))

(defun a64-set-local-label (buf label-id)
  "A64-SET-LABEL for a forward label inside ONE arm: reached only from that arm's own
   branches, all taken with the frame-slot cache as it is here, so the cache survives."
  (setf (gethash label-id (a64-buffer-labels buf))
        (a64-buffer-position buf)))

(defun a64-add-fixup (buf index label-id type)
  "Record a branch fixup: INDEX is the instruction to patch,
   LABEL-ID is the target, TYPE is :b/:bcond/:bl."
  (let ((chunk (car (a64-buffer-fixups buf))))
    (when (or (null chunk) (>= (a64-buffer-fixup-fill buf) (length chunk)))
      ;; 32 triples first, doubling to 32768 (768 KB)
      (let ((new (make-array (if chunk (min (* 2 (length chunk)) 98304) 96) :initial-element nil)))
        (setf (a64-buffer-fixups buf) (cons new (a64-buffer-fixups buf))))
      (setf (a64-buffer-fixup-fill buf) 0)))
  ;; read back after the allocations: a collection may have moved the chunk
  (let ((chunk (car (a64-buffer-fixups buf)))
        (fill (a64-buffer-fixup-fill buf)))
    (setf (svref chunk fill) index)
    (setf (svref chunk (+ fill 1)) label-id)
    (setf (svref chunk (+ fill 2)) type)
    (setf (a64-buffer-fixup-fill buf) (+ fill 3))))

(defun map-a64-fixups (buf fn)
  "Call FN with INDEX LABEL-ID TYPE for each fixup of BUF, newest first (the
   order of the list they used to be)."
  (let ((chunks (a64-buffer-fixups buf))
        (i (a64-buffer-fixup-fill buf)))
    (loop
      (when (null chunks) (return nil))
      (let ((chunk (car chunks)))
        (loop
          (when (<= i 0) (return nil))
          (setq i (- i 3))
          (funcall fn (svref chunk i) (svref chunk (+ i 1)) (svref chunk (+ i 2)))))
      (setq chunks (cdr chunks))
      (when chunks (setq i (length (car chunks)))))))

(defun a64-emit-call-label (buf label-id &optional tail)
  "Emit a control transfer to LABEL-ID.  TAIL nil = CALL (sets x30 for
   return: BL / BLR); TAIL t = TAIL JUMP (preserves the caller's x30 so the
   callee returns past us: B / BR).  Default: range-limited `BL`/`B` fixup.
   Under *aarch64-force-absolute-inmodule-calls* (the gate long-range mode):
   absolute MOVZ/MOVK x16, target-VA; BLR/BR x16 — UNLIMITED reach, so a
   >128MB baked image reaches any tail-emitted target (handler-push/pop
   helpers, generic-arith helpers) and any cross-function callee/tailcall
   with no branch horizon and no veneer islands.  BLR/BR match BL/B's x30
   contract; the loaded VA is a raw code address (no +tag-function+ —
   direct control transfer, not a value load).  x16 is ABI scratch (never a
   live vreg across a call/tailcall).  Build-time patched via
   *aarch64-inmodule-call-patches* (movz-abs-word-index . label-id).  Flag
   OFF (CLI/bare-metal/x64) → plain BL/B → byte-identical."
  (if *aarch64-force-absolute-inmodule-calls*
      (progn
        (push (cons (a64-current-index buf) label-id)
              *aarch64-inmodule-call-patches*)
        (a64-movz buf +a64-x16+ 0 0)   ; placeholder VA[15:0]  LSL 0
        (a64-movk buf +a64-x16+ 0 1)   ; placeholder VA[31:16] LSL 16
        (a64-movk buf +a64-x16+ 0 2)   ; placeholder VA[47:32] LSL 32
        (a64-movk buf +a64-x16+ 0 3)   ; placeholder VA[63:48] LSL 48
        (if tail (a64-br buf +a64-x16+) (a64-blr buf +a64-x16+)))
      (let ((idx (a64-current-index buf)))
        (if tail (a64-b buf 0) (a64-bl buf 0))
        (a64-add-fixup buf idx label-id (if tail :b :bl)))))

(defun a64-emit-handler-helper-call (buf which)
  "#307.  Emit a call to the per-fork handler-stack helper named by WHICH
   (:PUSH or :POP).  Returns T if a call was emitted and NIL if this
   configuration cannot reach the helper at all -- the caller must then reject
   the page, because emitting the jmpbuf save WITHOUT the matching frame
   push/pop is the disarmed-outer-handler bug (#307), i.e. a silently escaping
   error, which is far worse than interpreting the form.

   TWO WAYS TO GET THERE, and which one applies is a property of the emit, not
   of the code being emitted:
     BAKED IMAGE -- the helper is a LABEL in the same unified buffer, so
       a64-emit-call-label's BL (or the gate's absolute MOVZ/MOVK quad) reaches
       it.  Byte-identical to the pre-#307 emit.
     RUNTIME JIT -- there are no labels; read the helper's VA out of the
       convention slot the boot stub filled in (emit-aarch64-handler-va-init)
       and BLR it.  This is the GC trampoline's arrangement, minus the reserved
       register: the trampoline gets x28 because its call site is the HOT path
       of every allocation, while a handler frame is armed once per
       handler-case, so a load from a fixed slot is the right trade and costs no
       register.
   x16 is ABI scratch and dead at all three call sites (each one has already
   parked the caller's x30 in 0x10000FF0, or is about to BR away).  The helper
   itself touches only x9..x13 and RETs, which is what makes it callable from a
   foreign page without any further save/restore."
  (let ((label (if (eq which :push)
                   *aarch64-handler-push-label*
                   *aarch64-handler-pop-label*)))
    (cond
      (label (a64-emit-call-label buf label) t)
      ((and *aarch64-jit-mode* *aarch64-jit-handler-va-slots-p*)
       (a64-load-conv-addr buf +a64-x16+ (if (eq which :push)
                                             +a64-handler-push-va-slot+
                                             +a64-handler-pop-va-slot+))
       (a64-ldr-unsigned buf +a64-x16+ +a64-x16+ 0)
       (a64-blr buf +a64-x16+)
       t)
      (t nil))))

(defun a64-emit-handler-helper-call-framed (buf which)
  "A64-EMIT-HANDLER-HELPER-CALL wrapped in the caller-x30 save/restore through
   scratch slot 0x10000FF0.  Both the call and the branch-and-link inside it
   clobber x30, and the trap arms that use this one (SETJMP's push,
   CLEAR-HANDLER's pop) still have to RET to their caller afterwards.  Emits
   NOTHING and returns NIL when the helper is unreachable, so a rejecting
   caller is left with a well-formed buffer."
  (let ((probe (if (eq which :push)
                   (or *aarch64-handler-push-label*
                       (and *aarch64-jit-mode* *aarch64-jit-handler-va-slots-p*))
                   (or *aarch64-handler-pop-label*
                       (and *aarch64-jit-mode* *aarch64-jit-handler-va-slots-p*)))))
    (when probe
      ;; save caller x30 to 0x1000FFF0 — THIS thread's copy: two threads
      ;; arming handlers at once would otherwise return through each other's
      ;; LR.  x9 is free: the helper clobbers x9..x13 anyway.
      (a64-load-tls-addr buf +a64-x16+ #x1000FFF0 +a64-x9+)
      (a64-str-unsigned buf +a64-x30+ +a64-x16+ 0)
      (a64-emit-handler-helper-call buf which)
      ;; restore caller x30
      (a64-load-tls-addr buf +a64-x16+ #x1000FFF0 +a64-x9+)
      (a64-ldr-unsigned buf +a64-x30+ +a64-x16+ 0)
      t)))

(defun %a64-check-branch-range (type offset index)
  "Assert OFFSET (in 32-bit instruction units) fits the encoding range
   for the branch TYPE.  Without this each branch silently truncates
   via (logand offset MASK), turning an out-of-range branch into a
   wild jump.  Ranges are signed:
     :b / :bl         imm26 = ±2^25 instructions (±128 MB)
     :bcond / :cbz    imm19 = ±2^18 instructions (±1 MB)
     :adr             imm21 BYTES = ±2^20 (±1 MB) — offset arg is in
                      instruction units, so range is ±2^18 here.
     :tbz             imm14 = ±2^13 instructions (±32 KB)
   ADR's overflow class is the original (still-open) AArch64
   `reference_aarch64_fragility.md` cliff — the fn-addr SBCL-style
   fix moved most fn-addr loads to MOVZ+MOVK absolute, but pure
   `ADR` sites in the translator still exist."
  (let ((lo nil) (hi nil))
    (ecase type
      ((:b :bl)         (setq lo (- (ash 1 25)) hi (1- (ash 1 25))))
      ((:bcond :cbz)    (setq lo (- (ash 1 18)) hi (1- (ash 1 18))))
      (:adr             (setq lo (- (ash 1 18)) hi (1- (ash 1 18))))
      (:tbz             (setq lo (- (ash 1 13)) hi (1- (ash 1 13)))))
    (unless (<= lo offset hi)
      (error "AArch64 ~A branch offset ~D out of range [~D, ~D] at ~
              index ~D — would silently truncate"
             type offset lo hi index))))

(defun %a64-branch-in-range-p (type offset)
  "Non-erroring predicate mirror of %a64-check-branch-range: T iff OFFSET
   (in 32-bit instruction units) fits TYPE's signed imm range."
  (ecase type
    ((:b :bl)      (<= (- (ash 1 25)) offset (1- (ash 1 25))))
    ((:bcond :cbz) (<= (- (ash 1 18)) offset (1- (ash 1 18))))
    (:adr          (<= (- (ash 1 18)) offset (1- (ash 1 18))))
    (:tbz          (<= (- (ash 1 13)) offset (1- (ash 1 13))))))

(defun %a64-emit-veneer (buf target-word base-va)
  "Append a long-branch VENEER at the current buffer end and return its
   start word-index.  The veneer is a range-extension island for an
   out-of-range BL: it materialises the target's ABSOLUTE runtime VA into
   x16 (IP0 — the ABI intra-procedure scratch, never a live vreg across a
   call) and BR x16.  BR (not BLR) leaves the caller's BL-set x30 intact so
   the callee returns to the original caller.  TARGET-WORD is the target's
   word-index in BUF; BASE-VA is the runtime VA of buffer word 0
   (declared-load-addr + image-load-offset + wrap-header), so the target VA
   is BASE-VA + 4*TARGET-WORD.  MOVZ/MOVK give unlimited reach, so the
   veneer can target anywhere; only the *caller→veneer* hop must fit BL's
   +/-128MB (verified by the caller's range check after retargeting)."
  (let ((veneer-idx (a64-buffer-position buf))
        (target-va (+ base-va (* 4 target-word))))
    (a64-load-imm64 buf +a64-x16+ target-va)   ; MOVZ/MOVK x16, target-va
    (a64-br buf +a64-x16+)                       ; BR x16 (preserves x30)
    veneer-idx))

(defun a64-resolve-fixups (buf &optional veneer-base-va)
  "Resolve all branch fixups by patching instruction words.
   Each branch type's offset is range-checked before encoding so an
   out-of-range branch produces a build-time error instead of a
   silently-truncated wild jump.

   LONG-BRANCH VENEERS (WS4-AA64): when VENEER-BASE-VA is supplied and a
   :bl call's target is beyond BL's +/-128MB imm26 reach (only possible in
   the >128MB baked ANSI-gate image), the call is redirected to a veneer
   appended at the buffer end (MOVZ/MOVK x16,target-VA; BR x16 — see
   %a64-emit-veneer).  Veneers are created ONLY for out-of-range calls, so
   any sub-128MB image (CLI ~57MB, bare-metal ~84MB, x64) produces ZERO
   veneers and is byte-identical to the pre-veneer output.  The scheme is
   APPEND-ONLY: it never moves existing code, adds no new relative branches
   (the veneer body is absolute/register), so it converges in a single pass
   with no offset-shift oscillation — the classic linker range-extension
   fixpoint collapses to one iteration here.  Distinct targets share one
   veneer (dedup by target label).  A retargeted call whose veneer is still
   out of reach (an early-caller→late-target that the end island can't
   cover) surfaces as a precise range error rather than a silent truncation."
  (let ((code (a64-buffer-code buf))
        ;; target-label -> veneer start word-index (append-only dedup cache)
        (veneer-cache (and veneer-base-va (make-hash-table :test 'eql))))
    ;; ---- Phase 1: create end-veneers for out-of-range :bl calls ----
    ;; (Iterating the fixup list; appending veneers grows the buffer but
    ;;  moves nothing already emitted, so one pass suffices.)
    (when veneer-cache
      (map-a64-fixups buf
        (lambda (index label-id type)
          (when (eq type :bl)
            (let ((target (gethash label-id (a64-buffer-labels buf))))
              (when (and target
                         (not (%a64-branch-in-range-p :bl (- target index)))
                         (not (gethash label-id veneer-cache)))
                (setf (gethash label-id veneer-cache)
                      (%a64-emit-veneer buf target veneer-base-va))))))))
    ;; ---- Phase 2: encode every fixup (retargeting via veneer if needed) ----
    (map-a64-fixups buf
      (lambda (index label-id type)
       (if (eq type :adrp-abs)
        ;; LABEL-ID is an ABSOLUTE target address, not a label: see
        ;; A64-LOAD-REAL-ADDR.  Page delta from this ADRP's own VA.
        (progn
          (unless (or veneer-base-va *aarch64-jit-mode*)
            (error "AArch64: PC-relative address fixup at index ~D, but no image ~
                    base VA was given to resolve it" index))
          (if (not veneer-base-va)
              ;; A JIT page: its address is not known yet.
              (setq *aarch64-jit-adrp-fixups*
                    (cons (cons index label-id) *aarch64-jit-adrp-fixups*))
          (let ((pages (- (ash label-id -12)
                          (ash (+ veneer-base-va (* 4 index)) -12)))
                (word (aref code index)))
            (unless (and (>= pages (- (ash 1 20))) (< pages (ash 1 20)))
              (error "AArch64: address #x~X is ~D pages from its ADRP at index ~D ~
                      (+/-4 GB reach)" label-id pages index))
            (setf (aref code index)
                  (logior (logand word #x9F00001F)
                          (ash (logand pages 3) 29)
                          (ash (logand (ash pages -2) #x7FFFF) 5))))))
        (let* ((raw-target (gethash label-id (a64-buffer-labels buf))))
          (unless raw-target
            (error "AArch64: undefined label ~D (fixup at index ~D, type ~A)" label-id index type))
          ;; Redirect an out-of-range :bl to its veneer (if one was made).
          (let* ((veneer-idx (and veneer-cache (eq type :bl)
                                  (not (%a64-branch-in-range-p :bl (- raw-target index)))
                                  (gethash label-id veneer-cache)))
                 (target (or veneer-idx raw-target))
                 (offset (- target index)))
            (%a64-check-branch-range type offset index)
            (ecase type
              (:b
               ;; B imm26: patch bits [25:0]
               (let ((word (aref code index)))
                 (setf (aref code index)
                       (logior (logand word #xFC000000)
                               (logand offset #x3FFFFFF)))))
              (:bl
               ;; BL imm26: patch bits [25:0]
               (let ((word (aref code index)))
                 (setf (aref code index)
                       (logior (logand word #xFC000000)
                               (logand offset #x3FFFFFF)))))
              (:bcond
               ;; B.cond imm19: patch bits [23:5]
               (let ((word (aref code index)))
                 (setf (aref code index)
                       (logior (logand word #xFF00001F)
                               (ash (logand offset #x7FFFF) 5)))))
              (:adr
               ;; ADR Xd: immlo(2)|10000|immhi(19)|Rd(5)
               ;; offset is in instructions, convert to bytes for ADR encoding
               (let* ((byte-off (* offset 4))
                      (immlo (logand byte-off 3))
                      (immhi (logand (ash byte-off -2) #x7FFFF))
                      (word (aref code index))
                      (rd (logand word #x1F)))
                 ;; Use nested 2-arg logior (bare-metal multi-arg may clobber)
                 (setf (aref code index)
                       (logior (logior (ash immlo 29) (ash #b10000 24))
                               (logior (ash immhi 5) rd)))))
              (:tbz
               ;; TBZ Xt, #imm6, label  /  TBNZ same shape
               ;; Layout: b5|0110110|b40(5)|imm14(14 bits at [18:5])|Rt(5)
               ;; Patch bits [18:5] with the signed offset (offset = target - index).
               (let ((word (aref code index)))
                 (setf (aref code index)
                       (logior (logand word #xFFF8001F)
                               (ash (logand offset #x3FFF) 5)))))
              (:cbz
               ;; CBZ/CBNZ Xt, label
               ;; Layout: sf|011010|0/1|imm19(19 bits at [23:5])|Rt(5)
               ;; Patch bits [23:5] with the signed offset (±1MB, in instructions).
               (let ((word (aref code index)))
                 (setf (aref code index)
                       (logior (logand word #xFF00001F)
                               (ash (logand offset #x7FFFF) 5)))))))))))))

(defun a64-buffer-to-bytes (buf)
  "Convert the instruction buffer to a byte vector (little-endian).

   ORDER IS LOAD-BEARING: (make-array (* n 4)) must be evaluated BEFORE the
   CODE slot is read, not after.  Binding CODE first and then allocating is a
   stale-local-across-GC hazard -- harmless under SBCL (precise GC updates the
   local) but corrupting in-image, where the collector MOVES the code array and
   this local keeps pointing into from-space.  The loop below would then read
   whatever has since been allocated over the abandoned copy.  After the
   allocation the loop is allocation-free (fixnum logand/ash + aref), so one
   re-ordering closes the window.  Found while landing #210 rung 1."
  (a64-buffer-bytes-range buf 0 (a64-buffer-position buf)))

(defun a64-buffer-bytes-range (buf start end)
  "Instruction words START..END-1 of BUF as little-endian bytes (see
   A64-BUFFER-TO-BYTES, whose allocate-then-read order this keeps).  An image's
   boot and native code are two ranges of one buffer: converting each straight
   to its own vector, instead of the whole buffer and then a SUBSEQ of each,
   holds one copy of the native code (79 MB in the macOS CLI) instead of three."
  (let* ((bytes (make-array (* (- end start) 4) :element-type '(unsigned-byte 8)))
         (code (a64-buffer-code buf)))
    (do ((i start (+ i 1))
         (base 0 (+ base 4)))
        ((>= i end) bytes)
      (let ((w (aref code i)))
        (setf (aref bytes base)       (logand w #xFF))
        (setf (aref bytes (+ base 1)) (logand (ash w -8) #xFF))
        (setf (aref bytes (+ base 2)) (logand (ash w -16) #xFF))
        (setf (aref bytes (+ base 3)) (logand (ash w -24) #xFF))))))

;;; ============================================================
;;; AArch64 Instruction Encoders
;;; ============================================================
;;;
;;; All AArch64 instructions are 32-bit fixed width.
;;; We encode for the 64-bit (sf=1) variant unless noted.

;;; --- Condition codes ---

(defconstant +cc-eq+ #x0)    ; equal (Z=1)
(defconstant +cc-ne+ #x1)    ; not equal (Z=0)
(defconstant +cc-lt+ #xB)    ; signed less than (N!=V)
(defconstant +cc-ge+ #xA)    ; signed greater or equal (N==V)
(defconstant +cc-le+ #xD)    ; signed less or equal (Z=1 || N!=V)
(defconstant +cc-gt+ #xC)    ; signed greater than (Z=0 && N==V)
(defconstant +cc-cs+ #x2)    ; carry set / unsigned >=
(defconstant +cc-cc+ #x3)    ; carry clear / unsigned <
(defconstant +cc-vs+ #x6)    ; overflow set (V=1) — signed overflow occurred
(defconstant +cc-vc+ #x7)    ; overflow clear (V=0)
(defconstant +cc-al+ #xE)    ; always

;;; #160 bitmap set-bit emitters.  Defined HERE — after the +a64-x*+ register
;;; constants and the +cc-*+ codes — so every constant below folds to a literal
;;; when the MVM compiler bakes this file for the runtime JIT (see the note at
;;; the *aarch64-gc-bitmap-enabled* defvar).

(defun emit-aarch64-gc-set-bit (buf cfg-bitmap-addr)
  "WS4-AA64 #160: set the bit for the object whose raw base is in x24 (the alloc
   pointer, BEFORE the opcode bumps it) in the bitmap whose base pointer lives at
   config CFG-BITMAP-ADDR (0x10000E18 = object-start, 0x10000E40 = cons-kind).
   1 bit / 16-byte granule; page_base at config 0x10000E00 — both bases stored
   value<<1 by %gc-bitmap-init, so LDR then ASR #1 recovers the raw address.
   Scratch x9..x13 (dead across MVM opcodes; alloc opcodes use x16/x17 + phys
   vregs, never x9..x13).  Guarded: base == 0 (pre-init / disabled) skips the
   write.  AND/LSLV/LDRB/STRB encodings assembler-verified."
  (a64-load-conv-addr buf +a64-x10+ cfg-bitmap-addr)
  (a64-ldr-unsigned buf +a64-x11+ +a64-x10+ 0)
  (a64-asr-imm buf +a64-x11+ +a64-x11+ 1)            ; x11 = bitmap_base
  (a64-cmp-imm buf +a64-x11+ 0)
  (let ((skip (incf *mvm-label-counter*)))
    (let ((idx (a64-current-index buf)))
      (a64-bcond buf +cc-eq+ 0)                       ; base==0 → skip
      (a64-add-fixup buf idx skip :bcond))
    (a64-load-conv-addr buf +a64-x10+ #x10000E00)
    (a64-ldr-unsigned buf +a64-x9+ +a64-x10+ 0)
    (a64-asr-imm buf +a64-x9+ +a64-x9+ 1)             ; x9 = page_base
    (a64-sub-reg buf +a64-x9+ +a64-x24+ +a64-x9+ 0 0) ; x9 = addr - page_base
    (a64-lsr-imm buf +a64-x10+ +a64-x9+ 7)            ; x10 = byte offset (gran>>3)
    (a64-add-reg buf +a64-x11+ +a64-x11+ +a64-x10+ 0 0) ; x11 = byte address
    (a64-lsr-imm buf +a64-x9+ +a64-x9+ 4)             ; x9 = granule
    (a64-emit buf #x92400929)                         ; AND x9, x9, #7  (bit index)
    (a64-movz buf +a64-x12+ 1 0)                      ; x12 = 1
    (a64-emit buf #x9AC9218C)                         ; LSLV x12, x12, x9  (1<<bit)
    (a64-emit buf #x3940016D)                         ; LDRB w13, [x11]
    (a64-orr-reg buf +a64-x13+ +a64-x13+ +a64-x12+)   ; w13 |= mask
    (a64-emit buf #x3900016D)                         ; STRB w13, [x11]
    (a64-set-label buf skip)))

;;; THE MARKS ARE OUT OF LINE.  EMIT-AARCH64-GC-SET-BIT is 16 instructions, and
;;; every allocation site paid it inline -- every cons twice.  Measured on a
;;; saved Zero core (natrium, seal, cl-transport, cl-nostr; 2026-10-22): 370,086
;;; start marks and 185,602 cons marks, ~7.8 M of the arena's 11.3 M live
;;; instructions -- two thirds of all native code, in a 64 MB arena the board
;;; cannot grow.  So, as the shared-store guard does: one subroutine per mark
;;; per translation unit, emitted at the unit's end, and each site is two
;;; instructions -- ADR x15 (the return), B.  It returns with BR x15: x30 is
;;; untouched, and x15 holds no vreg (*A64-VREG-TO-PHYS*); the body clobbers
;;; x9..x13 exactly as the inline mark did.

(defvar *a64-mark-start-label* nil
  "The current unit's object-start mark subroutine, or NIL.  SETQ'd, never bound.")
(defvar *a64-mark-cons-label* nil
  "The current unit's cons-kind mark subroutine, or NIL.  SETQ'd, never bound.")

(defun a64-emit-mark-call (buf label)
  (let ((adr (a64-current-index buf)))
    (a64-emit buf (logior #x10000000 +a64-x15+))       ; ADR x15, <return>
    (a64-emit-call-label buf label t)                   ; B mark (any length)
    (setf (aref (a64-buffer-code buf) adr)
          (logior #x10000000 (ash (logand (- (a64-current-index buf) adr) #x7FFFF) 5)
                  +a64-x15+))))

(defvar *a64-cold-stubs* nil
  "The current unit's shared cold-call stubs: (KEY LABEL INSNS MVM-TO-NATIVE-LABEL)
   per distinct sequence.  SETQ'd, never bound.")
(defvar *a64-cold-stubs-on* t
  "Whether cold calls are shared out of line (A64-COLD-CALL-MATCH).")

;;; COLD CALLS ARE SHARED OUT OF LINE.  A failed bounds check calls
;;; %AREF-INDEX-ERROR through the compiler's fixed cold sequence -- save the
;;; live temps, move the arguments, SET-NARGS, CALL, take the value, restore,
;;; BR back (compiler.lisp %EMIT-INDEX-CHECK) -- 15 instructions inline at each
;;; of ~19,000 sites in a Zero network core, a quarter of all its calls.  The
;;; error functions CAN return (a reentrant signal returns NIL), so the way back
;;; is kept: the site is ADR x15, <its BR's target>; B stub, and each distinct
;;; sequence is ONE stub per unit -- x15 saved, the same instructions
;;; translated, x15 restored, BR x15.  Matched only where it is safe to move:
;;; the sequence starts at a branch target, nothing inside it is one, and every
;;; register is physical (a spilled vreg is a frame slot, which differs from
;;; function to function).

(defun a64-cold-call-match (tail mvm-to-native-label fn-bc-offsets)
  "When the instructions at TAIL are a cold call, (values COUNT BR-TARGET KEY);
   else NIL.  COUNT includes the closing BR."
  (let ((l tail) (n 0) (key nil) (nmov 0) (nargs nil)
        (phys (lambda (r) (a64-phys-reg r))))
    (flet ((op (i) (decoded-mvm-insn-opcode i))
           (ops (i) (decoded-mvm-insn-operands i))
           (inside-ok (i) (and (not (gethash (decoded-mvm-insn-offset i) mvm-to-native-label))
                               (not (gethash (decoded-mvm-insn-offset i) fn-bc-offsets)))))
      (when (null l) (return-from a64-cold-call-match nil))
      ;; pushes
      (loop while (and l (= (op (car l)) +op-push+) (funcall phys (car (ops (car l))))
                       (or (= n 0) (inside-ok (car l))))
            do (push (cons (op (car l)) (ops (car l))) key) (incf n) (setq l (cdr l)))
      ;; argument moves into V0, V1, ...
      ;; (at most four: V0-V3 are the argument registers -- a fifth argument
      ;; goes on the stack, where the stub's saved x15 would be in the way)
      (loop while (and l (< nmov 4) (= (op (car l)) +op-mov+) (or (= n 0) (inside-ok (car l)))
                       (= (car (ops (car l))) (+ +vreg-v0+ nmov))
                       (funcall phys (cadr (ops (car l)))))
            do (push (cons (op (car l)) (ops (car l))) key) (incf n) (incf nmov) (setq l (cdr l)))
      (unless (and (> nmov 0) l (= (op (car l)) +op-set-nargs+) (inside-ok (car l))
                   (= (car (ops (car l))) nmov))
        (return-from a64-cold-call-match nil))
      (setq nargs (car (ops (car l))))
      (push (cons (op (car l)) (ops (car l))) key) (incf n) (setq l (cdr l))
      (unless (and l (= (op (car l)) +op-call+) (inside-ok (car l)))
        (return-from a64-cold-call-match nil))
      (push (cons (op (car l)) (ops (car l))) key) (incf n) (setq l (cdr l))
      ;; the value: MOV Vd VR
      (when (and l (= (op (car l)) +op-mov+) (inside-ok (car l))
                 (= (cadr (ops (car l))) +vreg-vr+) (funcall phys (car (ops (car l)))))
        (push (cons (op (car l)) (ops (car l))) key) (incf n) (setq l (cdr l)))
      ;; pops
      (loop while (and l (= (op (car l)) +op-pop+) (inside-ok (car l))
                       (funcall phys (car (ops (car l)))))
            do (push (cons (op (car l)) (ops (car l))) key) (incf n) (setq l (cdr l)))
      (unless (and l (= (op (car l)) +op-br+) (inside-ok (car l)))
        (return-from a64-cold-call-match nil))
      (let* ((br (car l))
             (target (+ (decoded-mvm-insn-offset br) (decoded-mvm-insn-size br)
                        (car (ops br)))))
        (unless (gethash target mvm-to-native-label)
          (return-from a64-cold-call-match nil))
        nargs
        ;; the key is the sequence itself, compared by EQUAL: printing it with FORMAT ~S for a
        ;; string= lookup was most of the warm load of a cached library (every bounds check's cold
        ;; call is a candidate)
        (values (+ n 1) target (reverse key))))))

(defun a64-bounds-check-match (tail mvm-to-native-label)
  "The label of BAD when TAIL starts with the compiler's bounds check (%EMIT-INDEX-CHECK):
     CMP-IMM idx 0 / BLT bad / ARRAY-LEN len arr / CMP idx len / BGE bad
   with nothing but its first instruction a branch target; else NIL.  The two signed tests of
   the tagged index compare to ONE unsigned one -- a negative index read unsigned is above any
   length -- so the check is the length load, CMP and B.HS (A64-EMIT-BOUNDS-CHECK)."
  (flet ((op (i) (decoded-mvm-insn-opcode i))
         (ops (i) (decoded-mvm-insn-operands i))
         (target (i) (+ (decoded-mvm-insn-offset i) (decoded-mvm-insn-size i) (car (decoded-mvm-insn-operands i))))
         (inside-ok (i) (not (gethash (decoded-mvm-insn-offset i) mvm-to-native-label))))
    (let ((i1 (first tail)) (i2 (second tail)) (i3 (third tail)) (i4 (fourth tail)) (i5 (fifth tail)))
      (and i5
           (= (op i1) +op-cmp-imm+) (eql (second (ops i1)) 0)
           (= (op i2) +op-blt+) (inside-ok i2)
           (= (op i3) +op-array-len+) (inside-ok i3)
           (= (op i4) +op-cmp+) (inside-ok i4)
           (eql (first (ops i4)) (first (ops i1))) (eql (second (ops i4)) (first (ops i3)))
           (= (op i5) +op-bge+) (inside-ok i5)
           (= (target i2) (target i5))
           (gethash (target i5) mvm-to-native-label)))))

(defun a64-emit-cold-call-site (buf tail count target key mvm-to-native-label)
  "The site of a matched cold call: ADR x15, <target>; B <the shared stub>."
  (let ((e (assoc key *a64-cold-stubs* :test (function equal))))
    (unless e
      (let ((insns nil) (l tail))
        (dotimes (i (- count 1)) (push (car l) insns) (setq l (cdr l)))
        (setq e (list key (incf *mvm-label-counter*) (nreverse insns) mvm-to-native-label))
        (push e *a64-cold-stubs*)))
    (let ((adr (a64-current-index buf)))
      (a64-emit buf (logior #x10000000 +a64-x15+))          ; ADR x15, <target>
      (a64-add-fixup buf adr (gethash target mvm-to-native-label) :adr))
    (a64-emit-call-label buf (cadr e) t)                     ; B stub
    (a64-slot-cache-flush)))

(defvar *a64-runtime-marks* nil
  "(NAME . native byte offset) of the unnamed runtime code a whole-image translation appends
   after the last function -- the handler helpers, the native collector, the store guard, the
   cold stubs, the bitmap marks -- newest first.  WRITE-SYMMAP names them; without it a profiler
   charged all of it (the collector included) to whichever function happened to be last.")

(defun a64-runtime-mark (buf name)
  (when (and *aarch64-translate-into-buf* (not *aarch64-jit-mode*))
    (push (cons name (* 4 (a64-current-index buf))) *a64-runtime-marks*)))

(defun a64-emit-cold-stubs (buf)
  (when *a64-cold-stubs* (a64-runtime-mark buf "<runtime: cold-call stubs>"))
  (dolist (e (reverse *a64-cold-stubs*))
    (a64-slot-cache-flush)
    (a64-set-label buf (cadr e))
    (a64-str-pre buf +a64-x15+ +a64-sp+ -16)
    (dolist (insn (caddr e)) (translate-mvm-insn insn buf (cadddr e)))
    (a64-ldr-post buf +a64-x15+ +a64-sp+ 16)
    (a64-br buf +a64-x15+))
  (a64-slot-cache-flush)
  (setq *a64-cold-stubs* nil))

;;; OVERFLOW SLOW PATHS OUT OF LINE.  A checked add / subtract was ADDS; B.VC done; <the
;;; GENERIC-ADD call>; done: -- so the common, no-overflow case TOOK a branch, five times an element
;;; in mill's Where loop, and Apple cores retire about one taken branch a cycle: that, not the
;;; instruction count, was the loop's floor (docs/ir-rework.md).  Now it is ADDS; B.VS slow; done:
;;; and the call goes after the function (its slow-path block branches back to done).  At the end
;;; of each FUNCTION, not of the unit: a conditional branch reaches +-1 MB, a whole image is far
;;; bigger.  A function already past 512 KB of native code keeps the inline form.
(defvar *a64-slow-tails* nil "Pending out-of-line overflow calls: (SLOW DONE VA VB KIND PAYLOAD).")
(defvar *a64-fn-start-idx* nil "Native index where the current function began.")

(defun a64-slow-tails-ok-p (buf)
  (< (- (a64-current-index buf) (or *a64-fn-start-idx* 0)) (* 128 1024)))   ; 512 KB of code

(defun a64-flush-slow-tails (buf)
  "Emit the pending out-of-line overflow calls, behind a branch over them."
  (when *a64-slow-tails*
    (let ((over (incf *mvm-label-counter*)) (tails (reverse *a64-slow-tails*)))
      (setq *a64-slow-tails* nil)
      (a64-emit-call-label buf over t)
      (dolist (e tails)
        (let ((slow (first e)) (done (second e)) (va (third e)) (vb (fourth e))
              (kind (fifth e)) (payload (sixth e)))
          (a64-set-label buf slow)
          (cond ((eq kind :stw) (emit-aarch64-safepoint-park buf))
                ((eq kind :clamp) (emit-aarch64-stw-clamp-body buf))
                ((eq kind :abs) (a64-emit-generic-arith-call-abs buf va vb payload))
                (t (a64-emit-generic-arith-call buf va vb payload)))
          (a64-emit-call-label buf done t)))
      (a64-set-label buf over))))

(defun a64-emit-checked-overflow (buf va vb kind payload &optional (ovf +cc-vs+) (ok +cc-vc+))
  "After ADDS / SUBS into x16: branch to the overflow call when V is set.  The call is out of line
   (A64-FLUSH-SLOW-TAILS) when the function is small enough, else inline as before.  Leaves the
   position at DONE, where x16 holds the result on both paths."
  (let ((done (incf *mvm-label-counter*)))
    (if (a64-slow-tails-ok-p buf)
        (let ((slow (incf *mvm-label-counter*)) (idx (a64-current-index buf)))
          (a64-bcond buf ovf 0)
          (a64-add-fixup buf idx slow :bcond)
          (push (list slow done va vb kind payload) *a64-slow-tails*))
        (let ((idx (a64-current-index buf)))
          (a64-bcond buf ok 0)
          (a64-add-fixup buf idx done :bcond)
          (if (eq kind :abs)
              (a64-emit-generic-arith-call-abs buf va vb payload)
              (a64-emit-generic-arith-call buf va vb payload))))
    (a64-set-label buf done)))

(defun a64-emit-mark-subs (buf)
  "At a unit's end: the last function's out-of-line overflow calls, the mark subroutines its sites
   called, and its shared cold-call stubs."
  (a64-flush-slow-tails buf)
  (a64-emit-cold-stubs buf)
  (when *a64-mark-start-label*
    (a64-runtime-mark buf "<runtime: gc mark start bit>")
    (a64-set-label buf *a64-mark-start-label*)
    (emit-aarch64-gc-set-bit buf #x10000E18)
    (a64-br buf +a64-x15+)
    (setq *a64-mark-start-label* nil))
  (when *a64-mark-cons-label*
    (a64-runtime-mark buf "<runtime: gc mark cons bit>")
    (a64-set-label buf *a64-mark-cons-label*)
    (emit-aarch64-gc-set-bit buf #x10000E40)
    (a64-br buf +a64-x15+)
    (setq *a64-mark-cons-label* nil)))

(defun emit-aarch64-gc-mark-start (buf)
  "Set the OBJECT-START bit (bitmap base @0x10000E18) for the object at x24.
   Emitted at every alloc site under *aarch64-gc-bitmap-enabled*."
  (when *aarch64-gc-bitmap-enabled*
    (unless *a64-mark-start-label*
      (setq *a64-mark-start-label* (incf *mvm-label-counter*)))
    (a64-emit-mark-call buf *a64-mark-start-label*)))

(defun emit-aarch64-gc-mark-cons (buf)
  "WS4-AA64 #160 bug#4: ALSO set the CONS-KIND bit (bitmap base @0x10000E40) for
   the 16-byte cons at x24, so %gc-scan-copied classifies it as a cons (scan
   car+cdr) rather than reading car as an object header.  Emitted only at the
   CONS alloc site, after emit-aarch64-gc-mark-start."
  (when *aarch64-gc-bitmap-enabled*
    (unless *a64-mark-cons-label*
      (setq *a64-mark-cons-label* (incf *mvm-label-counter*)))
    (a64-emit-mark-call buf *a64-mark-cons-label*)))

;;; --- ADD (shifted register) ---
;;; sf|0|0|01011|shift(2)|0|Rm(5)|imm6(6)|Rn(5)|Rd(5)

(defun a64-add-reg (buf rd rn rm shift amount)
  "ADD Xd, Xn, Xm{, shift #amount}  (64-bit)  shift: 0=LSL 1=LSR 2=ASR"
  (a64-emit buf (logior (ash 1 31)        ; sf=1 (64-bit)
                        (ash 0 30)        ; op=0 (ADD)
                        (ash 0 29)        ; S=0
                        (ash #b01011 24)
                        (ash shift 22)
                        (ash 0 21)        ; must be 0
                        (ash rm 16)
                        (ash amount 10)
                        (ash rn 5)
                        rd)))

(defun a64-adds-reg (buf rd rn rm shift amount)
  "ADDS Xd, Xn, Xm{, shift #amount}  (64-bit, sets flags)  shift: 0=LSL 1=LSR 2=ASR"
  (a64-emit buf (logior (ash 1 31)        ; sf=1
                        (ash 0 30)        ; op=0
                        (ash 1 29)        ; S=1
                        (ash #b01011 24)
                        (ash shift 22)
                        (ash 0 21)
                        (ash rm 16)
                        (ash amount 10)
                        (ash rn 5)
                        rd)))

;;; --- SUB (shifted register) ---
;;; sf|1|0|01011|shift(2)|0|Rm(5)|imm6(6)|Rn(5)|Rd(5)

(defun a64-sub-reg (buf rd rn rm shift amount)
  "SUB Xd, Xn, Xm{, shift #amount}  (64-bit)  shift: 0=LSL 1=LSR 2=ASR"
  (a64-emit buf (logior (ash 1 31)        ; sf=1
                        (ash 1 30)        ; op=1 (SUB)
                        (ash 0 29)        ; S=0
                        (ash #b01011 24)
                        (ash shift 22)
                        (ash 0 21)
                        (ash rm 16)
                        (ash amount 10)
                        (ash rn 5)
                        rd)))

(defun a64-subs-reg (buf rd rn rm shift amount)
  "SUBS Xd, Xn, Xm{, shift #amount}  (64-bit, sets flags)  shift: 0=LSL 1=LSR 2=ASR"
  (a64-emit buf (logior (ash 1 31)
                        (ash 1 30)        ; SUB
                        (ash 1 29)        ; S=1
                        (ash #b01011 24)
                        (ash shift 22)
                        (ash 0 21)
                        (ash rm 16)
                        (ash amount 10)
                        (ash rn 5)
                        rd)))

(defun a64-cmp-reg (buf rn rm)
  "CMP Xn, Xm  →  SUBS XZR, Xn, Xm"
  (a64-subs-reg buf +a64-xzr+ rn rm 0 0))

;;; --- ADD/SUB (immediate) ---
;;; sf|op|S|100010|sh|imm12(12)|Rn(5)|Rd(5)
;;; sh=0: imm12 not shifted. sh=1: imm12 << 12.

(defun a64-add-imm (buf rd rn imm12)
  "ADD Xd, Xn, #imm12"
  (a64-emit buf (logior (ash 1 31)          ; sf=1
                        (ash 0 30)          ; op=0 (ADD)
                        (ash 0 29)          ; S=0
                        (ash #b100010 23)
                        (ash (logand imm12 #xFFF) 10)
                        (ash rn 5)
                        rd)))

(defun a64-adds-imm (buf rd rn imm12)
  "ADDS Xd, Xn, #imm12  (sets flags)"
  (a64-emit buf (logior (ash 1 31)
                        (ash 0 30)
                        (ash 1 29)          ; S=1
                        (ash #b100010 23)
                        (ash (logand imm12 #xFFF) 10)
                        (ash rn 5)
                        rd)))

(defun a64-sub-imm (buf rd rn imm12)
  "SUB Xd, Xn, #imm12"
  (a64-emit buf (logior (ash 1 31)
                        (ash 1 30)          ; SUB
                        (ash 0 29)
                        (ash #b100010 23)
                        (ash (logand imm12 #xFFF) 10)
                        (ash rn 5)
                        rd)))

(defun a64-subs-imm (buf rd rn imm12)
  "SUBS Xd, Xn, #imm12  (sets flags)"
  (a64-emit buf (logior (ash 1 31)
                        (ash 1 30)
                        (ash 1 29)          ; S=1
                        (ash #b100010 23)
                        (ash (logand imm12 #xFFF) 10)
                        (ash rn 5)
                        rd)))

(defun a64-tst-mask-fields (imm)
  "(IMMR . IMMS) of the 64-bit logical immediate IMM when it is a single bit 2^K or a run of low
   ones 2^M - 1 (M < 64), else NIL: the masks TST takes in the instruction."
  (cond ((and (> imm 0) (= (logand imm (- imm 1)) 0))          ; 2^K
         (let ((k (1- (integer-length imm))))
           (and (< k 63) (cons (mod (- 64 k) 64) 0))))
        ((and (> imm 0) (= (logand imm (+ imm 1)) 0))          ; 2^M - 1
         (let ((m (integer-length imm)))
           (and (< m 64) (cons 0 (1- m)))))
        (t nil)))

(defun a64-logical-imm-fields (imm)
  "(N IMMR IMMS) encoding the 64-bit pattern IMM as an AND / ORR / EOR immediate -- a run of
   ones, rotated, repeated in elements of 2..64 bits -- or NIL (all zeros and all ones are not)."
  (let ((v (logand imm #xFFFFFFFFFFFFFFFF)))
    (unless (or (= v 0) (= v #xFFFFFFFFFFFFFFFF))
      (let ((size 64))
        ;; the smallest element the pattern repeats in
        (loop (when (<= size 2) (return nil))
              (let* ((half (ash size -1)) (m (1- (ash 1 half))))
                (if (= (logand v m) (logand (ash v (- half)) m)) (setq size half) (return nil))))
        (let* ((m (1- (ash 1 size))) (e (logand v m)) (ones (logcount e)) (run (1- (ash 1 ones))))
          ;; E rotated right by R is the low run: E = the run rotated right by SIZE - R
          (dotimes (r size nil)
            (when (= run (logand m (logior (ash e (- r)) (ash e (- size r)))))
              (return (list (if (= size 64) 1 0)
                            (mod (- size r) size)
                            (logior (logand #x3F (lognot (1- (* 2 size)))) (1- ones)))))))))))

(defun a64-logical-imm (buf base rd rn fields)
  "AND / ORR / EOR (immediate) Xd, Xn: BASE #x92000000 / #xB2000000 / #xD2000000."
  (a64-emit buf (logior base (ash (first fields) 22) (ash (second fields) 16) (ash (third fields) 10)
                        (ash rn 5) rd)))

(defun a64-cmp-imm (buf rn imm12)
  "CMP Xn, #imm12  →  SUBS XZR, Xn, #imm12"
  (a64-subs-imm buf +a64-xzr+ rn imm12))

;;; --- MOV (register) ---
;;; MOV Xd, Xm  →  ORR Xd, XZR, Xm

(defun a64-mov-reg (buf rd rm)
  "MOV Xd, Xm  →  ORR Xd, XZR, Xm"
  ;; ORR (shifted register): sf|01|01010|shift|0|Rm|imm6|Rn|Rd
  (a64-emit buf (logior (ash 1 31)          ; sf=1
                        (ash #b01 29)       ; opc=01 (ORR)
                        (ash #b01010 24)
                        (ash 0 22)          ; shift=LSL
                        (ash 0 21)
                        (ash rm 16)
                        (ash 0 10)          ; imm6=0
                        (ash +a64-xzr+ 5)  ; Rn=XZR
                        rd)))

;;; --- Logical (shifted register) ---
;;; sf|opc(2)|01010|shift(2)|N|Rm(5)|imm6(6)|Rn(5)|Rd(5)
;;; opc: 00=AND, 01=ORR, 10=EOR, 11=ANDS

(defun a64-and-reg (buf rd rn rm)
  "AND Xd, Xn, Xm"
  (a64-emit buf (logior (ash 1 31)          ; sf=1
                        (ash #b00 29)       ; AND
                        (ash #b01010 24)
                        (ash 0 22)          ; shift=LSL
                        (ash 0 21)          ; N=0
                        (ash rm 16)
                        (ash 0 10)          ; imm6=0
                        (ash rn 5)
                        rd)))

(defun a64-orr-reg (buf rd rn rm)
  "ORR Xd, Xn, Xm"
  (a64-emit buf (logior (ash 1 31)
                        (ash #b01 29)       ; ORR
                        (ash #b01010 24)
                        (ash 0 22)
                        (ash 0 21)
                        (ash rm 16)
                        (ash 0 10)
                        (ash rn 5)
                        rd)))

(defun a64-eor-reg (buf rd rn rm)
  "EOR Xd, Xn, Xm"
  (a64-emit buf (logior (ash 1 31)
                        (ash #b10 29)       ; EOR
                        (ash #b01010 24)
                        (ash 0 22)
                        (ash 0 21)
                        (ash rm 16)
                        (ash 0 10)
                        (ash rn 5)
                        rd)))

(defun a64-ands-reg (buf rd rn rm)
  "ANDS Xd, Xn, Xm  (sets flags → TST when Rd=XZR)"
  (a64-emit buf (logior (ash 1 31)
                        (ash #b11 29)       ; ANDS
                        (ash #b01010 24)
                        (ash 0 22)
                        (ash 0 21)
                        (ash rm 16)
                        (ash 0 10)
                        (ash rn 5)
                        rd)))

(defun a64-tst-reg (buf rn rm)
  "TST Xn, Xm  →  ANDS XZR, Xn, Xm"
  (a64-ands-reg buf +a64-xzr+ rn rm))

;;; --- IEEE float (FP) instructions ---
;;; Double-precision (FP64).  D0-D31 are FP regs; same number space as
;;; X regs for register fields.  The float "object" layout matches x64
;;; (mvm/translate-x64.lisp +op-fadd+): a FOUR-slot heap object with subtag
;;; #x60, tagged pointer = raw+9; slot i holds one 16-bit chunk of the IEEE
;;; double, stored TAGGED (chunk << 1):
;;;   slot 0 = bits 63..48   slot 1 = bits 47..32
;;;   slot 2 = bits 31..16   slot 3 = bits 15..0
;;; Every chunk is 0..65535, so the stored word is 0..131070 — positive,
;;; low-bit-0 (no collision with the fixnum tag, so the conservative collector
;;; reads it as a fixnum and never follows the float's bit pattern as a
;;; pointer) — and it fits a 32-bit machine word, which hi32<<1 did not.  One
;;; layout for x64 / aarch64 / i386; see #201, docs/i386-float-blocker.md.

(defun a64-fadd-d (buf dd dn dm)
  "FADD Dd, Dn, Dm  (FP64 add)"
  (a64-emit buf (logior #x1E602800 (ash dm 16) (ash dn 5) dd)))

(defun a64-fsub-d (buf dd dn dm)
  "FSUB Dd, Dn, Dm  (FP64 sub)"
  (a64-emit buf (logior #x1E603800 (ash dm 16) (ash dn 5) dd)))

(defun a64-fmul-d (buf dd dn dm)
  "FMUL Dd, Dn, Dm  (FP64 mul)"
  (a64-emit buf (logior #x1E600800 (ash dm 16) (ash dn 5) dd)))

(defun a64-fdiv-d (buf dd dn dm)
  "FDIV Dd, Dn, Dm  (FP64 div)"
  (a64-emit buf (logior #x1E601800 (ash dm 16) (ash dn 5) dd)))

(defun a64-fcmp-d (buf dn dm)
  "FCMP Dn, Dm  (FP64 compare, sets NZCV)"
  (a64-emit buf (logior #x1E602000 (ash dm 16) (ash dn 5))))

(defun a64-scvtf-d-x (buf dd xn)
  "SCVTF Dd, Xn  (signed int64 → double)"
  (a64-emit buf (logior #x9E620000 (ash xn 5) dd)))

(defun a64-fcvtzs-x-d (buf xd dn)
  "FCVTZS Xd, Dn  (double → signed int64, truncate toward zero)"
  (a64-emit buf (logior #x9E780000 (ash dn 5) xd)))

(defun a64-fmov-d-x (buf dd xn)
  "FMOV Dd, Xn  (move raw int64 bits → FP reg, no conversion)"
  (a64-emit buf (logior #x9E670000 (ash xn 5) dd)))

(defun a64-fmov-x-d (buf xd dn)
  "FMOV Xd, Dn  (move raw FP reg bits → int64, no conversion)"
  (a64-emit buf (logior #x9E660000 (ash dn 5) xd)))

;;; --- Boxed float payload: four tagged 16-bit chunks (#201) ---

(defun a64-float-load-bits (buf ps acc tmp)
  "Reassemble the four tagged 16-bit chunks of the float object whose TAGGED
   pointer is in PS into the 64-bit IEEE bit pattern in ACC.  TMP is clobbered.
   Slot i sits at tagged-pointer offset i*8+7.  Each LSL 48 / LSR n pair both
   masks the chunk to 16 bits and positions it, so junk in a slot's upper bits
   cannot corrupt a neighbouring chunk."
  ;; slot 0 -> bits 63..48
  (a64-ldur buf acc ps 7)
  (a64-lsr-imm buf acc acc 1)
  (a64-lsl-imm buf acc acc 48)
  ;; slot 1 -> bits 47..32
  (a64-ldur buf tmp ps 15)
  (a64-lsr-imm buf tmp tmp 1)
  (a64-lsl-imm buf tmp tmp 48)
  (a64-lsr-imm buf tmp tmp 16)
  (a64-orr-reg buf acc acc tmp)
  ;; slot 2 -> bits 31..16
  (a64-ldur buf tmp ps 23)
  (a64-lsr-imm buf tmp tmp 1)
  (a64-lsl-imm buf tmp tmp 48)
  (a64-lsr-imm buf tmp tmp 32)
  (a64-orr-reg buf acc acc tmp)
  ;; slot 3 -> bits 15..0
  (a64-ldur buf tmp ps 31)
  (a64-lsr-imm buf tmp tmp 1)
  (a64-lsl-imm buf tmp tmp 48)
  (a64-lsr-imm buf tmp tmp 48)
  (a64-orr-reg buf acc acc tmp))

(defun a64-float-store-bits (buf base src tmp)
  "Split the 64-bit IEEE bit pattern in SRC into four tagged 16-bit chunks and
   STUR them into slots 0..3 of the object whose RAW base is BASE (offsets
   16/24/32/40).  TMP is clobbered; SRC is preserved."
  ;; slot 0 = bits 63..48  (LSR is logical, so already masked)
  (a64-lsr-imm buf tmp src 48)
  (a64-lsl-imm buf tmp tmp 1)
  (a64-stur buf tmp base 16)
  ;; slot 1 = bits 47..32
  (a64-lsl-imm buf tmp src 16)
  (a64-lsr-imm buf tmp tmp 48)
  (a64-lsl-imm buf tmp tmp 1)
  (a64-stur buf tmp base 24)
  ;; slot 2 = bits 31..16
  (a64-lsl-imm buf tmp src 32)
  (a64-lsr-imm buf tmp tmp 48)
  (a64-lsl-imm buf tmp tmp 1)
  (a64-stur buf tmp base 32)
  ;; slot 3 = bits 15..0
  (a64-lsl-imm buf tmp src 48)
  (a64-lsr-imm buf tmp tmp 48)
  (a64-lsl-imm buf tmp tmp 1)
  (a64-stur buf tmp base 40))

;;; --- Shift (register) ---
;;; Variable shifts: LSLV/LSRV/ASRV encoded as data-processing (2 source)
;;; sf|0|0|11010110|Rm|001000|Rn|Rd  = LSLV
;;; sf|0|0|11010110|Rm|001001|Rn|Rd  = LSRV
;;; sf|0|0|11010110|Rm|001010|Rn|Rd  = ASRV

(defun a64-lsrv (buf rd rn rm)
  "LSR Xd, Xn, Xm  (variable logical shift right)"
  (a64-emit buf (logior (ash 1 31)
                        (ash #b0011010110 21)
                        (ash rm 16)
                        (ash #b001001 10)
                        (ash rn 5)
                        rd)))

(defun a64-asrv (buf rd rn rm)
  "ASR Xd, Xn, Xm  (variable arithmetic shift right)"
  (a64-emit buf (logior (ash 1 31)
                        (ash #b0011010110 21)
                        (ash rm 16)
                        (ash #b001010 10)
                        (ash rn 5)
                        rd)))

;;; --- Bitfield: UBFM / SBFM ---
;;; sf|opc(2)|100110|N|immr(6)|imms(6)|Rn(5)|Rd(5)
;;; UBFM: opc=10, SBFM: opc=00

(defun a64-ubfm (buf rd rn immr imms)
  "UBFM Xd, Xn, #immr, #imms  (unsigned bitfield move)"
  (a64-emit buf (logior (ash 1 31)            ; sf=1
                        (ash #b10 29)         ; opc=10 (UBFM)
                        (ash #b100110 23)
                        (ash 1 22)            ; N=1 for 64-bit
                        (ash (logand immr #x3F) 16)
                        (ash (logand imms #x3F) 10)
                        (ash rn 5)
                        rd)))

(defun a64-lsr-imm (buf rd rn amount)
  "LSR Xd, Xn, #amount  →  UBFM Xd, Xn, #amount, #63"
  (a64-ubfm buf rd rn amount 63))

(defun a64-lsl-imm (buf rd rn amount)
  "LSL Xd, Xn, #amount  →  UBFM Xd, Xn, #(64-amount), #(63-amount)"
  (a64-ubfm buf rd rn (logand (- 64 amount) #x3F) (- 63 amount)))

(defun a64-sbfm (buf rd rn immr imms)
  "SBFM Xd, Xn, #immr, #imms  (signed bitfield move)"
  (a64-emit buf (logior (ash 1 31)            ; sf=1
                        (ash #b00 29)         ; opc=00 (SBFM)
                        (ash #b100110 23)
                        (ash 1 22)            ; N=1
                        (ash (logand immr #x3F) 16)
                        (ash (logand imms #x3F) 10)
                        (ash rn 5)
                        rd)))

(defun a64-asr-imm (buf rd rn amount)
  "ASR Xd, Xn, #amount  →  SBFM Xd, Xn, #amount, #63"
  (a64-sbfm buf rd rn amount 63))

;;; --- MUL / SDIV ---
;;; MUL: sf|00|11011|000|Rm|0|Ra(=11111)|Rn|Rd   (MADD with Ra=XZR)
;;; SDIV: sf|00|11010110|Rm|00001|1|Rn|Rd

(defun a64-mul (buf rd rn rm)
  "MUL Xd, Xn, Xm  →  MADD Xd, Xn, Xm, XZR"
  (a64-emit buf (logior (ash 1 31)            ; sf=1
                        (ash #b0011011000 21)
                        (ash rm 16)
                        (ash 0 15)            ; o0=0 (MADD)
                        (ash +a64-xzr+ 10)   ; Ra=XZR → MUL alias
                        (ash rn 5)
                        rd)))

(defun a64-msub (buf rd rn rm ra)
  "MSUB Xd, Xn, Xm, Xa  →  Xd = Xa - Xn*Xm  (MADD with o0=1).
   Encoding: 1|00|11011|000|Rm|1|Ra|Rn|Rd.
   All three sources are read before Rd is written, so this is safe even
   when Rd aliases Ra — which is what makes it the right instruction for
   +op-mod+'s remainder (see the clobber note there)."
  (a64-emit buf (logior (ash 1 31)            ; sf=1
                        (ash #b0011011000 21)
                        (ash rm 16)
                        (ash 1 15)            ; o0=1 (MSUB)
                        (ash ra 10)           ; Ra = minuend
                        (ash rn 5)
                        rd)))

(defun a64-umulh (buf rd rn rm)
  "UMULH Xd, Xn, Xm — high 64 bits of unsigned Xn*Xm.
   Encoding: 1|00|11011|1|10|Rm|0|Ra(=11111)|Rn|Rd"
  (a64-emit buf (logior (ash 1 31)            ; sf=1
                        (ash #b0011011110 21) ; UMULH
                        (ash rm 16)
                        (ash 0 15)            ; o0=0
                        (ash +a64-xzr+ 10)   ; Ra=XZR
                        (ash rn 5)
                        rd)))

(defun a64-smulh (buf rd rn rm)
  "SMULH Xd, Xn, Xm — high 64 bits of signed Xn*Xm.
   Encoding: 1|00|11011|0|10|Rm|0|Ra(=11111)|Rn|Rd (U=0 vs UMULH's U=1).
   Used by +op-mul-checked+'s overflow test: a signed 64x64 multiply
   overflowed iff SMULH(a,b) /= (MUL(a,b) ASR #63)."
  (a64-emit buf (logior (ash 1 31)            ; sf=1
                        (ash #b0011011010 21) ; SMULH
                        (ash rm 16)
                        (ash 0 15)            ; o0=0
                        (ash +a64-xzr+ 10)   ; Ra=XZR
                        (ash rn 5)
                        rd)))

(defun a64-extr (buf rd rn rm lsb)
  "EXTR Xd, Xn, Xm, #lsb — Xd = low 64 bits of (Xn:Xm) >> lsb.
   Encoding: 1|00|100111|1|0|Rm|imms(=lsb)|Rn|Rd"
  (a64-emit buf (logior #x93C00000
                        (ash rm 16)
                        (ash (logand lsb #x3F) 10)
                        (ash rn 5)
                        rd)))

(defun a64-adc (buf rd rn rm)
  "ADC Xd, Xn, Xm — add with carry (uses C flag from previous ADDS).
   Encoding: 1|00|11010000|Rm|000000|Rn|Rd"
  (a64-emit buf (logior (ash 1 31)            ; sf=1
                        (ash #b0011010000 21)
                        (ash rm 16)
                        (ash 0 10)
                        (ash rn 5)
                        rd)))

(defun a64-sdiv (buf rd rn rm)
  "SDIV Xd, Xn, Xm"
  (a64-emit buf (logior (ash 1 31)
                        (ash #b0011010110 21)
                        (ash rm 16)
                        (ash #b000011 10)
                        (ash rn 5)
                        rd)))

;;; --- NEG ---

(defun a64-neg (buf rd rm)
  "NEG Xd, Xm  →  SUB Xd, XZR, Xm"
  (a64-sub-reg buf rd +a64-xzr+ rm 0 0))

;;; --- Move wide (MOVZ / MOVK) ---
;;; sf|opc(2)|100101|hw(2)|imm16(16)|Rd(5)
;;; MOVZ: opc=10, MOVK: opc=11

(defun a64-movz (buf rd imm16 hw)
  "MOVZ Xd, #imm16{, LSL #(hw*16)}"
  (a64-emit buf (logior (ash 1 31)            ; sf=1
                        (ash #b10 29)         ; MOVZ
                        (ash #b100101 23)
                        (ash (logand hw 3) 21)
                        (ash (logand imm16 #xFFFF) 5)
                        rd)))

(defun a64-movk (buf rd imm16 hw)
  "MOVK Xd, #imm16{, LSL #(hw*16)}"
  (a64-emit buf (logior (ash 1 31)
                        (ash #b11 29)         ; MOVK
                        (ash #b100101 23)
                        (ash (logand hw 3) 21)
                        (ash (logand imm16 #xFFFF) 5)
                        rd)))

(defvar *a64-code-addr-wide* nil
  "T when the image's CODE is linked at or above 4 GB (docs/macos-hosting.md:
   the hosted layout's :CODE-BASE, e.g. 0x7000000000).  Every placeholder the
   cross-linker patches with a code address then carries a third halfword.
   NIL — every image linked low, and every in-image cross-emit — keeps the
   historic MOVZ+MOVK pair, byte-identical.")

(defvar *a64-pcrel* nil
  "T: the image is POSITION-INDEPENDENT for its own layout (docs/macos-hosting.md,
   PC-RELATIVE ADDRESSING).  Every address of the image's layout — code, the
   runtime-data region, heap and arena — is formed as ADRP Xd + ADD Xd,#lo12
   from the instruction's own PC instead of a MOVZ/MOVK absolute, so the whole
   layout can be mapped at any 4 KB-aligned slide without touching the code.
   iOS needs that: its code is signed and ASLR-slid, so nothing can patch it.
   Reach is +/-4 GB from each site.  Image builds only: the runtime JIT emits
   into a known page and keeps absolutes (A64-PCREL-P).  NIL is byte-identical
   to before.")

(defun a64-pcrel-p ()
  "PC-relative layout addresses: the image build, and since the snapshot work
   the runtime JIT too.  A JIT page's address is not known while it is
   translated, so its :ADRP-ABS fixups are deferred to *AARCH64-JIT-ADRP-
   FIXUPS* and the page builder resolves them (mvm-eval.lisp
   %JIT-RESOLVE-ADRP-FIXUPS).  A page that is position-independent for the
   layout can be saved in a snapshot and run at another slide unpatched --
   which iOS, where the saved pages are signed code, requires."
  (and *a64-pcrel* t))

(defvar *aarch64-jit-adrp-fixups* nil
  "JIT mode: (INDEX . TARGET) for each :ADRP-ABS fixup of the page being
   translated, resolved by the page builder once the page's address is known.")

(defun a64-emit-pcrel-pair (buf rd lo12)
  "ADRP Xd,#0 ; ADD Xd,Xd,#LO12 — the page delta is filled in once the site's
   VA is known."
  (a64-adrp buf rd 0)
  (a64-add-imm buf rd rd lo12))

(defun a64-load-real-addr (buf rd addr)
  "Xd := ADDR, a REAL address in this image's layout (already moved by
   CONV-REAL where it is a region address).  PC-relative under *A64-PCREL*,
   with an :ADRP-ABS fixup that A64-RESOLVE-FIXUPS resolves against the image
   base; otherwise the plain MOVZ/MOVK load, as before."
  (if (a64-pcrel-p)
      (progn
        (a64-add-fixup buf (a64-current-index buf) addr :adrp-abs)
        (a64-emit-pcrel-pair buf rd (logand addr #xFFF)))
      (a64-load-imm64 buf rd addr)))

(defun a64-emit-code-addr-placeholder (buf rd)
  "MOVZ Xd,#0 ; MOVK Xd,#0,LSL 16 [; MOVK Xd,#0,LSL 32] — a code address the
   cross-linker fills in (cross.lisp PATCH-AARCH64-MOV-ADDRESS, which reads how
   many halfwords follow and refuses an address that does not fit them).
   Under *A64-PCREL*: ADRP Xd ; ADD Xd, which the same patcher fills in
   relative to the site."
  (if (a64-pcrel-p)
      (a64-emit-pcrel-pair buf rd 0)
      (progn
        (a64-movz buf rd 0 0)
        (a64-movk buf rd 0 1)
        (when *a64-code-addr-wide* (a64-movk buf rd 0 2)))))

(defun a64-adrp (buf rd imm21)
  "ADRP Xd, #imm21  — Xd := (PC & ~0xFFF) + (imm21 << 12).

   Encoding: bit31=1, bits30:29=immlo (the low 2 bits of the signed 21-bit
   page delta), bits28:24=0b10000, bits23:5=immhi (the remaining 19), Rd in
   4:0.  IMM21 is the SIGNED page delta, i.e. (page(target)-page(pc))>>12;
   range ±2^20 pages = ±4 GB.  Emitted with 0 as a placeholder and patched
   once the page's runtime address is known (see %JIT-WRITE-CALL-ADRP)."
  (a64-emit buf (logior (ash 1 31)
                        (ash (logand imm21 3) 29)
                        (ash #b10000 24)
                        (ash (logand (ash imm21 -2) #x7FFFF) 5)
                        rd)))

(defun a64-movn (buf rd imm16 hw)
  "MOVN Xd, #imm16{, LSL #(hw*16)}  (move wide NOT)"
  (a64-emit buf (logior (ash 1 31)
                        (ash #b00 29)         ; MOVN
                        (ash #b100101 23)
                        (ash (logand hw 3) 21)
                        (ash (logand imm16 #xFFFF) 5)
                        rd)))

(defvar *a64-x18-base* t
  "x18 holds the convention-block base #x10000000 at every point native Lisp
   code runs (set by every boot stub; syscalls, the GC trampoline and the
   handler helpers preserve it; the SETJMP landing re-materializes it).  While
   T, a64-load-imm64 folds any address in [#x10000000, #x10001000) into ONE
   `add xd, x18, #off' and the convention-slot arms address [x18, #off]
   directly (SET-NARGS 4 -> 2 instructions, SET-MV-COUNT 3 -> 2, GET-NARGS
   3 -> 2).  The GC trampoline (x18 is its slot cursor) and the signal stub
   use a64-load-imm64-general instead.")
(defconstant +a64-conv-base+ #x10000000)
(defun a64-str32-unsigned (buf rt rn imm)
  "STR Wt, [Xn, #imm]  (unsigned offset, IMM in bytes, scaled by 4)"
  (a64-emit buf (logior #xB9000000 (ash (logand (ash imm -2) #xFFF) 10) (ash rn 5) rt)))
(defun a64-ldr32-unsigned (buf rt rn imm)
  "LDR Wt, [Xn, #imm]  (unsigned offset, IMM in bytes, scaled by 4; zero-extends)"
  (a64-emit buf (logior #xB9400000 (ash (logand (ash imm -2) #xFFF) 10) (ash rn 5) rt)))
(defun a64-load-imm64 (buf rd imm64)
  "Load a 64-bit immediate into Xd using minimal MOVZ/MOVK sequence.
   PERF: a non-negative FIXNUM immediate (the common case: tagged fixnums,
   heap/BSS addresses, offsets) takes an allocation-free path — the general
   path below masks with the BIGNUM literal #xFFFFFFFFFFFFFFFF, which turned
   every immediate into bignum limb shifting (28% of a Pi 5 quickload's
   samples) plus two lists and a closure.  Output is identical: for a value
   below 2^62 whose low 48 bits are not all ones the MOVN alternative never
   wins, so it is MOVZ + MOVK per non-zero halfword either way (verified
   byte-identical against the general path on the host)."
  (if (and (integerp imm64) (>= imm64 0) (< imm64 4611686018427387904)
           ;; low three halfwords all ones -> MOVN can win; keep the general path
           (/= (logand imm64 #xFFFFFFFFFFFF) #xFFFFFFFFFFFF))
      (let ((hw0 (logand imm64 #xFFFF))
            (hw1 (logand (ash imm64 -16) #xFFFF))
            (hw2 (logand (ash imm64 -32) #xFFFF))
            (hw3 (logand (ash imm64 -48) #xFFFF))
            (started nil))
        (if (= imm64 0)
            (a64-movz buf rd 0 0)
            (progn
              (when (/= hw0 0) (a64-movz buf rd hw0 0) (setq started t))
              (when (/= hw1 0) (if started (a64-movk buf rd hw1 1) (progn (a64-movz buf rd hw1 1) (setq started t))))
              (when (/= hw2 0) (if started (a64-movk buf rd hw2 2) (progn (a64-movz buf rd hw2 2) (setq started t))))
              (when (/= hw3 0) (if started (a64-movk buf rd hw3 3) (a64-movz buf rd hw3 3))))))
      (a64-load-imm64-general buf rd imm64)))

(defun a64-load-conv-addr (buf rd addr)
  "Materialise ADDR, which the CALLER asserts is an ADDRESS in the convention
   block, into Xd — as `ADD Xd, X18, #off' when x18 holds the base.

   THE ASSERTION IS THE POINT.  This fold used to live inside A64-LOAD-IMM64,
   which sees only a 64-bit machine word and cannot tell an address from a
   tagged Lisp integer that happens to look like one.  Tagged fixnums are
   value<<1, so the ordinary constant #x08000000 HAS the machine word
   #x10000000 — and +OP-LI+, the opcode that materialises data, went through
   that same path.  One such constant sat on the Pi's boot path:
   kernel-main's (%gc-init … #x08000000) passes it as the collector's
   conservative stack-scan base, so with x18 not yet established the root
   window became [SP, 0) — empty on a downward stack — and the collector
   scanned no stack at all.  See boot/boot-rpi-cl.lisp.

   So the fold is no longer inferred from the value.  A caller that knows it
   is naming a convention slot says so by calling THIS; everything else takes
   the plain MOVZ/MOVK sequence, which is correct for any word.

   Since the runtime-data region can move (docs/macos-hosting.md, option B),
   x18 holds its REAL base and the arm outside the window loads CONV-REAL of
   ADDR.  So a convention address loaded any OTHER way is a correctness bug
   once the region has moved, not just two wasted instructions."
  (if (and *a64-x18-base* (integerp addr)
           (>= addr +a64-conv-base+) (< addr (+ +a64-conv-base+ #x1000)))
      (a64-add-imm buf rd +a64-x18+ (- addr +a64-conv-base+))
      ;; Outside the fold window: the REAL address.  x18 holds the region's
      ;; real base, so the fold above is already moved; this arm must be
      ;; moved explicitly (docs/macos-hosting.md, option B).
      (a64-load-real-addr buf rd (conv-real addr))))

(defun a64-load-imm64-general (buf rd imm64)
  "General (bignum / negative two's-complement) case of A64-LOAD-IMM64."
  (let* ((val (logand imm64 #xFFFFFFFFFFFFFFFF))
         (hw0 (logand val #xFFFF))
         (hw1 (logand (ash val -16) #xFFFF))
         (hw2 (logand (ash val -32) #xFFFF))
         (hw3 (logand (ash val -48) #xFFFF))
         (chunks (list (cons 0 hw0) (cons 1 hw1) (cons 2 hw2) (cons 3 hw3)))
         (nonzero (remove-if (lambda (c) (zerop (cdr c))) chunks)))
    (cond
      ;; Zero
      ((zerop val)
       (a64-movz buf rd 0 0))
      ;; Single 16-bit chunk
      ((= (length nonzero) 1)
       (let ((c (first nonzero)))
         (a64-movz buf rd (cdr c) (car c))))
      ;; Check if all-ones complement is cheaper (MOVN)
      ((let* ((inv (logxor val #xFFFFFFFFFFFFFFFF))
              (ihw0 (logand inv #xFFFF))
              (ihw1 (logand (ash inv -16) #xFFFF))
              (ihw2 (logand (ash inv -32) #xFFFF))
              (ihw3 (logand (ash inv -48) #xFFFF))
              (ichunks (list (cons 0 ihw0) (cons 1 ihw1)
                             (cons 2 ihw2) (cons 3 ihw3)))
              (inv-nonzero (remove-if (lambda (c) (zerop (cdr c))) ichunks)))
         (when (= (length inv-nonzero) 1)
           (let ((c (first inv-nonzero)))
             (a64-movn buf rd (cdr c) (car c))
             t))))
      ;; General case: MOVZ first non-zero, then MOVK the rest
      (t
       (let ((first-chunk (first nonzero))
             (rest-chunks (rest nonzero)))
         (a64-movz buf rd (cdr first-chunk) (car first-chunk))
         (dolist (c rest-chunks)
           (a64-movk buf rd (cdr c) (car c))))))))

;;; --- Load/Store (unsigned offset) ---
;;; size(2)|111|V|01|opc(2)|imm12(12)|Rn(5)|Rt(5)
;;; LDR (64-bit): size=11, V=0, opc=01 → 0xF9400000
;;; STR (64-bit): size=11, V=0, opc=00 → 0xF9000000

(defun a64-ldr-unsigned (buf rt rn imm12)
  "LDR Xt, [Xn, #imm12]  (unsigned offset, scaled by 8)"
  ;; imm12 is byte offset / 8 for 64-bit loads
  (let ((scaled (ash imm12 -3)))
    (a64-emit buf (logior #xF9400000
                          (ash (logand scaled #xFFF) 10)
                          (ash rn 5)
                          rt))))

(defun a64-str-unsigned (buf rt rn imm12)
  "STR Xt, [Xn, #imm12]  (unsigned offset, scaled by 8)"
  (let ((scaled (ash imm12 -3)))
    (a64-emit buf (logior #xF9000000
                          (ash (logand scaled #xFFF) 10)
                          (ash rn 5)
                          rt))))

;;; --- Load/Store (unscaled immediate, LDUR/STUR) ---
;;; size(2)|111|V|00|opc(2)|0|imm9(9)|00|Rn(5)|Rt(5)
;;; LDUR (64-bit): 0xF8400000 | imm9<<12
;;; STUR (64-bit): 0xF8000000 | imm9<<12

(defun a64-ldur (buf rt rn simm9)
  "LDUR Xt, [Xn, #simm9]  (unscaled signed offset)"
  (a64-emit buf (logior #xF8400000
                        (ash (logand simm9 #x1FF) 12)
                        (ash rn 5)
                        rt)))

(defun a64-stur (buf rt rn simm9)
  "STUR Xt, [Xn, #simm9]  (unscaled signed offset)"
  (a64-emit buf (logior #xF8000000
                        (ash (logand simm9 #x1FF) 12)
                        (ash rn 5)
                        rt)))

;;; --- Load/Store with variable width ---

(defun a64-ldr-width (buf rt rn offset width)
  "Load from [Xn, #offset] with WIDTH (0=u8, 1=u16, 2=u32, 3=u64).
   Uses LDUR for the unscaled offset form."
  ;; LDURB: 00|111000|01|0|imm9|00|Rn|Rt  = #x38400000
  ;; LDURH: 01|111000|01|0|imm9|00|Rn|Rt  = #x78400000
  ;; LDUR W: 10|111000|01|0|imm9|00|Rn|Rt = #xB8400000
  ;; LDUR X: 11|111000|01|0|imm9|00|Rn|Rt = #xF8400000
  (let ((base (ecase width
                (0 #x38400000)    ; LDURB
                (1 #x78400000)    ; LDURH
                (2 #xB8400000)    ; LDUR W
                (3 #xF8400000)))) ; LDUR X
    (a64-emit buf (logior base
                          (ash (logand offset #x1FF) 12)
                          (ash rn 5)
                          rt))))

(defun a64-str-width (buf rt rn offset width)
  "Store to [Xn, #offset] with WIDTH (0=u8, 1=u16, 2=u32, 3=u64).
   Uses STUR for the unscaled offset form."
  (let ((base (ecase width
                (0 #x38000000)    ; STURB
                (1 #x78000000)    ; STURH
                (2 #xB8000000)    ; STUR W
                (3 #xF8000000)))) ; STUR X
    (a64-emit buf (logior base
                          (ash (logand offset #x1FF) 12)
                          (ash rn 5)
                          rt))))

;;; --- Load/Store Pair (STP/LDP) ---
;;; opc(2)|101|V|0|type(2)|L|imm7(7)|Rt2(5)|Rn(5)|Rt1(5)
;;; STP (64-bit, signed offset): opc=10, V=0, type=10, L=0 → 0xA9000000
;;; LDP (64-bit, signed offset): opc=10, V=0, type=10, L=1 → 0xA9400000
;;; STP (pre-index):  type=11 → 0xA9800000
;;; LDP (post-index): type=01 (L=1) → 0xA8C00000

(defun a64-stp-offset (buf rt1 rt2 rn simm7)
  "STP Xt1, Xt2, [Xn, #simm7]  (signed offset, scaled by 8)"
  (let ((scaled (ash simm7 -3)))
    (a64-emit buf (logior #xA9000000
                          (ash (logand scaled #x7F) 15)
                          (ash rt2 10)
                          (ash rn 5)
                          rt1))))

(defun a64-ldp-offset (buf rt1 rt2 rn simm7)
  "LDP Xt1, Xt2, [Xn, #simm7]  (signed offset, scaled by 8)"
  (let ((scaled (ash simm7 -3)))
    (a64-emit buf (logior #xA9400000
                          (ash (logand scaled #x7F) 15)
                          (ash rt2 10)
                          (ash rn 5)
                          rt1))))

(defun a64-stp-pre (buf rt1 rt2 rn simm7)
  "STP Xt1, Xt2, [Xn, #simm7]!  (pre-index)"
  (let ((scaled (ash simm7 -3)))
    (a64-emit buf (logior #xA9800000
                          (ash (logand scaled #x7F) 15)
                          (ash rt2 10)
                          (ash rn 5)
                          rt1))))

(defun a64-ldp-post (buf rt1 rt2 rn simm7)
  "LDP Xt1, Xt2, [Xn], #simm7  (post-index)"
  (let ((scaled (ash simm7 -3)))
    (a64-emit buf (logior #xA8C00000
                          (ash (logand scaled #x7F) 15)
                          (ash rt2 10)
                          (ash rn 5)
                          rt1))))

;;; --- Load/Store (pre-index / post-index, single register) ---
;;; Pre-index:  size|111|V|00|opc|0|imm9|11|Rn|Rt
;;; Post-index: size|111|V|00|opc|0|imm9|01|Rn|Rt

(defun a64-str-pre (buf rt rn simm9)
  "STR Xt, [Xn, #simm9]!  (pre-index, 64-bit)"
  (a64-emit buf (logior #xF8000C00
                        (ash (logand simm9 #x1FF) 12)
                        (ash rn 5)
                        rt)))

(defun a64-ldr-post (buf rt rn simm9)
  "LDR Xt, [Xn], #simm9  (post-index, 64-bit)"
  (a64-emit buf (logior #xF8400400
                        (ash (logand simm9 #x1FF) 12)
                        (ash rn 5)
                        rt)))

;;; --- Branch (unconditional) ---
;;; B:  0|00101|imm26(26)
;;; BL: 1|00101|imm26(26)

(defun a64-b (buf imm26)
  "B imm26  (unconditional branch, PC-relative)"
  (a64-emit buf (logior (ash #b000101 26)
                        (logand imm26 #x3FFFFFF))))

(defun a64-bl (buf imm26)
  "BL imm26  (branch with link, PC-relative)"
  (a64-emit buf (logior (ash #b100101 26)
                        (logand imm26 #x3FFFFFF))))

;;; --- Conditional branch ---
;;; 0101010|0|imm19(19)|0|cond(4)

(defun a64-bcond (buf cond imm19)
  "B.cond imm19  (conditional branch, PC-relative)"
  (a64-emit buf (logior (ash #b01010100 24)
                        (ash (logand imm19 #x7FFFF) 5)
                        (logand cond #xF))))

;;; --- Branch register ---
;;; 1101011|opc(4)|11111|000000|Rn(5)|00000
;;; RET: opc=0010, BR: opc=0000, BLR: opc=0001

(defun a64-ret (buf &optional (rn +a64-x30+))
  "RET {Xn}  (return, default x30)"
  (a64-emit buf (logior #xD65F0000
                        (ash rn 5))))

(defun a64-br (buf rn)
  "BR Xn  (branch to register)"
  (a64-emit buf (logior #xD61F0000
                        (ash rn 5))))

(defun a64-blr (buf rn)
  "BLR Xn  (branch with link to register)"
  (a64-emit buf (logior #xD63F0000
                        (ash rn 5))))

;;; --- System instructions ---

(defun a64-nop (buf)
  "NOP"
  (a64-emit buf #xD503201F))

(defun a64-wfi (buf)
  "WFI  (wait for interrupt)"
  (a64-emit buf #xD503207F))

(defun a64-wfe (buf)
  "WFE  (wait for event)"
  (a64-emit buf #xD503205F))

(defun a64-brk (buf imm16)
  "BRK #imm16  (software breakpoint)"
  (a64-emit buf (logior #xD4200000
                        (ash (logand imm16 #xFFFF) 5))))

(defun a64-hlt (buf imm16)
  "HLT #imm16  (halt / semihosting trap)"
  (a64-emit buf (logior #xD4400000
                        (ash (logand imm16 #xFFFF) 5))))

(defvar *aarch64-darwin-syscall-slot* nil
  "Darwin (docs/macos-hosting.md, M0): the fixed VA of a word holding the
   address of the host shim's syscall stub, or NIL for a Linux image.  When
   set, every syscall — SVC #0 with a LINUX aarch64 number in x8, exactly as
   the hosted-Linux trap codegen leaves it — becomes a call to that stub,
   which translates the call to libSystem and returns like SVC: only x0
   changes.  iOS has no raw syscalls at all, and Darwin's differ from Linux's
   in number, flags, structs and error convention; translating in the host's
   C is far simpler than emitting a second trap ABI here.")

(defun a64-svc (buf imm16)
  "SVC #imm16  (supervisor call).
   Darwin (*AARCH64-DARWIN-SYSCALL-SLOT*): SVC #0 becomes
     STR x30, [sp, #-16]! ; x16 = slot ; LDR x16, [x16] ; BLR x16 ; LDR x30, [sp], #16
   — x30 saved because BLR writes it (a helper reached by BL may issue a
   syscall), x16 is IP0 scratch.  Any other SVC immediate is a bare-metal
   trap with no Darwin meaning: BRK, so it stops loudly."
  (cond ((null *aarch64-darwin-syscall-slot*)
         (a64-emit buf (logior #xD4000001
                               (ash (logand imm16 #xFFFF) 5))))
        ((zerop imm16)
         (a64-str-pre buf +a64-x30+ +a64-sp+ -16)
         (a64-load-real-addr buf +a64-x16+ *aarch64-darwin-syscall-slot*)
         (a64-ldr-unsigned buf +a64-x16+ +a64-x16+ 0)
         (a64-blr buf +a64-x16+)
         (a64-ldr-post buf +a64-x30+ +a64-sp+ 16))
        (t (a64-brk buf imm16))))

;;; --- Data Memory Barrier ---
;;; DMB: 11010101000000110011|CRm(4)|1|01|11111
;;; CRm: #xB = ISH (inner shareable), #xF = SY (full system)

(defun a64-dmb (buf option)
  "DMB option  (data memory barrier)"
  (a64-emit buf (logior #xD503301F
                        (ash #b101 5)
                        (ash (logand option #xF) 8))))

(defun a64-dsb (buf option)
  "DSB option  (data synchronization barrier)"
  (a64-emit buf (logior #xD503301F
                        (ash #b100 5)
                        (ash (logand option #xF) 8))))

(defun a64-isb (buf)
  "ISB  (instruction synchronization barrier)"
  (a64-emit buf #xD5033FDF))

;;; --- MSR/MRS (interrupt control) ---
;;; MSR DAIFSet, #imm4:  1101010100|0|00|011|0100|imm4|110|11111
;;; MSR DAIFClr, #imm4:  1101010100|0|00|011|0100|imm4|111|11111

(defun a64-msr-daifset (buf imm4)
  "MSR DAIFSet, #imm4  (mask interrupts: bit 1=F, bit 2=I, bit 3=A)"
  ;; Encoding: D503419F | (imm4 << 8) for DAIFSet
  (a64-emit buf (logior #xD5034000
                        (ash #b110 5)
                        (ash (logand imm4 #xF) 8)
                        #x1F)))

(defun a64-msr-daifclr (buf imm4)
  "MSR DAIFClr, #imm4  (unmask interrupts)"
  (a64-emit buf (logior #xD5034000
                        (ash #b111 5)
                        (ash (logand imm4 #xF) 8)
                        #x1F)))

;;; --- MRS/MSR (system register access) ---
;;; System register encoding: op0[1:0]|op1[2:0]|CRn[3:0]|CRm[3:0]|op2[2:0] = 16 bits
;;; This 16-bit value must be shifted left by 5 to align with instruction bits [20:5].
;;; Common encodings:
;;;   TPIDR_EL1 (S3_0_C13_C0_4) = #xC684
;;;   VBAR_EL1  (S3_0_C12_C0_0) = #xC600

(defun a64-mrs (buf rt sysreg-encoding)
  "MRS Xt, <sysreg>  (read system register)"
  ;; MRS: 1101010100|1|op0[1:0]|op1[2:0]|CRn[3:0]|CRm[3:0]|op2[2:0]|Rt[4:0]
  ;; Base #xD5300000 has L=1 (read), op0 MSB set (op0 >= 2)
  (a64-emit buf (logior #xD5300000
                        (ash sysreg-encoding 5)
                        rt)))

(defun a64-msr-sysreg (buf sysreg-encoding rt)
  "MSR <sysreg>, Xt  (write system register)"
  ;; MSR: 1101010100|0|op0[1:0]|op1[2:0]|CRn[3:0]|CRm[3:0]|op2[2:0]|Rt[4:0]
  ;; Base #xD5100000 has L=0 (write), op0 MSB set (op0 >= 2)
  (a64-emit buf (logior #xD5100000
                        (ash sysreg-encoding 5)
                        rt)))

(defconstant +sysreg-tpidr-el1+ #xC684 "TPIDR_EL1: S3_0_C13_C0_4")
(defconstant +sysreg-vbar-el1+  #xC600 "VBAR_EL1: S3_0_C12_C0_0")

;;; ---- THE PER-THREAD WINDOW, AARCH64 -------------------------------------
;;;
;;; x86-64 makes the window per-thread with an FS segment override
;;; (mvm/compiler.lisp, THE PER-THREAD WINDOW): an access keeps its literal
;;; address and the segment base (0 on the main thread, block - window base on
;;; a worker) is added by the hardware.  AArch64 has no segments, so the same
;;; DELTA lives somewhere the kernel keeps per thread and every window access
;;; adds it explicitly:
;;;
;;;   Linux    TPIDR_EL0 — user-writable, saved and restored per thread.  A
;;;            static image's main thread starts with 0, which IS the main
;;;            thread's delta, so (as on x86-64) nothing has to be initialised
;;;            before the first MULTIPLE-VALUE-BIND.
;;;   Darwin   TPIDR_EL0 is the KERNEL's: it rewrites it with the CPU number on
;;;            context switches (measured: ~50 lost writes per thread in 3M
;;;            reads; docs/macos-hosting.md).  TPIDRRO_EL0 points at the
;;;            thread's pthread TSD array, so the delta lives in a pthread key
;;;            the host shim reserves, at a byte offset fixed at link time.  An
;;;            unset key reads 0: again nothing to initialise on the main thread.
;;;
;;; The window is x86-64's slot set PLUS what only AArch64 keeps in the low
;;; BSS: the handler-frame stack at 0x10010000 (x86-64's is at 0x10000400,
;;; inside the first page), the helper-call LR save at 0x1000FFF0, and the
;;; per-CPU block pointer at 0x1000FFE8 (x86-64 has GS for that).  So an
;;; AArch64 worker's block spans 0x11000 bytes, not 4 KB.
;;;
;;; Both specials default to NIL, which emits exactly the historic code; the
;;; in-image JIT gets them from the co-init (a defvar initform does not run
;;; there — see below).
(defvar *a64-tls-window* nil
  "Add the per-thread delta to every per-thread-window access (hosted threads).")

(defvar *a64-tls-tsd-offset* nil
  "NIL: the per-thread delta is TPIDR_EL0 (Linux).  An integer: it is the word
   at that byte offset in the pthread TSD array TPIDRRO_EL0 points at (Darwin),
   or from TPIDR_EL0 when *A64-TLS-TSD-TPIDR* (MODUS_HOST_SHIM: the host's TLS slots).")

(defvar *a64-tls-tsd-tpidr* nil
  "True: *A64-TLS-TSD-OFFSET* is from TPIDR_EL0 (an image inside a Linux/Android host process, whose libc owns
   TPIDR_EL0 and lends the app slot), not Darwin's TPIDRRO_EL0.")

;;; Handler-frame stack geometry: see THE HANDLER-FRAME STACK HAS NO SILENT
;;; CEILING (AArch64) at EMIT-AARCH64-HANDLER-PUSH-POP.
(defconstant +a64-hstack-win-frames+ 170
  "Hosted: handler frames kept in the window, +0x10008 .. +0x10FF8.")
(defconstant +a64-hstack-bare-frames+ 2730
  "Bare metal: handler frames from window +0x10008 up to window +0x1FFF8.")
(defconstant +a64-hstack-ext-addr+ #x10005600
  "Hosted, per-thread window word: ABSOLUTE address of this window's frame
   extension (frames 170 and up), 0 until the first push past 170 reserves it.")
(defconstant +a64-hstack-ext-limit-addr+ #x10005608
  "Hosted, per-thread window word: 0, or a test-only LOWER limit on this
   window's extension frames.")
(defconstant +a64-hstack-ext-frames+ #x100000
  "Frames in one extension: 1M x 24 bytes = 24 MB of reserved address space.")
(defconstant +a64-hstack-overflow-code+ #x0F0F
  "Recorded in the pending-fault word by an overflowing push;
   %TAKE-PENDING-FAULT turns it into HANDLER-STACK-EXHAUSTED.")

;;; THE FAULT RECORD IS PER THREAD (hosted threaded images) -- translate-x64's
;;; section of that name has the bug and the design.  The same window words:
;;;   +0x5610  the code (signal, #x0B0B, #x0F0F; a u32 in a zeroed word)
;;;   +0x5618  the fault address (si_addr)
;;;   +0x5620  the interrupted PC (uc_mcontext.pc)
;;; free on AArch64 too (see the window's words at THE HANDLER-FRAME STACK HAS
;;; NO SILENT CEILING) and covered by every window block (0x11000 bytes).
;;; mvm/cl-conditions reads it under (%LAYOUT-IF :STW ...): hosted AArch64 sets
;;; :STW exactly when it has the per-thread window (ENABLE-LAYOUT-THREADS),
;;; so A64-FAULT-REC-P is that test.  Bare metal (the Zero's SMP window
;;; included, which has no :STW) keeps the absolute 0x10000CB0.
(defconstant +a64-fault-rec-code-addr+ #x10005610)
(defconstant +a64-fault-rec-addr-addr+ #x10005618)
(defconstant +a64-fault-rec-pc-addr+ #x10005620)

(defun a64-fault-rec-p ()
  "The fault record is per thread (THE FAULT RECORD IS PER THREAD)."
  (and *aarch64-linux-mode* *a64-tls-window* t))

(defun a64-load-fault-code-addr (buf rd scratch)
  "Xd := the address of THIS thread's pending-fault word (SCRATCH /= RD)."
  (if (a64-fault-rec-p)
      (a64-load-tls-addr buf rd +a64-fault-rec-code-addr+ scratch)
      (a64-load-real-addr buf rd (conv-real #x10000CB0))))

;;; A FAULT INSIDE A COLLECTION STOPS THE PROCESS -- translate-x64's section of
;;; that name has the reasons.  The same window words: +0x5628 is non-zero
;;; while THIS thread runs the collector (EMIT-AARCH64-NATIVE-GC-TRAMPOLINE,
;;; from after its park handshake to before its release), +0x5630 the
;;; test-only knob that makes this thread's next collection fault.
(defconstant +a64-fault-rec-gc-addr+ #x10005628)
(defconstant +a64-fault-rec-gc-test-addr+ #x10005630)
(defconstant +a64-fault-in-gc-exit-code+ 71
  "exit_group code of a fault inside a collection (translate-x64's
   +FAULT-IN-GC-EXIT-CODE+).")
(defconstant +a64-uncaught-fault-exit-code+ 70
  "exit_group code of a fault with no handler armed (translate-x64's
   +UNCAUGHT-FAULT-EXIT-CODE+).")

(defun a64-emit-fault-record (buf)
  "Fault stub: record this fault for %TAKE-PENDING-FAULT -- x0 the signal, x1
   siginfo, x2 ucontext as the kernel passes them.  THIS thread's record
   (code, si_addr, PC) where it is per thread, else the code at 0x10000CB0;
   then #x0B0B in place of the signal for a stack overflow.  Leaves x16 = the
   code word's address.  Clobbers x13, x17."
  (a64-load-fault-code-addr buf +a64-x16+ +a64-x17+)
  (if (a64-fault-rec-p)
      (progn
        (a64-mov-reg buf +a64-x17+ +a64-x0+)
        (a64-emit buf #x2A1103F1)                       ; MOV w17, w17 (zero-extend)
        (a64-str-unsigned buf +a64-x17+ +a64-x16+ 0)    ; code
        (a64-ldur buf +a64-x17+ +a64-x1+ 16)            ; si_addr
        (a64-str-unsigned buf +a64-x17+ +a64-x16+ 8)
        (a64-ldr-unsigned buf +a64-x17+ +a64-x2+ 440)   ; uc_mcontext.pc
        (a64-str-unsigned buf +a64-x17+ +a64-x16+ 16))
      (a64-str-width buf +a64-x0+ +a64-x16+ 0 2))       ; STR w0
  ;; A STACK OVERFLOW, as translate-x64 tells it: the fault address (si_addr,
  ;; siginfo+16) lies within 64 KB of the interrupted SP (uc_mcontext.sp,
  ;; ucontext+432: 40 bytes of header, the 128-byte sigmask, sigcontext
  ;; aligned to 16 at +176 = fault_address, regs[31], sp).  A prologue's STP
  ;; pre-index faults just below SP, its spill stores just above the new SP;
  ;; the stack around SP is mapped, so a fault there is the stack's end (the
  ;; main thread's rlimit, a worker's guard region -- net/hosted-sync,
  ;; %THR-SLOT-STACK).  Record #x0B0B in place of the signal so
  ;; %TAKE-PENDING-FAULT makes STACK-EXHAUSTED.  This stub runs at all only
  ;; because SA_ONSTACK puts it on the thread's alternate stack (installed by
  ;; trap #x0520 for main, by %THR-TRAMPOLINE for a worker).
  (a64-ldur buf +a64-x13+ +a64-x1+ 16)           ; si_addr
  (a64-ldr-unsigned buf +a64-x17+ +a64-x2+ 432)  ; interrupted SP
  (a64-sub-reg buf +a64-x13+ +a64-x13+ +a64-x17+ 0 0)
  (a64-movz buf +a64-x17+ 1 1)                   ; 64 KB
  (a64-add-reg buf +a64-x13+ +a64-x13+ +a64-x17+ 0 0)
  (a64-movz buf +a64-x17+ 2 1)                   ; 128 KB
  (a64-cmp-reg buf +a64-x13+ +a64-x17+)
  (a64-bcond buf +cc-cs+ 3)                      ; outside: not ours
  (a64-movz buf +a64-x17+ #x0B0B 0)
  (a64-str-width buf +a64-x17+ +a64-x16+ 0 2))   ; STR w17

(defun a64-emit-fault-report (buf where suffix exit-code)
  "Write one line about THIS thread's recorded fault to stderr and
   exit_group(EXIT-CODE), from the fault stub (on the thread's alternate
   stack, which it uses for the line):
     modus: <what> WHERE on <the main thread | worker N> (tid T):
            address #x.., pc #x..; SUFFIX
   Needs this thread's record complete (A64-EMIT-FAULT-RECORD) and per thread
   (A64-FAULT-REC-P).  Clobbers everything: it never returns.  Branches are
   resolved here, by index, like the rest of the stub."
  (let ((fixups nil) (marks nil) (n 0))
    (labels ((here () (a64-current-index buf))
             (new-label () (setq n (+ n 1)) n)
             (place (l) (setq marks (cons (cons l (here)) marks)))
             (jump (l kind &optional (cc 0) (reg 0))
               (setq fixups (cons (list (here) l kind cc reg) fixups))
               (a64-emit buf 0))
             (lit (text)
               ;; x5 := the bytes (ADR over a B), x6 := count; copy to [x3].
               (let* ((bytes (map 'list #'char-code text))
                      (len (length bytes))
                      (words (floor (+ len 3) 4))
                      (b-idx (here)))
                 (a64-emit buf #x14000000)
                 (let ((data-idx (here)))
                   (dotimes (w words)
                     (let ((word 0))
                       (dotimes (k 4)
                         (let ((i (+ (* w 4) k)))
                           (when (< i len)
                             (setq word (logior word (ash (nth i bytes) (* 8 k)))))))
                       (a64-emit buf word)))
                   (let ((code (a64-buffer-code buf)))
                     (setf (aref code b-idx)
                           (logior #x14000000 (logand (- (here) b-idx) #x3FFFFFF))))
                   (let* ((adr-idx (here))
                          (byte-off (* (- data-idx adr-idx) 4)))
                     (a64-emit buf (logior #x10000000
                                           (ash (logand byte-off 3) 29)
                                           (ash (logand (ash byte-off -2) #x7FFFF) 5)
                                           +a64-x5+))))
                 (a64-movz buf +a64-x6+ len 0)
                 (let ((top (here)))
                   (a64-emit buf (logior #x38401400 (ash +a64-x5+ 5) +a64-x7+)) ; LDRB w7, [x5], #1
                   (a64-emit buf (logior #x38001400 (ash +a64-x3+ 5) +a64-x7+)) ; STRB w7, [x3], #1
                   (a64-emit buf (logior #xF1000400 (ash +a64-x6+ 5) +a64-x6+)) ; SUBS x6, x6, #1
                   (a64-bcond buf +cc-ne+ (- top (here))))))
             (dec ()
               ;; x12 in decimal at [x3]: digits backwards from x4+500.
               (a64-movz buf +a64-x13+ 10 0)
               (a64-add-imm buf +a64-x6+ +a64-x4+ 500)
               (a64-mov-reg buf +a64-x7+ +a64-x6+)
               (let ((top (here)))
                 (a64-emit buf (logior #x9AC00800 (ash +a64-x13+ 16) (ash +a64-x12+ 5) +a64-x14+)) ; UDIV x14, x12, x13
                 (a64-emit buf (logior #x9B008000 (ash +a64-x13+ 16) (ash +a64-x12+ 10)
                                       (ash +a64-x14+ 5) +a64-x15+))                       ; MSUB x15, x14, x13, x12
                 (a64-add-imm buf +a64-x15+ +a64-x15+ 48)
                 (a64-emit buf (logior #x381FFC00 (ash +a64-x7+ 5) +a64-x15+))  ; STRB w15, [x7, #-1]!
                 (a64-mov-reg buf +a64-x12+ +a64-x14+)
                 (a64-emit buf (logior #xB5000000 (ash (logand (- top (here)) #x7FFFF) 5) +a64-x12+))) ; CBNZ x12
               (let ((top (here)))
                 (a64-emit buf (logior #x38401400 (ash +a64-x7+ 5) +a64-x15+)) ; LDRB w15, [x7], #1
                 (a64-emit buf (logior #x38001400 (ash +a64-x3+ 5) +a64-x15+)) ; STRB w15, [x3], #1
                 (a64-cmp-reg buf +a64-x7+ +a64-x6+)
                 (a64-bcond buf +cc-ne+ (- top (here)))))
             (hex ()
               ;; x12 in hex, no leading zeros, at [x3].
               (lit "#x")
               (a64-movz buf +a64-x13+ 60 0)
               (a64-movz buf +a64-x14+ 0 0)
               (let ((top (here)) (emit (new-label)) (next (new-label)) (digit (new-label)) (store (new-label)))
                 (a64-emit buf (logior #x9AC02400 (ash +a64-x13+ 16) (ash +a64-x12+ 5) +a64-x15+)) ; LSRV x15, x12, x13
                 (a64-emit buf #x92400DEF)                                       ; AND x15, x15, #15
                 (jump emit :cbnz 0 +a64-x14+)
                 (jump emit :cbnz 0 +a64-x15+)
                 (jump next :cbnz 0 +a64-x13+)
                 (place emit)
                 (a64-movz buf +a64-x14+ 1 0)
                 (a64-cmp-imm buf +a64-x15+ 10)
                 (jump digit :bcond +cc-cc+)
                 (a64-add-imm buf +a64-x15+ +a64-x15+ 55)
                 (jump store :b)
                 (place digit)
                 (a64-add-imm buf +a64-x15+ +a64-x15+ 48)
                 (place store)
                 (a64-emit buf (logior #x38001400 (ash +a64-x3+ 5) +a64-x15+)) ; STRB w15, [x3], #1
                 (place next)
                 (a64-emit buf (logior #xF1001000 (ash +a64-x13+ 5) +a64-x13+)) ; SUBS x13, x13, #4
                 (a64-bcond buf 5 (- top (here)))))                          ; B.PL top
             (record (rd)
               (a64-load-tls-addr buf rd +a64-fault-rec-code-addr+ +a64-x17+)))
      (a64-sub-imm buf +a64-sp+ +a64-sp+ 512)
      (a64-add-imm buf +a64-x4+ +a64-sp+ 0)
      (a64-add-imm buf +a64-x3+ +a64-sp+ 0)
      (lit (format nil "~%modus: "))
      ;; what
      (let ((done (new-label)))
        (dolist (k '((#x0B0B . "stack exhausted (the control stack overflowed)")
                     (#x0F0F . "handler-frame stack exhausted")
                     (11 . "memory fault (SIGSEGV)")
                     (7 . "bus error (SIGBUS)")
                     (8 . "arithmetic fault (SIGFPE)")
                     (4 . "illegal instruction (SIGILL)")))
          (let ((next (new-label)))
            (record +a64-x16+)
            (a64-ldr-unsigned buf +a64-x12+ +a64-x16+ 0)
            (a64-movz buf +a64-x13+ (car k) 0)
            (a64-cmp-reg buf +a64-x12+ +a64-x13+)
            (jump next :bcond +cc-ne+)
            (lit (cdr k))
            (jump done :b)
            (place next)))
        (lit "hardware fault (signal ")
        (record +a64-x16+)
        (a64-ldr-unsigned buf +a64-x12+ +a64-x16+ 0)
        (dec)
        (lit ")")
        (place done))
      (lit (format nil " ~A on " where))
      ;; which thread: delta 0 is main; else the slot whose window block this
      ;; is (net/hosted-sync %THR-TLS-BLOCK: page + 0x94000 + slot*0x11000).
      (let ((worker (new-label)) (anon (new-label)) (thr-done (new-label)))
        (a64-load-thread-delta buf +a64-x12+)
        (jump worker :cbnz 0 +a64-x12+)
        (lit "the main thread")
        (jump thr-done :b)
        (place worker)
        (a64-load-real-addr buf +a64-x13+ (conv-real #x10000000))
        (a64-add-reg buf +a64-x12+ +a64-x12+ +a64-x13+ 0 0)
        (a64-load-real-addr buf +a64-x13+ (conv-real #x10000DA8))
        (a64-ldr-unsigned buf +a64-x13+ +a64-x13+ 0)
        (a64-load-imm64 buf +a64-x14+ #x94000)
        (a64-add-reg buf +a64-x13+ +a64-x13+ +a64-x14+ 0 0)
        (a64-emit buf (logior #xEB000000 (ash +a64-x13+ 16) (ash +a64-x12+ 5) +a64-x12+)) ; SUBS x12, x12, x13
        (jump anon :bcond +cc-cc+)
        (a64-load-imm64 buf +a64-x13+ #x11000)
        (a64-emit buf (logior #x9AC00800 (ash +a64-x13+ 16) (ash +a64-x12+ 5) +a64-x12+)) ; UDIV x12, x12, x13
        (a64-cmp-imm buf +a64-x12+ 16)
        (jump anon :bcond +cc-cs+)
        (lit "worker ")
        (dec)
        (jump thr-done :b)
        (place anon)
        (lit "a worker thread")
        (place thr-done))
      (lit " (tid ")
      (a64-movz buf +a64-x8+ 178 0)                     ; gettid
      (a64-svc buf 0)
      (a64-mov-reg buf +a64-x12+ +a64-x0+)
      (dec)
      (lit "): address ")
      (record +a64-x16+)
      (a64-ldr-unsigned buf +a64-x12+ +a64-x16+ 8)
      (hex)
      (lit ", pc ")
      (record +a64-x16+)
      (a64-ldr-unsigned buf +a64-x12+ +a64-x16+ 16)
      (hex)
      (lit (format nil "; ~A~%" suffix))
      (a64-movz buf +a64-x0+ 2 0)
      (a64-add-imm buf +a64-x1+ +a64-x4+ 0)
      (a64-sub-reg buf +a64-x2+ +a64-x3+ +a64-x4+ 0 0)
      (a64-movz buf +a64-x8+ 64 0)                      ; write
      (a64-svc buf 0)
      (a64-movz buf +a64-x0+ exit-code 0)
      (a64-movz buf +a64-x8+ 94 0)                      ; exit_group
      (a64-svc buf 0)
      ;; resolve
      (let ((code (a64-buffer-code buf)))
        (dolist (f fixups)
          (let* ((idx (first f))
                 (target (cdr (assoc (second f) marks)))
                 (off (- target idx)))
            (setf (aref code idx)
                  (cond ((eq (third f) :b) (logior #x14000000 (logand off #x3FFFFFF)))
                        ((eq (third f) :bcond)
                         (logior #x54000000 (ash (logand off #x7FFFF) 5) (fourth f)))
                        (t (logior #xB5000000 (ash (logand off #x7FFFF) 5) (fifth f)))))))))))

(defun a64-emit-gc-fault-check (buf)
  "Fault stub, right after A64-EMIT-FAULT-RECORD: a fault while THIS thread
   runs the collector (window word +0x5628) stops the process with a line
   saying so (A FAULT INSIDE A COLLECTION STOPS THE PROCESS).  Clobbers x17."
  (when (a64-fault-rec-p)
    (a64-load-tls-addr buf +a64-x17+ +a64-fault-rec-gc-addr+ +a64-x13+)
    (a64-ldr-unsigned buf +a64-x17+ +a64-x17+ 0)
    (let ((skip (a64-current-index buf)))
      (a64-emit buf 0)                                  ; CBZ x17, skip
      (a64-emit-fault-report buf "inside a garbage collection"
                             "the heap is half-copied and cannot be trusted; stopping."
                             +a64-fault-in-gc-exit-code+)
      (setf (aref (a64-buffer-code buf) skip)
            (logior #xB4000000 (ash (logand (- (a64-current-index buf) skip) #x7FFFF) 5) +a64-x17+)))))

(defconstant +sysreg-tpidr-el0+   #xDE82 "TPIDR_EL0: S3_3_C13_C0_2")
(defconstant +sysreg-tpidrro-el0+ #xDE83 "TPIDRRO_EL0: S3_3_C13_C0_3")

(defun a64-load-thread-delta (buf rd)
  "Xd = this thread's per-thread-window delta (0 on the main thread)."
  (if *a64-tls-tsd-offset*
      (progn (a64-mrs buf rd (if *a64-tls-tsd-tpidr* +sysreg-tpidr-el0+ +sysreg-tpidrro-el0+))
             (a64-ldr-unsigned buf rd rd *a64-tls-tsd-offset*))
      (a64-mrs buf rd +sysreg-tpidr-el0+)))

(defun a64-add-thread-delta (buf rd scratch)
  "Xd += this thread's delta, when the window is per-thread.  SCRATCH /= RD."
  (when *a64-tls-window*
    (a64-load-thread-delta buf scratch)
    (a64-add-reg buf rd rd scratch 0 0)))

(defun a64-load-tls-addr (buf rd addr scratch)
  "Per-thread-window address ADDR, for THIS thread, into Xd: A64-LOAD-CONV-ADDR
   plus the delta when threads are on (SCRATCH /= RD is clobbered then)."
  (a64-load-conv-addr buf rd addr)
  (a64-add-thread-delta buf rd scratch))

;;; SHARED-STORE GUARD — the AArch64 twin of translate-x64's (read that one
;;; first).  A worker's heap is its own region pair, which no other collector
;;; scans, so storing one of its objects into memory outside that pair leaves
;;; a pointer that goes stale at the worker's next collection.  The guard
;;; traps before such a store: it sets the window's marker word and executes
;;; UDF, a SIGILL, which the #x0520 stub recovers and %HC-FAULT-FIXUP turns
;;; into the guard's own error.  Same window words as x64 (seeded by
;;; %TLS-PREPARE-BLOCK): +0x5040 semispace A, +0x5048 B, +0x5050 size (0 = no
;;; region), +0x5058 marker, +0x5060 site.
;;;
;;; One subroutine per translation unit, emitted at its end; each store site
;;; is four instructions: value to x10, target to x11, return address to x9,
;;; B.  It returns with BR x9, so x30 is untouched and a leaf that never
;;; saved it stays correct.  It uses only x10-x15 besides x9 (no vreg lives
;;; there, see *A64-VREG-TO-PHYS*), so the store's own x16/x17 survive.  The
;;; main thread (delta 0), non-pointers and a closed threads gate
;;; (0x10000DB8) return at once.

(defconstant +a64-ssg-window-addr+ #x10005040)

(defvar *a64-ssg-label* nil
  "The current unit's guard subroutine label, made by its first guarded store
   and emitted at the unit's end.  SETQ'd, never bound: see
   *AARCH64-TRANSLATED-START-IDX* on in-image LET of specials.")

(defun a64-ssg-p ()
  "Whether stores get the shared-store guard: hosted with per-thread windows."
  (and *a64-tls-window* t))

;;; THE BARRIERS' GATES, INLINE.  The shared-store guard and the card barrier are out-of-line subroutines (one
;;; copy each: a copy per site was 1.8 MB of the image), each opening with "is this on?" -- the threads-live gate
;;; word, the card table's base -- and almost always answering no.  A store still went out and back to ask: two
;;; register moves, ADR, B, the subroutine's load and test, and BR x9 home, an indirect branch, around every heap
;;; store.  The question is now asked at the site -- the word loaded, CBZ past the call -- and the subroutine
;;; asks it again when it is on.  Three or four instructions and no branch taken when off.
(defun a64-emit-gate-skip (buf addr wide)
  "Load the gate at convention ADDR (64-bit when WIDE, else 32) into x12 and emit a CBZ x12 to be patched
   past what follows; returns the CBZ's index for A64-PATCH-GATE-SKIP.  Clobbers x12."
  (if (and (a64-pcrel-p)
           (not (and *a64-x18-base* (>= addr +a64-conv-base+) (< addr (+ +a64-conv-base+ #x1000)))))
      ;; ADRP to the gate's page, the load at its offset in the page: the ADD of A64-LOAD-REAL-ADDR folded
      ;; into the LDR (both resolvers patch the ADRP alone; the word's low 12 bits never move)
      (let ((real (conv-real addr)))
        (a64-add-fixup buf (a64-current-index buf) real :adrp-abs)
        (a64-adrp buf +a64-x12+ 0)
        (if wide
            (a64-ldr-unsigned buf +a64-x12+ +a64-x12+ (logand real #xFFF))
            (a64-ldr32-unsigned buf +a64-x12+ +a64-x12+ (logand real #xFFF))))
      (progn
        (a64-load-conv-addr buf +a64-x12+ addr)
        (if wide
            (a64-ldr-unsigned buf +a64-x12+ +a64-x12+ 0)
            (a64-ldr32-unsigned buf +a64-x12+ +a64-x12+ 0))))
  (let ((i (a64-current-index buf)))
    (a64-emit buf (logior #xB4000000 +a64-x12+))
    i))

(defun a64-patch-gate-skip (buf i)
  "Point the CBZ at I (A64-EMIT-GATE-SKIP) here."
  (setf (aref (a64-buffer-code buf) i)
        (logior #xB4000000 (ash (logand (- (a64-current-index buf) i) #x7FFFF) 5) +a64-x12+)))

(defun a64-emit-shared-store-guard (buf value target)
  "Call the guard with VALUE (a register) about to be stored into TARGET (the
   tagged object).  Clobbers x9-x15."
  (unless *a64-ssg-label* (setq *a64-ssg-label* (incf *mvm-label-counter*)))
  (a64-mov-reg buf +a64-x10+ value)
  (a64-mov-reg buf +a64-x11+ target)
  ;; the threads-live gate (0x10000DB8), asked here once the operands are in x10/x11 (either may have been
  ;; x12): single-threaded, no call.  BL, and the guard RETs: see A64-EMIT-CARD-CALL
  (let ((gate (a64-emit-gate-skip buf #x10000DB8 nil)))
    (a64-emit-call-label buf *a64-ssg-label*)
    (a64-patch-gate-skip buf gate)))

;;; ---- BULK-MOVE / BULK-FILL bodies (as/objdump on the Pi 5, 2026-10-13) ----
;;; Fixed blocks; every branch is relative and lands inside its block (each
;;; ends in the NOP its exits target).
(defparameter *a64-bulk-move-words*
  ;; x9 dst, x10 src, x11 nbytes; temps x12 x13.  memmove: forward in 16/8/1-byte
  ;; steps, or, when dst lies inside (src, src+n), backward in 8/1-byte steps.
  '(#xB400046B #xEB0A013F #x54000229 #x8B0B014C #xEB0C013F #x540001C2 #x8B0B0129
    #x8B0B014A #xF100217F #x540000A3 #xF85F8D4C #xF81F8D2C #xD100216B #x17FFFFFB
    #xB40002AB #x385FFD4C #x381FFD2C #xD100056B #x17FFFFFC #xF100417F #x540000A3
    #xA8C1354C #xA881352C #xD100416B #x17FFFFFB #xF100217F #x54000083 #xF840854C
    #xF800852C #xD100216B #xB40000AB #x3840154C #x3800152C #xD100056B #x17FFFFFC
    #xD503201F))
(defparameter *a64-bulk-fill-words-words*
  ;; x9 addr, x10 nwords, x11 the word: STP pairs, then one STR
  '(#xF100095F #x54000083 #xA8812D2B #xD100094A #x17FFFFFC #xB400004A #xF900012B
    #xD503201F))
(defparameter *a64-bulk-fill-bytes-words*
  ;; x9 addr, x10 nbytes, x11 the byte: x11 *= #x0101010101010101, 8-byte
  ;; stores, then STRB; temp x12
  '(#xB200C3EC #x9B0C7D6B #xF100215F #x54000083 #xF800852B #xD100214A #x17FFFFFC
    #xB400008A #x3800152B #xD100054A #x17FFFFFD #xD503201F))

(defun a64-bulk-elt-addr (buf rd pobj pidx bytes)
  "RD := address of element PIDX (tagged) of PObj: +7+idx*8 for word slots, +7+idx for bytes."
  (a64-add-imm buf rd pobj 7)
  (if bytes
      (a64-add-reg buf rd rd pidx 2 1)                  ; ASR #1
      (a64-add-reg buf rd rd pidx 0 2)))                ; LSL #2

(defun a64-emit-bulk-card-mark (buf pobj pidx pn)
  "After a word BULK-MOVE/BULK-FILL: mark the cards of elements [idx, idx+n)
   of POBJ (registers holding tagged object, index and count).  Nothing when
   n is 0.  Clobbers x9-x15."
  (let ((skip (incf *mvm-label-counter*)))
    (a64-cmp-imm buf pn 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-le+ 0) (a64-add-fixup buf i skip :bcond))
    (a64-bulk-elt-addr buf +a64-x10+ pobj pidx nil)          ; first element
    (a64-add-reg buf +a64-x11+ +a64-x10+ pn 0 2)             ; + n*8
    (a64-sub-imm buf +a64-x11+ +a64-x11+ 1)                  ; last byte
    (a64-emit-card-mark-range buf +a64-x10+ +a64-x11+)
    (a64-set-label buf skip)))

(defun a64-bulk-guard-pass (buf)
  "Before a word BULK-MOVE with threads live: every source word through the
   shared-store guard, against the destination object in x17 -- the per-element
   check ASET makes, done ahead of the copy.  x9 dst, x10 src, x11 nbytes are
   preserved; the guard clobbers x9-x15, so the walk runs on x16/x17 and the
   stack.  Single-threaded (the gate word is 0) it is one load and a branch."
  (a64-load-conv-addr buf +a64-x12+ #x10000DB8)
  (a64-ldr32-unsigned buf +a64-x12+ +a64-x12+ 0)
  (let ((skip (a64-current-index buf)))
    (a64-emit buf (logior #xB4000000 +a64-x12+))         ; CBZ x12, skip (patched)
    (a64-stp-pre buf +a64-x9+ +a64-x10+ +a64-sp+ -32)     ; [sp]=dst [sp+8]=src
    (a64-stp-offset buf +a64-x11+ +a64-x17+ +a64-sp+ 16)  ; [sp+16]=n [sp+24]=target
    (a64-mov-reg buf +a64-x16+ +a64-x10+)                ; cursor
    (a64-add-reg buf +a64-x17+ +a64-x10+ +a64-x11+ 0 0)  ; end
    (let ((top (a64-current-index buf)))
      (a64-cmp-reg buf +a64-x16+ +a64-x17+)
      (let ((exit (a64-current-index buf)))
        (a64-emit buf (logior #x54000000 +cc-cs+))        ; B.HS done (patched)
        (a64-ldr-unsigned buf +a64-x13+ +a64-x16+ 0)      ; the value
        (a64-ldr-unsigned buf +a64-x14+ +a64-sp+ 24)      ; the target
        (a64-emit-shared-store-guard buf +a64-x13+ +a64-x14+)
        (a64-add-imm buf +a64-x16+ +a64-x16+ 8)
        (a64-emit buf (logior #x14000000 (logand (- top (a64-current-index buf)) #x3FFFFFF)))
        (setf (aref (a64-buffer-code buf) exit)
              (logior #x54000000 (ash (logand (- (a64-current-index buf) exit) #x7FFFF) 5) +cc-cs+))))
    (a64-ldp-offset buf +a64-x11+ +a64-x17+ +a64-sp+ 16)
    (a64-ldp-post buf +a64-x9+ +a64-x10+ +a64-sp+ 32)
    (setf (aref (a64-buffer-code buf) skip)
          (logior #xB4000000 (ash (logand (- (a64-current-index buf) skip) #x7FFFF) 5) +a64-x12+))))

;;; Plain top-level functions and explicit calls, on purpose: this file is
;;; also compiled IN-IMAGE for the runtime JIT, and a first version built from
;;; FLET closures (one pushing onto its parent's variable) and a MACROLET that
;;; expanded into another made guarded pages fail to translate there --
;;; TYPE-ERROR, and 32 more runtime modules left to the interpreter, among
;;; them the SB-THREAD shim, whose interpreted SETJMPs under the runtime lock
;;; then tripped the guard itself.

(defun a64-ssg-untag (buf reg)
  "Clear the tag nibble of REG in place."
  (a64-lsr-imm buf reg reg 4)
  (a64-lsl-imm buf reg reg 4))

(defun a64-ssg-in-base (buf reg base)
  "Flags for: unsigned (REG - BASE) < the size in x15.  Clobbers x12."
  (a64-sub-reg buf +a64-x12+ reg base 0 0)
  (a64-cmp-reg buf +a64-x12+ +a64-x15+))

(defun a64-ssg-window (buf rd scratch)
  "Xd = this thread's guard words (+0x5040)."
  (a64-load-thread-delta buf scratch)
  (a64-load-conv-addr buf rd +a64-ssg-window-addr+)
  (a64-add-reg buf rd rd scratch 0 0))

(defun a64-ssg-branch-here (buf idx)
  "Point the CBZ / B.cond at IDX (imm19 still 0) at the current position."
  (setf (aref (a64-buffer-code buf) idx)
        (logior (aref (a64-buffer-code buf) idx)
                (ash (logand (- (a64-current-index buf) idx) #x7FFFF) 5))))

(defun a64-emit-shared-store-guard-sub (buf label)
  "The guard: x10 = value, x11 = target, entered by BL (x30 the return; copied to x9, which a refusal
   records as the site).  Traps if the
   value is a heap object in this thread's region pair and the target is not."
  (let ((rets nil) (vmine 0))
    (a64-set-label buf label)
    (a64-mov-reg buf +a64-x9+ +a64-x30+)                ; the site, for a refusal (entered by BL)
    ;; The threads gate: closed in every single-threaded process.
    (a64-load-conv-addr buf +a64-x12+ #x10000DB8)
    (a64-ldr32-unsigned buf +a64-x12+ +a64-x12+ 0)
    (setq rets (cons (a64-current-index buf) rets))
    (a64-emit buf (logior #xB4000000 +a64-x12+))        ; CBZ x12, ret
    ;; A heap object: (logand value 5) = 1.
    (a64-movz buf +a64-x12+ 5 0)
    (a64-and-reg buf +a64-x12+ +a64-x10+ +a64-x12+)
    (a64-cmp-imm buf +a64-x12+ 1)
    (setq rets (cons (a64-current-index buf) rets))
    (a64-emit buf (logior #x54000000 #b0001))           ; B.NE ret
    ;; A worker: its delta is its self slot, 0 on main.
    (a64-load-thread-delta buf +a64-x12+)
    (setq rets (cons (a64-current-index buf) rets))
    (a64-emit buf (logior #xB4000000 +a64-x12+))        ; CBZ x12, ret
    (a64-ssg-window buf +a64-x12+ +a64-x13+)
    (a64-ldp-offset buf +a64-x13+ +a64-x14+ +a64-x12+ 0)    ; A, B
    (a64-ldr-unsigned buf +a64-x15+ +a64-x12+ 16)           ; size
    ;; The value in A or B, else nothing to guard.
    (a64-ssg-untag buf +a64-x10+)
    (a64-ssg-in-base buf +a64-x10+ +a64-x13+)
    (setq vmine (a64-current-index buf))
    (a64-emit buf (logior #x54000000 #b0011))           ; B.LO vmine
    (a64-ssg-in-base buf +a64-x10+ +a64-x14+)
    (setq rets (cons (a64-current-index buf) rets))
    (a64-emit buf (logior #x54000000 #b0010))           ; B.HS ret
    (a64-ssg-branch-here buf vmine)
    ;; The target in A or B: a local store, fine.
    (a64-ssg-untag buf +a64-x11+)
    (a64-ssg-in-base buf +a64-x11+ +a64-x13+)
    (setq rets (cons (a64-current-index buf) rets))
    (a64-emit buf (logior #x54000000 #b0011))           ; B.LO ret
    (a64-ssg-in-base buf +a64-x11+ +a64-x14+)
    (setq rets (cons (a64-current-index buf) rets))
    (a64-emit buf (logior #x54000000 #b0011))           ; B.LO ret
    ;; Refused: the site (the return address), the marker, then trap.
    (a64-ssg-window buf +a64-x12+ +a64-x13+)
    (a64-str-unsigned buf +a64-x9+ +a64-x12+ 32)        ; +0x5060
    (a64-movz buf +a64-x13+ 1 0)
    (a64-str-unsigned buf +a64-x13+ +a64-x12+ 24)       ; +0x5058
    (a64-emit buf #x00000000)                           ; UDF #0
    (dolist (idx rets) (a64-ssg-branch-here buf idx))
    (a64-emit buf #xD65F03C0)))                         ; RET

;;; CARD-MARKING WRITE BARRIER (generational GC stage 2, docs/generational-gc.md).
;;; After a heap store, the card (512 bytes) holding the stored-to slot is
;;; marked DIRTY (byte 0) so a minor collection scans only dirty cards of the
;;; old space instead of all of it.  The table covers [area, area+512*ncards),
;;; the semispace that holds the old space; a slot outside it marks nothing.
;;; Four words, RAW (never scanned): +0 card bytes (0 = no table, the barrier
;;; and the collector's card scan are off), +8 area base, +16 ncards, +24 the
;;; crossing table (u32 per card: (object covering the card's first byte -
;;; area) >> 4), all written by GC-TENURE.  Same out-of-line shape as the
;;; shared-store guard: a site is x10/x11 = first/last byte stored, ADR x9, B;
;;; the subroutine uses x9-x15 only.  Raw (setf mem-ref) stores are NOT
;;; covered; %GC-CARD-AUDIT is the check that nothing relies on them.
(defconstant +gc-card-base-addr+ #x10000CE0)

(defvar *a64-card-barrier* t
  "Whether heap stores call the card-marking barrier.  Correct while the
   table is off (one load and a branch per store), so it is on everywhere.")

(defvar *a64-card-label* nil
  "The barrier subroutine's labels (see A64-CARD-LABELS).  Per unit for a
   runtime (JIT) translation; ONE set for the whole image when translating
   into the shared image buffer, whose branch fixups resolve across units --
   one copy per function was 1.8 MB of a 57 MB image.  SETQ'd, never bound
   (see *A64-SSG-LABEL*).")

(defvar *a64-card-image-label* nil
  "The image-wide barrier labels, and whether that copy is emitted yet:
   (LABELS . EMITTED-P).  Reset by each image build.")

(defun a64-card-new-labels ()
  "A vector: [0] the x10 entry, [1] the x10..x11 range entry, then per
   register R: [2+2R] `x10 := R', [3+2R] `x10..x11 := R..R+263'."
  (let ((v (make-array 66)))
    (dotimes (i 66) (setf (aref v i) (incf *mvm-label-counter*)))
    v))

(defun a64-card-labels ()
  (cond (*a64-card-label*)
        ((and *aarch64-translate-into-buf* (not *aarch64-jit-mode*))
         (unless *a64-card-image-label*
           (setq *a64-card-image-label* (cons (a64-card-new-labels) nil)))
         (setq *a64-card-label* (car *a64-card-image-label*)))
        (t (setq *a64-card-label* (a64-card-new-labels)))))

(defun a64-card-reg-entry-p (r)
  "Registers with their own barrier entries: everything but the barrier's own
   scratch x9-x15, x18 (the convention base) and sp/xzr."
  (and (<= 0 r 30) (not (<= +a64-x9+ r +a64-x15+)) (/= r 18)))

(defun a64-emit-card-call (buf label)
  "BL LABEL; the barrier RETs.  It was ADR x9, <return>; B LABEL, and the barrier came home with BR x9: ONE
   indirect branch shared by every store in the image, whose target the predictor could not keep -- on a
   store-heavy loop the barrier, off and doing nothing else, was a fifth of the time (ctak) and more
   (bitvectors).  BL / RET goes through the return-address stack, which is always right.  x30 is free in a
   body: every translated function saves it in its prologue (these calls come only from translated code)."
  (a64-emit-call-label buf label))

(defun a64-emit-card-mark-range (buf first last)
  "Mark the cards of the bytes FIRST..LAST (registers, inclusive) dirty.
   Clobbers x9-x15.  FIRST/LAST may be x10/x11 themselves."
  (let ((labels (a64-card-labels)))
    (unless (= first +a64-x10+) (a64-mov-reg buf +a64-x10+ first))
    (unless (= last +a64-x11+) (a64-mov-reg buf +a64-x11+ last))
    (let ((gate (a64-emit-gate-skip buf +gc-card-base-addr+ t)))
      (a64-emit-card-call buf (aref labels 1))
      (a64-patch-gate-skip buf gate))))

(defun a64-emit-card-mark (buf addr offset)
  "Mark the card of the slot at ADDR+OFFSET (ADDR a register; a tagged object
   is fine, the tag never crosses a card).  TWO instructions for the common
   shapes -- a per-register entry does the move -- and an offset up to 255
   marks the one or two cards the slot can be in (over-marking only costs a
   card scan).  Clobbers x9-x15."
  (when *a64-card-barrier*
    (let ((labels (a64-card-labels)) (gate nil))
      ;; the card table's base (0 = no table), asked here: no table, no call.  A register entry's ADDR is never
      ;; x9-x15 (A64-CARD-REG-ENTRY-P), so the gate's x12 cannot be it; any other ADDR is in x10 first.
      (cond ((and (= offset 0) (a64-card-reg-entry-p addr))
             (setq gate (a64-emit-gate-skip buf +gc-card-base-addr+ t))
             (a64-emit-card-call buf (aref labels (+ 2 (* 2 addr)))))
            ((and (<= 0 offset 255) (a64-card-reg-entry-p addr))
             (setq gate (a64-emit-gate-skip buf +gc-card-base-addr+ t))
             (a64-emit-card-call buf (aref labels (+ 3 (* 2 addr)))))
            (t
             (if (> offset 0)
                 (a64-add-imm buf +a64-x10+ addr offset)
                 (a64-mov-reg buf +a64-x10+ addr))
             (setq gate (a64-emit-gate-skip buf +gc-card-base-addr+ t))
             (a64-emit-card-call buf (aref labels 0))))
      (a64-patch-gate-skip buf gate))))

(defun a64-emit-card-mark-sub (buf labels)
  "The barrier (see A64-CARD-NEW-LABELS for its entries).  Entered by BL (an entry B's on), returns RET."
  (let ((ret (incf *mvm-label-counter*))
        (inrange (incf *mvm-label-counter*))
        (loop-l (incf *mvm-label-counter*)))
    (dotimes (r 31)
      (when (a64-card-reg-entry-p r)
        (a64-set-label buf (aref labels (+ 2 (* 2 r))))
        (a64-mov-reg buf +a64-x10+ r)
        (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i (aref labels 0) :b))
        (a64-set-label buf (aref labels (+ 3 (* 2 r))))
        (a64-add-imm buf +a64-x11+ r 263)
        (a64-mov-reg buf +a64-x10+ r)
        (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i (aref labels 1) :b))))
    (a64-set-label buf (aref labels 0))
    (a64-mov-reg buf +a64-x11+ +a64-x10+)
    (a64-set-label buf (aref labels 1))
    (a64-load-conv-addr buf +a64-x12+ +gc-card-base-addr+)
    (a64-ldp-offset buf +a64-x13+ +a64-x14+ +a64-x12+ 0)   ; card bytes, area
    (a64-cmp-imm buf +a64-x13+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i ret :bcond))
    (a64-ldr-unsigned buf +a64-x15+ +a64-x12+ 16)          ; ncards
    (a64-sub-reg buf +a64-x10+ +a64-x10+ +a64-x14+ 0 0)
    (a64-lsr-imm buf +a64-x10+ +a64-x10+ 9)                ; first card
    (a64-cmp-reg buf +a64-x10+ +a64-x15+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i ret :bcond))
    (a64-sub-reg buf +a64-x11+ +a64-x11+ +a64-x14+ 0 0)
    (a64-lsr-imm buf +a64-x11+ +a64-x11+ 9)                ; last card
    (a64-cmp-reg buf +a64-x11+ +a64-x15+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i inrange :bcond))
    (a64-sub-imm buf +a64-x11+ +a64-x15+ 1)
    (a64-set-label buf inrange)
    (a64-set-label buf loop-l)
    (a64-add-reg buf +a64-x12+ +a64-x13+ +a64-x10+ 0 0)
    (a64-strb buf +a64-xzr+ +a64-x12+)                     ; dirty
    (a64-add-imm buf +a64-x10+ +a64-x10+ 1)
    (a64-cmp-reg buf +a64-x10+ +a64-x11+)
    (let ((i (a64-current-index buf))) (a64-bcond buf #x9 0) (a64-add-fixup buf i loop-l :bcond)) ; LS
    (a64-set-label buf ret)
    (a64-emit buf #xD65F03C0)))                         ; RET (entered by BL)

(defconstant +a64-darwin-sys-set-thread-delta+ 1000
  "Pseudo-syscall number the Darwin host shim answers by storing x0 in the
   reserved pthread key (vessel's host/macos/modus-shim.c).  Past every Linux number.")

(defun a64-emit-set-thread-delta (buf)
  "This thread's per-thread-window delta := x0 (raw).  Clobbers x0 and x8."
  (cond
    ((and *a64-tls-tsd-offset* *a64-tls-tsd-tpidr*)
     (a64-mrs buf +a64-x8+ +sysreg-tpidr-el0+)
     (a64-str-unsigned buf +a64-x0+ +a64-x8+ *a64-tls-tsd-offset*))
    (*a64-tls-tsd-offset*
     (a64-movz buf +a64-x8+ +a64-darwin-sys-set-thread-delta+ 0)
     (a64-svc buf 0))
    (t (a64-msr-sysreg buf +sysreg-tpidr-el0+ +a64-x0+))))

(defconstant +a64-stw-flag-addr+ #x10000FC8
  "The region-0 stop-the-world flag: 0, or the collecting thread's token.
   See STOP-THE-WORLD FOR REGION 0.")

(defconstant +a64-percpu-ptr-addr+ #x1000FFE8
  "Per-thread window slot holding the per-CPU block's address: AArch64's GS
   base.  0 until %HA-PERCPU-INIT-CPU stores one, like a fresh GS.")

;;; HEAP EXHAUSTED.  The native collector copied without checking that to-space
;;; had room, so a live set larger than one semispace copied straight past its
;;; end -- into the from-space it was still reading, or into the runtime
;;; metadata at 0x10000000 -- and the machine wedged with nothing on the
;;; console (a 60 MB live set on the Zero's 56 MB semispaces).  Now every copy
;;; first checks free_ptr + size <= to_start + space_size; a collection that
;;; cannot fit says so and stops.  It cannot recover: half the live set is
;;; already forwarded.
(defun emit-aarch64-gc-room-check (buf size-reg full-label)
  "Branch to FULL-LABEL unless SIZE-REG more bytes fit in to-space.  Clobbers
   x16/x17 (copy_object scratch, not yet live where this is emitted)."
  (a64-add-reg buf +a64-x16+ +a64-x21+ size-reg 0 0)   ; free_ptr + size
  (a64-add-reg buf +a64-x17+ +a64-x22+ +a64-x25+ 0 0)  ; to_end = to_start + space_size
  (a64-cmp-reg buf +a64-x16+ +a64-x17+)
  (let ((i (a64-current-index buf))) (a64-bcond buf #x8 0) (a64-add-fixup buf i full-label :bcond))) ; HI

(defun a64-exhausted-put-x16 (buf)
  "The character in w16, to stderr (hosted) or the serial port.  A DEFUN, not an FLET in its
   caller: this file is baked into the image for the in-image JIT, which compiles every module's
   GC stub with it."
  (if *aarch64-linux-mode*
      (progn (a64-load-conv-addr buf +a64-x17+ #x100001F0)
             (a64-emit buf (logior #x39000000 (ash 17 5) 16))  ; strb w16,[x17]
             (a64-load-imm64 buf +a64-x0+ 2)
             (a64-mov-reg buf +a64-x1+ +a64-x17+)
             (a64-load-imm64 buf +a64-x2+ 1)
             (a64-load-imm64 buf +a64-x8+ 64)                  ; write
             (a64-svc buf 0))
      (progn (a64-load-imm64 buf +a64-x17+ *aarch64-serial-base*)
             (when *aarch64-serial-tx-poll*
               (destructuring-bind (offset bit polarity) *aarch64-serial-tx-poll*
                 (a64-ldr-width buf +a64-x15+ +a64-x17+ offset 2)
                 (a64-emit buf (logior (ash (ecase polarity (:tbz #b00110110) (:tbnz #b00110111)) 24)
                                       (ash bit 19) (ash (logand -1 #x3FFF) 5) +a64-x15+))))
             (a64-str-width buf +a64-x16+ +a64-x17+ 0 *aarch64-serial-width*))))

(defun a64-exhausted-put-string (buf str)
  (loop for ch across str
        do (a64-movz buf +a64-x16+ (char-code ch) 0)
           (a64-exhausted-put-x16 buf)))

(defun a64-exhausted-put-hex (buf reg)
  "Eight hex digits of the low 32 bits of REG, through w16: x16 = (REG << (32+4k)) >> 60,
   then to ASCII.  REG must not be one A64-EXHAUSTED-PUT-X16 clobbers (x0-x2, x8, x15, x16,
   x17)."
  (dotimes (k 8)
    (let ((digit (incf *mvm-label-counter*)))
      (a64-lsl-imm buf +a64-x16+ reg (+ 32 (* 4 k)))
      (a64-lsr-imm buf +a64-x16+ +a64-x16+ 60)
      (a64-add-imm buf +a64-x16+ +a64-x16+ 48)                          ; '0'..
      (a64-cmp-imm buf +a64-x16+ 58)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i digit :bcond)) ; < ':' : a digit
      (a64-add-imm buf +a64-x16+ +a64-x16+ 39)                          ; 'a'..'f'
      (a64-set-label buf digit)
      (a64-exhausted-put-x16 buf))))

(defun emit-aarch64-gc-exhausted (buf)
  "Print GC: HEAP EXHAUSTED and stop: exit_group(137) hosted, WFE forever on
   bare metal.  Reached from COPY_OBJECT's room check (EMIT-AARCH64-GC-ROOM-CHECK):
   x21 is to-space's free pointer, x22 its start, x15 the size that did not fit and
   x25 the semispace's size.  The message says all three, in hex:

     GC: HEAP EXHAUSTED (0x14f2c010 bytes copied, then 0x00001010 more,
                         > one semispace of 0x157fe000 bytes)

   The semispace NAMES THE HEAP -- with threads, which region ran out is the first
   question (a phone's 16 MB and 64 MB worker regions, region 0's young space).  The
   copied amount is what this collection found live before it stopped, so a live set
   the size of the whole semispace reads as one, and a single object too large for
   a small worker heap reads as that.  The first version printed the semispace
   alone, and its live data > one semispace, over 40 MB of a program's own arrays,
   sent a session looking for a collector bug when ~300 MB of world was live."
  ;; x14 = the size (the bare-metal put clobbers x15), x13 = copied = free - to_start
  (a64-mov-reg buf +a64-x14+ +a64-x15+)
  (a64-sub-reg buf +a64-x13+ +a64-x21+ +a64-x22+ 0 0)
  (a64-exhausted-put-string buf (format nil "~%GC: HEAP EXHAUSTED (0x"))
  (a64-exhausted-put-hex buf +a64-x13+)
  (a64-exhausted-put-string buf " bytes copied, then 0x")
  (a64-exhausted-put-hex buf +a64-x14+)
  (a64-exhausted-put-string buf " more, > one semispace of 0x")
  (a64-exhausted-put-hex buf +a64-x25+)
  (a64-exhausted-put-string buf (format nil " bytes)~%"))
  (if *aarch64-linux-mode*
      (progn (a64-load-imm64 buf +a64-x0+ 137)
             (a64-load-imm64 buf +a64-x8+ 94)                             ; exit_group
             (a64-svc buf 0))
      (let ((top (a64-current-index buf)))
        (a64-wfe buf)
        (a64-b buf (- top (a64-current-index buf))))))

(defun a64-gc-stat-addr (addr)
  "Where one of the aarch64-only words at 0x10000F20..0x10000F58 (the GC pause
   statistics and the JIT arena bump) lives in THIS image.  With threads they
   move to 0x1000FF00..0x1000FF38: 0x10000F08 + 8*cpu is the per-CPU
   active-region table (sixteen cells to 0x10000F88), and these words are CPU
   3..10's cells.  mvm/gc.lisp and lib/save-image.lisp follow the same switch
   through (%LAYOUT-IF :A64-THREADS ...)."
  (if *a64-tls-window* (+ #x1000FF00 (- addr #x10000F20)) addr))

(defun a64-load-percpu-base (buf rd scratch)
  "Xd = the per-CPU block.  Bare metal: TPIDR_EL1.  Hosted with threads: the
   window slot +A64-PERCPU-PTR-ADDR+ (EL0 cannot read TPIDR_EL1)."
  (if *a64-tls-window*
      (progn (a64-load-tls-addr buf rd +a64-percpu-ptr-addr+ scratch)
             (a64-ldr-unsigned buf rd rd 0))
      (a64-mrs buf rd +sysreg-tpidr-el1+)))

;;; JIT exec-page region for BARE METAL (#x0531 %MMAP-EXEC-PAGE bump allocator).
;;;
;;; DEFUNS, not defvars, and that is load-bearing: this file is BAKED INTO the
;;; image for the in-image JIT, and a defvar initform does not run there
;;; (MVM Active Limitation #7) — the reader would get NIL and hand it to
;;; a64-load-imm64.  That exact shape is #226 and #282.  A defun always works
;;; in both places, and a platform override is just a later defun
;;; (last-defun-wins).
;;;
;;; Defaults are the Raspberry Pi values.  QEMU virt CANNOT use them: under
;;; boot-aarch64's fixpoint tables L2[128..511] map VA 0x10000000-0x3FFFFFFF as
;;; identity DEVICE memory (PCI MMIO), so JIT pages written at 0x14000000 would
;;; land in unbacked MMIO and %jit-call would branch into zeros.  (The Pi's arena
;;; moved to 0x09000000 when its heap went above the runtime block -- boot-rpi-cl.lisp.)  The virt build
;;; overrides these with a real DRAM window.
(declaim (overridable %jit-exec-bump))
(defun %jit-exec-bump () #x08FFFFF0)
(declaim (overridable %jit-exec-lo))
(defun %jit-exec-lo   () #x09000000)
(declaim (overridable %jit-exec-hi))
(defun %jit-exec-hi   () #x0D000000)

(defconstant +sysreg-cntpct-el0+ #xDF01 "CNTPCT_EL0: S3_3_C14_C0_1")
;; MRS sysreg field = op0[1:0]<<14 | op1<<11 | CRn<<7 | CRm<<3 | op2.
;; CNTFRQ_EL0 is S3_3_C14_C0_0, i.e. CNTPCT's encoding with op2=0.
(defconstant +sysreg-cntfrq-el0+ #xDF00 "CNTFRQ_EL0: S3_3_C14_C0_0")
;; CNTVCT_EL0 (S3_3_C14_C0_2) is the VIRTUAL counter.  Prefer it over CNTPCT:
;; Linux/arm64 leaves CNTKCTL_EL1.EL0PCTEN clear, so reading the PHYSICAL
;; counter from EL0 traps — measured on a Pi 5, `mrs x, cntpct_el0` SIGILLs
;; while `mrs x, cntvct_el0` returns a live count and CNTFRQ_EL0 reads fine.
;; CNTVCT is readable at EL1 too, so one register serves hosted AND bare metal.
(defconstant +sysreg-cntvct-el0+ #xDF02 "CNTVCT_EL0: S3_3_C14_C0_2")

;;; --- Atomic exchange (LDXR/STXR pair) ---
;;; LDXR Xt, [Xn]: size|001000|0|1|0|Rs(11111)|0|Rt2(11111)|Rn|Rt
;;; STXR Ws, Xt, [Xn]: size|001000|0|0|0|Rs|0|Rt2(11111)|Rn|Rt
;;; 64-bit: size=11

(defun a64-ldxr (buf rt rn)
  "LDXR Xt, [Xn]  (load exclusive register)"
  (a64-emit buf (logior #xC85F7C00
                        (ash rn 5)
                        rt)))

(defun a64-stxr (buf rs rt rn)
  "STXR Ws, Xt, [Xn]  (store exclusive register, Rs=status)"
  (a64-emit buf (logior #xC8007C00
                        (ash rs 16)
                        (ash rn 5)
                        rt)))

;;; --- CSET (conditional set) ---
;;; CSET Xd, cond  →  CSINC Xd, XZR, XZR, invert(cond)
;;; CSINC encoding: sf|op|S|11010100|Rm(5)|cond(4)|0|o2|Rn(5)|Rd(5)
;;; For CSINC: sf=1, op=0, S=0, o2=1
;;; Rm=XZR(31), Rn=XZR(31), cond is inverted for CSET alias

(defun a64-cset (buf rd cond)
  "CSET Xd, cond  →  CSINC Xd, XZR, XZR, invert(cond)"
  (let ((inv-cond (logxor cond 1)))
    (a64-emit buf (logior (ash 1 31)              ; sf=1
                          (ash 0 30)              ; op=0
                          (ash 0 29)              ; S=0
                          (ash #b11010100 21)     ; CSINC fixed bits
                          (ash +a64-xzr+ 16)     ; Rm = XZR
                          (ash inv-cond 12)       ; cond (inverted)
                          (ash 0 11)              ; bit 11 = 0
                          (ash 1 10)              ; o2=1 (CSINC)
                          (ash +a64-xzr+ 5)      ; Rn = XZR
                          rd))))

;;; ============================================================
;;; Spill Slot Helpers
;;; ============================================================
;;;
;;; Spilled virtual registers (V9-V15) live in the stack frame.
;;; The frame layout (set up in prologue):
;;;   [FP+8]  = saved LR
;;;   [FP]    = saved FP
;;;   [FP-8]  = spill slot 0 (V9)
;;;   [FP-16] = spill slot 1 (V10)
;;;   ... etc
;;;
;;; For 7 spill slots (V9-V15) we need 56 bytes.

(defconstant +a64-spill-base-offset+ -8
  "Offset from FP to the first spill slot.")

(defconstant +a64-frame-slot-base+ -64
  "FP-relative offset for frame slot 0 (local variables via obj-ref VFP).
   Frame slots grow downward: slot N is at FP + frame-slot-base + N*(-8).
   This is below all spill slots (which end at FP-56) to avoid overlap.")

(defconstant +a64-locals-frame-size+ 1024
  "Extra stack allocation below FP for spill slots (56 bytes) and
   frame slots. 1024 bytes provides ~120 frame slots for local variables,
   sufficient for deeply nested crypto functions like fe-mul (~80 slots).")

;;; --- Frame addressing: x29 points at the BOTTOM of the locals region ---
;;;
;;; Historically x29 was the top of the frame and every local lived at a
;;; NEGATIVE offset from it, which forces LDUR/STUR (unscaled, signed imm9,
;;; reach +/-256) and therefore costs a second instruction — an address
;;; materialised into x16 — for every slot past the 24th.
;;;
;;; The prologue now sets x29 AFTER carving the locals region, so x29 sits
;;; +A64-FP-BIAS+ bytes lower and every local is at a POSITIVE offset, in
;;; reach of LDR/STR's unsigned imm12 (scaled by 8 => 32 KB).  The memory
;;; layout is BYTE-IDENTICAL to before: only the value of the base register
;;; changed.  That is deliberate — the GC's conservative stack scan, the
;;; SETJMP jmpbuf, SAVE-CTX/RESTORE-CTX and the overflow-argument area all
;;; describe the same words they always did.
(defvar *a64-locals-bytes* +a64-locals-frame-size+
  "Locals region (spills + frame slots) of the function being translated, set
   by its FRAME-ENTER.  x29 sits this many bytes below the frame top, so it is
   the bias every frame offset is converted with.")

(defvar *a64-no-frame-records*)        ; unbound = records on (see A64-FRAME-RECORDS-P)

(defun a64-frame-records-p ()
  "Give every frame a standard AArch64 FRAME RECORD at x29: [x29] = the caller's
   x29, [x29+8] = the return address.  x29 is modus's locals base (the bottom of
   the locals region, see above), so without this nothing at [x29] is a record
   and no unwinder can walk a modus stack: perf's call graphs came back 96%
   [unknown].  The record lives in 16 extra bytes BELOW every frame slot (slots
   are addressed from the frame top, so none of them moves), and costs a MOV and
   an STP per call.  Every frame's record points at its caller's, so the chain
   is exactly what perf, gdb and a stack-walking sampler expect.

   A FUNCTION, not a defvar: this file is baked into the image for the runtime
   JIT, where a defvar's initform never runs (Limitation 7) and a T default
   would read NIL -- every JIT-compiled frame would break the chain.  On by
   default everywhere; a host build with MODUS_A64_NO_FRAME_RECORDS=1 binds
   *A64-NO-FRAME-RECORDS* to compare against."
  (not (boundp '*a64-no-frame-records*)))

;; MODUS_A64_NO_FRAME_RECORDS=1 is read in lib/load-mvm.lisp (host-only): this
;; file is image source too, and a toplevel POSIX-GETENV here became an
;; unresolved call in every image that bakes the JIT.

(defun a64-locals-bytes (slots)
  "Locals region for SLOTS frame slots: slot N is at top-64-8N.  64+8*SLOTS is
   16-aligned since SLOTS is a multiple of 8.  Plus 16 for the frame record at
   the bottom.  128 slots, sized or not, get all 128: the unsized frame's old
   1024 bytes held slots 0..120 only, and a sized one of 121..128 slots (the
   same number here) had its last slots in the frame record and below SP."
  (+ 64 (* 8 slots)
     (if (a64-frame-records-p) 16 0)))

(defun a64-fp-off (top-relative-offset)
  "Convert a (negative) frame-top-relative offset to an x29-relative one."
  (+ top-relative-offset *a64-locals-bytes*))

(defun a64-fp-scaled-p (off)
  "Can OFF be encoded directly in LDR/STR Xt, [x29, #imm12]?"
  (and (>= off 0) (<= off 32760) (zerop (mod off 8))))

(defun a64-fp-addr (buf rd off)
  "Materialise x29 + OFF into RD for offsets outside the scaled imm12 form."
  (if (>= off 0)
      (a64-add-imm buf rd +a64-x29+ off)
      (a64-sub-imm buf rd +a64-x29+ (- off))))

(defun a64-fp-load (buf rt off)
  "Load [x29 + OFF] into RT, one instruction whenever the offset encodes."
  (if (a64-fp-scaled-p off)
      (a64-ldr-unsigned buf rt +a64-x29+ off)
      (progn (a64-fp-addr buf +a64-x16+ off)
             (a64-ldur buf rt +a64-x16+ 0))))

(defun a64-fp-store (buf rt off &optional (scratch +a64-x16+))
  "Store RT into [x29 + OFF], one instruction whenever the offset encodes."
  (if (a64-fp-scaled-p off)
      (a64-str-unsigned buf rt +a64-x29+ off)
      (progn (a64-fp-addr buf scratch off)
             (a64-stur buf rt scratch 0))))

;;; --- Block-local frame-slot -> vreg cache ---
;;;
;;; The compiler re-reads a local from its frame slot at every use: on the
;;; decoder's hot path 38 of 47 frame loads re-read a slot that was already
;;; loaded or stored earlier in the SAME basic block.  This tracks which frame
;;; slots are currently live in a virtual register so a redundant OBJ-REF can
;;; be dropped entirely (the value is already in the destination) or demoted
;;; from a load to a register move.
;;;
;;; The cache is PURELY BLOCK-LOCAL and invalidation is deliberately blunt:
;;; only opcodes on *A64-SLOT-CACHE-SAFE-OPS* -- each audited to write exactly
;;; one vreg (operand 0) and to emit no branch, label or call (ARRAY-LEN's two
;;; are A64-SET-LOCAL-LABELs: both paths rejoin) -- keep it alive,
;;; and everything else, plus every label, prologue and epilogue, drops the
;;; whole thing.  Entries name VREGS, never scratch registers, so a value the
;;; translator parked in x16/x17 is never claimed to survive.
(defparameter *a64-slot-cache* nil
  "Alist (frame-slot-index . PHYSICAL-REGISTER) valid within the current
   basic block.  Keyed on the PHYSICAL register, never on the vreg: the vreg
   file is not injective.  +VREG-VR+ (16) and +VREG-V0+ (0) are BOTH x0, so a
   vreg-keyed cache believes `MOV VR, Vx' -- the move in front of every
   return -- leaves V0 alone, and hands the next reader of a slot cached in
   V0 the returned value instead.  Physical keys cannot express that mistake.")
(defparameter *a64-slot-cache-on* t
  "NIL disables the block-local frame-slot cache (rollback knob).")
(defparameter *a64-slot-cache-free* 0)
(defparameter *a64-slot-cache-mov* 0)

(defun a64-slot-cache-flush () (setf *a64-slot-cache* nil))

(defun a64-slot-cache-drop (slot phys)
  "Drop every entry naming SLOT or PHYS (either may be NIL = don't match)."
  (let ((keep nil))
    (dolist (e *a64-slot-cache*)
      (unless (or (and slot (eql (car e) slot))
                  (and phys (eql (cdr e) phys)))
        (push e keep)))
    (setf *a64-slot-cache* keep)))

(defun a64-slot-cache-kill-vreg (vreg)
  "Invalidate whatever VREG's destination write clobbers.  A write to the
   frame pointer moves every slot, so that drops the lot."
  (when *a64-slot-cache*
    (if (or (eql vreg +vreg-vfp+) (eql vreg +vreg-vsp+))
        (a64-slot-cache-flush)
        (let ((p (a64-phys-reg vreg)))
          (when p (a64-slot-cache-drop nil p))))))

(defun a64-slot-cache-get (slot)
  (and *a64-slot-cache-on* (cdr (assoc slot *a64-slot-cache*))))

(defun a64-slot-cache-put (slot vreg)
  "Record that VREG's physical register holds frame slot SLOT.  A spilled
   vreg lives in memory, not a register, so it is not recorded."
  (when *a64-slot-cache-on*
    (let ((p (a64-phys-reg vreg)))
      ;; V0-V13 and VR are ordinary value registers.  VA/VL/VN/VSP/VFP are
      ;; machine state, never a copy of a frame slot.
      (when (and p (<= vreg +vreg-vr+))
        (a64-slot-cache-drop slot p)
        (push (cons slot p) *a64-slot-cache*)))))

(defparameter *a64-slot-cache-safe-ops*
  (list +op-mov+ +op-li+ +op-li-const+ +op-li-addr+ +op-li-taddr+
        +op-add+ +op-sub+ +op-adds+ +op-subs+
        +op-and+ +op-or+ +op-xor+
        +op-add-imm+ +op-and-imm+ +op-or-imm+ +op-xor-imm+
        +op-shl+ +op-shr+ +op-sar+ +op-shlv+ +op-sarv+ +op-ldb+
        +op-car+ +op-cdr+ +op-obj-tag+ +op-array-len+
        +op-pop+ +op-obj-ref+ +op-obj-set+)
  "Opcodes whose aarch64 arm writes at most operand 0's vreg and emits no
   branch, label or call, but for A64-SET-LOCAL-LABEL's.  Every OTHER opcode flushes the slot cache.")

(defparameter *a64-slot-cache-noder-ops* (list +op-cmp+ +op-test+ +op-cmp-imm+ +op-test-imm+ +op-push+)
  "Opcodes that write NO vreg at all: they only set flags or touch the
   operand stack, so the cache survives them untouched.")

;;; --- Register homes for frame slots (run-time translation only) ---
;;;
;;; A pea's 64-bit layer is one bytecode for x64 and aarch64, and x64 has no registers for V9-V13: they are
;;; memory there, so the layer keeps every local in a frame slot.  Every aarch64 prologue saves the five
;;; registers they are here, whether or not the function names them.  So a function's hottest slots, uses
;;; weighted by loop depth, get the registers it leaves unused: a slot's OBJ-SET / OBJ-REF is a MOV to or
;;; from its home, and the slot's memory is never touched.  Which locals live in registers is the
;;; translator's decision, not the bytecode's.
;;;
;;; A register can stand for a slot only when nothing reaches the slot's memory another way and nothing
;;; comes back into the frame behind the register's back.  So a function is left alone when it
;;;   - holds a TRAP other than FRAME-ENTER and the frame-alloc / frame-free markers: a SETJMP landing would find the registers of the throw,
;;;     and the &rest prologue (#x0530) writes slots by address;
;;;   - switches coroutines (SAVE-CTX / RESTORE-CTX keep SP, FP, x19 and x27 only);
;;;   - names VFP or VSP other than as the base of a constant-index OBJ-REF / OBJ-SET;
;;; and a slot FP-SPILL / FP-RELOAD touches stays in memory.

(defvar *a64-homes* nil
  "Simple vector: frame slot -> physical register, for the function being translated; or NIL.  SETQ'd.")
(defvar *a64-homes-count* 0 "Functions given homes since the last reset (diagnostics).")

(defun a64-homes-on-p ()
  "Homes are given in run-time translation.  MODUS_A64_HOMES=0 turns them off."
  (and *aarch64-jit-mode*
       (not (equal (and (fboundp (quote %ira-env)) (funcall (quote %ira-env) "MODUS_A64_HOMES")) "0"))))

(defun a64-home (slot)
  (let ((h *a64-homes*)) (and h (< slot (length h)) (svref h slot))))

;; What the pre-pass knows of the function it is in: #(OK USED-REGISTERS USES LOOPS BAD-SLOTS), USES a list
;; of (POSITION . SLOT) and LOOPS of (TARGET . BRANCH-POSITION).
(defun %a64-homes-start () (vector t 0 nil nil nil))

(defun %a64-homes-note (st insn)
  "Add INSN to ST."
  (let ((op (decoded-mvm-insn-opcode insn)) (args (decoded-mvm-insn-operands insn))
        (pos (decoded-mvm-insn-offset insn)))
    (when (svref st 0)
      (cond
        ((= op +op-trap+)
         (unless (or (frame-enter-code-p (car args))
                     (< (car args) #x0300))      ; frame-alloc / frame-free: no code here
           (setf (svref st 0) nil)))
        ((or (= op +op-save-ctx+) (= op +op-restore-ctx+)) (setf (svref st 0) nil))
        ((or (= op +op-fp-spill+) (= op +op-fp-reload+))
         (dotimes (i 4) (setf (svref st 4) (cons (+ (cadr args) i) (svref st 4)))))
        (t
         (let ((slot (cond ((and (= op +op-obj-ref+) (= (cadr args) +vreg-vfp+)) (caddr args))
                           ((and (= op +op-obj-set+) (= (car args) +vreg-vfp+)) (cadr args))
                           (t nil)))
               (info (gethash op *opcode-table*)))
           (when slot (setf (svref st 2) (cons (cons pos slot) (svref st 2))))
           (do ((ty (and info (opcode-info-operands info)) (cdr ty)) (a args (cdr a)) (vfp slot))
               ((or (null ty) (null a)) nil)
             (when (eq (car ty) :reg)
               (let ((r (car a)))
                 (cond ((or (= r +vreg-vfp+) (= r +vreg-vsp+))
                        ;; once, as the base of the slot access; anything else is an address
                        (if (and vfp (= r +vreg-vfp+)) (setq vfp nil) (setf (svref st 0) nil)))
                       ((and (>= r +vreg-v9+) (<= r +vreg-v13+))
                        (setf (svref st 1) (logior (svref st 1) (ash 1 r))))))))
           ;; a branch back closes a loop
           (when (and (>= op +op-br+) (<= op +op-bnnull+))
             (let* ((off (if (or (= op +op-bnull+) (= op +op-bnnull+)) (cadr args) (car args)))
                    (target (+ pos (decoded-mvm-insn-size insn) off)))
               (when (<= target pos)
                 (setf (svref st 3) (cons (cons target pos) (svref st 3))))))))))))

(defun %a64-homes-plan (st)
  "The homes vector for the function ST describes, or NIL."
  (let ((uses (svref st 2)) (n 0) (weight nil) (homes nil))
    (when (and (svref st 0) uses)
      (dolist (u uses) (when (>= (cdr u) n) (setq n (+ (cdr u) 1))))
      (setq weight (make-array n :initial-element 0))
      (dolist (u uses)
        (let ((w 1) (depth 0))
          (dolist (l (svref st 3))
            (when (and (< depth 5) (<= (car l) (car u)) (<= (car u) (cdr l)))
              (setq depth (+ depth 1) w (* w 8))))
          (setf (svref weight (cdr u)) (+ (svref weight (cdr u)) w))))
      (dolist (b (svref st 4)) (when (< b n) (setf (svref weight b) 0)))
      (dolist (r (list +vreg-v9+ +vreg-v10+ +vreg-v11+ +vreg-v12+ +vreg-v13+))
        (unless (logbitp r (svref st 1))
          (let ((best nil))
            (dotimes (s n)
              (when (and (> (svref weight s) 0) (or (null best) (> (svref weight s) (svref weight best))))
                (setq best s)))
            (when best
              (unless homes (setq homes (make-array n :initial-element nil)))
              (setf (svref homes best) (a64-phys-reg r))
              (setf (svref weight best) 0))))))
    (when homes (setq *a64-homes-count* (+ 1 *a64-homes-count*)))
    homes))

(defun a64-frame-slot-offset (idx)
  "x29-relative byte offset of frame slot IDX."
  (a64-fp-off (+ +a64-frame-slot-base+ (* idx -8))))

(defun a64-spill-slot-offset (vreg)
  "Compute the x29-relative offset for a spilled vreg (V9-V15)."
  (a64-fp-off (+ +a64-spill-base-offset+ (* (- vreg +vreg-v9+) -8))))

(defun a64-load-spill (buf phys-dest vreg)
  "Load a spilled virtual register from its frame slot into PHYS-DEST."
  (a64-ldr-unsigned buf phys-dest +a64-x29+ (a64-spill-slot-offset vreg)))

(defun a64-store-spill (buf phys-src vreg)
  "Store PHYS-SRC into the frame spill slot for VREG."
  (a64-str-unsigned buf phys-src +a64-x29+ (a64-spill-slot-offset vreg)))

(defun a64-emit-load-vreg (buf phys-dest vreg)
  "Ensure VREG is in PHYS-DEST. If VREG maps to a physical register,
   emit MOV if needed. If it spills, emit a load from the frame."
  (let ((phys (a64-phys-reg vreg)))
    (cond
      (phys
       (unless (= phys phys-dest)
         (a64-mov-reg buf phys-dest phys)))
      ((and (>= vreg +vreg-v14+) (<= vreg +vreg-v15+))
       (a64-load-spill buf phys-dest vreg))
      (t
       (error "AArch64: cannot load virtual register ~D" vreg)))))

(defun a64-emit-store-vreg (buf phys-src vreg)
  "Store PHYS-SRC into VREG's location. If VREG maps to a physical
   register, emit MOV if needed. If it spills, store to frame."
  (let ((phys (a64-phys-reg vreg)))
    (cond
      (phys
       (unless (= phys phys-src)
         (a64-mov-reg buf phys phys-src)))
      ((and (>= vreg +vreg-v14+) (<= vreg +vreg-v15+))
       (a64-store-spill buf phys-src vreg))
      (t
       (error "AArch64: cannot store to virtual register ~D" vreg)))))

;;; ============================================================
;;; Prologue / Epilogue
;;; ============================================================

(defconstant +a64-save-area+ 112
  "Bytes of the callee-save area a prologue pushes: FP/LR, x19-x23, x27, and
   the five local registers x6/x7/x4/x5/x8 (V9-V13).  Overflow arguments
   live above it at [FP + +a64-save-area+ + k*stride].")
(defun a64-emit-local-regs-save (buf)
  "Save the local registers (V9-V13 = x6 x7 x4 x5 x8) into the save area."
  (a64-stp-offset buf +a64-x6+ +a64-x7+ +a64-sp+ 64)
  (a64-stp-offset buf +a64-x4+ +a64-x5+ +a64-sp+ 80)
  (a64-stp-offset buf +a64-x8+ +a64-xzr+ +a64-sp+ 96))
(defun a64-emit-local-regs-restore (buf)
  (a64-ldp-offset buf +a64-x6+ +a64-x7+ +a64-sp+ 64)
  (a64-ldp-offset buf +a64-x4+ +a64-x5+ +a64-sp+ 80)
  (a64-ldr-unsigned buf +a64-x8+ +a64-sp+ 96))
(defparameter *a64-local-scratch-traps*
  '(#x0300 #x0301 #x0500 #x0502 #x050B #x0503 #x0504 #x0505 #x0506 #x0507
    #x0508 #x0509 #x050A #x0531 #x0534 #x0520 #x0540 #x0541)
  "Trap codes whose expansion clobbers x4/x5/x8 (syscall arguments and the
   syscall number).  Those are local registers V11-V13 now, so the trap op
   saves them around these arms.  SETJMP/LONGJMP and the overflow-arg copy
   (#x0530) read SP and are NOT wrapped; they do not touch these registers.")
(defun a64-local-scratch-trap-p (code) (member code *a64-local-scratch-traps*))
(defun a64-save-local-scratch (buf)
  (a64-stp-pre buf +a64-x4+ +a64-x5+ +a64-sp+ -32)
  (a64-stp-offset buf +a64-x8+ +a64-xzr+ +a64-sp+ 16))
(defun a64-restore-local-scratch (buf)
  (a64-ldr-unsigned buf +a64-x8+ +a64-sp+ 16)
  (a64-ldp-post buf +a64-x4+ +a64-x5+ +a64-sp+ 32))
(defun a64-emit-prologue (buf)
  "Emit the standard function prologue:
     STP x29, x30, [sp, #-80]!
     MOV x29, sp
     STP x19, x20, [sp, #16]
     STP x21, x22, [sp, #32]
     STP x23, x27, [sp, #48]
     ;; x24/x25/x26 are global state (alloc/limit/nil) — NOT saved
     SUB sp, sp, #1024
   Frame: 80 bytes save area + 1024 bytes for spill slots and frame locals.
   Note: x24 (alloc ptr), x25 (alloc limit), x26 (nil) are global state
   shared across all functions. They must NOT be saved/restored, or
   allocations made by callees would be lost on return.
   x27 (CENV) is callee-saved per AAPCS and IS preserved — set-cenv
   in the closure-dispatch path overwrites it on the path TO a callee,
   but a caller that itself was called by something expects its own
   x27 to survive the inner call."
  ;; Entering a new function: nothing the caller's block knew is true here.
  (a64-slot-cache-flush)
  ;; The caller's frame pointer, for this frame's record (A64-FRAME-RECORDS-P)
  (when (a64-frame-records-p) (a64-mov-reg buf +a64-x16+ +a64-x29+))
  ;; Save FP and LR, allocate save area
  (a64-stp-pre buf +a64-x29+ +a64-x30+ +a64-sp+ (- +a64-save-area+))
  ;; Save callee-saved registers (x19-x23, x27)
  ;; x24/x25/x26 are global alloc/limit/nil — must persist across calls
  (a64-stp-offset buf +a64-x19+ +a64-x20+ +a64-sp+ 16)
  (a64-stp-offset buf +a64-x21+ +a64-x22+ +a64-sp+ 32)
  ;; Save x23 paired with x27 (CENV).  Replaces the previous xzr slot.
  (a64-stp-offset buf +a64-x23+ +a64-x27+ +a64-sp+ 48)
  ;; x6/x7/x4/x5/x8 = V9-V13, callee-saved by Modus convention (see *a64-vreg-to-phys*)
  (a64-emit-local-regs-save buf)
  ;; Allocate space for spill slots and frame locals below the save area
  (a64-sub-imm buf +a64-sp+ +a64-sp+ *a64-locals-bytes*)
  ;; Set up frame pointer LAST, at the BOTTOM of the locals region, so every
  ;; local is at a positive (scaled-imm12-encodable) offset from it.
  ;; (Cannot use a64-mov-reg because ORR encodes reg 31 as XZR, not SP)
  (a64-add-imm buf +a64-x29+ +a64-sp+ 0)
  ;; The frame record: [x29] = caller's x29, [x29+8] = return address
  (when (a64-frame-records-p) (a64-stp-offset buf +a64-x16+ +a64-x30+ +a64-x29+ 0)))

(defun a64-emit-epilogue (buf)
  "Emit the standard function epilogue:
     ADD sp, sp, #1024
     LDP x23, x27, [sp, #48]
     LDP x21, x22, [sp, #32]
     LDP x19, x20, [sp, #16]
     LDP x29, x30, [sp], #80
     RET
   Note: x24/x25/x26 are NOT restored (global state).  x27 (CENV) IS
   restored — see prologue docstring."
  (a64-slot-cache-flush)
  ;; Deallocate spill/frame-slot area FROM X29, the frame bottom, not from SP:
  ;; a RETURN-FROM out of a call's argument list (block exit to this
  ;; epilogue) leaves the call's argument pushes on the stack, and SP-relative
  ;; it restored the callee-saved registers and LR from the wrong words --
  ;; (flet ((f () (rem b (return-from f 0)))) (f)) was a MEMORY-FAULT (upstream
  ;; MISC.68/80/300).  x64's epilogue is MOV RSP, RBP for the same reason.
  ;; One instruction either way.
  (a64-add-imm buf +a64-sp+ +a64-x29+ *a64-locals-bytes*)
  ;; Restore callee-saved registers (x19-x23, x27, and x6/x7 = V9/V10)
  ;; x24/x25/x26 are global alloc/limit/nil — do NOT restore
  (a64-emit-local-regs-restore buf)
  (a64-ldp-offset buf +a64-x23+ +a64-x27+ +a64-sp+ 48)
  (a64-ldp-offset buf +a64-x21+ +a64-x22+ +a64-sp+ 32)
  (a64-ldp-offset buf +a64-x19+ +a64-x20+ +a64-sp+ 16)
  ;; Restore FP/LR and deallocate save area
  (a64-ldp-post buf +a64-x29+ +a64-x30+ +a64-sp+ +a64-save-area+)
  (a64-ret buf))

;;; ============================================================
;;; MVM Bytecode Decoder Helpers
;;; ============================================================
;;;
;;; These walk through MVM bytecode and build a list of decoded
;;; instructions with their source byte positions, used for
;;; computing branch target mappings.

(defstruct decoded-mvm-insn
  offset      ; byte position in MVM bytecode
  opcode      ; numeric opcode
  operands    ; list of operand values
  size)       ; size in bytes

(defun decode-mvm-stream (bytes &key (start 0) (end nil))
  "Decode all MVM instructions from BYTES into a list of decoded-mvm-insn."
  (let ((limit (or end (length bytes)))
        (pos start)
        (insns nil))
    (loop while (< pos limit)
          do (let ((ipos pos))
               (let* ((decoded (decode-instruction bytes pos))
                      (opcode (car decoded))
                      (operands (cadr decoded))
                      (new-pos (cddr decoded)))
                 (push (make-decoded-mvm-insn
                        :offset ipos
                        :opcode opcode
                        :operands operands
                        :size (- new-pos ipos))
                       insns)
                 (setf pos new-pos))))
    (nreverse insns)))

(defun %a64-decode-one (bytes pos)
  "The instruction at POS of BYTES, as DECODE-MVM-STREAM makes it."
  (let* ((decoded (decode-instruction bytes pos)))
    (make-decoded-mvm-insn :offset pos :opcode (car decoded) :operands (cadr decoded)
                           :size (- (cddr decoded) pos))))

;;; A MODULE'S INSTRUCTIONS ARE DECODED AS THE TRANSLATOR GOES, through a window.
;;; The translator reads an instruction with a few after it (a bounds check is five,
;;; a cold call its pushes, moves, call and pops: tens), never more; decoding the whole
;;; module first held a struct and an operand list per instruction -- millions in a
;;; CLI image, more than the rest of the translation together.  The window is
;;; #(HEAD LAST POS COUNT): the list from the current instruction on, its last cons,
;;; the byte offset to decode next, and how many it holds.

(defun %a64-window-top-up (w bytes)
  (let ((limit (length bytes)))
    (loop
      (when (or (>= (svref w 3) 256) (>= (svref w 2) limit)) (return w))
      (let* ((insn (%a64-decode-one bytes (svref w 2)))
             (cell (list insn)))
        (if (svref w 1)
            (setf (cdr (svref w 1)) cell)
            (setf (svref w 0) cell))
        (setf (svref w 1) cell)
        (setf (svref w 2) (+ (svref w 2) (decoded-mvm-insn-size insn)))
        (setf (svref w 3) (+ (svref w 3) 1))))))

(defun %a64-window-new (bytes)
  (%a64-window-top-up (vector nil nil 0 0) bytes))

(defun %a64-window-advance (w bytes)
  (setf (svref w 0) (cdr (svref w 0)))
  (setf (svref w 3) (- (svref w 3) 1))
  (when (null (svref w 0)) (setf (svref w 1) nil))
  (%a64-window-top-up w bytes))

(defun build-offset-to-index-map (insns)
  "Build a hash table mapping MVM byte offset → instruction index."
  (let ((map (make-hash-table :test 'eql)))
    (loop for insn in insns
          for idx from 0
          do (setf (gethash (decoded-mvm-insn-offset insn) map) idx))
    map))

;;; ============================================================
;;; MVM → AArch64 Instruction Translation
;;; ============================================================
;;;
;;; Each MVM opcode translates to a short sequence of AArch64
;;; instructions. The translator does a two-pass approach:
;;;   Pass 1: Translate all instructions, emit placeholder branches
;;;   Pass 2: Resolve branch fixups (MVM offsets → native offsets)

(defun a64-emit-generic-arith-call (buf va vb bc-offset)
  "Emit the +op-add-checked+ / +op-mul-checked+ overflow slow path:
   an inline call GENERIC-ADD/GENERIC-MULTIPLY(va, vb), result left in
   x16.  Mirrors x64's op-mul-checked slow path (translate-x64.lisp
   ~line 1260) with the aarch64 twist that x19-x23/x27 (V4-V8, CENV)
   are callee-saved by the callee's own prologue and spilled vregs
   (V9+) live in the FP frame — so only the caller-scratch arg regs
   x0-x3 (V0-V3) need saving here.  x30 (LR) is clobbered by the BLR,
   which is fine: the enclosing function's prologue saved LR and its
   epilogue restores from the stack (same as every +op-call+ BL).
   The call target is materialised via a fn-addr-patched MOVZ+MOVK
   (+tag-function+ OR'd in by apply-aarch64-fn-addr-patches; SUB-3
   strips it before BLR — same convention as the GC trampoline)."
  ;; Save x0-x3 (two STP pairs = 32 bytes, keeps SP 16-aligned).
  (a64-stp-pre    buf +a64-x0+ +a64-x1+ +a64-sp+ -32)
  (a64-stp-offset buf +a64-x2+ +a64-x3+ +a64-sp+ 16)
  ;; Stage BOTH args before writing x0/x1 — va/vb may themselves live
  ;; in x0-x3 (their values are still intact; STP doesn't clobber), and
  ;; e.g. va=V1/vb=V0 would collide if we loaded x0 first.
  (a64-emit-load-vreg buf +a64-x9+  va)
  (a64-emit-load-vreg buf +a64-x10+ vb)
  (a64-mov-reg buf +a64-x0+ +a64-x9+)
  (a64-mov-reg buf +a64-x1+ +a64-x10+)
  ;; NARGS = 2 at the fixed convention slot (32-bit store).
  (a64-load-tls-addr buf +a64-x17+ #x10000150 +a64-x16+)
  (a64-movz buf +a64-x16+ 2 0)
  (a64-str-width buf +a64-x16+ +a64-x17+ 0 2)
  ;; Call via fn-addr-patched MOVZ+MOVK+BLR.
  (let ((movz-byte-pos
         (* (- (a64-current-index buf)
               (or *aarch64-translated-start-idx* 0))
            4)))
    (push (cons movz-byte-pos bc-offset) *aarch64-fn-addr-patches*))
  (a64-emit-code-addr-placeholder buf +a64-x16+)   ; placeholder: patched with a code address
  (a64-sub-imm buf +a64-x16+ +a64-x16+ 3)   ; strip +tag-function+
  (a64-blr buf +a64-x16+)
  ;; Result -> x16, then restore the arg regs.
  (a64-mov-reg buf +a64-x16+ +a64-x0+)
  (a64-ldp-offset buf +a64-x2+ +a64-x3+ +a64-sp+ 16)
  (a64-ldp-post   buf +a64-x0+ +a64-x1+ +a64-sp+ 32))

(defun a64-emit-generic-arith-call-abs (buf va vb entry)
  "As A64-EMIT-GENERIC-ARITH-CALL, but the callee is an ABSOLUTE, already
   untagged native entry address (from %A64-JIT-GENARITH-ENTRY) materialised
   with LOAD-IMM64, instead of the MOVZ/MOVK placeholder that
   APPLY-AARCH64-FN-ADDR-PATCHES fixes up at image-assembly time.  The runtime
   JIT never runs that pass, so a placeholder there would branch to address 0.
   Identical in every other respect — same caller-save set, same NARGS=2 store,
   same result-in-x16 contract — so the two paths are interchangeable at the
   call site.  Separate DEFUN rather than an &optional on the original: this
   file is baked into the image when the JIT is on, and the emitted callers
   there are compiled by the MVM compiler, not SBCL."
  (a64-stp-pre    buf +a64-x0+ +a64-x1+ +a64-sp+ -32)
  (a64-stp-offset buf +a64-x2+ +a64-x3+ +a64-sp+ 16)
  (a64-emit-load-vreg buf +a64-x9+  va)
  (a64-emit-load-vreg buf +a64-x10+ vb)
  (a64-mov-reg buf +a64-x0+ +a64-x9+)
  (a64-mov-reg buf +a64-x1+ +a64-x10+)
  (a64-load-tls-addr buf +a64-x17+ #x10000150 +a64-x16+)
  (a64-movz buf +a64-x16+ 2 0)
  (a64-str-width buf +a64-x16+ +a64-x17+ 0 2)
  (a64-load-real-addr buf +a64-x16+ entry)   ; image code: PC-relative where the layout is
  (a64-blr buf +a64-x16+)
  (a64-mov-reg buf +a64-x16+ +a64-x0+)
  (a64-ldp-offset buf +a64-x2+ +a64-x3+ +a64-sp+ 16)
  (a64-ldp-post   buf +a64-x0+ +a64-x1+ +a64-sp+ 32))

(defparameter *aarch64-linux-syscall-remap*
  ;; x86-64 syscall number -> AArch64 generic-ABI number, for the generic
  ;; 3-arg (0x0502) and 6-arg (0x050B) syscall traps.  A MISSING ENTRY IS A
  ;; WRONG SYSCALL (see the comment at the 0x0502 arm).
  ;;
  ;; EVERY ENTRY COMPARES THE ORIGINAL NUMBER (A64-EMIT-SYSCALL-REMAP keeps it
  ;; in x17), so entries do not chain and their order does not matter.  It
  ;; used to be a sequential CMP/CSEL on the running x8, where an entry whose
  ;; FROM equalled an earlier entry's TO re-mapped that result (x64 202 futex
  ;; had to come before (43 . 202)); the process calls below could not all be
  ;; ordered that way -- chdir 80 is fstat's TO and its own TO 49 is bind's
  ;; FROM.  FROMs must still be distinct: two entries for one FROM would
  ;; silently mean the later.
  ;;
  ;; A call whose AArch64 form takes different arguments is issued in its
  ;; x86-64 *AT form, which has the AArch64 shape: access is faccessat (269),
  ;; open is openat (257), stat is newfstatat (262), poll is ppoll (271) --
  ;; x86-64 has all of them, so the same source is right on both.
  '(;; Processes (net/hosted-process.lisp, net/hosted-process-a64.lisp) and the
    ;; SB-POSIX floor (net/hosted-posix-a64.lisp).  clone's argument order
    ;; differs (AArch64: flags, stack, ptid, tls, ctid), but the process layer
    ;; passes flags and five zeros, which mean the same on both.
    (56 . 220)   ; clone
    (59 . 221)   ; execve
    (61 . 260)   ; wait4
    (293 . 59)   ; pipe2
    (33 . 24)    ; dup2 -> dup3: the caller passes flags 0, and never old = new
                 ; (dup3 refuses it; %PROC-DUP-TO clears FD_CLOEXEC instead)
    (80 . 49)    ; chdir
    (62 . 129)   ; kill
    (13 . 134)   ; rt_sigaction
    (14 . 135)   ; rt_sigprocmask
    (112 . 157)  ; setsid
    (231 . 94)   ; exit_group
    (257 . 56)   ; openat
    (262 . 79)   ; newfstatat
    (263 . 35)   ; unlinkat
    (266 . 36)   ; symlinkat
    (267 . 78)   ; readlinkat
    (268 . 53)   ; fchmodat
    (269 . 48)   ; faccessat
    (271 . 73)   ; ppoll
    (79 . 17)    ; getcwd
    (104 . 176)  ; getgid
    (74 . 82)    ; fsync (net/hosted-storage's %SYS-FSYNC was signalfd4 here)
    (75 . 83)    ; fdatasync (was vmsplice)
    (77 . 46)    ; ftruncate (was tee, which answered 0 and changed nothing)
    ;; A worker's stack guard and alternate signal stack (net/hosted-sync,
    ;; %THR-SLOT-STACK / %THR-SIGALTSTACK).
    (10 . 226)   ; mprotect
    (131 . 132)  ; sigaltstack
    ;; Threads (net/hosted-sync.lisp, net/sb-thread-shim.lisp).  Unmapped,
    ;; futex 202 was aarch64 accept and gettid 186 msgsnd.
    (186 . 178)  ; gettid
    (202 . 98)   ; futex
    (35 . 101)   ; nanosleep
    (24 . 124)   ; sched_yield
    (72 . 25)    ; fcntl
    (102 . 174)  ; getuid
    ( 0 . 63)    ; read
                                  ( 1 . 64)    ; write
                                  ( 3 . 57)    ; close
                                  ( 5 . 80)    ; fstat
                                  ( 8 . 62)    ; lseek
                                  ( 9 . 222)   ; mmap
                                  (11 . 215)   ; munmap (FREE-STATIC-VECTOR)
                                  (39 . 172)   ; getpid
                                  (41 . 198)   ; socket
                                  (42 . 203)   ; connect
                                  (43 . 202)   ; accept
                                  ;; net/hosted-sockets.lisp issues these too.
                                  ;; Unmapped, they passed through as the
                                  ;; aarch64 syscall of the same NUMBER:
                                  ;; getsockname 51 = chroot (every bind's
                                  ;; port read back -1), setsockopt 54 =
                                  ;; fchownat, sendto 44 = fstatfs, recvfrom
                                  ;; 45 = truncate.
                                  (44 . 206)   ; sendto
                                  (45 . 207)   ; recvfrom
                                  (48 . 210)   ; shutdown
                                  (51 . 204)   ; getsockname
                                  (54 . 208)   ; setsockopt
                                  (55 . 209)   ; getsockopt
                                  (49 . 200)   ; bind
                                  (50 . 201)   ; listen
                                  (60 . 93)    ; exit
                                  (93 . 93)    ; exit_group (idempotent)
                                  (217 . 61)   ; getdents64
                                  ;; clock_gettime — GET-INTERNAL-REAL-TIME.
                                  ;; Unmapped, x64's 228 would land on aa64
                                  ;; 228 (sched_getaffinity): no fault, just
                                  ;; a wrong answer, which is exactly how the
                                  ;; socket syscalls hid for so long.
                                  (228 . 113)
     (16 . 29)    ; ioctl
     ;; NOT x86-64's timer calls 222/223/226 (tools/prof/prof.lisp passes the
     ;; AArch64 numbers itself): 222 and 226 are AArch64's mmap and mprotect,
     ;; which AArch64-only code passes RAW -- vessel's android-jni.lisp
     ;; (#-x86-64 222).  Remapped, that mmap became timer_create and the
     ;; Android app's image jumped to #x400.  A FROM must never be a number
     ;; anyone passes raw here.
     (298 . 241))) ; perf_event_open

(defun a64-emit-syscall-remap (buf)
  "x8 = the AArch64 number for the x86-64 syscall number in x8, through
   *AARCH64-LINUX-SYSCALL-REMAP*; a number with no entry passes unchanged.
   One MOV, then CMP / MOVZ / CSEL per entry, every CMP against the ORIGINAL
   number in x17, so no entry can re-map another's result.  x11 and x17 are
   clobbered."
  (a64-mov-reg buf +a64-x17+ +a64-x8+)
  (dolist (pair *aarch64-linux-syscall-remap*)
    (let ((from (car pair)) (to (cdr pair)))
      (a64-cmp-imm buf +a64-x17+ from)
      (a64-movz buf +a64-x11+ (logand to #xFFFF) 0)
      (when (> to #xFFFF) (a64-movk buf +a64-x11+ (logand (ash to -16) #xFFFF) 1))
      ;; CSEL x8, x11, x8, EQ
      (a64-emit buf (logior #x9A800000 (ash +a64-x8+ 16) (ash +cc-eq+ 12)
                            (ash +a64-x11+ 5) +a64-x8+)))))

;;; ------------------------------------------------------------
;;; A NATIVE DARWIN SYSTEM CALL (docs/macos-hosting.md, "Processes")
;;; ------------------------------------------------------------
;;;
;;; Every other syscall a Darwin image makes is a LINUX AArch64 call that the
;;; host's syscall slot translates.  Process creation cannot go that way: a
;;; fork must happen in the image's own code, on its own registers, or the
;;; child comes back inside the host's C.  So the generic 6-argument trap
;;; (0x050B, SYSCALL6) takes a number with bit 25 set -- #x2000000 + N, the
;;; "UNIX class" encoding xnu itself uses on x86-64 -- as Darwin's call N:
;;;
;;;   x16 = N, x0..x5 = the arguments, SVC #0x80.  Darwin sets the carry flag
;;;   on failure with a POSITIVE errno in x0; it is negated, so a caller sees
;;;   Linux's -errno like everywhere else.
;;;
;;; Two calls answer in x1 as well:
;;;   pipe (42)  x0 = read fd, x1 = write fd.  Returned PACKED, x0 | x1 << 32
;;;              (both are small non-negative ints, so the fixnum is exact).
;;;   fork (2)   x1 = 0 in the parent (x0 = the child's pid), 1 in the child.
;;;              THE CHILD NEVER RETURNS TO LISP.  It runs the SYSCALL PROGRAM
;;;              whose address is fork's first argument and exits 127 when the
;;;              program ends (an execve that works never comes back).  The
;;;              reason is the stack: fork copies the address space, but a
;;;              worker thread's stack is a MAP_SHARED mapping
;;;              (net/hosted-sync %THR-SLOT-STACK), which a child SHARES, and
;;;              unlike Linux's CLONE_VFORK nothing stops the parent -- the two
;;;              would run on one stack.  vfork (66) is SIGSYS from a raw SVC
;;;              (measured, macOS 26).  So the child touches no memory but the
;;;              program's, and nothing but registers.
;;;
;;; A SYSCALL PROGRAM is a sequence of 64-byte records, raw 64-bit words:
;;;   +0 the Darwin syscall number (0 ends the program), +8..+48 x0..x5,
;;;   +56 flags: bit 0 = exit 127 if this call fails.
;;; Darwin's SVC preserves every register but x0 and x1 (measured: x2-x5,
;;; x9-x17 come back unchanged), so x16 still names the call afterwards.
;;;
;;; Only a Darwin image emits this (*AARCH64-DARWIN-SYSCALL-SLOT*); a Linux or
;;; bare-metal image's trap is unchanged.
(defconstant +darwin-native-syscall-bit+ 25)

(defun a64-emit-darwin-native-syscall (buf done)
  "Inside trap 0x050B, after x8 = number and x9/x10/x12..x15 = the arguments:
   when bit 25 of x8 is set, make the native Darwin call and branch to DONE
   with the raw result in x0.  Otherwise fall through to the Linux path."
  (let ((linux (incf *mvm-label-counter*))
        (ok (incf *mvm-label-counter*))
        (notfork (incf *mvm-label-counter*))
        (child (incf *mvm-label-counter*))
        (prog-loop (incf *mvm-label-counter*))
        (next (incf *mvm-label-counter*))
        (die (incf *mvm-label-counter*)))
    (flet ((tbz (bit reg label opcode)
             (let ((i (a64-current-index buf)))
               (a64-emit buf (logior opcode (ash (logand bit 31) 19) reg))
               (a64-add-fixup buf i label :tbz)))
           (cbz (reg label opcode)
             (let ((i (a64-current-index buf)))
               (a64-emit buf (logior opcode reg))
               (a64-add-fixup buf i label :cbz)))
           (bcond (cc label)
             (let ((i (a64-current-index buf)))
               (a64-bcond buf cc 0) (a64-add-fixup buf i label :bcond)))
           (b (label)
             (let ((i (a64-current-index buf)))
               (a64-b buf 0) (a64-add-fixup buf i label :b)))
           (svc80 () (a64-emit buf #xD4001001)))             ; SVC #0x80
      (tbz +darwin-native-syscall-bit+ +a64-x8+ linux #x36000000)   ; TBZ: a Linux call
      (a64-movz buf +a64-x11+ (ash 1 (- +darwin-native-syscall-bit+ 16)) 1)
      (a64-sub-reg buf +a64-x16+ +a64-x8+ +a64-x11+ 0 0)              ; x16 = N
      (a64-mov-reg buf +a64-x0+ +a64-x9+)
      (a64-mov-reg buf +a64-x1+ +a64-x10+)
      (a64-mov-reg buf +a64-x2+ +a64-x12+)
      (a64-mov-reg buf +a64-x3+ +a64-x13+)
      (a64-mov-reg buf +a64-x4+ +a64-x14+)
      (a64-mov-reg buf +a64-x5+ +a64-x15+)
      (svc80)
      (bcond +cc-cc+ ok)
      (a64-neg buf +a64-x0+ +a64-x0+)                                 ; -errno
      (b done)
      (a64-set-label buf ok)
      (a64-cmp-imm buf +a64-x16+ 2)                                   ; fork?
      (bcond +cc-ne+ notfork)
      (cbz +a64-x1+ child #xB5000000)                                 ; CBNZ x1: the child
      (b done)                                                        ; parent: x0 = pid
      (a64-set-label buf notfork)
      (a64-cmp-imm buf +a64-x16+ 42)                                  ; pipe?
      (bcond +cc-ne+ done)
      ;; ORR x0, x0, x1, LSL #32
      (a64-emit buf (logior #xAA000000 (ash +a64-x1+ 16) (ash 32 10) (ash +a64-x0+ 5) +a64-x0+))
      (b done)
      ;; ---- THE CHILD: run the program at x9, registers only ----
      (a64-set-label buf child)
      (a64-mov-reg buf +a64-x12+ +a64-x9+)
      (cbz +a64-x12+ die #xB4000000)                                  ; no program
      (a64-set-label buf prog-loop)
      (a64-ldr-unsigned buf +a64-x16+ +a64-x12+ 0)
      (cbz +a64-x16+ die #xB4000000)                                  ; end of program
      (a64-ldp-offset buf +a64-x0+ +a64-x1+ +a64-x12+ 8)
      (a64-ldp-offset buf +a64-x2+ +a64-x3+ +a64-x12+ 24)
      (a64-ldp-offset buf +a64-x4+ +a64-x5+ +a64-x12+ 40)
      (a64-ldr-unsigned buf +a64-x13+ +a64-x12+ 56)
      (svc80)
      (bcond +cc-cc+ next)
      (tbz 0 +a64-x13+ die #x37000000)                                ; TBNZ: fatal
      (a64-set-label buf next)
      (a64-add-imm buf +a64-x12+ +a64-x12+ 64)
      (b prog-loop)
      (a64-set-label buf die)
      (a64-movz buf +a64-x0+ 127 0)
      (a64-movz buf +a64-x16+ 1 0)                                    ; exit
      (svc80)
      (a64-brk buf 0)
      (a64-set-label buf linux))))

(defun a64-emit-jit-extern-target (buf target-offset)
  "Load x16 with the address of the out-of-module function TARGET-OFFSET (a runtime JIT's), patched
   at link time; the caller branches to it: BLR for CALL, BR for TAILCALL."
  (let ((site-byte-off (* (- (a64-current-index buf)
                             (or *aarch64-translated-start-idx* 0))
                          4)))
    (push (cons site-byte-off target-offset) *aarch64-call-relocs*)
    (push (cons site-byte-off *aarch64-last-set-nargs*) *aarch64-call-reloc-nargs*))
  ;; LINKAGE CELL (the shipping configuration): the callee is
  ;; reached through a stable per-name u64 cell, so a later
  ;; redefinition that repoints the cell is seen here.  The cell
  ;; lives in the same %mmap-exec-page arena as this code page, so
  ;; it is reachable PC-relatively:
  ;;     ADRP x16, page(cell)
  ;;     LDR  x16, [x16, #lo12(cell)]
  ;;     BLR  x16                     (BR for a tail call)
  ;; THREE instructions where this used to spend SIX (a MOVZ/MOVK
  ;; quad materialising the cell's absolute address, then the same
  ;; LDR and BLR).  Calls are the densest thing in JIT'd code and
  ;; the A53 stalls 30% of its cycles on instruction fetch, so the
  ;; three words saved at every site are paid back twice: fewer
  ;; instructions retired and less icache pressure.  ADRP reaches
  ;; ±4 GB, which is four orders of magnitude more than the
  ;; distance between two pages of one arena; %JIT-WRITE-CALL-ADRP
  ;; still CHECKS it and rejects the page (→ interpret) rather
  ;; than emit a wild branch if that ever stops being true.
  ;;
  ;; Cells OFF is early binding with the callee's code address
  ;; baked in — a main-image address, which is NOT within ADRP
  ;; range of an mmap'd page — so that mode keeps the absolute
  ;; MOVZ/MOVK quad.  Emit and patch read the same
  ;; *jit-linkage-cells* within one page, so they agree.
  (if (and (boundp (quote *jit-linkage-cells*)) *jit-linkage-cells*)
      (progn
        (a64-adrp buf +a64-x16+ 0)              ; placeholder page delta
        (a64-ldr-unsigned buf +a64-x16+ +a64-x16+ 0)) ; placeholder lo12
      (progn
        (a64-movz buf +a64-x16+ 0 0)   ; placeholder addr[15:0]  LSL 0
        (a64-movk buf +a64-x16+ 0 1)   ; placeholder addr[31:16] LSL 16
        (a64-movk buf +a64-x16+ 0 2)   ; placeholder addr[47:32] LSL 32
        (a64-movk buf +a64-x16+ 0 3)))) ; placeholder addr[63:48] LSL 48

(defun translate-mvm-insn (insn buf mvm-to-native-label)
  "Translate a single decoded MVM instruction, emitting AArch64
   native code into BUF. MVM-TO-NATIVE-LABEL maps MVM byte offsets
   to native label IDs for branch targets."
  (let ((op (decoded-mvm-insn-opcode insn))
        (args (decoded-mvm-insn-operands insn)))
    (macrolet ((vr (n) `(nth ,n args))
               (phys (n) `(a64-resolve-reg (nth ,n args) +a64-x16+))
               (phys2 (n) `(a64-resolve-reg (nth ,n args) +a64-x17+)))
      (flet ((ensure-src (vreg scratch)
               "Load vreg into scratch if it spills, return the physical reg."
               (let ((p (a64-phys-reg vreg)))
                 (if p p
                     (progn (a64-emit-load-vreg buf scratch vreg) scratch))))
             (store-dst (phys-src vreg)
               "Store phys-src into vreg's location."
               (a64-emit-store-vreg buf phys-src vreg))
             (fpp (n)
               "FP vreg N -> physical NEON reg: 0-5 -> v2..v7, 6-11 -> v16..v21 (caller-saved)."
               (if (< n 6) (+ n 2) (+ 16 (- n 6)))))

        ;; Block-local frame-slot cache upkeep.  Done BEFORE the arm runs,
        ;; which is equivalent to after: only the OBJ-REF frame arm CONSULTS
        ;; the cache, and it maintains its own entry.
        (cond
          ((member op *a64-slot-cache-noder-ops*) nil)   ; writes no vreg
          ((or (= op +op-obj-ref+) (= op +op-obj-set+)) nil) ; maintained in-arm
          ((member op *a64-slot-cache-safe-ops*)
           ;; Audited single-destination arm: only operand 0's vreg dies.
           (a64-slot-cache-kill-vreg (nth 0 args)))
          (t (a64-slot-cache-flush)))

        (cond
          ;; ---- NOP ----
          ((= op +op-nop+)
           (a64-nop buf))

          ;; ---- BREAK ----
          ((= op +op-break+)
           (a64-brk buf 0))

          ;; ---- TRAP ----
          ((= op +op-trap+)
           (let ((code (vr 0)))
             (when (a64-local-scratch-trap-p code) (a64-save-local-scratch buf))
             (cond
               ((frame-enter-code-p code)
                ;; Frame-enter: emit function prologue, sized for this function
                (setq *a64-locals-bytes* (a64-locals-bytes (frame-enter-slots code)))
                (a64-emit-prologue buf)
                ;; If > 4 params, copy overflow args from caller's stack
                ;; to local frame slots so stack-load can find them.
                ;;
                ;; Source stride matches caller's :push stride.  When
                ;; *aarch64-stack-align-16* is enabled (Linux EL0
                ;; SCTLR.SA0 demands 16-byte SP alignment at every
                ;; SP-relative load/store), :push reserves 16 bytes per
                ;; arg — the value at [SP+0], 8 bytes of padding above.
                ;; So overflow arg k lives at [FP + 80 + k*16].  In
                ;; bare-metal 8-byte-stack mode it lives at [FP + 80 + k*8].
                ;;
                ;; Mismatching these silently corrupts every >4-param
                ;; call's args 5+ (slot N reads either junk padding or
                ;; the NEXT arg's value).  Found by probing %alloc-mda
                ;; (7 args): slot 6 (data) consistently read symbol T
                ;; (slot 5's etype value) instead of the underlying
                ;; array — triggering SIGSEGV at every subsequent aref
                ;; on fill-pointer arrays.  See feedback_aa64_stride.
                (when (> (frame-enter-nparams code) 4)
                  (let ((arg-stride (if *aarch64-stack-align-16* 16 8)))
                    (loop for i from 4 below (frame-enter-nparams code)
                          ;; x29 is the frame BOTTOM, so BOTH the incoming
                          ;; overflow area (above the save area) and the frame
                          ;; slots are at positive offsets from it.
                          for src-offset = (a64-fp-off (+ +a64-save-area+
                                                          (* (- i 4) arg-stride)))
                          for dst-offset = (a64-frame-slot-offset i)
                          ;; LDUR/STUR carry a SIGNED imm9 (-256..255).  A
                          ;; function with enough params runs SRC past +255 and
                          ;; DST past -256 (src grows +stride/arg, dst shrinks
                          ;; -8/arg); the bare imm9 then silently wrapped, so
                          ;; every arg past ~slot 24-30 landed in the wrong
                          ;; frame slot.  This is the >32-ARG STRUCT-CTOR bug:
                          ;; reel's 42-slot DEC ctor is a fixed-arity call, so
                          ;; its high slots were built from garbage → type BIT →
                          ;; "fill: not a sequence".  Materialise the address in
                          ;; x17 (ADD/SUB imm12, ample for any real arity) when
                          ;; the offset is outside imm9, exactly as the obj-ref/
                          ;; obj-set wide path does.  x16 is the value temp.
                          do (let ((home (a64-home i)))
                               (if home
                                   (a64-fp-load buf home src-offset)
                                   (progn
                                     (a64-fp-load buf +a64-x16+ src-offset)
                                     (a64-fp-store buf +a64-x16+ dst-offset +a64-x17+))))))))
               ((< code #x0300)
                ;; Frame-alloc/frame-free: NOP for now
                nil)
               ((= code #x0300)
                (cond
                  (*aarch64-linux-mode*
                   ;; Linux userspace: write 1 byte to fd=1 via write(2).
                   ;; V0 holds the tagged char code.  The byte goes in the
                   ;; spare word of the frame A64-SAVE-LOCAL-SCRATCH pushed
                   ;; around this arm ([sp+24]), so each thread has its own.
                   ;; It was the one global byte 0x100001F0: a thread that
                   ;; stored its character between another's store and write
                   ;; replaced it.
                   ;; Result discarded.  Caller-saved regs x0/x1/x2 are
                   ;; clobbered — translator already treats them as
                   ;; scratch around any function call boundary, and
                   ;; trap 0x0300 is only emitted in tail position via
                   ;; compile-write-char-serial which then emits
                   ;; (li dest 0), so no live value needs preserving.
                   ;;
                   ;;   asr x16, x0, #1      ; x16 = untagged char
                   ;;   strb w16, [sp, #24]  ; store byte
                   ;;   mov x0, #1           ; fd=1
                   ;;   add x1, sp, #24      ; buf addr
                   ;;   mov x2, #1           ; count
                   ;;   mov x8, #64          ; write
                   ;;   svc #0
                   (a64-asr-imm buf +a64-x16+ +a64-x0+ 1)
                   ;; strb w16, [sp, #24] — encoding 0x39000000 | (24 << 10) | (31 << 5) | 16
                   (a64-emit buf (logior #x39000000 (ash 24 10) (ash 31 5) 16))
                   (a64-load-imm64 buf +a64-x0+ 1)
                   (a64-add-imm buf +a64-x1+ +a64-sp+ 24)
                   (a64-load-imm64 buf +a64-x2+ 1)
                   (a64-load-imm64 buf +a64-x8+ 64)
                   (a64-svc buf 0))     ; SVC #0
                  (t
                   ;; Bare-metal: write to UART data register.
                   (a64-asr-imm buf +a64-x16+ +a64-x0+ 1)
                   (a64-load-imm64 buf +a64-x17+ *aarch64-serial-base*)
                   (when *aarch64-serial-tx-poll*
                     (destructuring-bind (offset bit polarity) *aarch64-serial-tx-poll*
                       (a64-ldr-width buf +a64-x15+ +a64-x17+ offset 2)   ; x15: x18 is the convention base
                       (let ((opcode (ecase polarity
                                       (:tbz  #b00110110)
                                       (:tbnz #b00110111))))
                         (a64-emit buf (logior (ash opcode 24)
                                               (ash bit 19)
                                               (ash (logand -1 #x3FFF) 5)
                                               +a64-x15+)))))
                   (a64-str-width buf +a64-x16+ +a64-x17+ 0 *aarch64-serial-width*)
                   (when *aarch64-serial-ring*
                     ;; ...and into the ring: x16 is the byte, x15/x17 are free again
                     ;;   ldurh w15, [x17]          ; count mod 65536 = where it goes
                     ;;   strb  w16, [x17+16, x15]
                     ;;   count + 1 -> [x17]        ; after the byte, so a reader never
                     ;;                             ; counts a byte not yet written
                     (a64-load-imm64 buf +a64-x17+ *aarch64-serial-ring*)
                     (a64-ldr-width buf +a64-x15+ +a64-x17+ 0 1)
                     (a64-add-imm buf +a64-x17+ +a64-x17+ 16)
                     (a64-emit buf (logior #x38206800 (ash +a64-x15+ 16) (ash +a64-x17+ 5) +a64-x16+)) ; strb w16,[x17,x15]
                     (a64-sub-imm buf +a64-x17+ +a64-x17+ 16)
                     (a64-ldr-width buf +a64-x15+ +a64-x17+ 0 2)
                     (a64-add-imm buf +a64-x15+ +a64-x15+ 1)
                     (a64-str-width buf +a64-x15+ +a64-x17+ 0 2)))))
               ((= code #x0301)
                ;; Serial read: poll UART until a byte is available,
                ;; return tagged fixnum char code in x0.
                ;; Ready-poll is PARAMETERIZED via *aarch64-serial-rx-poll*,
                ;; mirroring the TX side above.  Default '(#x18 4 :tbnz) is
                ;; PL011 (wait while UARTFR.RXFE is set); the BCM2835 mini UART
                ;; supplies '(#x14 0 :tbz) (wait while AUX_MU_LSR.bit0 clear).
                ;; Hardcoding this was why the Pi Zero 2 W could print but not
                ;; read — invisible under QEMU raspi3b, which is a PL011.
                ;; load UART base into x17
                (a64-load-imm64 buf +a64-x17+ *aarch64-serial-base*)
                ;; poll loop (2 instructions), flag read at width 2 like TX:
                ;;   ldr w15, [x17, #offset]
                (destructuring-bind (offset bit polarity) *aarch64-serial-rx-poll*
                  (a64-ldr-width buf +a64-x15+ +a64-x17+ offset 2)   ; x15: x18 is the convention base
                  ;;   tb(n)z x15, #bit, -4    ; loop while not-ready
                  ;; TB(N)Z encoding: b5|011011|op|b40|imm14|Rt
                  (let ((opcode (ecase polarity
                                  (:tbz  #b00110110)
                                  (:tbnz #b00110111))))
                    (a64-emit buf (logior (ash opcode 24)
                                          (ash bit 19)
                                          (ash (logand -1 #x3FFF) 5)  ; imm14 = -1
                                          +a64-x15+))))
                ;; read data register at the configured width (0 = byte for
                ;; PL011, 2 = 32-bit for the mini UART's AUX_MU_IO_REG)
                (a64-ldr-width buf +a64-x0+ +a64-x17+ 0 *aarch64-serial-width*)
                ;; tag as fixnum: lsl x0, x0, #1
                (a64-lsl-imm buf +a64-x0+ +a64-x0+ 1))
               ((= code #x0302)
                ;; DSB SY barrier: force all previous memory accesses to complete
                ;; Required on AArch64 with MMU off (Normal Non-cacheable) to
                ;; prevent write buffer reordering between peripheral pages
                (a64-dsb buf #xF))  ;; SY = full system
               ((= code #x0303)
                ;; Jump to address: untag V0 (ASR 1), BR x0
                (a64-asr-imm buf +a64-x0+ +a64-x0+ 1)
                (a64-br buf +a64-x0+))
               ((= code #x0304)
                ;; WFI: Wait For Interrupt (sleep until next IRQ)
                (a64-emit buf #xD503207F))
               ((= code #x0310)
                ;; RDTSC equivalent: read the generic timer counter into X0 (VR).
                ;; VIRTUAL counter, not physical — see +sysreg-cntvct-el0+.  This
                ;; read used to be CNTPCT_EL0, which FAULTS at EL0: on hosted
                ;; aarch64 every (rdtsc) raised SIGILL, and because Modus installs
                ;; a SIGILL handler the fault was swallowed and the call quietly
                ;; returned 0 instead of crashing.
                ;; The LSL is not cosmetic: a value register holds a TAGGED word,
                ;; and a raw counter with its low bit set has the cons tag (0x1),
                ;; so any code that let the value reach the GC or a type test was
                ;; handing them a wild pointer half the time.  Tag it as a fixnum.
                (a64-mrs buf +a64-x0+ +sysreg-cntvct-el0+)
                (a64-lsl-imm buf +a64-x0+ +a64-x0+ 1))
               ((= code #x0311)
                ;; CNTFRQ_EL0: counter ticks per second.  Same tagging rule.
                ;; Firmware programs this register; it reads 0 if firmware did
                ;; not, which callers must treat as "frequency unknown".
                (a64-mrs buf +a64-x0+ +sysreg-cntfrq-el0+)
                (a64-lsl-imm buf +a64-x0+ +a64-x0+ 1))
               ((= code #x0320)
                ;; SETUP-IRQ: virtual timer init (always) + GICv2 (conditional)
                ;; Save x0/x16 — TRAP is inline, compiler doesn't know we clobber them
                (a64-str-pre buf +a64-x0+ +a64-sp+ -16)
                (a64-str-pre buf +a64-x16+ +a64-sp+ -16)
                ;; GICv2 only on QEMU virt (not RPi, not fixpoint)
                (when *aarch64-setup-irq-enable*
                  ;; GIC distributor enable: GICD_CTLR = 1
                  (a64-load-imm64 buf +a64-x16+ #x08000000)
                  (a64-load-imm64 buf +a64-x0+ 1)
                  (a64-str-width buf +a64-x0+ +a64-x16+ 0 2)
                  ;; Enable virtual timer PPI (INTID 27): GICD_ISENABLER0[27] = 1
                  ;; GICD_ISENABLER0 at GICD_base+0x100 — load full address (STUR max offset=255)
                  (a64-load-imm64 buf +a64-x16+ #x08000100)
                  (a64-load-imm64 buf +a64-x0+ #x08000000)  ; 1<<27
                  (a64-str-width buf +a64-x0+ +a64-x16+ 0 2)
                  ;; Enable E1000 PCI INTA SPI (INTID 35): GICD_ISENABLER1[3] = 1
                  ;; GICD_ISENABLER1 at GICD_base+0x104 — covers INTIDs 32-63
                  (a64-load-imm64 buf +a64-x16+ #x08000104)
                  (a64-load-imm64 buf +a64-x0+ 8)  ; 1<<3 = INTID 35
                  (a64-str-width buf +a64-x0+ +a64-x16+ 0 2)
                  ;; GIC CPU interface enable: GICC_CTLR = 1
                  (a64-load-imm64 buf +a64-x16+ #x08010000)
                  (a64-load-imm64 buf +a64-x0+ 1)
                  (a64-str-width buf +a64-x0+ +a64-x16+ 0 2)
                  ;; GICC_PMR = 0xFF (accept all priorities)
                  (a64-load-imm64 buf +a64-x0+ #xFF)
                  (a64-str-width buf +a64-x0+ +a64-x16+ 4 2))
                ;; Virtual timer: always init (works on virt, RPi, fixpoint)
                ;; CNTV_TVAL_EL0 = 62500 (1ms at 62.5MHz)
                (a64-load-imm64 buf +a64-x0+ 62500)
                (a64-emit buf #xD51BE300)  ; MSR CNTV_TVAL_EL0, x0
                ;; Enable timer: CNTV_CTL_EL0 = 1
                (a64-load-imm64 buf +a64-x0+ 1)
                (a64-emit buf #xD51BE320)  ; MSR CNTV_CTL_EL0, x0
                ;; NOTE: IRQs stay masked. WFI wakes on pending timer PPI
                ;; even with PSTATE.I=1. io-delay re-arms timer before WFI.
                ;; Restore x16/x0 (reverse order)
                (a64-ldr-post buf +a64-x16+ +a64-sp+ 16)
                (a64-ldr-post buf +a64-x0+ +a64-sp+ 16))
               ((= code #x0321)
                ;; TIMER-REARM: re-arm virtual timer (always emit on AArch64)
                (a64-load-imm64 buf +a64-x0+ 62500)
                (a64-emit buf #xD51BE300))  ; MSR CNTV_TVAL_EL0, x0
               ((= code #x0323)
                ;; UNMASK-IRQS: clear DAIF.{I,F} so IRQ and FIQ both fire.
                ;; Used by per-test deadline mechanism.  FIQ matters because
                ;; on QEMU virt the vtimer fires as Group 0 (which the GICv2
                ;; non-secure CPU interface routes as FIQ, vector entry 6),
                ;; not as IRQ (vector entry 5).  Unmasking I alone leaves
                ;; FIQ masked and the vtimer goes silent.
                ;; MSR DAIFClr, #3 — encoding 0xD50343FF (imm=3 = I+F).
                (a64-emit buf #xD50343FF))
               ((= code #x0400)
                ;; switch-idle-stack: set SP to per-CPU idle-stack-top
                (a64-load-percpu-base buf +a64-x16+ +a64-x17+)
                (a64-ldr-unsigned buf +a64-x16+ +a64-x16+ #x38)
                (a64-add-imm buf +a64-sp+ +a64-x16+ 0))
               ((and *aarch64-linux-mode* (= code #x0500))
                ;; Linux sys-exit: V0 (x0) = TAGGED exit status.  exit_group(2) = 94.
                ;; asr x0, x0, #1 (untag); mov x8, #94; svc #0.
                ;; The untag is what x64, i386, arm32 and RISC-V do; without it every
                ;; aarch64 image (Linux and the Darwin host) exited with TWICE the code
                ;; -- (uiop:quit 1) was 2, (uiop:quit 3) was 6 -- and only 0 survived.
                (a64-asr-imm buf +a64-x0+ +a64-x0+ 1)
                (a64-load-imm64 buf +a64-x8+ 94)
                (a64-svc buf 0))      ; SVC #0
               ((= code #x0502)
                ;; Generic 3-arg Linux syscall — AArch64 ABI.
                ;;   Inputs: V0=x0=syscall#(tagged), V1=x1=arg1(tagged),
                ;;           V2=x2=arg2(tagged), V3=x3=arg3(tagged).
                ;;   Output: V0=x0=result(tagged).
                ;; Linux AArch64 syscall ABI:
                ;;   x8 = syscall number (raw)
                ;;   x0..x5 = args (raw)
                ;;   SVC #0; result in x0 (raw).
                ;;
                ;; cl-fileio.lisp uses x86-64 syscall numbers — remap
                ;; to AArch64 generic ABI in Linux mode.  For numerical
                ;; remaps the dispatch is a cmp/csel chain.  For the
                ;; few syscalls whose AArch64 equivalent takes a
                ;; different arg shape (open → openat needs AT_FDCWD
                ;; prepended; stat → newfstatat similarly; unlink/mkdir/
                ;; rename → ...at), they're handled via a `%linux-*`
                ;; helper defun in the build script rather than here —
                ;; the trap just does straight numerical remap.
                ;;
                ;; Untag args into x9/x10 first to avoid clobbering
                ;; x0/x1 mid-shuffle.
                (a64-asr-imm buf +a64-x10+ +a64-x3+ 1)  ; x10 = arg3 untag
                (a64-asr-imm buf +a64-x9+  +a64-x2+ 1)  ; x9  = arg2 untag
                (a64-asr-imm buf +a64-x8+  +a64-x0+ 1)  ; x8  = syscall# untag
                (a64-asr-imm buf +a64-x0+  +a64-x1+ 1)  ; x0  = arg1 untag
                (a64-mov-reg buf +a64-x1+ +a64-x9+)     ; x1  = arg2
                (a64-mov-reg buf +a64-x2+ +a64-x10+)    ; x2  = arg3
                ;; Args 4-6 are zero (x3 still held arg3 TAGGED, x4/x5 are
                ;; saved locals): a syscall that reads a fourth argument -- WAIT4's
                ;; RUSAGE -- must not get a pointer-shaped leftover.  See the x64 arm.
                (a64-mov-reg buf +a64-x3+ +a64-xzr+)
                (a64-mov-reg buf +a64-x4+ +a64-xzr+)
                (a64-mov-reg buf +a64-x5+ +a64-xzr+)
                ;; AArch64 Linux: remap x86-64 syscall numbers to AArch64
                ;; generic ABI numbers via a sequence of cmp/csel.  Skip
                ;; the remap path on bare-metal (no Linux syscalls).
                (when *aarch64-linux-mode*
                  ;; Remap table for one-to-one cases (same arg shape).
                  ;; Format: ((x64-num . aarch64-num) ...).
                  ;;
                  ;; A MISSING ENTRY IS NOT A NO-OP — it is a wrong syscall.
                  ;; An unmapped number passes through to SVC as-is, so it
                  ;; names whatever AArch64 assigned to it.  The socket
                  ;; entries below were absent until 2026-08-31: net/hosted-
                  ;; sockets.lisp issues socket=41/connect=42 (x86-64
                  ;; numbering), and on AArch64 41 is pivot_root and 42 is
                  ;; nfsservctl, so EVERY socket-connect returned -1 and the
                  ;; hosted aarch64 CLI had no working networking at all —
                  ;; ql:quickload could not fetch, and quicklisp:setup came
                  ;; back with dists=NIL.  Symptom was indistinguishable from
                  ;; a network/firewall problem; curl from the same box
                  ;; reached the server fine.  When adding a syscall to the
                  ;; hosted layer, ADD IT HERE TOO or it silently calls
                  ;; something else.
                  (a64-emit-syscall-remap buf))
                (a64-svc buf 0)                       ; SVC #0
                (a64-lsl-imm buf +a64-x0+ +a64-x0+ 1)) ; tag result
               ((and *aarch64-linux-mode* (= code #x050B))
                ;; Generic 6-arg Linux syscall (compile-syscall6) — AArch64 ABI.
                ;;   Inputs: V0..V6 = num,a1..a6 (tagged) = x0,x1,x2,x3,x19,x20,x21.
                ;;   Output: V0 = x0 = result (tagged).  Same remap as 0x0502.
                ;; (0x0507 is unlinkat on AArch64, so syscall6 could never be the
                ;; generic call here before this arm existed.)
                (a64-asr-imm buf +a64-x9+  +a64-x1+  1)   ; a1
                (a64-asr-imm buf +a64-x10+ +a64-x2+  1)   ; a2
                (a64-asr-imm buf +a64-x12+ +a64-x3+  1)   ; a3
                (a64-asr-imm buf +a64-x13+ +a64-x19+ 1)   ; a4
                (a64-asr-imm buf +a64-x14+ +a64-x20+ 1)   ; a5
                (a64-asr-imm buf +a64-x15+ +a64-x21+ 1)   ; a6
                (a64-asr-imm buf +a64-x8+  +a64-x0+  1)   ; syscall# untag
                (let ((done (and *aarch64-darwin-syscall-slot* (incf *mvm-label-counter*))))
                  (when done (a64-emit-darwin-native-syscall buf done))
                  (a64-emit-syscall-remap buf)             ; x11, x17 are the remap temps
                  (a64-mov-reg buf +a64-x0+ +a64-x9+)
                  (a64-mov-reg buf +a64-x1+ +a64-x10+)
                  (a64-mov-reg buf +a64-x2+ +a64-x12+)
                  (a64-mov-reg buf +a64-x3+ +a64-x13+)
                  (a64-mov-reg buf +a64-x4+ +a64-x14+)
                  (a64-mov-reg buf +a64-x5+ +a64-x15+)
                  (a64-svc buf 0)
                  (when done (a64-set-label buf done))
                  (a64-lsl-imm buf +a64-x0+ +a64-x0+ 1)))
               ((= code #x0503)
                ;; Raw 3-arg Linux syscall — args passed untagged as-is.
                ;;   V0=x0=syscall#(tagged), V1-V3 = raw args.
                ;;   Output: V0=x0=result(raw, untagged).
                (a64-asr-imm buf +a64-x8+ +a64-x0+ 1)  ; x8 = syscall# untag
                (a64-mov-reg buf +a64-x0+ +a64-x1+)    ; x0 = arg1 raw
                (a64-mov-reg buf +a64-x1+ +a64-x2+)    ; x1 = arg2 raw
                (a64-mov-reg buf +a64-x2+ +a64-x3+)    ; x2 = arg3 raw
                (a64-svc buf 0))
               ((and *aarch64-linux-mode* (= code #x0540))
                ;; %SPAWN-THREAD — clone(2) a NATIVE OS THREAD.  The AArch64
                ;; twin of translate-x64's #x0540, whose comment says why this
                ;; is a stub and not a syscall6: clone returns TWICE, the child
                ;; with the parent's FP and every other register, so it must
                ;; branch off here, before any compiled Lisp touches a frame.
                ;;   x0 = entry (tagged raw address of a 0-arg native function)
                ;;   x1 = stack top (tagged, 16-aligned)   x2 = tid word (tagged)
                ;; Parent: x0 = child TID (or -errno), tagged; x1..x3 kept.
                ;; Child: FP = LR = 0, BLR entry on its own stack, then exit(93)
                ;; — the THREAD, never exit_group.
                ;;
                ;; clone(flags, newsp, parent_tid, tls, child_tid) — the
                ;; generic-ABI argument order, not x86-64's.  Same flags,
                ;; 0x350F00: VM|FS|FILES|SIGHAND|THREAD|SYSVSEM|PARENT_SETTID|
                ;; CHILD_CLEARTID (the join is the kernel zeroing the tid word).
                ;; Never CLONE_SETTLS (0x80000): the tls passed is 0, and the
                ;; flag would zero the child's TPIDR_EL0.
                ;; THE CHILD TAKES ITS OWN WINDOW BEFORE IT RUNS ANY LISP.  It is
                ;; born with the parent's delta, and a child that called its
                ;; trampoline that way stored argument counts in the PARENT's
                ;; nargs slot between the parent's store and its callee's read:
                ;; with the image-wide arity check, MAKE-THREAD faulted on the
                ;; parent in two runs of three.  The spawner leaves the child's
                ;; prepared delta at #x10005020 (x64's +STW-CLONE-TLS-ADDR+, which
                ;; x64 hands to CLONE_SETTLS) until the child acknowledges; 0 =
                ;; none prepared, and it stays on the parent's.  Set here and not
                ;; by CLONE_SETTLS, so that Linux, Darwin's pthread key and the
                ;; host shim's slot are one path.
                ;;
                ;; x9 carries the entry into the child: every register but x0
                ;; and SP is copied.  x4/x5/x8 are saved around this arm
                ;; (*A64-LOCAL-SCRATCH-TRAPS*).
                (a64-stp-pre buf +a64-x1+ +a64-x2+ +a64-sp+ -32)
                (a64-stp-offset buf +a64-x3+ +a64-x9+ +a64-sp+ 16)
                (a64-asr-imm buf +a64-x9+ +a64-x0+ 1)          ; entry
                (a64-asr-imm buf +a64-x1+ +a64-x1+ 1)          ; newsp
                (a64-asr-imm buf +a64-x2+ +a64-x2+ 1)          ; parent_tid
                (a64-mov-reg buf +a64-x4+ +a64-x2+)            ; child_tid
                (a64-movz buf +a64-x3+ 0 0)                    ; tls: unused
                (a64-movz buf +a64-x0+ #x0F00 0)
                (a64-movk buf +a64-x0+ #x0035 1)               ; flags
                (a64-movz buf +a64-x8+ 220 0)                  ; SYS_clone
                (a64-svc buf 0)
                (let ((child (incf *mvm-label-counter*))
                      (done (incf *mvm-label-counter*)))
                  (a64-cmp-imm buf +a64-x0+ 0)
                  (let ((i (a64-current-index buf)))
                    (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i child :bcond))
                  ;; ---- PARENT ----
                  (a64-lsl-imm buf +a64-x0+ +a64-x0+ 1)
                  (a64-ldp-offset buf +a64-x3+ +a64-x9+ +a64-sp+ 16)
                  (a64-ldp-post buf +a64-x1+ +a64-x2+ +a64-sp+ 32)
                  (let ((i (a64-current-index buf)))
                    (a64-b buf 0) (a64-add-fixup buf i done :b))
                  ;; ---- CHILD: SP = its own stack top ----
                  (a64-set-label buf child)
                  (a64-movz buf +a64-x29+ 0 0)
                  (a64-movz buf +a64-x30+ 0 0)
                  (when *a64-tls-window*
                    (let ((none (incf *mvm-label-counter*)))
                      (a64-load-conv-addr buf +a64-x17+ #x10005020)
                      (a64-ldr-unsigned buf +a64-x0+ +a64-x17+ 0)
                      (a64-cmp-imm buf +a64-x0+ 0)
                      (let ((i (a64-current-index buf)))
                        (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i none :bcond))
                      (a64-emit-set-thread-delta buf)
                      (a64-set-label buf none)))
                  (a64-blr buf +a64-x9+)
                  (a64-movz buf +a64-x0+ 0 0)
                  (a64-movz buf +a64-x8+ 93 0)                 ; SYS_exit (thread)
                  (a64-svc buf 0)
                  (a64-brk buf 0)                              ; unreachable
                  (a64-set-label buf done)))
               ((and (or *aarch64-linux-mode* *a64-tls-window*) (= code #x0542))
                ;; %GC-SAFE-ENTER — this thread is about to BLOCK (a futex wait,
                ;; a sleep) holding no heap pointer in a register: publish its
                ;; SP and frontier and mark it SAFE, so a region-0 collector
                ;; scans its stack instead of waiting for it.  A no-op until
                ;; stop-the-world is armed.  Returns NIL.
                (when *a64-tls-window*
                  (let ((skip (incf *mvm-label-counter*)))
                    (a64-stw-table buf +a64-x9+ skip)
                    (a64-stw-token-and-rec buf +a64-x9+ +a64-x13+ +a64-x14+)
                    (when *aarch64-linux-mode*
                      (a64-r0-count-snapshot buf +a64-x10+ +a64-x11+ +a64-x12+))
                    (a64-stw-publish buf +a64-x14+ 2)
                    ;; A collector may be asleep waiting for exactly this
                    ;; (THE WAITS SLEEP).  x0 is the result, set below.
                    (when *aarch64-linux-mode*
                      (a64-stp-pre buf +a64-x1+ +a64-x2+ +a64-sp+ -16)
                      (a64-stp-pre buf +a64-x3+ +a64-x8+ +a64-sp+ -16)
                      (a64-stw-wake-collector buf)
                      (a64-ldp-post buf +a64-x3+ +a64-x8+ +a64-sp+ 16)
                      (a64-ldp-post buf +a64-x1+ +a64-x2+ +a64-sp+ 16))
                    (a64-set-label buf skip)))
                (a64-mov-reg buf +a64-x0+ +a64-x26+))
               ((and (or *aarch64-linux-mode* *a64-tls-window*) (= code #x0544))
                ;; %GC-COLLECT-NOW — enter the collector with no allocation to
                ;; follow: the caller has set the limit to the pointer, so the
                ;; trampoline collects the ACTIVE region (for the lock arena's
                ;; refill, region 0 — net/hosted-sync.lisp).  Returns NIL.
                (a64-mov-reg buf +a64-x16+ +a64-x24+)
                (a64-blr buf +a64-x28+)
                (a64-mov-reg buf +a64-x0+ +a64-x26+))
               ((and (or *aarch64-linux-mode* *a64-tls-window*) (= code #x0543))
                ;; %GC-SAFE-LEAVE — running again: mark RUNNING, then (after a
                ;; full barrier, so a collector that has not seen us running
                ;; has set its flag where we can see it) check the flag.  Held:
                ;; go back to SAFE — the collector may be scanning this stack,
                ;; which has not changed since %GC-SAFE-ENTER published it —
                ;; wait for the flag to clear, and try again.  Returns NIL.
                (when *a64-tls-window*
                  (let* ((skip (incf *mvm-label-counter*))
                         (again (incf *mvm-label-counter*))
                         (spin (incf *mvm-label-counter*))
                         ;; RUNNING with the flag clear -- but a WHOLE region-0
                         ;; collection may have come and gone while this thread
                         ;; was safe (a sleep), and nothing else reloads x24/x25
                         ;; (translate-x64's EMIT-X64-GC-SAFE-TRAP).
                         (running (incf *mvm-label-counter*)))
                    (a64-stw-table buf +a64-x9+ skip)
                    (a64-stw-token-and-rec buf +a64-x9+ +a64-x13+ +a64-x14+)
                    (a64-set-label buf again)
                    (a64-load-real-addr buf +a64-x11+ (conv-real +a64-stw-flag-addr+))
                    (a64-movz buf +a64-x10+ 3 0)                    ; running
                    (a64-str-unsigned buf +a64-x10+ +a64-x14+ #x68)
                    (a64-dmb buf #xB)
                    (a64-ldar buf +a64-x12+ +a64-x11+)
                    (a64-cmp-imm buf +a64-x12+ 0)
                    (let ((i (a64-current-index buf)))
                      (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i running :bcond))
                    (a64-movz buf +a64-x10+ 2 0)                    ; safe again
                    (a64-dmb buf #xB)
                    (a64-str-unsigned buf +a64-x10+ +a64-x14+ #x68)
                    (if *aarch64-linux-mode*
                        ;; HOSTED: the collector may have seen RUNNING and
                        ;; gone to sleep on it; wake it, then sleep until the
                        ;; flag clears (THE WAITS SLEEP).  x0-x3 and x8 (a
                        ;; local register) are saved around the calls.
                        (progn
                          (a64-stp-pre buf +a64-x0+ +a64-x1+ +a64-sp+ -16)
                          (a64-stp-pre buf +a64-x2+ +a64-x3+ +a64-sp+ -16)
                          (a64-stp-pre buf +a64-x8+ +a64-x9+ +a64-sp+ -16)
                          (a64-stw-wake-collector buf)
                          (a64-stw-wait-release buf)
                          (a64-ldp-post buf +a64-x8+ +a64-x9+ +a64-sp+ 16)
                          (a64-ldp-post buf +a64-x2+ +a64-x3+ +a64-sp+ 16)
                          (a64-ldp-post buf +a64-x0+ +a64-x1+ +a64-sp+ 16))
                        (progn
                          ;; sched_yield clobbers x0/x8, and x8 is a local register.
                          (a64-stp-pre buf +a64-x0+ +a64-x8+ +a64-sp+ -16)
                          (a64-set-label buf spin)
                          (a64-sched-yield buf)
                          (a64-ldar buf +a64-x12+ +a64-x11+)
                          (a64-cmp-imm buf +a64-x12+ 0)
                          (let ((i (a64-current-index buf)))
                            (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i spin :bcond))
                          (a64-ldp-post buf +a64-x0+ +a64-x8+ +a64-sp+ 16)))
                    ;; No look at region 0's block here: still SAFE, the next
                    ;; collection may be half done (translate-x64's
                    ;; EMIT-X64-GC-SAFE-TRAP).
                    (let ((i (a64-current-index buf)))
                      (a64-b buf 0) (a64-add-fixup buf i again :b))
                    (a64-set-label buf running)
                    (let ((back (incf *mvm-label-counter*)))
                      (emit-aarch64-stw-refresh buf back)
                      (a64-set-label buf back))
                    (a64-set-label buf skip)))
                (a64-mov-reg buf +a64-x0+ +a64-x26+))
               ((and (or *aarch64-linux-mode* *a64-tls-window*) (= code #x0541))
                ;; %SET-THREAD-DELTA — THIS thread's per-thread-window delta
                ;; (x0, tagged).  Linux: TPIDR_EL0 directly.  Darwin: the host
                ;; shim stores it in the reserved pthread key
                ;; (+A64-DARWIN-SYS-SET-THREAD-DELTA+).  Host shim: the host
                ;; thread's TLS slot, written here directly.  Returns 0.
                (a64-asr-imm buf +a64-x0+ +a64-x0+ 1)
                (a64-emit-set-thread-delta buf)
                (a64-movz buf +a64-x0+ 0 0))
               ((and *aarch64-linux-mode* (= code #x0505))
                ;; LINUX-ALARM: AArch64 setitimer(ITIMER_REAL, &new, NULL).
                ;; V0 = duration in seconds (tagged; 0 = clear).
                ;; AArch64 generic ABI removed alarm(2); use setitimer (103).
                ;; struct itimerval is 32 bytes:
                ;;   it_interval.tv_sec  @ 0  = 0
                ;;   it_interval.tv_usec @ 8  = 0
                ;;   it_value.tv_sec     @ 16 = duration
                ;;   it_value.tv_usec    @ 24 = 0
                ;; We stage it at fixed BSS slot 0x100002A0..0x100002C0 (registered
                ;; as :A64-ITIMERVAL in mvm/fixed-addresses.lisp).  It was 0x10000280,
                ;; whose first 8 bytes were argv[2]'s copy (0x10000248..0x10000287).
                ;; Default SIGALRM action is process termination, which is
                ;; what we want for fork-file's per-file timeout — the
                ;; child gets killed, parent wait4 returns, we move on.
                (a64-asr-imm buf +a64-x10+ +a64-x0+ 1)  ; x10 = seconds untag
                (a64-load-conv-addr buf +a64-x9+ #x100002A0)
                (a64-str-unsigned buf +a64-xzr+ +a64-x9+ 0)   ; it_interval.tv_sec
                (a64-str-unsigned buf +a64-xzr+ +a64-x9+ 8)   ; it_interval.tv_usec
                (a64-str-unsigned buf +a64-x10+ +a64-x9+ 16)  ; it_value.tv_sec = N
                (a64-str-unsigned buf +a64-xzr+ +a64-x9+ 24)  ; it_value.tv_usec
                (a64-mov-reg buf +a64-x1+ +a64-x9+)     ; new = &itimerval
                (a64-movz buf +a64-x0+ 0 0)             ; which = ITIMER_REAL
                (a64-movz buf +a64-x2+ 0 0)             ; old = NULL
                (a64-movz buf +a64-x8+ 103 0)
                (a64-svc buf 0)
                (a64-lsl-imm buf +a64-x0+ +a64-x0+ 1))
               ((and *aarch64-linux-mode* (= code #x0504))
                ;; LINUX-MMAP-SHARED-PAGE: anonymous MAP_SHARED mmap.
                ;; V0(x0) = size (tagged); result = mmap address (tagged).
                ;; Equivalent to mmap(NULL, size, PROT_RW,
                ;;   MAP_SHARED|MAP_ANONYMOUS, -1, 0) — 6-arg syscall.
                ;; AArch64 mmap syscall # = 222.
                (a64-asr-imm buf +a64-x1+ +a64-x0+ 1)   ; x1 = size
                (a64-movz buf +a64-x0+ 0 0)             ; x0 = NULL
                (a64-movz buf +a64-x2+ 3 0)             ; x2 = PROT_RW
                (a64-movz buf +a64-x3+ #x21 0)          ; x3 = MAP_SHARED|MAP_ANON
                ;; x4 = -1 (fd) via MOVN
                (a64-emit buf (logior #x92800000 (ash 0 5) +a64-x4+))
                (a64-movz buf +a64-x5+ 0 0)             ; x5 = offset
                (a64-movz buf +a64-x8+ 222 0)
                (a64-svc buf 0)
                (a64-lsl-imm buf +a64-x0+ +a64-x0+ 1))  ; tag result
               ((and *aarch64-linux-mode* (= code #x0506))
                ;; LINUX-OPENAT: AArch64 openat(AT_FDCWD, path, flags, mode).
                ;;   Inputs: V1=path-addr(tagged), V2=flags(tagged), V3=mode(tagged).
                ;;   Output: V0 = fd or -errno (tagged).
                ;; AArch64 removed the legacy `open(2)` from the generic
                ;; ABI; the replacement is `openat(2)` (syscall 56) with
                ;; an extra `dirfd` arg (-100 = AT_FDCWD → relative to CWD).
                ;; All five existing cl-fileio.lisp open paths funnel
                ;; through `(syscall3 2 path flags mode)` — they instead
                ;; emit trap 0x0506 on Linux/AArch64 builds (see
                ;; cl-fileio override in build script).
                ;;   x0 = -100 (AT_FDCWD)
                ;;   x1 = untagged path-addr (V1 >> 1)
                ;;   x2 = untagged flags     (V2 >> 1)
                ;;   x3 = untagged mode      (V3 >> 1)
                ;;   x8 = 56; SVC #0; LSL x0 by 1 to re-tag.
                (a64-asr-imm buf +a64-x10+ +a64-x3+ 1)  ; x10 = mode
                (a64-asr-imm buf +a64-x9+  +a64-x2+ 1)  ; x9  = flags
                (a64-asr-imm buf +a64-x1+  +a64-x1+ 1)  ; x1  = path
                ;; x0 = -100 (AT_FDCWD) — MOVN to load negative 16-bit.
                ;; MOVN Xd, #imm16 = 0x92800000 | (imm16<<5) | Rd.
                ;; -100 = ~99 → MOVN x0, #99.
                (a64-emit buf (logior #x92800000 (ash 99 5) +a64-x0+))
                (a64-mov-reg buf +a64-x2+ +a64-x9+)
                (a64-mov-reg buf +a64-x3+ +a64-x10+)
                (a64-movz buf +a64-x8+ 56 0)
                (a64-svc buf 0)
                (a64-lsl-imm buf +a64-x0+ +a64-x0+ 1))
               ((and *aarch64-linux-mode* (= code #x0507))
                ;; LINUX-UNLINKAT: AArch64 unlinkat(AT_FDCWD, path, 0).
                ;; Caller: V1 = path-addr (tagged), V2/V3 ignored.
                (a64-asr-imm buf +a64-x1+ +a64-x1+ 1)   ; x1 = path
                (a64-emit buf (logior #x92800000 (ash 99 5) +a64-x0+))  ; x0 = -100
                (a64-movz buf +a64-x2+ 0 0)             ; x2 = 0 (flags)
                (a64-movz buf +a64-x8+ 35 0)            ; unlinkat
                (a64-svc buf 0)
                (a64-lsl-imm buf +a64-x0+ +a64-x0+ 1))
               ((and *aarch64-linux-mode* (= code #x0508))
                ;; LINUX-NEWFSTATAT: stat(path, buf) via newfstatat(AT_FDCWD,
                ;;   path, buf, AT_NO_AUTOMOUNT=0).  V1=path, V2=buf, V3 ignored.
                (a64-asr-imm buf +a64-x9+ +a64-x2+ 1)   ; x9 = buf
                (a64-asr-imm buf +a64-x1+ +a64-x1+ 1)   ; x1 = path
                (a64-emit buf (logior #x92800000 (ash 99 5) +a64-x0+))  ; x0 = -100
                (a64-mov-reg buf +a64-x2+ +a64-x9+)     ; x2 = buf
                (a64-movz buf +a64-x3+ 0 0)             ; x3 = 0 (flags)
                (a64-movz buf +a64-x8+ 79 0)            ; newfstatat
                (a64-svc buf 0)
                (a64-lsl-imm buf +a64-x0+ +a64-x0+ 1))
               ((and *aarch64-linux-mode* (= code #x0509))
                ;; LINUX-MKDIRAT: mkdirat(AT_FDCWD, path, mode).  V1=path, V2=mode.
                (a64-asr-imm buf +a64-x9+ +a64-x2+ 1)   ; x9 = mode
                (a64-asr-imm buf +a64-x1+ +a64-x1+ 1)   ; x1 = path
                (a64-emit buf (logior #x92800000 (ash 99 5) +a64-x0+))  ; x0 = -100
                (a64-mov-reg buf +a64-x2+ +a64-x9+)
                (a64-movz buf +a64-x8+ 34 0)            ; mkdirat
                (a64-svc buf 0)
                (a64-lsl-imm buf +a64-x0+ +a64-x0+ 1))
               ((and *aarch64-linux-mode* (= code #x050A))
                ;; LINUX-RENAMEAT: renameat(AT_FDCWD, old, AT_FDCWD, new).
                ;; V1=old, V2=new.
                (a64-asr-imm buf +a64-x9+ +a64-x2+ 1)   ; x9 = new
                (a64-asr-imm buf +a64-x1+ +a64-x1+ 1)   ; x1 = old
                (a64-emit buf (logior #x92800000 (ash 99 5) +a64-x0+))  ; x0 = AT_FDCWD
                (a64-emit buf (logior #x92800000 (ash 99 5) +a64-x2+))  ; x2 = AT_FDCWD
                (a64-mov-reg buf +a64-x3+ +a64-x9+)
                (a64-movz buf +a64-x8+ 38 0)            ; renameat
                (a64-svc buf 0)
                (a64-lsl-imm buf +a64-x0+ +a64-x0+ 1))
               ((and *aarch64-linux-mode* (= code #x0531))
                ;; %MMAP-EXEC-PAGE (WS4 JIT exec-memory primitive; arch-neutral
                ;; trap — x64 uses the same #x0531).  V0(x0)=size(tagged);
                ;; result = address (tagged).
                ;;
                ;; SAVE-AND-DIE (lib/save-image.lisp): when the boot stub mapped
                ;; the fixed RWX JIT arena, its bump word at 0x10000F58 is
                ;; non-zero and pages are bump-allocated from it exactly like
                ;; the bare-metal arm below — so every process puts its JIT
                ;; pages (and the GC bitmaps, which come through this trap) at
                ;; the same addresses, and a snapshot can carry [arena, bump)
                ;; verbatim.  Bump word 0 (no arena: an older stub, or the
                ;; kernel refused the fixed mapping) falls back to the
                ;; historical mmap(NULL, size, PROT_RWX=7, MAP_PRIVATE|MAP_ANON
                ;; =0x22, -1, 0); mmap = 222.
                (a64-asr-imm buf +a64-x1+ +a64-x0+ 1)        ; x1 = size
                (a64-add-imm buf +a64-x1+ +a64-x1+ 15)
                (a64-lsr-imm buf +a64-x1+ +a64-x1+ 4)
                (a64-lsl-imm buf +a64-x1+ +a64-x1+ 4)        ; 16-align size
                (a64-load-conv-addr buf +a64-x9+ (a64-gc-stat-addr #x10000F58)) ; x9 = &bump
                (a64-ldr-unsigned buf +a64-x10+ +a64-x9+ 0)  ; x10 = cur
                (let ((cbz-at (a64-current-index buf)))
                  (a64-emit buf 0)                           ; CBZ x10 -> fallback
                  (a64-add-reg buf +a64-x12+ +a64-x10+ +a64-x1+ 0 0) ; new = cur+size
                  (a64-str-unsigned buf +a64-x12+ +a64-x9+ 0)
                  (a64-lsl-imm buf +a64-x0+ +a64-x10+ 1)     ; tagged result
                  (let ((b-at (a64-current-index buf)))
                    (a64-emit buf 0)                         ; B -> done
                    (setf (aref (a64-buffer-code buf) cbz-at)
                          (logior #xB4000000
                                  (ash (- (a64-current-index buf) cbz-at) 5)
                                  +a64-x10+))
                    ;; fallback: x0 still holds the tagged size.
                    (a64-asr-imm buf +a64-x1+ +a64-x0+ 1)   ; x1 = size
                (a64-movz buf +a64-x0+ 0 0)             ; x0 = NULL
                (a64-movz buf +a64-x2+ 7 0)             ; x2 = PROT_READ|WRITE|EXEC
                (a64-movz buf +a64-x3+ #x22 0)          ; x3 = MAP_PRIVATE|MAP_ANON
                (a64-emit buf (logior #x92800000 (ash 0 5) +a64-x4+)) ; x4 = -1 (fd)
                (a64-movz buf +a64-x5+ 0 0)             ; x5 = offset
                (a64-movz buf +a64-x8+ 222 0)
                (a64-svc buf 0)
                (a64-lsl-imm buf +a64-x0+ +a64-x0+ 1)  ; tag result
                    (setf (aref (a64-buffer-code buf) b-at)
                          (logior #x14000000 (- (a64-current-index buf) b-at))))))
               ((= code #x0531)
                ;; BARE-METAL %MMAP-EXEC-PAGE: no mmap — bump-allocate from the
                ;; reserved JIT code region [%JIT-EXEC-LO, %JIT-EXEC-HI) -- on the Pi
                ;; [0x09000000, 0x0D000000).  The
                ;; bare-metal page tables map all RAM Normal-WB with no PXN/UXN
                ;; (block attr 0x701), so the region is already executable; the
                ;; #x0533 DC CVAU / IC IVAU flush provides SMC coherency.  The
                ;; bump pointer lives at %JIT-EXEC-BUMP (Pi: 0x08FFFFF0); real-hardware DRAM is NOT
                ;; zeroed, so a range check re-initialises it on first use
                ;; (garbage/0 -> region base) instead of trusting a boot zero.
                ;; V0(x0)=size(tagged); result = tagged 16-aligned address.
                (a64-asr-imm buf +a64-x1+ +a64-x0+ 1)        ; x1 = size
                (a64-add-imm buf +a64-x1+ +a64-x1+ 15)
                (a64-lsr-imm buf +a64-x1+ +a64-x1+ 4)
                (a64-lsl-imm buf +a64-x1+ +a64-x1+ 4)        ; 16-align size
                (a64-load-conv-addr buf +a64-x9+ (%jit-exec-bump))  ; x9  = &bump
                (a64-ldr-unsigned buf +a64-x10+ +a64-x9+ 0)  ; x10 = cur
                (a64-load-conv-addr buf +a64-x11+ (%jit-exec-lo)) ; x11 = lo
                (a64-load-conv-addr buf +a64-x12+ (%jit-exec-hi)) ; x12 = hi
                ;; CSEL Xd, Xn, Xm, cond: Xd = cond ? Xn : Xm — Rn is bits 5-9,
                ;; Rm bits 16-20.  (First cut had Rn/Rm swapped: the garbage-
                ;; reset arm was a no-op and the valid-pointer arm clobbered to
                ;; base, so EVERY page allocated at 0x14000000 and overlapped.)
                (a64-cmp-reg buf +a64-x10+ +a64-x11+)
                (a64-emit buf (logior #x9A800000 (ash +a64-x10+ 16)
                                      (ash 3 12) (ash +a64-x11+ 5) +a64-x10+)) ; CSEL x10,x11,x10,LO
                (a64-cmp-reg buf +a64-x10+ +a64-x12+)
                (a64-emit buf (logior #x9A800000 (ash +a64-x10+ 16)
                                      (ash 2 12) (ash +a64-x11+ 5) +a64-x10+)) ; CSEL x10,x11,x10,HS
                (a64-add-reg buf +a64-x12+ +a64-x10+ +a64-x1+ 0 0) ; new = cur+size
                (a64-str-unsigned buf +a64-x12+ +a64-x9+ 0)
                (a64-lsl-imm buf +a64-x0+ +a64-x10+ 1))      ; tagged result
               ((= code #x0532)
                ;; %JIT-CALL (arch-neutral trap; x64 uses the same #x0532).
                ;; V0(x0) = entry byte-address as a TAGGED fixnum (word =
                ;; addr<<1).  Untag (ASR 1), then BLR it.  BLR clobbers x30
                ;; (our own return address), so save/restore the caller's LR
                ;; across the call via a pre/post-indexed stack slot.  The
                ;; JIT'd thunk sets up its own AAPCS frame and returns its
                ;; value in x0 — which IS VR on AArch64 (vreg-vr → x0), so no
                ;; extra move is needed.
                (a64-asr-imm buf +a64-x0+ +a64-x0+ 1)     ; x0 = raw entry addr
                (a64-str-pre buf +a64-x30+ +a64-sp+ -16)  ; STR x30,[sp,#-16]!
                (a64-blr buf +a64-x0+)                     ; call (result → x0)
                (a64-ldr-post buf +a64-x30+ +a64-sp+ 16)) ; LDR x30,[sp],#16
               ((= code #x0533)
                ;; %JIT-ICACHE-FLUSH base len (arch-neutral trap; NO-OP on x64).
                ;; After writing native bytes into a %mmap-exec-page region,
                ;; make them fetchable: clean the D-cache to PoU then invalidate
                ;; the I-cache over [base, base+len).  x86-64 needs none of this
                ;; (coherent I-fetch); AArch64 does, or the core executes stale
                ;; I-cache — a SILENT failure (works under qemu-user, crashes on
                ;; real Cortex-A hardware).  Stride 16 = the ARMv8 minimum cache
                ;; line; a stride no larger than the true line size is always
                ;; safe (redundant maintenance is harmless), so this is correct
                ;; on any implementation without reading CTR_EL0.
                ;; V0(x0)=base(tagged, page-aligned), V1(x1)=len(tagged).
                (a64-asr-imm buf +a64-x9+ +a64-x0+ 1)     ; x9  = base (raw)
                (a64-asr-imm buf +a64-x10+ +a64-x1+ 1)    ; x10 = len
                (a64-add-reg buf +a64-x10+ +a64-x9+ +a64-x10+ 0 0) ; x10 = end
                ;; D-cache clean to PoU
                (a64-mov-reg buf +a64-x14+ +a64-x9+)      ; cursor = base
                (let ((d-top (a64-current-index buf)))
                  (a64-emit buf (logior #xD50B7B20 +a64-x14+)) ; DC CVAU, x14
                  (a64-add-imm buf +a64-x14+ +a64-x14+ 16)
                  (a64-cmp-reg buf +a64-x14+ +a64-x10+)
                  (a64-bcond buf +cc-cc+ (- d-top (a64-current-index buf)))) ; B.LO
                (a64-dsb buf #xB)                          ; DSB ISH
                ;; I-cache invalidate to PoU
                (a64-mov-reg buf +a64-x14+ +a64-x9+)      ; cursor = base
                (let ((i-top (a64-current-index buf)))
                  (a64-emit buf (logior #xD50B7520 +a64-x14+)) ; IC IVAU, x14
                  (a64-add-imm buf +a64-x14+ +a64-x14+ 16)
                  (a64-cmp-reg buf +a64-x14+ +a64-x10+)
                  (a64-bcond buf +cc-cc+ (- i-top (a64-current-index buf)))) ; B.LO
                (a64-dsb buf #xB)                          ; DSB ISH
                (a64-isb buf))                             ; ISB
               ((and *aarch64-linux-mode* (= code #x0534))
                ;; %JIT-FREE-PAGE base len — munmap(addr, len).  aarch64=215.
                ;; Reclaims a transient JIT exec page (x64 = no-op); reclaim is
                ;; runtime-gated to *jit-reclaim-on* (currently off; flip round).
                (a64-asr-imm buf +a64-x0+ +a64-x0+ 1)     ; x0 = addr
                (a64-asr-imm buf +a64-x1+ +a64-x1+ 1)     ; x1 = len
                (a64-movz buf +a64-x8+ 215 0)             ; munmap
                (a64-svc buf 0)
                (a64-lsl-imm buf +a64-x0+ +a64-x0+ 1))    ; tag result
               ((= code #x0534)
                ;; BARE-METAL %JIT-FREE-PAGE: the bump region is never
                ;; reclaimed (and reclaim is runtime-gated off anyway) — no-op.
                (a64-movz buf +a64-x0+ 0 0))
               ((= code #x0510)
                ;; SETJMP: Save SP, FP (X29), return-IP to 0x10000180/188/190.
                ;; First call: return NIL (=X26=0) in X0.  On longjmp:
                ;; execution resumes here with X0 = T (#xDEAD1009).
                ;;
                ;; RAW-ADDR-AUDIT: writes RAW SP, RAW FP, RAW IP into the
                ;; three handler-state slots (8 bytes each).  These slots
                ;; are read RAW by the sync-exception handler at entry
                ;; offset 0x200 (boot-aarch64.lisp::emit-aarch64-exception-vectors
                ;; entry 4) and by the IRQ deadline handler at entry
                ;; offset 0x280 — both restore SP from slot 180 and BR
                ;; to slot 190.  Nothing reads these via mem-ref :u64,
                ;; so NO SHL convention applies (unlike the GC metadata
                ;; at 0x10000068+).  Treat slots 180/188/190 + the
                ;; per-fork handler-stack frames as raw-only.
                ;; Mirrors x64 #x0510 (translate-x64.lisp:584).  Saved IP
                ;; is the byte AFTER the trap block — both first-call and
                ;; longjmp-call land there.  No skip-branch needed.
                ;;
                ;; Phase 3(b): if the per-fork handler-stack push helper
                ;; is registered, BL it FIRST so the OUTER 180/188/190
                ;; triple gets saved before this SETJMP overwrites it.
                ;; BL clobbers x30, so we save/restore the caller's LR
                ;; via scratch slot 0x10000FF0 (unused elsewhere).
                ;; CLEAR-HANDLER and LONGJMP (later steps) will pop the
                ;; outer triple back into 180/188/190.
                ;;
                ;; #307: a RUNTIME-JIT page has no labels, so it reaches the
                ;; same helper through the VA slot the boot stub filled in.
                ;; If NEITHER route exists the page must be REJECTED -- a
                ;; jmpbuf save with no frame push leaves the OUTER handler-case
                ;; disarmed and the next error escapes.  Rejection travels as a
                ;; flag the caller checks, never as a signal (see
                ;; *a64-jit-page-reject*: the condition being reported IS that
                ;; handler frames are unreliable here).  Emission continues
                ;; either way so the buffer stays well-formed.
                (unless (a64-emit-handler-helper-call-framed buf :push)
                  (setq *a64-jit-page-reject* t))
                ;; x6/x7 (V9/V10 local registers) are not in the jmpbuf: park
                ;; them in this frame's (otherwise unused) V9/V10 spill slots
                ;; and reload them at the landing point below, on both the
                ;; first-call and the longjmp path.  A thrower's chain
                ;; clobbers them freely (its epilogues never run).
                (a64-store-spill buf +a64-x6+ +vreg-v9+)
                (a64-store-spill buf +a64-x7+ +vreg-v10+)
                (a64-store-spill buf +a64-x4+ +vreg-v11+)
                (a64-store-spill buf +a64-x5+ +vreg-v12+)
                (a64-store-spill buf +a64-x8+ +vreg-v13+)
                (a64-load-tls-addr buf +a64-x16+ #x10000180 +a64-x17+)
                (a64-add-imm buf +a64-x17+ +a64-sp+ 0)        ; mov x17, sp
                (a64-str-unsigned buf +a64-x17+ +a64-x16+ 0)
                (a64-str-unsigned buf +a64-x29+ +a64-x16+ 8)
                ;; ADR x17, <after-mov-x0> — placeholder, patched below.
                (let ((adr-idx (a64-current-index buf)))
                  (a64-emit buf 0)  ; placeholder for ADR x17
                  (a64-str-unsigned buf +a64-x17+ +a64-x16+ 16)
                  (a64-mov-reg buf +a64-x0+ +a64-x26+)         ; first-time return = NIL
                  ;; AFTER this point execution falls through.  ADR target is here.
                  (let ((return-idx (a64-current-index buf)))
                    (when *a64-x18-base*           ; x18 = convention base again
                      (a64-load-real-addr buf +a64-x18+ (conv-real +a64-conv-base+)))
                    (a64-load-spill buf +a64-x6+ +vreg-v9+)
                    (a64-load-spill buf +a64-x7+ +vreg-v10+)
                    (a64-load-spill buf +a64-x4+ +vreg-v11+)
                    (a64-load-spill buf +a64-x5+ +vreg-v12+)
                    (a64-load-spill buf +a64-x8+ +vreg-v13+)
                    (let* ((byte-off (* (- return-idx adr-idx) 4))
                           (immlo (logand byte-off 3))
                           (immhi (logand (ash byte-off -2) #x7FFFF)))
                      (setf (aref (a64-buffer-code buf) adr-idx)
                            (logior (ash immlo 29)
                                    (ash #b10000 24)
                                    (ash immhi 5)
                                    17))))))
               ((= code #x0511)
                ;; LONGJMP: Restore SP, FP, IP from 0x10000180.
                ;; Set X0 = T (#xDEAD1009). BR to saved IP.
                ;;
                ;; RAW-ADDR-AUDIT: BR x16/x17 below jumps to a raw
                ;; native address read from slot 0x10000180+16.  That
                ;; slot is written by SETJMP (trap #x0510) with the
                ;; resume-PC of the active handler-case.  If LONGJMP
                ;; ever fires with no handler-case armed (slot=0), we
                ;; BR to 0 and wedge.  In normal use the sync-exception
                ;; handler at entry-4 takes that "no handler" path
                ;; *before* SVC #x0511 ever executes, so the trap body
                ;; assumes a handler is armed — but a stale call-ind to
                ;; this trap from outside a handler-case would skip the
                ;; pre-check.  TODO: prepend a CBZ x16, halt to be safe.
                ;;
                ;; Phase 3(d): if the per-fork pop helper is wired up,
                ;; we copy the inner 180/188/190 triple to scratch
                ;; slots (mirrors x64 #x10000C10/18/20), BL pop so
                ;; that 180/188/190 now hold the OUTER handler-case,
                ;; then restore SP/FP/IP from scratch.  The outer
                ;; becomes active for any future sync exception that
                ;; fires AFTER we BR back into the body.  When depth
                ;; is zero the pop helper writes zeros — same as the
                ;; pre-Phase-3 LONGJMP-then-CLEAR semantics.
                (cond
                  ((or *aarch64-handler-pop-label*
                       (and *aarch64-jit-mode* *aarch64-jit-handler-va-slots-p*))
                   ;; Read current 180/188/190 → scratch 0xC10/C18/C20.
                   (a64-load-tls-addr buf +a64-x16+ #x10000180 +a64-x17+)
                   (a64-load-tls-addr buf +a64-x17+ #x10000C10 +a64-x15+)
                   (a64-ldr-unsigned buf +a64-x15+ +a64-x16+ 0)
                   (a64-str-unsigned buf +a64-x15+ +a64-x17+ 0)
                   (a64-ldr-unsigned buf +a64-x15+ +a64-x16+ 8)
                   (a64-str-unsigned buf +a64-x15+ +a64-x17+ 8)
                   (a64-ldr-unsigned buf +a64-x15+ +a64-x16+ 16)
                   (a64-str-unsigned buf +a64-x15+ +a64-x17+ 16)
                   ;; Pop the handler stack — overwrites 180/188/190
                   ;; with outer (or zeros if depth==0).  No need to
                   ;; preserve x30 here: we BR to scratch-IP at the end
                   ;; rather than returning.
                   ;; Call handler_pop (BL by label in a baked image, or through
                   ;; the VA slot from a runtime-JIT page — #307).
                   (a64-emit-handler-helper-call buf :pop)
                   ;; Restore inner SP/FP/IP from scratch.
                   (a64-load-tls-addr buf +a64-x17+ #x10000C10 +a64-x16+)
                   (a64-ldr-unsigned buf +a64-x16+ +a64-x17+ 0)
                   (a64-add-imm buf +a64-sp+ +a64-x16+ 0)
                   (a64-ldr-unsigned buf +a64-x29+ +a64-x17+ 8)
                   (a64-ldr-unsigned buf +a64-x16+ +a64-x17+ 16)
                   (a64-load-imm64 buf +a64-x0+ #xDEAD1009)
                   (a64-br buf +a64-x16+))
                  (t
                   (a64-load-tls-addr buf +a64-x16+ #x10000180 +a64-x17+)
                   (a64-ldr-unsigned buf +a64-x17+ +a64-x16+ 0)  ; saved SP
                   (a64-add-imm buf +a64-sp+ +a64-x17+ 0)
                   (a64-ldr-unsigned buf +a64-x29+ +a64-x16+ 8)  ; FP
                   (a64-ldr-unsigned buf +a64-x17+ +a64-x16+ 16) ; IP
                   (a64-load-imm64 buf +a64-x0+ #xDEAD1009)      ; T
                   (a64-br buf +a64-x17+))))
               ((= code #x0512)
                ;; CLEAR-HANDLER: Phase 3(c) — BL the per-fork handler
                ;; stack POP helper if it's wired up.  The helper either
                ;; reloads slot 0x10000180/188/190 from frame[depth-1]
                ;; (uncovering the outer handler-case) OR — when depth
                ;; is zero — writes zeros to slot 180/188/190 so the
                ;; sync-exception handler still sees "no handler"
                ;; (legacy semantics).  Preserves X0 (the handler-case
                ;; body's return value); see emit-aarch64-handler-helpers
                ;; — only x9..x13 are touched.
                ;;
                ;; Fall back to the simple STR XZR if helpers aren't
                ;; registered (non-unified caller or pre-Phase-3 build).
                (cond
                  ;; save caller x30 to 0x10000FF0 (slot reserved for trap-time
                  ;; LR scratch by Phase 3(b)), call handler_pop by label or —
                  ;; from a runtime-JIT page — through the VA slot (#307).
                  ((a64-emit-handler-helper-call-framed buf :pop))
                  (t
                   (a64-load-tls-addr buf +a64-x16+ #x10000180 +a64-x17+)
                   (a64-str-unsigned buf +a64-xzr+ +a64-x16+ 0))))
               ((= code #x0513)
                ;; SAVE-OUTER: copy slot 0x10000180/188/190 → 0x100001A0/1A8/1B0.
                ;; Used by fork-file to establish a "fallback" handler that
                ;; the IRQ deadline can longjmp to even when slot 180 has
                ;; been zeroed by a per-test CLEAR-HANDLER.
                (a64-load-tls-addr buf +a64-x16+ #x10000180 +a64-x17+)
                (a64-load-tls-addr buf +a64-x17+ #x100001C0 +a64-x15+)
                (a64-ldr-unsigned buf +a64-x15+ +a64-x16+ 0)
                (a64-str-unsigned buf +a64-x15+ +a64-x17+ 0)
                (a64-ldr-unsigned buf +a64-x15+ +a64-x16+ 8)
                (a64-str-unsigned buf +a64-x15+ +a64-x17+ 8)
                (a64-ldr-unsigned buf +a64-x15+ +a64-x16+ 16)
                (a64-str-unsigned buf +a64-x15+ +a64-x17+ 16))
               ((= code #x0514)
                ;; CLEAR-OUTER: zero slot 0x100001C0 so the IRQ handler
                ;; falls through to "no handler".
                (a64-load-tls-addr buf +a64-x16+ #x100001C0 +a64-x17+)
                (a64-str-unsigned buf +a64-xzr+ +a64-x16+ 0))
               ((= code #x0515)
                ;; RESTORE-OUTER: copy slot 0x100001C0/1C8/1D0 → 0x10000180/188/190.
                ;; Re-establishes the fork-file outer handler-case as
                ;; slot 180's value, so a subsequent SETJMP overwriting
                ;; slot 180 doesn't lose the outer.  Counterpart to
                ;; SAVE-OUTER (#x0513).  Use case: between per-test
                ;; handler-cases inside fork-file's thunk, where the
                ;; previous test's CLEAR-HANDLER zeroed slot 180.
                (a64-load-tls-addr buf +a64-x16+ #x100001C0 +a64-x17+)
                (a64-load-tls-addr buf +a64-x17+ #x10000180 +a64-x15+)
                (a64-ldr-unsigned buf +a64-x15+ +a64-x16+ 0)
                (a64-str-unsigned buf +a64-x15+ +a64-x17+ 0)
                (a64-ldr-unsigned buf +a64-x15+ +a64-x16+ 8)
                (a64-str-unsigned buf +a64-x15+ +a64-x17+ 8)
                (a64-ldr-unsigned buf +a64-x15+ +a64-x16+ 16)
                (a64-str-unsigned buf +a64-x15+ +a64-x17+ 16))
               ((= code #x0530)
                ;; COPY-OVERFLOW-ARGS — mirrors translate-x64.lisp:711.
                ;; Read dynamic nargs from slot 0x10000150, then copy stack
                ;; args 4..min(nargs,23) from caller's frame ([FP+80+(i-4)*8])
                ;; into the callee's local frame slots ([FP + frame-slot-base
                ;; + i*-8]) so emit-rest-prologue's cond ladder can stack-load
                ;; them uniformly.  Without this trap, AArch64 hit the SVC
                ;; fallback (sync exception → halt at boot 'B .') whenever a
                ;; &rest function was called.  Confirmed cause of the
                ;; AArch64-ANSI hang at make-package → %mapcar-…-designator →
                ;; nreverse → rplacd (2-arg call to a &rest defun).
                ;;
                ;; Scratch: x9 (count, then temp), x10 (src ptr), x11 (dst ptr).
                ;; x16/x17 used by load-imm64 sequences.  We DO NOT touch
                ;; x12-x15 either, since the IR allocator skips them but
                ;; the rest of the function still expects them stable.
                ;;
                ;; Layout (matches x64 cap of 24 total args):
                ;;   load nargs (32-bit zero-extend to x9 — strip any noise
                ;;             SET-NARGS writes only 16 bits).
                ;;   cmp w9, #5; b.lt done            (no overflow)
                ;;   cmp w9, #24; b.le nocap; mov w9, #24
                ;;   sub w9, w9, #4
                ;;   add x10, x29, #80   (src = FP + 80)
                ;;   sub x11, x29, #96   (dst = FP - 96, slot 4 raw offset)
                ;; loop:
                ;;   cbz w9, done
                ;;   ldr x16, [x10]; str x16, [x11]
                ;;   add x10, x10, #8; sub x11, x11, #8; sub w9, w9, #1
                ;;   b loop
                ;; done:
                (a64-load-tls-addr buf +a64-x17+ #x10000150 +a64-x9+)
                ;; ldr w9, [x17] — read 32-bit nargs (zero-extends to x9)
                (a64-ldr-width buf 9 +a64-x17+ 0 2)
                ;; cmp w9, #5  (32-bit subs-imm form: SF=0)
                ;; Encoding: 31|30 28|24 22|21|imm12|Rn|Rd  for SUBS imm:
                ;;   sf=0, op=1 (SUB), S=1 (set flags), 100010, sh=0, imm12, Rn, Rd=31(wzr)
                ;; Easier: use existing helper.  a64-cmp-imm is sf=1; we need
                ;; a 32-bit cmp for the zero-extended w9, but a 64-bit cmp
                ;; gives the same result here (w9 only holds 32 bits).
                (a64-cmp-imm buf 9 5)
                ;; b.lt done — placeholder; back-patched after loop end.
                (let ((blt-idx (a64-current-index buf)))
                  (a64-emit buf 0)   ; B.LT placeholder
                  ;; cmp w9, #64  (CALL-ARGUMENTS-LIMIT; was 24 — 33..64 handled
                  ;; by emit-rest-prologue's variable-index :aref loop)
                  ;; 121 = +apply-spread-max+ positional + the tail-list word
                  ;; of a +rest-tail-nargs+ (254) call
                  (a64-cmp-imm buf 9 121)
                  ;; b.le nocap (skip "mov w9, 120")
                  (let ((ble-idx (a64-current-index buf)))
                    (a64-emit buf 0)   ; B.LE placeholder
                    ;; movz w9, #121 — w9 = 121 (caps high nargs)
                    (a64-movz buf 9 121 0)
                    ;; nocap:
                    (let ((nocap-idx (a64-current-index buf)))
                      ;; patch ble → nocap
                      (let* ((bo (* (- nocap-idx ble-idx) 4))
                             (imm19 (logand (ash bo -2) #x7FFFF)))
                        (setf (aref (a64-buffer-code buf) ble-idx)
                              (logior #x54000000 (ash imm19 5) #b1101)))) ; LE
                    ;; sub w9, w9, #4
                    (a64-sub-imm buf 9 9 4)
                    ;; add x10, x29, #(bias + save-area) — src ptr.  x29 is the
                    ;; frame BOTTOM, so the incoming overflow area is above it.
                    (a64-add-imm buf 10 +a64-x29+ (a64-fp-off +a64-save-area+))
                    ;; add x11, x29, #(slot 4) — dst ptr
                    (a64-add-imm buf 11 +a64-x29+ (a64-frame-slot-offset 4))
                    ;; loop:
                    (let ((loop-idx (a64-current-index buf)))
                      ;; cbz w9, done — 32-bit CBZ
                      (let ((cbz-idx (a64-current-index buf)))
                        (a64-emit buf 0)   ; CBZ placeholder
                        ;; ldr x16, [x10]
                        (a64-ldr-unsigned buf +a64-x16+ 10 0)
                        ;; str x16, [x11]
                        (a64-str-unsigned buf +a64-x16+ 11 0)
                        ;; add x10, x10, #(stride) — caller's :push stride
                        ;; (16 in Linux/aligned mode, 8 in bare-metal).
                        ;; Mismatching this corrupts the copied args the
                        ;; same way the static frame-enter copy did
                        ;; before the corresponding fix in <#x0100>.
                        (a64-add-imm buf 10 10
                                     (if *aarch64-stack-align-16* 16 8))
                        ;; sub x11, x11, #8 — dst stride is the frame
                        ;; slot pitch (always 8), independent of push
                        ;; mode — frame slots are densely packed in our
                        ;; spill area.
                        (a64-sub-imm buf 11 11 8)
                        ;; sub w9, w9, #1
                        (a64-sub-imm buf 9 9 1)
                        ;; b loop
                        (let* ((bo (* (- loop-idx (a64-current-index buf)) 4))
                               (imm26 (logand (ash bo -2) #x3FFFFFF)))
                          (a64-emit buf (logior #x14000000 imm26)))
                        ;; done:
                        (let ((done-idx (a64-current-index buf)))
                          ;; patch CBZ → done
                          (let* ((bo (* (- done-idx cbz-idx) 4))
                                 (imm19 (logand (ash bo -2) #x7FFFF)))
                            (setf (aref (a64-buffer-code buf) cbz-idx)
                                  (logior #x34000000 (ash imm19 5) 9)))
                          ;; patch initial B.LT → done
                          (let* ((bo (* (- done-idx blt-idx) 4))
                                 (imm19 (logand (ash bo -2) #x7FFFF)))
                            (setf (aref (a64-buffer-code buf) blt-idx)
                                  (logior #x54000000 (ash imm19 5) #b1011))))))))) ; LT
               ((= code #x0520)
                ;; INSTALL-SIGNAL-HANDLERS — AArch64 Linux.  Mirror of
                ;; translate-x64.lisp trap #x0520.  Installs SIGSEGV(11),
                ;; SIGBUS(7), SIGFPE(8), SIGILL(4) via rt_sigaction
                ;; (syscall 134).  The handler is an embedded asm stub —
                ;; NOT a Lisp function — because Lisp entry would allocate
                ;; stack/GC, both unsafe in signal context.
                ;;
                ;; Stub semantics: if a handler-case is active (saved SP
                ;; at #x10000180 != 0), pop the handler stack INLINE,
                ;; restore SP/FP/PC, jump back with x0 = T (#xDEAD1009).
                ;; Otherwise sys_exit(139).
                ;;
                ;; Branches inside the stub are manually patched (record
                ;; index, emit placeholder, compute offset, patch in
                ;; place) instead of using the fixup table — the fixup
                ;; resolver may not run for this emit context.
                ;;
                ;; Without this trap, CAR/CDR on non-NIL non-cons (and
                ;; other faulting fast-paths) propagate the SIGSEGV out
                ;; to qemu's "uncaught target signal 11" handler and kill
                ;; the fork — explaining the "uncatchable runtime EVAL
                ;; SEGV" pattern that pre-stamped probes 56491-56493 and
                ;; prestamped most of the documentation / defmethod /
                ;; gensym test clusters.

                ;; --- Branch past the embedded stub on this exec path ---
                (let ((past-stub-b-idx (a64-current-index buf)))
                  (a64-emit buf #x14000000)   ; B #0 — patched below.

                  ;; ============================================================
                  ;; Embedded signal handler stub.  Entry: x0=signum,
                  ;; x1=siginfo*, x2=ucontext*.  We don't touch ucontext.
                  ;; ============================================================
                  (let ((stub-start-idx (a64-current-index buf)))

                    ;; THIS thread's fault record first, where it is per thread
                    ;; (THE FAULT RECORD IS PER THREAD), so every path below --
                    ;; the handler, a fault inside a collection, no handler --
                    ;; has it; and a fault in this thread's collector stops
                    ;; here (A FAULT INSIDE A COLLECTION STOPS THE PROCESS).
                    (when (a64-fault-rec-p)
                      (a64-emit-fault-record buf)
                      (a64-emit-gc-fault-check buf))

                    ;; x9/x10/x11 = saved SP / FP / PC.
                    ;; THIS thread's slots (the fault is delivered on the
                    ;; faulting thread; its delta register is intact).
                    (a64-load-real-addr buf +a64-x16+ (conv-real #x10000180))
                    (a64-add-thread-delta buf +a64-x16+ +a64-x9+)
                    (a64-ldur buf +a64-x9+  +a64-x16+ 0)
                    (a64-ldur buf +a64-x10+ +a64-x16+ 8)
                    (a64-ldur buf +a64-x11+ +a64-x16+ 16)

                    ;; If x9 == 0, no handler active → exit path.
                    ;; CBZ x9, #0 — patched to jump to exit-label.
                    (let ((cbz-exit-idx (a64-current-index buf)))
                      (a64-emit buf (logior #xB4000000 9))    ; CBZ x9
                      ;; Record the signal (x0) for %TAKE-PENDING-FAULT: the
                      ;; handler-case dispatch builds the condition from it.
                      ;; Per thread, it was recorded above; else the
                      ;; process-global word, moved with the region.
                      (unless (a64-fault-rec-p) (a64-emit-fault-record buf))
                      ;; The recovered-fault COUNT at 0x10000CA0, as on x64:
                      ;; %HC-FAULT-FIXUP compares it with the last count it
                      ;; saw to tell a fresh fault (the shared-store guard's
                      ;; UDF among them) from a stale condition.  Atomic: two
                      ;; threads can fault at once.
                      (a64-load-real-addr buf +a64-x16+ (conv-real #x10000CA0))
                      (a64-ldxr buf +a64-x17+ +a64-x16+)
                      (a64-add-imm buf +a64-x17+ +a64-x17+ 1)
                      (a64-stxr buf +a64-x13+ +a64-x17+ +a64-x16+)
                      (a64-emit buf (logior #xB5000000 (ash (logand -3 #x7FFFF) 5) 13)) ; CBNZ x13, ldxr

                      ;; ---- Inline handler-stack pop ----
                      ;; depth at #x10010000 ; frames at #x10010008 + depth*24.
                      ;; Scratch: x12 = depth-addr, x13 = depth, x14 = frame
                      ;; ptr, x15 = slot ptr (#x10000180), x16 = temp.
                      (a64-load-real-addr buf +a64-x12+ (conv-real #x10010000))
                      (a64-add-thread-delta buf +a64-x12+ +a64-x13+)
                      (a64-ldur buf +a64-x13+ +a64-x12+ 0)
                      (a64-load-real-addr buf +a64-x15+ (conv-real #x10000180))
                      (a64-add-thread-delta buf +a64-x15+ +a64-x14+)
                      ;; If depth == 0, write zeros to slot then skip.
                      (let ((cbz-zero-idx (a64-current-index buf)))
                        (a64-emit buf (logior #xB4000000 13))  ; CBZ x13

                        ;; --- depth > 0 branch: depth--, copy frame ---
                        (a64-sub-imm buf +a64-x13+ +a64-x13+ 1)
                        (a64-str-unsigned buf +a64-x13+ +a64-x12+ 0)
                        ;; Hosted: a frame past the window's 170 is in this
                        ;; window's extension (THE HANDLER-FRAME STACK HAS
                        ;; NO SILENT CEILING, AArch64): x14 = [+0x5600] +
                        ;; (depth-170)*24.  The push that stored it reserved
                        ;; the extension.
                        (let ((blo-idx nil) (b-win-idx nil))
                          (when *aarch64-linux-mode*
                            (a64-cmp-imm buf +a64-x13+ +a64-hstack-win-frames+)
                            (setq blo-idx (a64-current-index buf))
                            (a64-bcond buf +cc-cc+ 0)                  ; B.LO window
                            (a64-load-real-addr buf +a64-x14+ (conv-real +a64-hstack-ext-addr+))
                            (a64-add-thread-delta buf +a64-x14+ +a64-x16+)
                            (a64-ldur buf +a64-x14+ +a64-x14+ 0)
                            (a64-sub-imm buf +a64-x16+ +a64-x13+ +a64-hstack-win-frames+)
                            (a64-add-reg buf +a64-x14+ +a64-x14+ +a64-x16+ 0 4)
                            (a64-add-reg buf +a64-x14+ +a64-x14+ +a64-x16+ 0 3)
                            (setq b-win-idx (a64-current-index buf))
                            (a64-emit buf #x14000000)                  ; B copy
                            (let ((code (a64-buffer-code buf)))
                              (setf (aref code blo-idx)
                                    (logior (aref code blo-idx)
                                            (ash (logand (- (a64-current-index buf) blo-idx) #x7FFFF) 5)))))
                          (a64-add-imm buf +a64-x14+ +a64-x12+ 8)        ; 0x10010008
                          (a64-lsl-imm buf +a64-x16+ +a64-x13+ 4)        ; depth*16
                          (a64-add-reg buf +a64-x14+ +a64-x14+ +a64-x16+ 0 0)
                          (a64-lsl-imm buf +a64-x16+ +a64-x13+ 3)        ; depth*8
                          (a64-add-reg buf +a64-x14+ +a64-x14+ +a64-x16+ 0 0)
                          (when b-win-idx
                            (let ((code (a64-buffer-code buf)))
                              (setf (aref code b-win-idx)
                                    (logior #x14000000
                                            (logand (- (a64-current-index buf) b-win-idx) #x3FFFFFF))))))
                        (a64-ldur buf +a64-x16+ +a64-x14+ 0)
                        (a64-stur buf +a64-x16+ +a64-x15+ 0)
                        (a64-ldur buf +a64-x16+ +a64-x14+ 8)
                        (a64-stur buf +a64-x16+ +a64-x15+ 8)
                        (a64-ldur buf +a64-x16+ +a64-x14+ 16)
                        (a64-stur buf +a64-x16+ +a64-x15+ 16)
                        ;; Jump past zero branch.
                        (let ((b-after-pop-idx (a64-current-index buf)))
                          (a64-emit buf #x14000000)             ; B #0

                          ;; zero-depth target: write zeros to slot.
                          (let ((zero-target-idx (a64-current-index buf)))
                            (a64-stur buf +a64-xzr+ +a64-x15+ 0)
                            (a64-stur buf +a64-xzr+ +a64-x15+ 8)
                            (a64-stur buf +a64-xzr+ +a64-x15+ 16)

                            ;; after-pop target: restore SP/FP, x0=T, BR PC.
                            (let ((after-pop-idx (a64-current-index buf)))
                              ;; mov sp, x9  →  ADD sp, x9, #0.
                              (a64-add-imm buf +a64-sp+ +a64-x9+ 0)
                              (a64-mov-reg buf +a64-x29+ +a64-x10+)
                              ;; x0 = T = #xDEAD1009.
                              (a64-movz buf +a64-x0+ #x1009 0)
                              (a64-movk buf +a64-x0+ #xDEAD 1)
                              ;; BR x11.
                              (a64-emit buf (logior #xD61F0000 (ash +a64-x11+ 5)))

                              ;; --- exit label: exit_group(139) ---
                              ;;
                              ;; 94 (exit_group), NOT 93 (exit).  `exit' ends
                              ;; only the calling thread, leaving the group
                              ;; leader an unreapable zombie and any sibling
                              ;; parked in futex_wait forever unwoken — a
                              ;; faulting threaded program then HANGS instead
                              ;; of reporting.  Identical bug to x86-64's
                              ;; 60-vs-231; see translate-x64.lisp.
                              (let ((exit-label-idx (a64-current-index buf)))
                                ;; SAY WHY (translate-x64's exit path has the
                                ;; story): one line from this thread's record
                                ;; and exit 70, not a bare 139.
                                (when (a64-fault-rec-p)
                                  (a64-emit-fault-report buf "with no handler armed" "stopping."
                                                         +a64-uncaught-fault-exit-code+))
                                (a64-movz buf +a64-x0+ 139 0)
                                (a64-movz buf +a64-x8+ 94 0)
                                (a64-svc buf 0)

                                ;; ============================================
                                ;; Patch in-stub branches (instruction-offset
                                ;; relative).  Note: B/CBZ imm fields are
                                ;; signed; logand with mask clips correctly
                                ;; for positive forward jumps used here.
                                ;; ============================================

                                ;; CBZ x9 → exit-label.
                                (let* ((off (- exit-label-idx cbz-exit-idx))
                                       (imm19 (logand off #x7FFFF))
                                       (code (a64-buffer-code buf)))
                                  (setf (aref code cbz-exit-idx)
                                        (logior (aref code cbz-exit-idx)
                                                (ash imm19 5))))
                                ;; CBZ x13 → zero-depth target.
                                (let* ((off (- zero-target-idx cbz-zero-idx))
                                       (imm19 (logand off #x7FFFF))
                                       (code (a64-buffer-code buf)))
                                  (setf (aref code cbz-zero-idx)
                                        (logior (aref code cbz-zero-idx)
                                                (ash imm19 5))))
                                ;; B (in depth-decrement branch) → after-pop.
                                (let* ((off (- after-pop-idx b-after-pop-idx))
                                       (imm26 (logand off #x3FFFFFF))
                                       (code (a64-buffer-code buf)))
                                  (setf (aref code b-after-pop-idx)
                                        (logior (aref code b-after-pop-idx)
                                                imm26)))

                                ;; ============================================
                                ;; Past stub — install handler.
                                ;; ============================================
                                (let ((past-stub-idx (a64-current-index buf)))

                                  ;; Patch the initial "B past_stub" branch.
                                  (let* ((off (- past-stub-idx past-stub-b-idx))
                                         (imm26 (logand off #x3FFFFFF))
                                         (code (a64-buffer-code buf)))
                                    (setf (aref code past-stub-b-idx)
                                          (logior (aref code past-stub-b-idx)
                                                  imm26)))

                                  ;; SUB sp, sp, #32 — reserve sigaction.
                                  (a64-emit buf #xD10083FF)

                                  ;; ADR x16, stub-start — sa_handler.
                                  (let ((adr-idx (a64-current-index buf)))
                                    (a64-emit buf (logior #x10000000 +a64-x16+))
                                    (let* ((byte-off (* (- stub-start-idx adr-idx) 4))
                                           (immlo (logand byte-off 3))
                                           (immhi (logand (ash byte-off -2) #x7FFFF))
                                           (code (a64-buffer-code buf)))
                                      (setf (aref code adr-idx)
                                            (logior (aref code adr-idx)
                                                    (ash immlo 29)
                                                    (ash #b10000 24)
                                                    (ash immhi 5)))))
                                  ;; STR x16, [sp, #0].
                                  (a64-str-unsigned buf +a64-x16+ +a64-sp+ 0)

                                  ;; sa_flags = SA_SIGINFO | SA_NODEFER = 0x40000004,
                                  ;; | SA_ONSTACK (0x08000000) on hosted Linux:
                                  ;; the stub runs on the thread's alternate
                                  ;; stack, so a fault that IS the stack running
                                  ;; out is handled (STACK-EXHAUSTED) instead of
                                  ;; the kernel killing the process for want of
                                  ;; a frame to push.  A thread without one runs
                                  ;; it on its own stack, as before.
                                  (a64-movz buf +a64-x16+ 4 0)
                                  (a64-movk buf +a64-x16+ (if *aarch64-linux-mode* #x4800 #x4000) 1)
                                  (a64-str-unsigned buf +a64-x16+ +a64-sp+ 8)

                                  ;; sa_restorer = 0; sa_mask = 0.
                                  (a64-str-unsigned buf +a64-xzr+ +a64-sp+ 16)
                                  (a64-str-unsigned buf +a64-xzr+ +a64-sp+ 24)

                                  ;; Install each signum via rt_sigaction.
                                  (dolist (signum '(11 7 8 4))
                                    (a64-movz buf +a64-x0+ signum 0)
                                    (a64-add-imm buf +a64-x1+ +a64-sp+ 0)
                                    (a64-movz buf +a64-x2+ 0 0)
                                    (a64-movz buf +a64-x3+ 8 0)
                                    (a64-movz buf +a64-x8+ 134 0)   ; rt_sigaction
                                    (a64-svc buf 0))

                                  ;; THE MAIN THREAD'S ALTERNATE SIGNAL STACK, for
                                  ;; SA_ONSTACK: 64 KB from mmap, handed to
                                  ;; sigaltstack(2) as a stack_t built where the
                                  ;; sigaction was (ss_sp, ss_flags, ss_size).  Per
                                  ;; thread, and cleared for a CLONE_VM child, so a
                                  ;; worker installs its own (%THR-TRAMPOLINE).  An
                                  ;; mmap failure skips it and changes nothing.
                                  (when *aarch64-linux-mode*
                                    (a64-movz buf +a64-x0+ 0 0)
                                    (a64-movz buf +a64-x1+ 1 1)          ; 64 KB
                                    (a64-movz buf +a64-x2+ 3 0)          ; PROT_READ|WRITE
                                    (a64-movz buf +a64-x3+ #x22 0)       ; PRIVATE|ANONYMOUS
                                    (a64-movn buf +a64-x4+ 0 0)          ; fd -1
                                    (a64-movz buf +a64-x5+ 0 0)
                                    (a64-movz buf +a64-x8+ 222 0)        ; mmap
                                    (a64-svc buf 0)
                                    ;; An errno is -4095..-1: skip.  CMN x0, #4095
                                    ;; carries exactly for those.
                                    (a64-adds-imm buf +a64-xzr+ +a64-x0+ 4095)
                                    (a64-bcond buf +cc-cs+ 9)
                                    (a64-str-unsigned buf +a64-x0+ +a64-sp+ 0)   ; ss_sp
                                    (a64-str-unsigned buf +a64-xzr+ +a64-sp+ 8)  ; ss_flags
                                    (a64-movz buf +a64-x16+ 1 1)
                                    (a64-str-unsigned buf +a64-x16+ +a64-sp+ 16) ; ss_size
                                    (a64-add-imm buf +a64-x0+ +a64-sp+ 0)
                                    (a64-movz buf +a64-x1+ 0 0)
                                    (a64-movz buf +a64-x8+ 132 0)        ; sigaltstack
                                    (a64-svc buf 0))

                                  ;; ADD sp, sp, #32 — free sigaction.
                                  (a64-emit buf #x910083FF)

                                  ;; V0 = NIL (x26).
                                  (a64-mov-reg buf +a64-x0+ +a64-x26+)))))))))))

               (t
                ;; Real CPU trap
                (a64-svc buf code)))
             (when (a64-local-scratch-trap-p code) (a64-restore-local-scratch buf))))

          ;; ---- MOV Vd, Vs ----
          ((= op +op-mov+)
           (let* ((vd (vr 0)) (vs (vr 1))
                  (ps (ensure-src vs +a64-x16+)))
             (store-dst ps vd)))

          ;; ---- LI Vd, imm64 ----
          ((= op +op-li+)
           (let ((vd (vr 0)) (imm (vr 1)))
             (let ((pd (a64-phys-reg vd)))
               (if pd
                   (a64-load-imm64 buf pd imm)
                   (progn
                     (a64-load-imm64 buf +a64-x16+ imm)
                     (store-dst +a64-x16+ vd))))))

          ;; ---- LI-ADDR / LI-TADDR Vd, addr: an address in this image's
          ;; layout, raw or as a fixnum (addr<<1) — PC-relative under
          ;; *a64-pcrel* (compiler.lisp PCREL-LAYOUT-ADDR-P).
          ((or (= op +op-li-addr+) (= op +op-li-taddr+))
           (let* ((vd (vr 0))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             ;; The operand is the link-time address (mvm.lisp, LAYOUT
             ;; ADDRESSES IN BYTECODE): where it is in THIS process.
             (a64-load-real-addr buf pd (+ (vr 1) (%layout-slide)))
             (when (= op +op-li-taddr+) (a64-lsl-imm buf pd pd 1))
             (unless (a64-phys-reg vd) (store-dst pd vd))))

          ;; ---- PUSH Vs ----
          ((= op +op-push+)
           (let ((ps (ensure-src (vr 0) +a64-x16+)))
             (cond
               (*aarch64-stack-align-16*
                ;; SUB SP, SP, #16 ; STR Xs, [SP].  Keeps SP 16-byte aligned
                ;; for Linux EL0 SCTLR.SA stack-alignment-check.
                (a64-sub-imm buf +a64-sp+ +a64-sp+ 16)
                (a64-str-unsigned buf ps +a64-sp+ 0))
               (t
                ;; STR Xs, [SP, #-8]! — original bare-metal path.
                (a64-str-pre buf ps +a64-sp+ -8)))))

          ;; ---- POP Vd ----
          ((= op +op-pop+)
           (let ((pd (a64-phys-reg (vr 0))))
             (cond
               (*aarch64-stack-align-16*
                ;; LDR Xd, [SP] ; ADD SP, SP, #16.
                (let ((dest (or pd +a64-x16+)))
                  (a64-ldr-unsigned buf dest +a64-sp+ 0)
                  (a64-add-imm buf +a64-sp+ +a64-sp+ 16)
                  (unless pd (store-dst +a64-x16+ (vr 0)))))
               (t
                (if pd
                    (a64-ldr-post buf pd +a64-sp+ 8)
                    (progn
                      (a64-ldr-post buf +a64-x16+ +a64-sp+ 8)
                      (store-dst +a64-x16+ (vr 0))))))))

          ;; ---- ADD Vd, Va, Vb ----
          ((= op +op-add+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (pb (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-add-reg buf pd pa pb 0 0)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- SUB Vd, Va, Vb ----
          ((= op +op-sub+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (pb (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-sub-reg buf pd pa pb 0 0)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- ADDS Vd, Va, Vb (sets V on signed overflow) ----
          ((= op +op-adds+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (pb (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-adds-reg buf pd pa pb 0 0)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- SUBS Vd, Va, Vb (sets V on signed overflow) ----
          ((= op +op-subs+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (pb (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-subs-reg buf pd pa pb 0 0)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- BVS off32 — branch if V flag set ----
          ((= op +op-bvs+)
           (let* ((mvm-offset (vr 0))
                  (target-byte (+ (decoded-mvm-insn-offset insn)
                                  (decoded-mvm-insn-size insn)
                                  mvm-offset))
                  (label (or (gethash target-byte mvm-to-native-label)
                             (setf (gethash target-byte mvm-to-native-label)
                                   (incf *mvm-label-counter*)))))
             (let ((idx (a64-current-index buf)))
               (a64-bcond buf +cc-vs+ 0)
               (a64-add-fixup buf idx label :bcond))))

          ;; ---- ADD-CHECKED Vd, Va, Vb ----
          ;; Tagged + with bignum overflow promotion (x64 sibling:
          ;; translate-x64.lisp +op-add-checked+).  tag(a)+tag(b) =
          ;; 2(a+b) = tag(a+b) directly; ADDS sets V iff the sum left
          ;; the 64-bit signed (= tagged fixnum) range.  On overflow,
          ;; call GENERIC-ADD(va,vb) -> bignum via the inline slow path.
          ;; Result flows through x16 on both paths so the fast path
          ;; can't clobber a phys-reg vd before the slow path reads
          ;; va/vb.
          ((= op +op-add-checked+)
           (let* ((vd (vr 0)) (va (vr 1)) (vb (vr 2))
                  (pa (ensure-src va +a64-x16+))
                  (pb (ensure-src vb +a64-x17+))
                  ;; RUNTIME-JIT slow-path target: see %A64-JIT-GENARITH-ENTRY.
                  ;; Only consulted when the image-assembly offset is absent,
                  ;; which at image-build time it never is — so whole-image
                  ;; codegen is untouched.
                  (ga-entry (if (or *aarch64-genadd-bytecode-offset*
                                    (not *aarch64-jit-mode*))
                                nil
                                (%a64-jit-genarith-entry "GENERIC-ADD"))))
             (cond
               ((or *aarch64-genadd-bytecode-offset* ga-entry)
                (a64-adds-reg buf +a64-x16+ pa pb 0 0)
                (if ga-entry
                    (a64-emit-checked-overflow buf va vb :abs ga-entry)
                    (a64-emit-checked-overflow buf va vb :offset *aarch64-genadd-bytecode-offset*))
                (store-dst +a64-x16+ vd))
               (t
                ;; No GENERIC-ADD reachable at all: plain wrapping add.
                (a64-add-reg buf +a64-x16+ pa pb 0 0)
                (store-dst +a64-x16+ vd)))))

          ;; ---- SUB-CHECKED Vd, Va, Vb ----
          ;; Tagged - with bignum overflow promotion (x64 sibling:
          ;; translate-x64.lisp +op-sub-checked+; add-checked mirror above).
          ;; tag(a)-tag(b) = 2(a-b) = tag(a-b) directly; SUBS sets V iff the
          ;; difference left the 64-bit signed (= tagged fixnum) range (e.g.
          ;; (- 0 most-negative-fixnum) = 2^62).  On overflow, call
          ;; GENERIC-SUBTRACT(va,vb) -> bignum via the inline slow path.
          ;; Result flows through x16 on both paths.
          ((= op +op-sub-checked+)
           (let* ((vd (vr 0)) (va (vr 1)) (vb (vr 2))
                  (pa (ensure-src va +a64-x16+))
                  (pb (ensure-src vb +a64-x17+))
                  (gs-entry (if (or *aarch64-gensub-bytecode-offset*
                                    (not *aarch64-jit-mode*))
                                nil
                                (%a64-jit-genarith-entry "GENERIC-SUBTRACT"))))
             (cond
               ((or *aarch64-gensub-bytecode-offset* gs-entry)
                (a64-subs-reg buf +a64-x16+ pa pb 0 0)
                (if gs-entry
                    (a64-emit-checked-overflow buf va vb :abs gs-entry)
                    (a64-emit-checked-overflow buf va vb :offset *aarch64-gensub-bytecode-offset*))
                (store-dst +a64-x16+ vd))
               (t
                ;; No GENERIC-SUBTRACT reachable at all: plain wrapping sub.
                (a64-sub-reg buf +a64-x16+ pa pb 0 0)
                (store-dst +a64-x16+ vd)))))

          ;; ---- MUL-CHECKED Vd, Va, Vb ----
          ;; Tagged * with bignum overflow promotion.  Fast path:
          ;; untag(va) * tagged(vb) = tag(a*b); a signed 64x64 multiply
          ;; overflowed iff SMULH(high 64) /= (low 64 ASR #63).  On
          ;; overflow, call GENERIC-MULTIPLY(va,vb) -> bignum.
          ((= op +op-mul-checked+)
           (let* ((vd (vr 0)) (va (vr 1)) (vb (vr 2))
                  (pa (ensure-src va +a64-x16+))
                  (pb (ensure-src vb +a64-x17+))
                  (gm-entry (if (or *aarch64-genmul-bytecode-offset*
                                    (not *aarch64-jit-mode*))
                                nil
                                (%a64-jit-genarith-entry "GENERIC-MULTIPLY"))))
             (cond
               ((or *aarch64-genmul-bytecode-offset* gm-entry)
                (a64-asr-imm buf +a64-x9+ pa 1)          ; x9 = untag(va)
                (a64-mov-reg buf +a64-x10+ pb)           ; x10 = vb (tagged)
                (a64-mul   buf +a64-x16+ +a64-x9+ +a64-x10+) ; low 64
                (a64-smulh buf +a64-x11+ +a64-x9+ +a64-x10+) ; high 64
                ;; CMP x11, x16 ASR #63 -- not equal means overflow (out of line)
                (a64-subs-reg buf +a64-xzr+ +a64-x11+ +a64-x16+ 2 63)
                (if gm-entry
                    (a64-emit-checked-overflow buf va vb :abs gm-entry +cc-ne+ +cc-eq+)
                    (a64-emit-checked-overflow buf va vb :offset *aarch64-genmul-bytecode-offset* +cc-ne+ +cc-eq+))
                (store-dst +a64-x16+ vd))
               (t
                ;; No GENERIC-MULTIPLY reachable at all: plain wrapping mul.
                (a64-asr-imm buf +a64-x9+ pa 1)
                (a64-mul buf +a64-x16+ +a64-x9+ pb)
                (store-dst +a64-x16+ vd)))))

          ;; ---- LI-CONST Vd, idx ----
          ;; Load the tagged address of constant-pool slot IDX.  Emit a
          ;; MOVZ + 3xMOVK placeholder quad; apply-li-const-patches
          ;; (cross.lisp) writes the four imm16 fields once the pool
          ;; vaddr is known.  Mirrors x64's MOVABS-placeholder scheme.
          ((= op +op-li-const+)
           (let* ((vd (vr 0))
                  (idx (vr 1))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (if (and *aarch64-jit-mode* *aarch64-jit-constvec-p*
                      ;; The slot load below is an LDR with a 12-bit SCALED
                      ;; unsigned offset (idx <= 4095), with an ADD #imm, LSL 12
                      ;; in front for the rest: idx < 2^21.  The pool is one
                      ;; growing table for the whole process, so a big world
                      ;; (kiln's iOS snapshot) passes 4095 early -- and every
                      ;; later module with a constant fell to the baked quad,
                      ;; which the R-CONST-BAKED gate rejects: all of it ran
                      ;; interpreted.
                      (< idx 2097152))
                 ;; #282 CONSTVEC PATH (aarch64 port of WS5 #223 / #226).
                 ;; Load the pool object THROUGH the GC-updated vector, so
                 ;; nothing is baked and nothing needs re-baking after a
                 ;; collection — including a collection that fires while this
                 ;; very thunk is mid-run, which is what the baked form could
                 ;; not survive.  PD is its own address scratch, so no register
                 ;; beyond the destination is touched (same as the baked form).
                 (progn
                   ;; Negative offset = a sizing record, not a patch site.
                   (push (cons -1 idx) *aarch64-li-const-patches*)
                   (when (> idx (if (integerp *aarch64-li-constvec-max*)
                                    *aarch64-li-constvec-max* -1))
                     (setq *aarch64-li-constvec-max* idx))
                   ;; This branch runs IN-IMAGE, where defvar initforms may not
                   ;; have run (Limitation #7): a NIL read here would bake
                   ;; NIL-as-address and every constant load would return
                   ;; garbage.  Fall back to the same literal %jit-constvec
                   ;; hard-codes.  Host-side the defvar IS initialised, so
                   ;; image builds are unaffected.
                   ;; A region address: PC-relative where the layout is.
                   (a64-load-real-addr buf pd (if (integerp *aarch64-jit-constvec-root*)
                                                  (conv-real *aarch64-jit-constvec-root*)
                                                  (conv-real #x10000FD0)))
                   (a64-ldr-unsigned buf pd pd 0)      ; pd = tagged vector
                   ;; Slot address = (vec - 9) + 16 + idx*8 = vec + idx*8 + 7,
                   ;; the formula obj-ref/aref use.  LDR needs an 8-aligned
                   ;; scaled offset, so fold the +7 into the base first.
                   (a64-add-imm buf pd pd 7)
                   (when (> idx 4095)                  ; ADD pd, pd, #hi, LSL #12
                     (a64-emit buf (logior #x91400000 (ash (* (ash idx -12) 8) 10)
                                           (ash pd 5) pd)))
                   (a64-ldr-unsigned buf pd pd (* (logand idx 4095) 8)))
                 ;; Image-build path (unchanged): MOVZ/MOVK placeholder quad,
                 ;; patched with the tagged pool address once layout is final.
                 (let ((movz-byte-pos
                        (* (- (a64-current-index buf)
                              (or *aarch64-translated-start-idx* 0))
                           4)))
                   (push (cons movz-byte-pos idx) *aarch64-li-const-patches*)
                   (if (a64-pcrel-p)
                       (a64-emit-pcrel-pair buf pd 0)   ; ADRP ; ADD (*a64-pcrel*)
                       (progn
                         (a64-movz buf pd 0 0)   ; bits 0-15
                         (a64-movk buf pd 0 1)   ; bits 16-31
                         (a64-movk buf pd 0 2)   ; bits 32-47
                         (a64-movk buf pd 0 3))))) ; bits 48-63
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- MUL Vd, Va, Vb ----
          ;; Tagged fixnum multiply: Vd = (Va >> 1) * Vb
          ;; (because both args carry a tag bit; shifting one removes double-tag)
          ((= op +op-mul+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (pb (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             ;; ASR x16, Va, #1  (remove one tag bit)
             (a64-asr-imm buf +a64-x16+ pa 1)
             ;; MUL Vd, x16, Vb
             (a64-mul buf pd +a64-x16+ pb)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- MUL26LO Vd, Va, Vb ----
          ;; Low 26 bits of untag(Va)*untag(Vb), tagged
          ((= op +op-mul26lo+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (pb (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-asr-imm buf +a64-x16+ pa 1)  ; untag va
             (a64-asr-imm buf +a64-x17+ pb 1)  ; untag vb
             (a64-mul buf pd +a64-x16+ +a64-x17+) ; 64-bit result
             ;; UBFX pd, pd, #0, #26 → UBFM pd, pd, #0, #25
             (a64-ubfm buf pd pd 0 25)          ; mask to 26 bits
             (a64-lsl-imm buf pd pd 1)          ; retag
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- MUL26HI Vd, Va, Vb ----
          ;; Bits 26+ of untag(Va)*untag(Vb), tagged
          ((= op +op-mul26hi+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (pb (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-asr-imm buf +a64-x16+ pa 1)  ; untag va
             (a64-asr-imm buf +a64-x17+ pb 1)  ; untag vb
             (a64-mul buf pd +a64-x16+ +a64-x17+) ; 64-bit result
             (a64-lsr-imm buf pd pd 26)         ; shift right 26
             (a64-lsl-imm buf pd pd 1)          ; retag
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- MULSPLIT-LO / MULSPLIT-HI Vd, Va, Vb, k ----
          ;; The SIGNED 128-bit product untag(Va)*untag(Vb) split at bit K:
          ;; LO = bits [0,K), HI = (SMULH:MUL) >> K via EXTR, each retagged.
          ;; x9-x11 are free scratch here, as in +op-mul-checked+.
          ((or (= op +op-mulsplit-lo+) (= op +op-mulsplit-hi+))
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (pb (ensure-src (vr 2) +a64-x17+))
                  (k (vr 3))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-asr-imm buf +a64-x9+ pa 1)            ; untag va
             (a64-asr-imm buf +a64-x10+ pb 1)           ; untag vb
             (a64-mul buf +a64-x11+ +a64-x9+ +a64-x10+) ; low 64 of the product
             (if (= op +op-mulsplit-hi+)
                 (progn
                   (a64-smulh buf +a64-x9+ +a64-x9+ +a64-x10+) ; high 64, signed
                   (a64-extr buf pd +a64-x9+ +a64-x11+ k))     ; (hi:lo) >> k
                 (progn                                       ; low k bits
                   (a64-lsl-imm buf pd +a64-x11+ (- 64 k))
                   (a64-lsr-imm buf pd pd (- 64 k))))
             (a64-lsl-imm buf pd pd 1)                  ; retag
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- MUL64LO Vd, Va, Vb ----
          ;; Low 64 bits of raw Va*Vb (no tag/untag)
          ((= op +op-mul64lo+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (pb (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             ;; MUL Xd, Xa, Xb — raw 64-bit multiply, no untag/retag
             (a64-mul buf pd pa pb)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- MUL64HI Vd, Va, Vb ----
          ;; High 64 bits of raw Va*Vb (no tag/untag)
          ((= op +op-mul64hi+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (pb (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             ;; UMULH Xd, Xa, Xb — upper 64 bits of unsigned multiply
             (a64-umulh buf pd pa pb)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- ACC128 Vaddr, Vlo, Vhi ----
          ;; mem128[Vaddr] += Vhi:Vlo  (128-bit accumulate, raw)
          ;; Strategy: push hi to stack, addr→x30, lo→x16, then:
          ;;   load mem[addr+0]→x17, ADDS x17,x17,x16, store back
          ;;   load mem[addr+8]→x16, pop hi→x17, ADC x16,x16,x17, store back
          ((= op +op-acc128+)
           (let* ((vaddr (vr 0))
                  (vlo (vr 1))
                  (vhi (vr 2)))
             ;; Step 1: Load hi into x17 and push to stack
             (let ((phi (ensure-src vhi +a64-x17+)))
               (unless (= phi +a64-x17+)
                 (a64-mov-reg buf +a64-x17+ phi)))
             (a64-stp-pre buf +a64-x17+ +a64-xzr+ +a64-sp+ -16)
             ;; Step 2: Load addr→x30, lo→x16
             (let ((paddr (ensure-src vaddr +a64-x16+)))
               (a64-mov-reg buf +a64-x30+ paddr))
             (let ((plo (ensure-src vlo +a64-x16+)))
               (unless (= plo +a64-x16+)
                 (a64-mov-reg buf +a64-x16+ plo)))
             ;; Now: x30=addr, x16=lo_add, stack[0]=hi_add
             ;; Step 3: Load mem_lo, ADDS, store
             (a64-ldur buf +a64-x17+ +a64-x30+ 0)       ; x17 = mem[addr+0]
             (a64-adds-reg buf +a64-x17+ +a64-x17+ +a64-x16+ 0 0) ; x17 += lo_add, sets C
             (a64-stur buf +a64-x17+ +a64-x30+ 0)       ; mem[addr+0] = x17
             ;; Step 4: Load mem_hi, pop hi_add, ADC, store
             (a64-ldur buf +a64-x16+ +a64-x30+ 8)       ; x16 = mem[addr+8]
             (a64-ldp-post buf +a64-x17+ +a64-xzr+ +a64-sp+ 16)  ; pop hi_add→x17
             (a64-adc buf +a64-x16+ +a64-x16+ +a64-x17+) ; x16 += hi_add + carry
             (a64-stur buf +a64-x16+ +a64-x30+ 8)))

          ;; ---- DIV Vd, Va, Vb ----
          ;; Tagged fixnum divide: result = (Va / Vb) then re-tag
          ;; SDIV gives untagged quotient, must shift left by 1 to re-tag
          ((= op +op-div+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (pb (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             ;; SDIV x16, Va, Vb  (tagged / tagged = untagged)
             (a64-sdiv buf +a64-x16+ pa pb)
             ;; LSL Vd, x16, #1  (re-tag)
             (a64-lsl-imm buf pd +a64-x16+ 1)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- MOD Vd, Va, Vb ----
          ;; Vd = Va - (Va/Vb)*Vb  (tagged); the TRUNCATE remainder, i.e. the
          ;; aarch64 stand-in for x64's IDIV→RDX.  Both operands are tagged
          ;; (2A, 2B), so SDIV yields the untagged quotient Q and 2A - Q*2B =
          ;; 2(A - QB) is the correctly tagged remainder.
          ;;
          ;; The quotient MUST NOT be computed into x16.  `ensure-src` returns
          ;; the SCRATCH register x16 whenever Va is a spilled vreg (V9-V15),
          ;; so `pa` IS x16 at those sites, and the old sequence
          ;;     SDIV x16, pa, pb  /  MUL x16, x16, pb  /  SUB pd, pa, x16
          ;; overwrote its own dividend: by the SUB, `pa` and x16 named the
          ;; same register, making it `SUB pd, x16, x16` — a hard ZERO for
          ;; every such site, whatever the operands.  That is task #220's
          ;; `(mod 1 64)` => 0.  It is remainder-only (the quotient path
          ;; +op-div+ reads pa and writes x16 in ONE instruction, so it was
          ;; always correct) and it is codegen-only — the MVM interpreter and
          ;; the x64 translator were never affected.  Measured incidence on
          ;; the aarch64 CLI image: 9 sites, including %LEAP-YEAR-P (making
          ;; EVERY year a leap year), %FMT-INTEGER, EXACT-DIVIDE,
          ;; %GF-CHECK-KEYS, %CLOS-VALIDATE-INITARGS and two functions of the
          ;; self-hosted compiler itself.
          ;;
          ;; Fix: compute the quotient into x9 — a caller-saved temp that is
          ;; never in *a64-vreg-to-phys* and is never an `ensure-src` scratch,
          ;; so it can alias neither pa nor pb (+op-mul-checked+ already uses
          ;; x9/x10/x11 the same way) — then fold the multiply-subtract into
          ;; MSUB, which reads pa, pb and x9 before writing pd.  Correct for
          ;; every operand/dest combination, including pd == pa == x16.
          ((= op +op-mod+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (pb (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             ;; SDIV x9, Va, Vb          (x9 = untagged quotient)
             (a64-sdiv buf +a64-x9+ pa pb)
             ;; MSUB Vd, x9, Vb, Va      (Vd = Va - x9*Vb)
             (a64-msub buf pd +a64-x9+ pb pa)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- NEG Vd, Vs ----
          ((= op +op-neg+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-neg buf pd ps)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- INC Vd ----
          ;; Tagged increment: add 2 (because tag bit is in bit 0)
          ((= op +op-inc+)
           (let* ((vd (vr 0))
                  (pd (ensure-src vd +a64-x16+)))
             (a64-add-imm buf pd pd 2)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- DEC Vd ----
          ((= op +op-dec+)
           (let* ((vd (vr 0))
                  (pd (ensure-src vd +a64-x16+)))
             (a64-sub-imm buf pd pd 2)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- AND Vd, Va, Vb ----
          ((= op +op-and+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (pb (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-and-reg buf pd pa pb)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- ADD-IMM / AND-IMM / OR-IMM / XOR-IMM Vd, Va, #W (%IR-FOLD-IMMEDIATES) ----
          ;; The instruction's own immediate when it encodes (ADD/SUB imm12, optionally <<12; a
          ;; logical bitmask), else the word in x17 and the register form.
          ((= op +op-add-imm+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (k (%imm32-signed (vr 2)))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (cond ((<= 0 k 4095) (a64-add-imm buf pd pa k))
                   ((<= -4095 k -1) (a64-sub-imm buf pd pa (- k)))
                   ((and (> k 0) (= (logand k #xFFF) 0) (< k (ash 1 24)))
                    (a64-emit buf (logior #x91400000 (ash (ash k -12) 10) (ash pa 5) pd)))    ; ADD #imm, LSL 12
                   ((and (< k 0) (= (logand (- k) #xFFF) 0) (< (- k) (ash 1 24)))
                    (a64-emit buf (logior #xD1400000 (ash (ash (- k) -12) 10) (ash pa 5) pd)))  ; SUB #imm, LSL 12
                   (t (a64-load-imm64 buf +a64-x17+ (logand k #xFFFFFFFFFFFFFFFF))
                      (a64-add-reg buf pd pa +a64-x17+ 0 0)))
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))
          ((or (= op +op-and-imm+) (= op +op-or-imm+) (= op +op-xor-imm+))
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (w (vr 2))                  ; the decoded u64 bit pattern
                  (pd (or (a64-phys-reg vd) +a64-x16+))
                  (f (a64-logical-imm-fields w)))
             (if f
                 (a64-logical-imm buf (cond ((= op +op-and-imm+) #x92000000)
                                            ((= op +op-or-imm+) #xB2000000)
                                            (t #xD2000000))
                                  pd pa f)
                 (progn
                   (a64-load-imm64 buf +a64-x17+ w)
                   (cond ((= op +op-and-imm+) (a64-and-reg buf pd pa +a64-x17+))
                         ((= op +op-or-imm+) (a64-orr-reg buf pd pa +a64-x17+))
                         (t (a64-eor-reg buf pd pa +a64-x17+)))))
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- OR Vd, Va, Vb ----
          ((= op +op-or+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (pb (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-orr-reg buf pd pa pb)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- XOR Vd, Va, Vb ----
          ((= op +op-xor+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (pb (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-eor-reg buf pd pa pb)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- SHL Vd, Vs, imm8 ----
          ((= op +op-shl+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (amt (vr 2))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             ;; LSL's fields hold the count mod 64; a shift of 64 or more is 0 (as in the
             ;; interpreter and on x64).
             (if (>= amt 64) (a64-movz buf pd 0 0) (a64-lsl-imm buf pd ps amt))
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- SHR Vd, Vs, imm8 ----
          ((= op +op-shr+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (amt (vr 2))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (if (>= amt 64) (a64-movz buf pd 0 0) (a64-lsr-imm buf pd ps amt))   ; 0 from 64 up
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- SAR Vd, Vs, imm8 ----
          ((= op +op-sar+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (amt (vr 2))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-asr-imm buf pd ps (min amt 63))   ; the sign everywhere from 63 up
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- SHLV Vd, Vs, Vc ---- (shift left by register)
          ;; SHLV / SARV are VALUE-level like the interpreter (mvm.lisp): the
          ;; count register holds a TAGGED fixnum, untagged here; shifting the
          ;; tagged word by the untagged count keeps the tag for SHLV, and the
          ;; compiler clears the low bit after SARV.
          ((= op +op-shlv+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (pc (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-asr-imm buf +a64-x17+ pc 1)          ; untag the count
             (a64-lslv buf pd ps +a64-x17+)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- SARV Vd, Vs, Vc ---- (arithmetic shift right by register)
          ((= op +op-sarv+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (pc (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-asr-imm buf +a64-x17+ pc 1)          ; untag the count
             (a64-asrv buf pd ps +a64-x17+)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- LDB Vd, Vs, pos, size ----
          ;; Bit field extract: UBFM Xd, Xn, #pos, #(pos+size-1)
          ((= op +op-ldb+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (pos (vr 2))
                  (sz (vr 3))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-ubfm buf pd ps pos (+ pos sz -1))
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- CMP Va, Vb ----
          ((= op +op-cmp+)
           (let ((pa (ensure-src (vr 0) +a64-x16+))
                 (pb (ensure-src (vr 1) +a64-x17+)))
             (a64-cmp-reg buf pa pb)))

          ;; ---- CMP-IMM / TEST-IMM Va, imm32 ---- the immediate in the instruction when it
          ;; fits: CMP Xn, #imm12 / CMN Xn, #imm12, and TST Xn, #mask for a single bit or a run of
          ;; low ones (the tag tests).  Same flags as the register forms.  Otherwise the
          ;; sign-extended immediate into x17, then CMP / TST.  (Every bounds check's index >= 0
          ;; test and every tag test was a MOVZ into x17 and a register compare.)
          ((or (= op +op-cmp-imm+) (= op +op-test-imm+))
           (let* ((pa (ensure-src (vr 0) +a64-x16+))
                  (imm (%imm32-signed (vr 1)))
                  (mask (and (= op +op-test-imm+) (> imm 0) (a64-tst-mask-fields imm))))
             (cond ((and (= op +op-cmp-imm+) (<= 0 imm 4095)) (a64-cmp-imm buf pa imm))
                   ((and (= op +op-cmp-imm+) (<= -4095 imm -1)) (a64-adds-imm buf +a64-xzr+ pa (- imm)))
                   (mask
                    ;; ANDS XZR, Xn, #bitmask (N=1)
                    (a64-emit buf (logior #xF2000000 (ash 1 22) (ash (car mask) 16) (ash (cdr mask) 10)
                                          (ash pa 5) +a64-xzr+)))
                   (t
                    (a64-load-imm64 buf +a64-x17+ (if (< imm 0) (logand imm #xFFFFFFFFFFFFFFFF) imm))
                    (if (= op +op-cmp-imm+)
                        (a64-cmp-reg buf pa +a64-x17+)
                        (a64-tst-reg buf pa +a64-x17+))))))

          ;; ---- TEST Va, Vb ----
          ((= op +op-test+)
           (let ((pa (ensure-src (vr 0) +a64-x16+))
                 (pb (ensure-src (vr 1) +a64-x17+)))
             (a64-tst-reg buf pa pb)))

          ;; ---- BR off16 ----
          ((= op +op-br+)
           (let* ((mvm-offset (vr 0))
                  (target-byte (+ (decoded-mvm-insn-offset insn)
                                  (decoded-mvm-insn-size insn)
                                  mvm-offset))
                  (label (gethash target-byte mvm-to-native-label)))
             (unless label
               (setf label (incf *mvm-label-counter*))
               (setf (gethash target-byte mvm-to-native-label) label))
             (let ((idx (a64-current-index buf)))
               (a64-b buf 0)  ; placeholder
               (a64-add-fixup buf idx label :b))))

          ;; ---- Conditional branches: BEQ/BNE/BLT/BGE/BLE/BGT ----
          ((= op +op-beq+)
           (let* ((mvm-offset (vr 0))
                  (target-byte (+ (decoded-mvm-insn-offset insn)
                                  (decoded-mvm-insn-size insn)
                                  mvm-offset))
                  (label (or (gethash target-byte mvm-to-native-label)
                             (setf (gethash target-byte mvm-to-native-label)
                                   (incf *mvm-label-counter*)))))
             (let ((idx (a64-current-index buf)))
               (a64-bcond buf +cc-eq+ 0)
               (a64-add-fixup buf idx label :bcond))))

          ((= op +op-bne+)
           (let* ((mvm-offset (vr 0))
                  (target-byte (+ (decoded-mvm-insn-offset insn)
                                  (decoded-mvm-insn-size insn)
                                  mvm-offset))
                  (label (or (gethash target-byte mvm-to-native-label)
                             (setf (gethash target-byte mvm-to-native-label)
                                   (incf *mvm-label-counter*)))))
             (let ((idx (a64-current-index buf)))
               (a64-bcond buf +cc-ne+ 0)
               (a64-add-fixup buf idx label :bcond))))

          ((= op +op-blt+)
           (let* ((mvm-offset (vr 0))
                  (target-byte (+ (decoded-mvm-insn-offset insn)
                                  (decoded-mvm-insn-size insn)
                                  mvm-offset))
                  (label (or (gethash target-byte mvm-to-native-label)
                             (setf (gethash target-byte mvm-to-native-label)
                                   (incf *mvm-label-counter*)))))
             (let ((idx (a64-current-index buf)))
               (a64-bcond buf +cc-lt+ 0)
               (a64-add-fixup buf idx label :bcond))))

          ((= op +op-bge+)
           (let* ((mvm-offset (vr 0))
                  (target-byte (+ (decoded-mvm-insn-offset insn)
                                  (decoded-mvm-insn-size insn)
                                  mvm-offset))
                  (label (or (gethash target-byte mvm-to-native-label)
                             (setf (gethash target-byte mvm-to-native-label)
                                   (incf *mvm-label-counter*)))))
             (let ((idx (a64-current-index buf)))
               (a64-bcond buf +cc-ge+ 0)
               (a64-add-fixup buf idx label :bcond))))

          ((= op +op-ble+)
           (let* ((mvm-offset (vr 0))
                  (target-byte (+ (decoded-mvm-insn-offset insn)
                                  (decoded-mvm-insn-size insn)
                                  mvm-offset))
                  (label (or (gethash target-byte mvm-to-native-label)
                             (setf (gethash target-byte mvm-to-native-label)
                                   (incf *mvm-label-counter*)))))
             (let ((idx (a64-current-index buf)))
               (a64-bcond buf +cc-le+ 0)
               (a64-add-fixup buf idx label :bcond))))

          ((= op +op-bgt+)
           (let* ((mvm-offset (vr 0))
                  (target-byte (+ (decoded-mvm-insn-offset insn)
                                  (decoded-mvm-insn-size insn)
                                  mvm-offset))
                  (label (or (gethash target-byte mvm-to-native-label)
                             (setf (gethash target-byte mvm-to-native-label)
                                   (incf *mvm-label-counter*)))))
             (let ((idx (a64-current-index buf)))
               (a64-bcond buf +cc-gt+ 0)
               (a64-add-fixup buf idx label :bcond))))

          ;; ---- BNULL Vs, off16 ----
          ;; CMP Vs, VN(x26); B.EQ target
          ((= op +op-bnull+)
           (let* ((ps (ensure-src (vr 0) +a64-x16+))
                  (mvm-offset (vr 1))
                  (target-byte (+ (decoded-mvm-insn-offset insn)
                                  (decoded-mvm-insn-size insn)
                                  mvm-offset))
                  (label (or (gethash target-byte mvm-to-native-label)
                             (setf (gethash target-byte mvm-to-native-label)
                                   (incf *mvm-label-counter*)))))
             (a64-cmp-reg buf ps +a64-x26+)
             (let ((idx (a64-current-index buf)))
               (a64-bcond buf +cc-eq+ 0)
               (a64-add-fixup buf idx label :bcond))))

          ;; ---- BNNULL Vs, off16 ----
          ((= op +op-bnnull+)
           (let* ((ps (ensure-src (vr 0) +a64-x16+))
                  (mvm-offset (vr 1))
                  (target-byte (+ (decoded-mvm-insn-offset insn)
                                  (decoded-mvm-insn-size insn)
                                  mvm-offset))
                  (label (or (gethash target-byte mvm-to-native-label)
                             (setf (gethash target-byte mvm-to-native-label)
                                   (incf *mvm-label-counter*)))))
             (a64-cmp-reg buf ps +a64-x26+)
             (let ((idx (a64-current-index buf)))
               (a64-bcond buf +cc-ne+ 0)
               (a64-add-fixup buf idx label :bcond))))

          ;; ---- CAR Vd, Vs ----
          ;; Cons cell layout: [car|cdr] with tag=1 (low bit)
          ;; CAR: LDUR Xd, [Xs, #-1]  (untag cons pointer)
          ((= op +op-car+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-ldur buf pd ps -1)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- CDR Vd, Vs ----
          ;; CDR: LDR Xd, [Xs, #7]  (untag + skip car = -1 + 8 = 7)
          ((= op +op-cdr+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-ldur buf pd ps 7)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- CONS Vd, Va, Vb ----
          ;; STP Va, Vb, [VA]  (store car, cdr at alloc pointer)
          ;; ADD Vd, VA, #1    (tag the pointer with cons tag = 1)
          ;; ADD VA, VA, #16   (bump alloc pointer by 2 words)
          ((= op +op-cons+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (pb (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (emit-aarch64-gc-mark-start buf)   ; #160: x24 = new cons base
             (emit-aarch64-gc-mark-cons buf)    ; #160 bug#4: mark it CONS-KIND
             (a64-stp-offset buf pa pb +a64-x24+ 0)
             (a64-add-imm buf pd +a64-x24+ 1)
             (a64-add-imm buf +a64-x24+ +a64-x24+ 16)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- SETCAR Vd, Vs ----
          ;; STUR Vs, [Vd, #-1]  (untag and store to car)
          ((= op +op-setcar+)
           (when (a64-ssg-p)               ; first: the call may clobber x16
             (a64-emit-shared-store-guard buf (ensure-src (vr 1) +a64-x17+)
                                          (ensure-src (vr 0) +a64-x16+)))
           (let ((pd (ensure-src (vr 0) +a64-x16+))
                 (ps (ensure-src (vr 1) +a64-x17+)))
             (a64-stur buf ps pd -1)
             (a64-emit-card-mark buf pd 0)))

          ;; ---- SETCDR Vd, Vs ----
          ;; STUR Vs, [Vd, #7]  (untag + skip car)
          ((= op +op-setcdr+)
           (when (a64-ssg-p)               ; first: the call may clobber x16
             (a64-emit-shared-store-guard buf (ensure-src (vr 1) +a64-x17+)
                                          (ensure-src (vr 0) +a64-x16+)))
           (let ((pd (ensure-src (vr 0) +a64-x16+))
                 (ps (ensure-src (vr 1) +a64-x17+)))
             (a64-stur buf ps pd 7)
             (a64-emit-card-mark buf pd 0)))

          ;; ---- CONSP Vd, Vs ----
          ;; (consp NIL) MUST return NIL even though NIL=#xDEAD0001 has
          ;; cons-tag 1.  Pre-check Vs == x26 (NIL); if so force the nibble
          ;; to 0 so the cons-tag (1) test downstream fails.  Then test low
          ;; 4 bits for cons tag.  Mirrors x64's NIL pre-check.
          ;;
          ;; The nibble MUST NOT be computed into x16.  `ensure-src` returns
          ;; the SCRATCH x16 whenever Vs is a spilled vreg (V9-V15), so `ps`
          ;; IS x16 at those sites, and the old sequence
          ;;     MOVZ x17,#xF / AND x16,ps,x17 / CMP ps,x26 / CSEL x16,...
          ;; overwrote its own operand: by the CMP, `ps` and x16 named the
          ;; same register, so the NIL pre-check compared the MASKED NIBBLE
          ;; (1, for NIL) against #xDEAD0001.  That never matches, the CSEL
          ;; left the nibble at 1, and `CMP x16,#1` then reported EQ —
          ;; `(consp nil)` returned **T** at every such site.  Exactly task
          ;; #220's `:mod` bug class (scratch clobbered, then a source that
          ;; may BE that scratch is re-read).
          ;;
          ;; Fix: compute the nibble into x9 with the mask in x10.  Neither
          ;; is in *a64-vreg-to-phys*, and neither is an `ensure-src` scratch
          ;; IN THIS OPCODE (here the only scratch is x16), so they can alias
          ;; neither `ps` nor `pd` — correct for every operand/dest
          ;; combination.  (x9 is NOT globally off-limits: +op-u8-set+ uses it
          ;; as a third ensure-src scratch.  That is fine because register
          ;; state never crosses an MVM instruction boundary — the claim that
          ;; matters is per-opcode.)  Same discipline as +op-mul-checked+ and
          ;; #220's MSUB fix.  Instruction count is unchanged; only register
          ;; numbers move.
          ((= op +op-consp+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (pd (or (a64-phys-reg vd) +a64-x17+)))
             ;; x9 = ps & 0xF.
             (a64-movz buf +a64-x10+ #xF 0)
             (a64-and-reg buf +a64-x9+ ps +a64-x10+)
             ;; CMP ps, x26; CSEL x9, XZR, x9, EQ.
             ;; Encoding: Rd=Rn if cond else Rm.  Want: ps==x26 → x9=0,
             ;; ps!=x26 → x9 unchanged.  Rn=XZR (selected when EQ),
             ;; Rm=x9 (selected when NE).
             (a64-cmp-reg buf ps +a64-x26+)
             (a64-emit buf (logior #x9A800000
                                   (ash +a64-x9+ 16)         ; Rm = x9
                                   (ash +cc-eq+ 12)
                                   (ash 31 5)                ; Rn = XZR
                                   +a64-x9+))                ; Rd = x9
             (a64-cmp-imm buf +a64-x9+ 1)
             ;; x14 = T literal (x18 is the convention base) 0xDEAD1009
             (a64-movz buf +a64-x14+ #x1009 0)
             (a64-movk buf +a64-x14+ #xDEAD 1)
             ;; CSEL pd, x14, x26, EQ  →  pd = T if EQ else NIL.
             (a64-emit buf (logior #x9A800000
                                   (ash +a64-x26+ 16)
                                   (ash +cc-eq+ 12)
                                   (ash +a64-x14+ 5)
                                   pd))
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- ATOM Vd, Vs ----
          ;; NIL IS an atom — but NIL=#xDEAD0001 has cons-tag 1, so the
          ;; low-nibble test would mis-classify.  Same pre-check as
          ;; consp: ps==NIL → nibble 0 (not 1) so the NE-against-1 path
          ;; below returns T (atom).
          ;;
          ;; Same scratch-clobber fix as +op-consp+ above (see that comment
          ;; for the full mechanism): the nibble goes to x9, the mask to x10,
          ;; so `AND` cannot destroy `ps` when `ps` IS the x16 scratch.  With
          ;; the old x16 sequence the NIL pre-check was defeated and, because
          ;; ATOM's final CSEL uses NE, `(atom nil)` returned **NIL** — the
          ;; exact inverse of CONSP's failure, from the identical cause.
          ((= op +op-atom+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (pd (or (a64-phys-reg vd) +a64-x17+)))
             (a64-movz buf +a64-x10+ #xF 0)
             (a64-and-reg buf +a64-x9+ ps +a64-x10+)
             ;; CMP ps, x26; CSEL x9, XZR, x9, EQ — Rn=XZR (EQ-path),
             ;; Rm=x9 (NE-path).
             (a64-cmp-reg buf ps +a64-x26+)
             (a64-emit buf (logior #x9A800000
                                   (ash +a64-x9+ 16)         ; Rm = x9
                                   (ash +cc-eq+ 12)
                                   (ash 31 5)                ; Rn = XZR
                                   +a64-x9+))                ; Rd = x9
             (a64-cmp-imm buf +a64-x9+ 1)
             (a64-movz buf +a64-x14+ #x1009 0)
             (a64-movk buf +a64-x14+ #xDEAD 1)
             ;; CSEL pd, x18, x26, NE  →  pd = T if not-EQ else NIL.
             (a64-emit buf (logior #x9A800000
                                   (ash +a64-x26+ 16)
                                   (ash +cc-ne+ 12)
                                   (ash +a64-x14+ 5)
                                   pd))
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- ALLOC-OBJ Vd, count:imm16, subtag:imm8 ----
          ;; LAYOUT matches x64 and cross.lisp's constant-pool emitter:
          ;;   [header(8) | padding(8) | slot0(8) | slot1(8) ... | align]
          ;; Header = (count << 8) | subtag.  Tagged pointer = raw + 9.
          ;; Total bytes = (count+2)*8 rounded up to 16.
          ;; OBJ-REF/OBJ-SET use offset = idx*8 + 7 (= raw - 9 + 16 + idx*8).
          ((= op +op-alloc-obj+)
           (let* ((vd (vr 0))
                  (count (vr 1))
                  (subtag (vr 2))
                  (total-size (logand (+ (* (+ count 2) 8) 15) (lognot 15)))
                  (header-imm (logior (ash count 8) subtag))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (emit-aarch64-gc-mark-start buf)   ; #160: x24 = new object base
             ;; Header value fits in MOVZ (if subtag-only) or MOVZ+MOVK
             ;; for larger counts — a64-load-imm64 picks the right form.
             (a64-load-imm64 buf +a64-x16+ header-imm)
             (a64-stur buf +a64-x16+ +a64-x24+ 0)
             ;; ---- Zero-initialise the payload (CRITICAL for GC correctness) ----
             ;; Port of translate-x64.lisp's +op-alloc-obj+ zero-init.  The
             ;; Cheney scan is a FLAT word-by-word walk that does not respect
             ;; object headers, so any payload word a callsite has not written
             ;; yet is scanned as a potential root; if it looks like a tagged
             ;; pointer into from-space the collector stamps a forwarding
             ;; pointer over an unrelated live object.  x64 closed this in
             ;; 2faad76/8a76e16; aarch64 never got it, and QEMU HID the gap
             ;; because it zero-fills guest RAM.  On real hardware (Pi Zero 2 W)
             ;; DRAM comes up as garbage, and a sparsely-filled object — e.g. a
             ;; readtable with only its macro chars set — faults in the reader.
             ;; Payload = the +8 padding word plus COUNT data words = COUNT+1.
             ;; The 16-byte alignment tail is deliberately left alone, matching
             ;; x64 (zeroing it there shifted code layout and re-exposed a
             ;; separate residual).  XZR is a free zero source.  x16 held the
             ;; header and is dead here, and pd is written afterwards, so using
             ;; x16 as a cursor is safe even when pd IS x16.
             (let ((words (+ count 1)))
               (if (<= (+ 8 (* count 8)) 255)   ; STUR's signed 9-bit offset
                   (dotimes (i words)
                     (a64-stur buf +a64-xzr+ +a64-x24+ (+ 8 (* i 8))))
                   (progn                        ; past range: walk a cursor
                     (a64-add-imm buf +a64-x16+ +a64-x24+ 8)
                     (dotimes (i words)
                       (a64-stur buf +a64-xzr+ +a64-x16+ 0)
                       (when (< (1+ i) words)
                         (a64-add-imm buf +a64-x16+ +a64-x16+ 8))))))
             ;; Tagged result = alloc_ptr + 9 (object tag matches x64).
             (a64-add-imm buf pd +a64-x24+ 9)
             (if (<= total-size #xFFF)
                 (a64-add-imm buf +a64-x24+ +a64-x24+ total-size)
                 (progn
                   (a64-load-imm64 buf +a64-x17+ total-size)
                   (a64-add-reg buf +a64-x24+ +a64-x24+ +a64-x17+ 0 0)))
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- SAP-NEW Vd, Vaddr / SAP-ADDR Vd, Vsap ----
          ;; AArch64 did not implement these AT ALL, though i386 and x64 both
          ;; do -- the opcode gap between the back ends is not a simple
          ;; ordering by size.  A SAP is a one-slot object, subtag #x16:
          ;; header (1<<8)|#x16 then the raw address, then 16 unused bytes: the
          ;; size every walk gives its header is align16((count + 2) * 8) = 32, and
          ;; an object must take what the walks step over (translate-x64, SAP).
          ((= op +op-sap-new+)
           (let* ((vd (vr 0))
                  (vaddr (vr 1))
                  (pd (or (a64-phys-reg vd) +a64-x16+))
                  (pa (ensure-src vaddr +a64-x17+)))
             (emit-aarch64-gc-mark-start buf)   ; x24 = new object base
             (a64-load-imm64 buf +a64-x16+ #x116)
             (a64-stur buf +a64-x16+ +a64-x24+ 0)
             (a64-stur buf pa +a64-x24+ 8)
             (a64-stur buf +a64-xzr+ +a64-x24+ 16)
             (a64-stur buf +a64-xzr+ +a64-x24+ 24)
             ;; Tagged result = alloc_ptr + 9 (object tag, as in :alloc-obj).
             (a64-add-imm buf pd +a64-x24+ 9)
             (a64-add-imm buf +a64-x24+ +a64-x24+ 32)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ((= op +op-sap-addr+)
           ;; Raw address out, TAGGED as a fixnum (as on x64/i386) so it can
           ;; be handed to a syscall that untags every argument.
           (let* ((vd (vr 0))
                  (vsap (vr 1))
                  (pd (or (a64-phys-reg vd) +a64-x17+))
                  (ps (ensure-src vsap +a64-x16+)))
             (a64-ldur buf pd ps (- 8 9))       ; slot 0 at sap - 9 + 8
             (a64-lsl-imm buf pd pd 1)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- OBJ-REF Vd, Vobj, idx:imm8 ----
          ;; Load slot: LDR Vd, [Vobj + idx*8 - tag_offset]
          ((= op +op-obj-ref+)
           (let* ((vd (vr 0))
                  (vobj (vr 1))
                  (idx (vr 2))
                  (pd (or (a64-phys-reg vd) +a64-x17+)))
             (if (= vobj +vreg-vfp+)
                 ;; Frame slot access: x29 is the frame BOTTOM, so the slot is
                 ;; at a positive offset and LDR's scaled imm12 reaches it in
                 ;; ONE instruction for every slot the 1024-byte frame has.
                 ;; If the block-local cache already knows the slot is in a
                 ;; register, the load is redundant: free when that register
                 ;; IS the destination, a MOV otherwise.
                 (let* ((cp (a64-slot-cache-get idx))
                        (vdp (a64-phys-reg vd)))
                   (cond
                     ((and cp vdp (= cp vdp))                 ; already there
                      (setq *a64-slot-cache-free* (+ 1 *a64-slot-cache-free*)))
                     ((and cp vdp)                            ; move, not load
                      (setq *a64-slot-cache-mov* (+ 1 *a64-slot-cache-mov*))
                      (a64-mov-reg buf vdp cp))
                     ((a64-home idx) (a64-mov-reg buf pd (a64-home idx)))
                     (t (a64-fp-load buf pd (a64-frame-slot-offset idx))))
                   ;; The destination register just changed, so whatever slot
                   ;; the cache thought IT held is stale -- this has to happen
                   ;; even when PUT declines to record the new binding, which
                   ;; is exactly the case that broke: an OBJ-REF into VR
                   ;; writes x0, and x0 is also V0.
                   (a64-slot-cache-kill-vreg vd)
                   (a64-slot-cache-put idx vd))
                 ;; Normal object slot access — tag=9 layout, slot N at
                 ;; tagged + N*8 + 7 (= raw + 16 + N*8).  This writes VD, so
                 ;; whatever frame slot the cache thought VD held is stale.
                 (let* ((pobj (progn (a64-slot-cache-kill-vreg vd)
                                     (ensure-src vobj +a64-x16+)))
                        (offset (+ (* idx 8) 7)))
                   (if (and (>= offset -256) (<= offset 255))
                       (a64-ldur buf pd pobj offset)
                       (progn
                         (a64-load-imm64 buf +a64-x17+ offset)
                         (a64-add-reg buf +a64-x17+ pobj +a64-x17+ 0 0)
                         (a64-ldur buf pd +a64-x17+ 0)))))
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- OBJ-SET Vobj, idx:imm8, Vs ----
          ((= op +op-obj-set+)
           (let* ((vobj (vr 0))
                  (idx (vr 1))
                  (ps (ensure-src (vr 2) +a64-x17+)))
             (if (= vobj +vreg-vfp+)
                 ;; Frame slot store — positive offset from the frame bottom.
                 ;; The stored register now holds the slot, so a following
                 ;; read of it needs no load at all.
                 (progn
                   (if (a64-home idx)
                       (a64-mov-reg buf (a64-home idx) ps)
                       (a64-fp-store buf ps (a64-frame-slot-offset idx)))
                   (a64-slot-cache-drop idx nil)
                   (a64-slot-cache-put idx (vr 2)))
                 ;; Normal object slot store — tag=9 layout, slot N at +N*8+7.
                 ;;
                 ;; The large-offset address temp MUST NOT be x16.  `pobj` IS
                 ;; the x16 scratch whenever Vobj is a spilled vreg (V9-V15),
                 ;; so `load-imm64 x16, offset` destroyed the base and the
                 ;; following ADD computed offset+offset — the store then went
                 ;; to a WILD ADDRESS (2*offset, not object+offset).  Narrow
                 ;; but silent: it fires only when idx*8+7 > 255, i.e. slot
                 ;; index > 31.  Note `ps` already occupies x17, so with both
                 ;; operands spilled the collision is guaranteed (ps=x17,
                 ;; pobj=x16).  x9 is not a vreg and is not an `ensure-src`
                 ;; scratch in THIS opcode.  Same class as #220's :mod.
                 (let* ((pobj (progn
                                (when (a64-ssg-p)   ; first: may clobber x16
                                  (a64-emit-shared-store-guard
                                   buf (ensure-src (vr 2) +a64-x17+)
                                   (ensure-src vobj +a64-x16+)))
                                (ensure-src vobj +a64-x16+)))
                        (offset (+ (* idx 8) 7)))
                   (if (and (>= offset -256) (<= offset 255))
                       (progn (a64-stur buf ps pobj offset)
                              (a64-emit-card-mark buf pobj offset))
                       (progn
                         (a64-load-imm64 buf +a64-x9+ offset)
                         (a64-add-reg buf +a64-x9+ pobj +a64-x9+ 0 0)
                         (a64-stur buf ps +a64-x9+ 0)
                         (a64-emit-card-mark buf +a64-x9+ 0)))))))

          ;; ---- OBJ-TAG Vd, Vs ----
          ;; Extract low 4 bits, then fixnum-tag (SHL 1) — matches x64.
          ;; compile-funcall compares against `(ash +tag-object+ +fixnum-shift+)`
          ;; = 18; result must be the shifted value or closure/symbol dispatch
          ;; is silently bypassed.  UBFIZ Xd, Xn, #1, #4 = UBFM Xd, Xn, #63, #3
          ;; — one instruction (replaces 2-insn AND+SHL).
          ((= op +op-obj-tag+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-ubfm buf pd ps 63 3)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- OBJ-SUBTAG Vd, Vs ----
          ;; Load header at raw = tagged-9, extract low 8 bits, fixnum-tag.
          ;; Returns (subtag << 1) so downstream `(= (obj-subtag x) #x32)`
          ;; patterns match the same fixnum-tagged constants as on x64.
          ;;
          ;; TAG-SAFETY (mirrors translate-x64.lisp +op-obj-subtag+):
          ;;   1. Low nibble != 9 → not a heap pointer (fixnum/cons/imm/forward).
          ;;      Loading at [Vs-9] would hit unmapped memory.  Return 0.
          ;;   2. Vs == T (#xDEAD1009) → low nibble 9 but T is an immediate.
          ;;      [T-9] = #xDEAD1000 is unmapped on AArch64 (beyond L2 range).
          ;;      Return 0.
          ;;
          ;; Result-on-fail = 0 (subtag 0) falsifies any caller's specific-
          ;; subtag comparison.  E.g. `(= (obj-subtag x) #x32)` on T returns
          ;; NIL — matches the x64 behaviour.
          ((= op +op-obj-subtag+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (pd (or (a64-phys-reg vd) +a64-x16+))
                  (fail-label (incf *mvm-label-counter*))
                  (done-label (incf *mvm-label-counter*)))
             ;; Check 1: low nibble == 9 ?
             (a64-ubfm buf +a64-x17+ ps 63 3)  ; x17 = (Vs & 0xF) << 1
             (a64-cmp-imm buf +a64-x17+ 18)    ; compare to 18 (= 9 << 1)
             (let ((idx (a64-current-index buf)))
               (a64-bcond buf +cc-ne+ 0)
               (a64-add-fixup buf idx fail-label :bcond))
             ;; Check 2: Vs == T (#xDEAD1009) ?
             (a64-load-imm64 buf +a64-x17+ #xDEAD1009)
             (a64-cmp-reg buf ps +a64-x17+)
             (let ((idx (a64-current-index buf)))
               (a64-bcond buf +cc-eq+ 0)
               (a64-add-fixup buf idx fail-label :bcond))
             ;; Real object: load header, extract subtag, fixnum-tag.
             (a64-ldur buf +a64-x17+ ps -9)
             (a64-ubfm buf pd +a64-x17+ 63 7)
             (let ((idx (a64-current-index buf)))
               (a64-emit buf (logior (ash #b000101 26) (logand 0 #x3FFFFFF)))  ; B placeholder
               (a64-add-fixup buf idx done-label :b))
             (a64-set-label buf fail-label)
             ;; fail: pd = 0
             (a64-movz buf pd 0 0)
             (a64-set-label buf done-label)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- AREF Vd, Vobj, Vidx ----
          ;; Variable-index array load.  tag=9 layout: slot 0 at tagged+7
          ;; (= raw+16).  Vidx is fixnum-tagged (real_idx*2); shifting by 2
          ;; gives real_idx*8 in the address computation.
          ((= op +op-aref+)
           (let* ((vd (vr 0))
                  (vobj (vr 1))
                  (pidx (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (if (= vobj +vreg-vfp+)
                 ;; VARIABLE-INDEX FRAME SLOT load: addr = x29 - real_idx*8 + base
                 ;; (frame-slot-base = -64).  Mirrors the constant-index VFP case
                 ;; in +op-obj-ref+; lets emit-rest-prologue's >32 loop walk frame
                 ;; slots.  pidx is a tagged fixnum (real*2); <<2 gives real*8.
                 (progn
                   (a64-lsl-imm buf +a64-x16+ pidx 2)                       ; x16 = real_idx*8
                   ;; x29 is the frame BOTTOM now: slot 0 is at +a64-frame-slot-offset 0,
                   ;; and slot N is that MINUS N*8.
                   (a64-add-imm buf +a64-x17+ +a64-x29+ (a64-frame-slot-offset 0))
                   (a64-sub-reg buf pd +a64-x17+ +a64-x16+ 0 0)
                   (a64-ldur buf pd pd 0))
                 ;; slot 0 at tagged+7: the 7 rides in the load's offset
                 (let ((pobj (ensure-src (vr 1) +a64-x16+)))
                   (a64-add-reg buf +a64-x16+ pobj pidx 0 2)
                   (a64-ldur buf pd +a64-x16+ 7)))
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- ASET Vobj, Vidx, Vs ----
          ;; Variable-index array store — tag=9 layout, slot 0 at tagged+7.
          ((= op +op-aset+)
           (when (a64-ssg-p)               ; first: the call may clobber x16
             (a64-emit-shared-store-guard buf (ensure-src (vr 2) +a64-x17+)
                                          (ensure-src (vr 0) +a64-x16+)))
           (let* ((pobj (ensure-src (vr 0) +a64-x16+))
                  (pidx (ensure-src (vr 1) +a64-x17+)))
             (a64-add-imm buf +a64-x16+ pobj 7)
             (a64-add-reg buf +a64-x16+ +a64-x16+ pidx 0 2)
             (let ((ps (ensure-src (vr 2) +a64-x17+)))
               (a64-stur buf ps +a64-x16+ 0))
             (a64-emit-card-mark buf +a64-x16+ 0)))

          ;; ---- ARRAY-LEN Vd, Vobj ----
          ;; Extract element count from header at raw = tagged-9.
          ;; count = header >> 8 (matches x64 count<<8 packing).
          ;; Tagged fixnum result = count << 1.
          ((= op +op-array-len+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (pd (or (a64-phys-reg vd) +a64-x16+))
                  (fail-label (incf *mvm-label-counter*))
                  (done-label (incf *mvm-label-counter*)))
             ;; Tag-safety, as +op-obj-subtag+ above and translate-x64: a word that is not an
             ;; object (low nibble not 9, or T) has length 0.  Without it (SVREF 5 0) and
             ;; (AREF T 0) loaded from [Vs-9] and faulted; with it the length 0 fails the
             ;; bounds check, which signals the TYPE-ERROR.
             (a64-ubfm buf +a64-x17+ ps 63 3)  ; x17 = (Vs & 0xF) << 1
             (a64-cmp-imm buf +a64-x17+ 18)
             (let ((idx (a64-current-index buf)))
               (a64-bcond buf +cc-ne+ 0)
               (a64-add-fixup buf idx fail-label :bcond))
             (a64-load-imm64 buf +a64-x17+ #xDEAD1009)
             (a64-cmp-reg buf ps +a64-x17+)
             (let ((idx (a64-current-index buf)))
               (a64-bcond buf +cc-eq+ 0)
               (a64-add-fixup buf idx fail-label :bcond))
             (a64-ldur buf +a64-x17+ ps -9)
             (a64-lsr-imm buf +a64-x17+ +a64-x17+ 8)
             (a64-lsl-imm buf pd +a64-x17+ 1)
             (let ((idx (a64-current-index buf)))
               (a64-emit buf (ash #b000101 26))
               (a64-add-fixup buf idx done-label :b))
             (a64-set-local-label buf fail-label)
             (a64-movz buf pd 0 0)
             (a64-set-local-label buf done-label)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- ALLOC-ARRAY Vd, Vcount ----
          ;; Dynamic array allocation (tag=9 layout, matches x64).
          ;; Header = (count << 8) | #x32 (array subtag).
          ;; Layout: header(8)+padding(8)+count*slot(8).
          ;; Total bytes = (count+2)*8 round-up-16 = floor((count+3)/2)*16
          ;; — correct for BOTH even and odd counts under the padding layout.
          ;; (The earlier (count+2)/2*16 formula under-allocates by 8 bytes
          ;;  for odd count when padding is present.)
          ((= op +op-alloc-array+)
           (let* ((vd (vr 0))
                  (pcount (ensure-src (vr 1) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (emit-aarch64-gc-mark-start buf)   ; #160: x24 = new array base
             ;; Build header: x16 = (count << 8) | #x32 via LSL + ORR-reg
             ;; (MOVK at shift=0 would clobber bits 0-15 and corrupt the
             ;;  low byte of count for count>=256, so use a separate temp).
             (a64-lsl-imm buf +a64-x16+ pcount 8)
             (a64-movz buf +a64-x9+ #x32 0)
             (a64-orr-reg buf +a64-x16+ +a64-x16+ +a64-x9+)
             (a64-stur buf +a64-x16+ +a64-x24+ 0)
             ;; ---- Zero-initialise the payload (CRITICAL for GC correctness) ----
             ;; Same contract as +op-alloc-obj+ above, but COUNT is a RUNTIME
             ;; value, so this is a loop rather than unrolled stores.  This is
             ;; the site that actually bit us on real hardware: a readtable is
             ;; an ARRAY, and its unset character slots held DRAM garbage.
             ;; x16 = cursor (dead: it held the header, and pd is written
             ;; later) and x9 = end (dead: it held the #x32 subtag constant).
             ;; Neither can alias pcount, which ensure-src puts in a vreg phys
             ;; reg (x0-x3 / x19-x23) or x17.
             (a64-add-imm buf +a64-x16+ +a64-x24+ 8)             ; cursor
             (a64-add-imm buf +a64-x9+ pcount 1)                 ; words = N+1
             (a64-lsl-imm buf +a64-x9+ +a64-x9+ 3)               ; bytes
             (a64-add-reg buf +a64-x9+ +a64-x16+ +a64-x9+ 0 0)   ; end
             (let ((loop-start (a64-current-index buf)))
               (a64-stur buf +a64-xzr+ +a64-x16+ 0)
               (a64-add-imm buf +a64-x16+ +a64-x16+ 8)
               (a64-cmp-reg buf +a64-x16+ +a64-x9+)
               ;; B.LO (unsigned <) back to the store.  N=0 still writes the
               ;; single padding word, then falls through on the first compare.
               (a64-bcond buf #b0011 (- loop-start (a64-current-index buf))))
             ;; Aligned size = floor((count+3)/2)*16.
             (a64-add-imm buf +a64-x17+ pcount 3)
             (a64-lsr-imm buf +a64-x17+ +a64-x17+ 1)
             (a64-lsl-imm buf +a64-x17+ +a64-x17+ 4)
             (a64-add-imm buf pd +a64-x24+ 9)
             (a64-add-reg buf +a64-x24+ +a64-x24+ +a64-x17+ 0 0)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- ALLOC-U8 Vd, Vcount ----  (byte-packed (unsigned-byte 8) vector)
          ;; Feature #183, ported from translate-x64.lisp +op-alloc-u8+.  Vcount
          ;; is a TAGGED fixnum (element/byte count N).  Object: header at [x24]
          ;; = (N << 8) | #x11 (u8-vector subtag), then 8-byte pad, then N packed
          ;; bytes at +16.  Total size = align16(16 + N).  (No MCGC start-bit /
          ;; zero-init — matches the aarch64 :alloc-array convention above.)
          ((= op +op-alloc-u8+)
           (let* ((vd (vr 0))
                  (pcount (ensure-src (vr 1) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (emit-aarch64-gc-mark-start buf)   ; #160: x24 = new u8-vector base
             (a64-asr-imm buf +a64-x9+ pcount 1)              ; x9 = N (untagged)
             (a64-lsl-imm buf +a64-x16+ +a64-x9+ 8)           ; x16 = N << 8
             (a64-movz buf +a64-x10+ #x11 0)                  ; x10 = 0x11 subtag
             (a64-orr-reg buf +a64-x16+ +a64-x16+ +a64-x10+)  ; x16 = header
             (a64-stur buf +a64-x16+ +a64-x24+ 0)             ; [x24] = header
             ;; ---- Zero-initialise the payload (CRITICAL for GC correctness) ----
             ;; The bytes are PACKED, but the collector's flat scan reads WORDS,
             ;; so an unwritten 8-byte group is a root candidate like any other.
             ;; Zero the pad word at +8 and every word covering the N payload
             ;; bytes at +16: end = x24 + 16 + ((N+7) & ~7).  x16 held the
             ;; header and x10 the subtag — both dead — while x9 (= N) must
             ;; SURVIVE for the size calc below, so it is only read here.
             (a64-add-imm buf +a64-x16+ +a64-x9+ 7)
             (a64-lsr-imm buf +a64-x16+ +a64-x16+ 3)
             (a64-lsl-imm buf +a64-x16+ +a64-x16+ 3)             ; (N+7) & ~7
             (a64-add-reg buf +a64-x16+ +a64-x24+ +a64-x16+ 0 0)
             (a64-add-imm buf +a64-x16+ +a64-x16+ 16)            ; end
             (a64-add-imm buf +a64-x10+ +a64-x24+ 8)             ; cursor
             (let ((loop-start (a64-current-index buf)))
               (a64-stur buf +a64-xzr+ +a64-x10+ 0)
               (a64-add-imm buf +a64-x10+ +a64-x10+ 8)
               (a64-cmp-reg buf +a64-x10+ +a64-x16+)
               (a64-bcond buf #b0011 (- loop-start (a64-current-index buf))))
             (a64-add-imm buf pd +a64-x24+ 9)                 ; result = base | tag9
             ;; size = align16(16 + N) = ((N + 31) >> 4) << 4
             (a64-add-imm buf +a64-x17+ +a64-x9+ 31)
             (a64-lsr-imm buf +a64-x17+ +a64-x17+ 4)
             (a64-lsl-imm buf +a64-x17+ +a64-x17+ 4)
             (a64-add-reg buf +a64-x24+ +a64-x24+ +a64-x17+ 0 0) ; bump alloc ptr
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- ALLOC-F32 Vd, Vcount ----  packed single-float vector (#x12):
          ;; header (N << 8) | #x12 with N in ELEMENTS, pad, N 4-byte lanes at
          ;; +16; size = align16(16 + 4N).  Same zeroing as :alloc-u8.
          ((= op +op-alloc-f32+)
           (let* ((vd (vr 0))
                  (pcount (ensure-src (vr 1) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (emit-aarch64-gc-mark-start buf)
             (a64-asr-imm buf +a64-x9+ pcount 1)              ; x9 = N
             (a64-lsl-imm buf +a64-x16+ +a64-x9+ 8)           ; x16 = N << 8
             (a64-movz buf +a64-x10+ #x12 0)                  ; subtag
             (a64-orr-reg buf +a64-x16+ +a64-x16+ +a64-x10+)
             (a64-stur buf +a64-x16+ +a64-x24+ 0)             ; header
             (a64-lsl-imm buf +a64-x9+ +a64-x9+ 2)            ; x9 = 4N bytes
             (a64-add-imm buf +a64-x16+ +a64-x9+ 7)
             (a64-lsr-imm buf +a64-x16+ +a64-x16+ 3)
             (a64-lsl-imm buf +a64-x16+ +a64-x16+ 3)             ; (4N+7) & ~7
             (a64-add-reg buf +a64-x16+ +a64-x24+ +a64-x16+ 0 0)
             (a64-add-imm buf +a64-x16+ +a64-x16+ 16)            ; zero end
             (a64-add-imm buf +a64-x10+ +a64-x24+ 8)             ; cursor
             (let ((loop-start (a64-current-index buf)))
               (a64-stur buf +a64-xzr+ +a64-x10+ 0)
               (a64-add-imm buf +a64-x10+ +a64-x10+ 8)
               (a64-cmp-reg buf +a64-x10+ +a64-x16+)
               (a64-bcond buf #b0011 (- loop-start (a64-current-index buf))))
             (a64-add-imm buf pd +a64-x24+ 9)                 ; result = base | tag9
             (a64-add-imm buf +a64-x17+ +a64-x9+ 31)          ; align16(16 + 4N)
             (a64-lsr-imm buf +a64-x17+ +a64-x17+ 4)
             (a64-lsl-imm buf +a64-x17+ +a64-x17+ 4)
             (a64-add-reg buf +a64-x24+ +a64-x24+ +a64-x17+ 0 0)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- F32-REF Vd, Varr, Vidx ----  the lane's 32 bits, tagged.
          ;; Address = Varr + 7 + 4*real_idx.  LDUR W, [x9, #7].
          ((= op +op-f32-ref+)
           (let* ((vd (vr 0))
                  (parr (ensure-src (vr 1) +a64-x16+))
                  (pidx (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-add-reg buf +a64-x9+ parr pidx 0 1)
             ;; tagged index * 2 = untagged * 4: one ADD with a shifted operand
             ;; LDUR W<pd>, [x9, #7] = 0xB8400000 | (7<<12) | (x9<<5) | pd
             (a64-emit buf (logior #xB8407000 (ash +a64-x9+ 5) pd))
             (a64-lsl-imm buf pd pd 1)                        ; tag
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- F32-SET Varr, Vidx, Vval ----  STUR W, [x10, #7]
          ((= op +op-f32-set+)
           (let* ((parr (ensure-src (vr 0) +a64-x16+))
                  (pidx (ensure-src (vr 1) +a64-x17+))
                  (pval (ensure-src (vr 2) +a64-x9+)))
             (a64-add-reg buf +a64-x10+ parr pidx 0 1)
             ;; tagged index * 2 = untagged * 4: one ADD with a shifted operand
             (a64-asr-imm buf +a64-x11+ pval 1)               ; untagged bits
             ;; STUR W11, [x10, #7] = 0xB8000000 | (7<<12) | (x10<<5) | 11
             (a64-emit buf (logior #xB8007000 (ash +a64-x10+ 5) +a64-x11+))))

          ;; ---- F32-LOAD Vd, Varr, Vidx ----  lane → FCVT D,S → boxed single
          ((= op +op-f32-load+)
           (let* ((vd (vr 0))
                  (parr (ensure-src (vr 1) +a64-x16+))
                  (pidx (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             ;; Set the object-start bit for x24 FIRST — gc-set-bit clobbers
             ;; x9..x13, so it must run before the value bits land in x9.
             (emit-aarch64-gc-mark-start buf)
             (a64-add-reg buf +a64-x9+ parr pidx 0 1)
             ;; tagged index * 2 = untagged * 4: one ADD with a shifted operand
             (a64-emit buf (logior #xB8407000 (ash +a64-x9+ 5) +a64-x10+)) ; LDUR W10, [x9,#7]
             (a64-emit buf (logior #x1E270000 (ash +a64-x10+ 5) 0))        ; FMOV S0, W10
             (a64-emit buf (logior #x1E22C000 0))                          ; FCVT D0, S0
             (a64-fmov-x-d buf +a64-x9+ 0)                    ; x9 = double bits
             (a64-movz buf +a64-x10+ #x464 0)                 ; header: 4 slots, subtag #x64
             (a64-stur buf +a64-x10+ +a64-x24+ 0)
             (a64-float-store-bits buf +a64-x24+ +a64-x9+ +a64-x10+)
             (a64-add-imm buf pd +a64-x24+ 9)
             (a64-add-imm buf +a64-x24+ +a64-x24+ 48)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- F32-STORE Varr, Vidx, Vval ----  boxed float → FCVT S,D → lane
          ((= op +op-f32-store+)
           (let* ((parr (ensure-src (vr 0) +a64-x16+))
                  (pidx (ensure-src (vr 1) +a64-x17+))
                  (pval (ensure-src (vr 2) +a64-x11+)))
             (a64-float-load-bits buf pval +a64-x9+ +a64-x10+) ; x9 = payload bits
             (a64-fmov-d-x buf 0 +a64-x9+)                    ; D0 ← bits
             (a64-emit buf (logior #x1E624000 0))              ; FCVT S0, D0
             (a64-emit buf (logior #x1E260000 (ash 0 5) +a64-x11+)) ; FMOV W11, S0
             (a64-add-reg buf +a64-x10+ parr pidx 0 1)
             ;; tagged index * 2 = untagged * 4: one ADD with a shifted operand
             (a64-emit buf (logior #xB8007000 (ash +a64-x10+ 5) +a64-x11+)))) ; STUR W11, [x10,#7]

          ;; ---- FSQRT Vd, Vs ----  payload → FSQRT D0 → boxed double (FROUND32's shape)
          ((= op +op-fsqrt+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (emit-aarch64-gc-mark-start buf)
             (a64-float-load-bits buf ps +a64-x9+ +a64-x10+)
             (a64-fmov-d-x buf 0 +a64-x9+)
             (a64-emit buf (logior #x1E61C000 0))              ; FSQRT D0, D0
             (a64-fmov-x-d buf +a64-x9+ 0)
             (a64-movz buf +a64-x10+ #x460 0)
             (a64-stur buf +a64-x10+ +a64-x24+ 0)
             (a64-float-store-bits buf +a64-x24+ +a64-x9+ +a64-x10+)
             (a64-add-imm buf pd +a64-x24+ 9)
             (a64-add-imm buf +a64-x24+ +a64-x24+ 48)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- FROUND32 Vd, Vs ----  payload → FCVT S,D → FCVT D,S → boxed single
          ((= op +op-fround32+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             ;; gc-set-bit clobbers x9..x13 — but ps may itself be x16 and the
             ;; float-load-bits reads through it, so set the start bit first
             ;; (x24 is stable) and only then compute the value into x9.
             (emit-aarch64-gc-mark-start buf)
             (a64-float-load-bits buf ps +a64-x9+ +a64-x10+)
             (a64-fmov-d-x buf 0 +a64-x9+)
             (a64-emit buf (logior #x1E624000 0))              ; FCVT S0, D0
             (a64-emit buf (logior #x1E22C000 0))              ; FCVT D0, S0
             (a64-fmov-x-d buf +a64-x9+ 0)
             (a64-movz buf +a64-x10+ #x464 0)
             (a64-stur buf +a64-x10+ +a64-x24+ 0)
             (a64-float-store-bits buf +a64-x24+ +a64-x9+ +a64-x10+)
             (a64-add-imm buf pd +a64-x24+ 9)
             (a64-add-imm buf +a64-x24+ +a64-x24+ 48)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ==== Unboxed single-float FP register class (F0..F5 = s2..s7) ====
          ;; The a64 vreg homes are x0-x3/x19-x23 and the float scratch is
          ;; x9/x10/x16/x17 + d0, so these ops are clobber-safe by
          ;; construction.  gc-set-bit clobbers x9..x13 — always FIRST.

          ;; ---- FP-UNBOX Fd, Vsrc ----  boxed float payload → FCVT S(2+d), D0
          ((= op +op-fp-unbox+)
           (let* ((fd (fpp (vr 0)))
                  (ps (ensure-src (vr 1) +a64-x16+)))
             (a64-float-load-bits buf ps +a64-x9+ +a64-x10+)
             (a64-fmov-d-x buf 0 +a64-x9+)
             (a64-emit buf (logior #x1E624000 (ash 0 5) fd))))          ; FCVT Sd, D0

          ;; ---- FP-BOX Vd, Fs ----  FCVT D0, S(2+s) → fresh boxed single
          ((= op +op-fp-box+)
           (let* ((vd (vr 0))
                  (fs (fpp (vr 1)))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (emit-aarch64-gc-mark-start buf)                            ; first: clobbers x9..x13
             (a64-emit buf (logior #x1E22C000 (ash fs 5) 0))             ; FCVT D0, Ss
             (a64-fmov-x-d buf +a64-x9+ 0)
             (a64-movz buf +a64-x10+ #x464 0)
             (a64-stur buf +a64-x10+ +a64-x24+ 0)
             (a64-float-store-bits buf +a64-x24+ +a64-x9+ +a64-x10+)
             (a64-add-imm buf pd +a64-x24+ 9)
             (a64-add-imm buf +a64-x24+ +a64-x24+ 48)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- FP-LANE-LOAD Fd, Varr, Vidx ----  LDUR S(2+d), [x9,#7]
          ((= op +op-fp-lane-load+)
           (let* ((fd (fpp (vr 0)))
                  (parr (ensure-src (vr 1) +a64-x16+))
                  (pidx (ensure-src (vr 2) +a64-x17+)))
             (a64-add-reg buf +a64-x9+ parr pidx 0 1)
             ;; tagged index * 2 = untagged * 4: one ADD with a shifted operand
             (a64-emit buf (logior #xBC407000 (ash +a64-x9+ 5) fd))))

          ;; ---- FP-LANE-STORE Varr, Vidx, Fs ----  STUR S(2+s), [x10,#7]
          ((= op +op-fp-lane-store+)
           (let* ((parr (ensure-src (vr 0) +a64-x16+))
                  (pidx (ensure-src (vr 1) +a64-x17+))
                  (fs (fpp (vr 2))))
             (a64-add-reg buf +a64-x10+ parr pidx 0 1)
             ;; tagged index * 2 = untagged * 4: one ADD with a shifted operand
             (a64-emit buf (logior #xBC007000 (ash +a64-x10+ 5) fs))))

          ;; ---- FP-ADD/SUB/MUL/DIV Fd, Fa, Fb ----  F<op> Sd, Sn, Sm (single)
          ((or (= op +op-fp-add+) (= op +op-fp-sub+)
               (= op +op-fp-mul+) (= op +op-fp-div+))
           (let* ((fd (fpp (vr 0))) (fa (fpp (vr 1))) (fb (fpp (vr 2)))
                  (base (cond ((= op +op-fp-add+) #x1E202800)
                              ((= op +op-fp-sub+) #x1E203800)
                              ((= op +op-fp-mul+) #x1E200800)
                              (t                  #x1E201800))))
             (a64-emit buf (logior base (ash fb 16) (ash fa 5) fd))))

          ;; ==== Unboxed DOUBLE-float class (fpd-*): the single-float ops above in
          ;; double precision on D(2+n).  No FCVT: the boxed payload is already a
          ;; double.  Same scratch discipline (x9/x10/x16/x17, d0).

          ;; ---- FPD-UNBOX Fd, Vsrc ----  boxed float payload -> FMOV Dd, x9
          ((= op +op-fpd-unbox+)
           (let* ((fd (fpp (vr 0)))
                  (ps (ensure-src (vr 1) +a64-x16+)))
             (a64-float-load-bits buf ps +a64-x9+ +a64-x10+)
             (a64-fmov-d-x buf fd +a64-x9+)))

          ;; ---- FPD-LANE-LOAD Fd, Varr, Vidx / FPD-LANE-STORE Varr, Vidx, Fs ----
          ;; packed double-float vector (#x18): LDUR / STUR D, [x9, #7] with
          ;; x9 = arr + 4*tagged-idx (= 8*idx), as FP-LANE-LOAD's 4-byte lane.
          ((= op +op-fpd-lane-load+)
           (let* ((fd (fpp (vr 0)))
                  (parr (ensure-src (vr 1) +a64-x16+))
                  (pidx (ensure-src (vr 2) +a64-x17+)))
             (a64-add-reg buf +a64-x9+ parr pidx 0 2)
             (a64-emit buf (logior #xFC407000 (ash +a64-x9+ 5) fd))))
          ((= op +op-fpd-lane-store+)
           (let* ((parr (ensure-src (vr 0) +a64-x16+))
                  (pidx (ensure-src (vr 1) +a64-x17+))
                  (fs (fpp (vr 2))))
             (a64-add-reg buf +a64-x10+ parr pidx 0 2)
             (a64-emit buf (logior #xFC007000 (ash +a64-x10+ 5) fs))))

          ;; ---- FPD-LT / FPD-LE Vd, Fa, Fb ----  FCMP Da, Db; CSET x9, MI / LS
          ;; (both false for an unordered pair); tag as a fixnum.
          ((or (= op +op-fpd-lt+) (= op +op-fpd-le+))
           (let* ((vd (vr 0)) (fa (fpp (vr 1))) (fb (fpp (vr 2)))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-emit buf (logior #x1E602000 (ash fb 16) (ash fa 5)))      ; fcmp Da, Db
             ;; CSET x9, cond == CSINC x9, xzr, xzr, invert(cond):
             ;; MI (4) -> PL (5); LS (9) -> HI (8)
             (a64-emit buf (logior #x9A9F07E0 (ash (if (= op +op-fpd-lt+) 5 8) 12) +a64-x9+))
             (a64-lsl-imm buf pd +a64-x9+ 1)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ==== the FP-register ops a float tree was missing: one instruction each,
          ;; encodings assembler-checked (as -arch arm64; objdump -d).
          ;; ---- FP-OP1 Fd, Fs, sub ----  FABS Sd / FABS Dd / FCVT Dd,Sn / FCVT Sd,Dn
          ((= op +op-fp-op1+)
           (let* ((fd (fpp (vr 0))) (fs (fpp (vr 1))) (sub (vr 2))
                  (base (case sub (0 #x1E20C000) (1 #x1E60C000) (2 #x1E22C000) (t #x1E624000))))
             (a64-emit buf (logior base (ash fs 5) fd))))
          ;; ---- FP-OP2 Fd, Fa, Fb, sub ----  FMAX/FMIN, S then D
          ((= op +op-fp-op2+)
           (let* ((fd (fpp (vr 0))) (fa (fpp (vr 1))) (fb (fpp (vr 2))) (sub (vr 3))
                  (base (case sub (0 #x1E204800) (1 #x1E205800) (2 #x1E604800) (t #x1E605800))))
             (a64-emit buf (logior base (ash fb 16) (ash fa 5) fd))))
          ;; ---- FP-CMP Vd, Fa, Fb, sub ----  FCMP Sa, Sb; CSET x9, MI (lt) / LS (le); tag
          ((= op +op-fp-cmp+)
           (let* ((vd (vr 0)) (fa (fpp (vr 1))) (fb (fpp (vr 2))) (sub (vr 3))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-emit buf (logior #x1E202000 (ash fb 16) (ash fa 5)))      ; fcmp Sa, Sb
             (a64-emit buf (logior #x9A9F07E0 (ash (if (= sub 0) 5 8) 12) +a64-x9+))
             (a64-lsl-imm buf pd +a64-x9+ 1)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))
          ;; ---- FP-TOI Vd, Fs, sub ----  FCVT{NS,ZS,MS,PS} x9, S/D; tag
          ((= op +op-fp-toi+)
           (let* ((vd (vr 0)) (fs (fpp (vr 1))) (sub (vr 2))
                  (pd (or (a64-phys-reg vd) +a64-x16+))
                  (base (aref #(#x9E200000 #x9E380000 #x9E300000 #x9E280000
                                #x9E600000 #x9E780000 #x9E700000 #x9E680000)
                              sub)))
             (a64-emit buf (logior base (ash fs 5) +a64-x9+))
             (a64-lsl-imm buf pd +a64-x9+ 1)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- FPD-LI / FP-LI Fd, hi, lo ----  x9 = hi:lo, FMOV Dd, x9;
          ;; FP-LI then FCVT Sd, Dd (the double is exactly the single).
          ((or (= op +op-fpd-li+) (= op +op-fp-li+))
           (let ((fd (fpp (vr 0)))
                 (bits (logior (ash (logand (vr 1) #xFFFFFFFF) 32) (logand (vr 2) #xFFFFFFFF))))
             (a64-load-imm64 buf +a64-x9+ bits)
             (a64-fmov-d-x buf fd +a64-x9+)
             (when (= op +op-fp-li+)
               (a64-emit buf (logior #x1E624000 (ash fd 5) fd)))))          ; fcvt Sd, Dd

;; ---- FP-SPILL Fs, slot, kind / FP-RELOAD Fd, slot, kind ----  An FP-resident
          ;; local's bits in its frame slot(s) across a call (every FP register is
          ;; caller-saved): a single's 32 bits in SLOT, a double's high and low
          ;; halves in SLOT and SLOT+1, each shifted left one -- a fixnum, so the
          ;; frame stays a set of tagged words the collector may scan.
          ((and (= op +op-fp-spill+) (= (vr 2) 2))
           ;; kind 2, a four-lane vector: each 32-bit lane, shifted left one, in SLOT+i
           (let ((fs (fpp (vr 0))) (slot (vr 1)))
             (dotimes (i 4)
               (a64-emit buf (logior #x0E003C00 (ash (+ (* i 8) 4) 16) (ash fs 5) +a64-x9+))  ; umov w9, Vs.s[i]
               (a64-lsl-imm buf +a64-x9+ +a64-x9+ 1)
               (a64-fp-store buf +a64-x9+ (a64-frame-slot-offset (+ slot i)))
               (a64-slot-cache-drop (+ slot i) nil))))
          ((and (= op +op-fp-reload+) (= (vr 2) 2))
           (let ((fd (fpp (vr 0))) (slot (vr 1)))
             (dotimes (i 4)
               (a64-fp-load buf +a64-x9+ (a64-frame-slot-offset (+ slot i)))
               (a64-lsr-imm buf +a64-x9+ +a64-x9+ 1)
               (a64-emit buf (logior #x4E001C00 (ash (+ (* i 8) 4) 16) (ash +a64-x9+ 5) fd)))))  ; ins Vd.s[i], w9
          ((= op +op-fp-spill+)
           (let ((fs (fpp (vr 0))) (slot (vr 1)) (kind (vr 2)))
             (if (= kind 0)
                 (progn
                   (a64-emit buf (logior #x1E260000 (ash fs 5) +a64-x9+))          ; fmov w9, Ss
                   (a64-lsl-imm buf +a64-x9+ +a64-x9+ 1)
                   (a64-fp-store buf +a64-x9+ (a64-frame-slot-offset slot)))
                 (progn
                   (a64-fmov-x-d buf +a64-x9+ fs)                                   ; fmov x9, Ds
                   (a64-lsr-imm buf +a64-x10+ +a64-x9+ 32)                          ; hi
                   (a64-lsl-imm buf +a64-x10+ +a64-x10+ 1)
                   (a64-fp-store buf +a64-x10+ (a64-frame-slot-offset slot))
                   (a64-lsl-imm buf +a64-x9+ +a64-x9+ 32)                           ; lo << 1
                   (a64-lsr-imm buf +a64-x9+ +a64-x9+ 31)
                   (a64-fp-store buf +a64-x9+ (a64-frame-slot-offset (+ slot 1)))
                   (a64-slot-cache-drop (+ slot 1) nil)))
             (a64-slot-cache-drop slot nil)))
          ((= op +op-fp-reload+)
           (let ((fd (fpp (vr 0))) (slot (vr 1)) (kind (vr 2)))
             (if (= kind 0)
                 (progn
                   (a64-fp-load buf +a64-x9+ (a64-frame-slot-offset slot))
                   (a64-lsr-imm buf +a64-x9+ +a64-x9+ 1)
                   (a64-emit buf (logior #x1E270000 (ash +a64-x9+ 5) fd)))         ; fmov Sd, w9
                 (progn
                   (a64-fp-load buf +a64-x10+ (a64-frame-slot-offset slot))
                   (a64-fp-load buf +a64-x9+ (a64-frame-slot-offset (+ slot 1)))
                   (a64-lsr-imm buf +a64-x10+ +a64-x10+ 1)
                   (a64-lsr-imm buf +a64-x9+ +a64-x9+ 1)
                   ;; orr x9, x9, x10, lsl #32
                   (a64-emit buf (logior #xAA000000 (ash +a64-x10+ 16) (ash 32 10) (ash +a64-x9+ 5) +a64-x9+))
                   (a64-fmov-d-x buf fd +a64-x9+)))))

          ;; ---- FPD-SCALE Fd, Vk ----  Fd *= 2^k: the double 2^k from its
          ;; exponent bits (k + 1023) << 52 in D0 (FP scratch), then FMUL.
          ((= op +op-fpd-scale+)
           (let* ((fd (fpp (vr 0)))
                  (pk (ensure-src (vr 1) +a64-x16+)))
             (a64-asr-imm buf +a64-x9+ pk 1)
             (a64-add-imm buf +a64-x9+ +a64-x9+ 1023)
             (a64-lsl-imm buf +a64-x9+ +a64-x9+ 52)
             (a64-fmov-d-x buf 0 +a64-x9+)
             (a64-emit buf (logior #x1E600800 (ash 0 16) (ash fd 5) fd))))   ; fmul Dd, Dd, D0

          ;; ---- FPD-ITOF Fd, Vsrc ----  ASR x9, src, 1 ; SCVTF Dd, x9 (no box)
          ((= op +op-fpd-itof+)
           (let* ((fd (fpp (vr 0)))
                  (ps (ensure-src (vr 1) +a64-x16+)))
             (a64-asr-imm buf +a64-x9+ ps 1)
             (a64-scvtf-d-x buf fd +a64-x9+)))

          ;; ---- FPD-BOX Vd, Fs ----  FMOV x9, Ds -> fresh boxed double (#x460)
          ((= op +op-fpd-box+)
           (let* ((vd (vr 0))
                  (fs (fpp (vr 1)))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (emit-aarch64-gc-mark-start buf)                            ; first: clobbers x9..x13
             (a64-fmov-x-d buf +a64-x9+ fs)
             (a64-movz buf +a64-x10+ #x460 0)
             (a64-stur buf +a64-x10+ +a64-x24+ 0)
             (a64-float-store-bits buf +a64-x24+ +a64-x9+ +a64-x10+)
             (a64-add-imm buf pd +a64-x24+ 9)
             (a64-add-imm buf +a64-x24+ +a64-x24+ 48)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- FPD-ADD/SUB/MUL/DIV Fd, Fa, Fb ----  F<op> Dd, Dn, Dm (type 01)
          ((or (= op +op-fpd-add+) (= op +op-fpd-sub+)
               (= op +op-fpd-mul+) (= op +op-fpd-div+))
           (let* ((fd (fpp (vr 0))) (fa (fpp (vr 1))) (fb (fpp (vr 2)))
                  (base (cond ((= op +op-fpd-add+) #x1E602800)
                              ((= op +op-fpd-sub+) #x1E603800)
                              ((= op +op-fpd-mul+) #x1E600800)
                              (t                   #x1E601800))))
             (a64-emit buf (logior base (ash fb 16) (ash fa 5) fd))))

          ;; ==== f32x4 vector class on the FP vregs (F0..F5 = v2..v7.4s) ====
          ;; Encodings assembler-verified (ldur/stur q, fadd/fsub/fmul/fdiv .4s,
          ;; dup .4s, ld1r).

          ;; ---- V4-LANE-LOAD Fd, Varr, Vidx ----  LDUR Qd, [x9,#7]
          ((= op +op-v4-lane-load+)
           (let* ((fd (fpp (vr 0)))
                  (parr (ensure-src (vr 1) +a64-x16+))
                  (pidx (ensure-src (vr 2) +a64-x17+)))
             (a64-add-reg buf +a64-x9+ parr pidx 0 1)
             ;; tagged index * 2 = untagged * 4: one ADD with a shifted operand
             (a64-emit buf (logior #x3CC07000 (ash +a64-x9+ 5) fd))))

          ;; ---- V4-LANE-STORE Varr, Vidx, Fs ----  STUR Qs, [x10,#7]
          ((= op +op-v4-lane-store+)
           (let* ((parr (ensure-src (vr 0) +a64-x16+))
                  (pidx (ensure-src (vr 1) +a64-x17+))
                  (fs (fpp (vr 2))))
             (a64-add-reg buf +a64-x10+ parr pidx 0 1)
             ;; tagged index * 2 = untagged * 4: one ADD with a shifted operand
             (a64-emit buf (logior #x3C807000 (ash +a64-x10+ 5) fs))))

          ;; ---- V4-DUP Fd, Fs ----  DUP Vd.4S, Vs.S[0]
          ((= op +op-v4-dup+)
           (let* ((fd (fpp (vr 0))) (fs (fpp (vr 1))))
             (a64-emit buf (logior #x4E040400 (ash fs 5) fd))))

          ;; ---- V4-DUP-LANE-LOAD Fd, Varr, Vidx ----  x9 = lane addr; LD1R {Vd.4S}, [x9]
          ((= op +op-v4-dup-lane-load+)
           (let* ((fd (fpp (vr 0)))
                  (parr (ensure-src (vr 1) +a64-x16+))
                  (pidx (ensure-src (vr 2) +a64-x17+)))
             (a64-add-reg buf +a64-x9+ parr pidx 0 1)
             ;; tagged index * 2 = untagged * 4: one ADD with a shifted operand
             (a64-add-imm buf +a64-x9+ +a64-x9+ 7)
             (a64-emit buf (logior #x4D40C800 (ash +a64-x9+ 5) fd))))

          ;; ---- V4-ADD/SUB/MUL/DIV Fd, Fa, Fb ----  F<op> Vd.4S, Va.4S, Vb.4S
          ((or (= op +op-v4-add+) (= op +op-v4-sub+)
               (= op +op-v4-mul+) (= op +op-v4-div+))
           (let* ((fd (fpp (vr 0))) (fa (fpp (vr 1))) (fb (fpp (vr 2)))
                  (base (cond ((= op +op-v4-add+) #x4E20D400)
                              ((= op +op-v4-sub+) #x4EA0D400)
                              ((= op +op-v4-mul+) #x6E20DC00)
                              (t                  #x6E20FC00))))
             (a64-emit buf (logior base (ash fb 16) (ash fa 5) fd))))

          ;; ---- FP-MOV Fd, Fs ----  ORR Vd.16B, Vs.16B, Vs.16B (128-bit copy)
          ((= op +op-fp-mov+)
           (let* ((fd (fpp (vr 0))) (fs (fpp (vr 1))))
             (unless (= fd fs)
               (a64-emit buf (logior #x4EA01C00 (ash fs 16) (ash fs 5) fd)))))

          ;; ==== INTEGER LANE class (SIMD 2b) on the same F vregs (v2..v7) ====
          ;; Every encoding below assembler-verified (aarch64-linux-gnu-as,
          ;; 2026-09-16; scratchpad neon.s/neon2.s).  Byte address of lane 0 of
          ;; a u8 array at byte index Vidx (TAGGED) is Varr + (Vidx>>1) + 7.
          ;; ---- VI-LD Fd, Varr, Vidx, width ----  LDUR S/D/Qd, [x9,#7]
          ((= op +op-vi-ld+)
           (let* ((fd (fpp (vr 0)))
                  (parr (ensure-src (vr 1) +a64-x16+))
                  (pidx (ensure-src (vr 2) +a64-x17+))
                  (w (vr 3)))
             (a64-asr-imm buf +a64-x9+ pidx 1)
             (a64-add-reg buf +a64-x9+ parr +a64-x9+ 0 0)
             (a64-emit buf (logior (cond ((= w 4) #xBC407000) ((= w 8) #xFC407000) (t #x3CC07000))
                                   (ash +a64-x9+ 5) fd))))
          ;; ---- VI-ST Varr, Vidx, Fs, width ----  STUR S/D/Qs, [x10,#7]
          ((= op +op-vi-st+)
           (let* ((parr (ensure-src (vr 0) +a64-x16+))
                  (pidx (ensure-src (vr 1) +a64-x17+))
                  (fs (fpp (vr 2)))
                  (w (vr 3)))
             (a64-asr-imm buf +a64-x10+ pidx 1)
             (a64-add-reg buf +a64-x10+ parr +a64-x10+ 0 0)
             (a64-emit buf (logior (cond ((= w 4) #xBC007000) ((= w 8) #xFC007000) (t #x3C807000))
                                   (ash +a64-x10+ 5) fs))))
          ;; ---- VI-DUP Fd, Vsrc, kind ----  x9 = untagged; DUP Vd.16B/8H/4S, W9
          ((= op +op-vi-dup+)
           (let* ((fd (fpp (vr 0)))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (kind (vr 2)))
             (a64-asr-imm buf +a64-x9+ ps 1)
             (a64-emit buf (logior (cond ((= kind 1) #x4E010C00) ((= kind 2) #x4E020C00) (t #x4E040C00))
                                   (ash +a64-x9+ 5) fd))))
          ;; ---- VI-UN Fd, Fs, sub ----  uxtl / sqxtun / sxtl / xtn / mov
          ((= op +op-vi-un+)
           (let* ((fd (fpp (vr 0))) (fs (fpp (vr 1))) (sub (vr 2)))
             (cond ((= sub 0) (a64-emit buf (logior #x2F08A400 (ash fs 5) fd)))   ; UXTL Vd.8H, Vs.8B
                   ((= sub 1) (a64-emit buf (logior #x2E212800 (ash fs 5) fd)))   ; SQXTUN Vd.8B, Vs.8H
                   ((= sub 2) (a64-emit buf (logior #x0F10A400 (ash fs 5) fd)))   ; SXTL Vd.4S, Vs.4H
                   ((= sub 3) (a64-emit buf (logior #x0E612800 (ash fs 5) fd)))   ; XTN Vd.4H, Vs.4S
                   ((= sub 5) (a64-emit buf (logior #x4F10A400 (ash fs 5) fd)))   ; SXTL2 Vd.4S, Vs.8H
                   ((= sub 6) (a64-emit buf (logior #x6F08A400 (ash fs 5) fd)))   ; UXTL2 Vd.8H, Vs.16B
                   ((= sub 7) (a64-emit buf (logior #x4E612800 (ash fs 5) fd)))   ; XTN2 Vd.8H, Vs.4S
                   ((= sub 8) (a64-emit buf (logior #x0E614800 (ash fs 5) fd)))   ; SQXTN Vd.4H, Vs.4S
                   ((= sub 9) (a64-emit buf (logior #x4E614800 (ash fs 5) fd)))   ; SQXTN2 Vd.8H, Vs.4S
                   ((= sub 10) (a64-emit buf (logior #x0F08A400 (ash fs 5) fd)))  ; SXTL Vd.8H, Vs.8B (s8->s16)
                   ((= sub 11) (a64-emit buf (logior #x4E60B800 (ash fs 5) fd)))  ; ABS Vd.8H, Vs.8H
                   ((= sub 12) (a64-emit buf (logior #x4E21D800 (ash fs 5) fd)))  ; SCVTF Vd.4S, Vs.4S
                   (t (unless (= fd fs)
                        (a64-emit buf (logior #x4EA01C00 (ash fs 16) (ash fs 5) fd)))))))
          ;; ---- VI-SHIFT Fd, Fs, sub, n ----  immediate shifts (immh:immb in bits 22:16)
          ((= op +op-vi-shift+)
           (let* ((fd (fpp (vr 0))) (fs (fpp (vr 1))) (sub (vr 2)) (n (vr 3)))
             (a64-emit buf (logior (cond ((= sub 0) (logior #x2F008C00 (ash (- 16 n) 16)))   ; SQRSHRUN Vd.8B, Vs.8H, #n
                                         ((= sub 1) (logior #x4F000400 (ash (- 32 n) 16)))   ; SSHR Vd.8H, #n
                                         ((= sub 2) (logior #x4F005400 (ash (+ 16 n) 16)))   ; SHL Vd.8H, #n
                                         ((= sub 3) (logior #x4F000400 (ash (- 16 n) 16)))   ; SSHR Vd.16B, #n
                                         ((= sub 4) (logior #x4F000400 (ash (- 64 n) 16)))   ; SSHR Vd.4S, #n
                                         (t (logior #x0F009C00 (ash (- 32 n) 16))))          ; SQRSHRN Vd.4H, Vs.4S, #n
                                   (ash fs 5) fd))))
          ;; ---- VI-BIN Fd, Fa, Fb, sub ----  table; mla/mls/bsl accumulate into Fd
          ((= op +op-vi-bin+)
           (let* ((fd (fpp (vr 0))) (fa (fpp (vr 1))) (fb (fpp (vr 2))) (sub (vr 3))
                  (base (case sub
                          (0 #x4E608400) (1 #x6E608400) (2 #x4E609C00) (3 #x4E609400) (4 #x6E609400)
                          (5 #x4E60B400) (6 #x6E60B400) (7 #x6E207400) (8 #x6E203C00) (9 #x4E201C00)
                          (10 #x4EA01C00) (11 #x6E201C00) (12 #x6E601C00) (13 #x4E200C00) (14 #x4E202C00)
                          (15 #x4E208400) (16 #x6E208400) (17 #x4EA08400) (18 #x6EA08400) (19 #x4EA09C00)
                          (20 #x0E402800) (21 #x0E406800) (22 #x0E403800) (23 #x0E407800)
                          (24 #x4E606C00) (25 #x4E606400) (26 #x6E206C00) (27 #x6E206400)
                          (28 #x0E002800) (29 #x0E006800) (30 #x0E802800) (31 #x0E806800)   ; TRN1/TRN2 .8B, TRN1/TRN2 .2S
                          (32 #x4E809400) (33 #x4EA0BC00)   ; SDOT .4S,.16B,.16B (accumulates into Vd); ADDP .4S
                          (t #x0E407800))))
             (a64-emit buf (logior base (ash fb 16) (ash fa 5) fd))))
          ;; ---- VI-MOVI Fd, kind, val ----  MOVI Vd.16B / Vd.8H, #val  (abc:defgh split)
          ((= op +op-vi-movi+)
           (let* ((fd (fpp (vr 0))) (kind (vr 1)) (val (vr 2)))
             (a64-emit buf (logior (cond ((= kind 1) #x4F00E400) ((= kind 3) #x6F008400) (t #x4F008400))   ; MOVI .16B / MVNI .8H / MOVI .8H
                                   (ash (logand (ash val -5) 7) 16) (ash (logand val 31) 5) fd))))
          ;; ---- VI-UMOV Vd, Fs, kind, lane ----  UMOV W9, Vs.B/H/S[lane]; tag; store
          ((= op +op-vi-umov+)
           (let* ((vd (vr 0)) (fs (fpp (vr 1))) (kind (vr 2)) (lane (vr 3))
                  (imm5 (cond ((= kind 1) (logior (ash lane 1) 1))
                              ((= kind 2) (logior (ash lane 2) 2))
                              (t (logior (ash lane 3) 4))))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-emit buf (logior #x0E003C00 (ash imm5 16) (ash fs 5) +a64-x9+))
             (a64-lsl-imm buf pd +a64-x9+ 1)
             (unless (a64-phys-reg vd) (store-dst pd vd))))
          ;; ---- VI-LANE Fd, Fa, Fb, sub, lane ----  8H by-element; lane bits H=11 L=21 M=20
          ((= op +op-vi-lane+)
           (let* ((fd (fpp (vr 0))) (fa (fpp (vr 1))) (fb (fpp (vr 2))) (sub (vr 3)) (lane (vr 4))
                  (base (case sub (0 #x6F400000) (1 #x6F404000) (2 #x4F408000) (3 #x4F40C000) (t #x4F40D000)))
                  (lbits (logior (ash (logand (ash lane -2) 1) 11) (ash (logand (ash lane -1) 1) 21)
                                 (ash (logand lane 1) 20))))
             (a64-emit buf (logior base lbits (ash fb 16) (ash fa 5) fd))))

          ;; ==== BULK MEMORY (mvm.lisp +op-bulk-move+ / +op-bulk-fill+) ====
          ;; Element addresses as AREF (Vobj+7+idx*8) and U8-REF (Vobj+7+idx)
          ;; compute them; the loops are the assembler-checked blocks in
          ;; *A64-BULK-MOVE-WORDS* & co.  Operands go through x12-x16 only, so
          ;; x17 (and x16 once loaded) survive to the guard pass below.
          ;; ---- BULK-MOVE Vdst, Vdi, Vsrc, Vsi, Vn, kind ----
          ((= op +op-kernel+)
           ;; KERNEL Vd .. kind: kind 6 alone here -- the core's MIDR_EL1, tagged (the same kind
           ;; is CPUID on the x86s: MACHINE-VERSION's question).  An EL0 read traps to the OS: Linux
           ;; emulates it, others need not, so only bare images ask.  Kinds 0-5 are x86-64 only.
           (unless (eql (vr 5) 6)
             (error "KERNEL kinds 0-5 are x86-64 only"))
           (let* ((vd (vr 0))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-emit buf (logior #xD5380000 pd))            ; MRS Xpd, MIDR_EL1
             (a64-lsl-imm buf pd pd 1)                        ; tag
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))
          ((= op +op-bulk-move+)
           (when (>= (vr 5) 2)
             (error "BULK-MOVE kinds 2 and 3 (to raw memory) are x86-64 only"))
           (let ((bytes (= (vr 5) 1)))
             (a64-bulk-elt-addr buf +a64-x9+ (ensure-src (vr 0) +a64-x12+)
                                (ensure-src (vr 1) +a64-x13+) bytes)
             (when (and (a64-ssg-p) (not bytes))
               (a64-mov-reg buf +a64-x17+ (ensure-src (vr 0) +a64-x12+)))
             (a64-bulk-elt-addr buf +a64-x10+ (ensure-src (vr 2) +a64-x14+)
                                (ensure-src (vr 3) +a64-x15+) bytes)
             (let ((pn (ensure-src (vr 4) +a64-x16+)))
               (if bytes
                   (a64-asr-imm buf +a64-x11+ pn 1)        ; n bytes
                   (a64-lsl-imm buf +a64-x11+ pn 2)))      ; n words * 8
             (when (and (a64-ssg-p) (not bytes))
               (a64-bulk-guard-pass buf))
             (dolist (w *a64-bulk-move-words*) (a64-emit buf w))
             (when (and *a64-card-barrier* (not bytes))
               (a64-emit-bulk-card-mark buf (ensure-src (vr 0) +a64-x12+)
                                        (ensure-src (vr 1) +a64-x13+)
                                        (ensure-src (vr 4) +a64-x14+)))))
          ;; ---- BULK-FILL Varr, Vi, Vn, Vval, kind ----
          ((= op +op-bulk-fill+)
           (let ((bytes (= (vr 4) 1)))
             ;; the one value, guarded once, before x9-x15 are in use (it
             ;; clobbers them); x16/x17 are not the guard's
             (when (and (a64-ssg-p) (not bytes))
               (a64-emit-shared-store-guard buf (ensure-src (vr 3) +a64-x16+)
                                            (ensure-src (vr 0) +a64-x17+)))
             (a64-bulk-elt-addr buf +a64-x9+ (ensure-src (vr 0) +a64-x12+)
                                (ensure-src (vr 1) +a64-x13+) bytes)
             (a64-asr-imm buf +a64-x10+ (ensure-src (vr 2) +a64-x14+) 1)   ; n
             (let ((pv (ensure-src (vr 3) +a64-x15+)))
               (if bytes
                   (progn (a64-lsl-imm buf +a64-x11+ pv 55)              ; low byte of
                          (a64-lsr-imm buf +a64-x11+ +a64-x11+ 56)       ; the untagged value
                          (dolist (w *a64-bulk-fill-bytes-words*) (a64-emit buf w)))
                   (progn (a64-mov-reg buf +a64-x11+ pv)                   ; the tagged word
                          (dolist (w *a64-bulk-fill-words-words*) (a64-emit buf w))
                          (when *a64-card-barrier*
                            (a64-emit-bulk-card-mark buf (ensure-src (vr 0) +a64-x12+)
                                                     (ensure-src (vr 1) +a64-x13+)
                                                     (ensure-src (vr 2) +a64-x14+))))))))

          ;; ---- U8-REF Vd, Varr, Vidx ----  (load one byte from a u8 vector)
          ;; Byte address = (Varr - 9) + 16 + real_idx = Varr + 7 + real_idx.
          ;; Vidx is a TAGGED fixnum (real_idx*2); result is a TAGGED fixnum
          ;; (byte << 1), matching mem-ref :u8 and translate-x64 +op-u8-ref+.
          ((= op +op-u8-ref+)
           (let* ((vd (vr 0))
                  (parr (ensure-src (vr 1) +a64-x16+))
                  (pidx (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-add-reg buf +a64-x9+ parr pidx 2 1)
             ;; Varr + (tagged index ASR 1): one ADD
             ;; LDRB Wpd, [x9, #7]  = 0x39401C00 | (x9<<5) | pd
             (a64-emit buf (logior #x39401C00 (ash +a64-x9+ 5) pd))
             (a64-lsl-imm buf pd pd 1)                        ; tag: byte << 1
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- U8-SET Varr, Vidx, Vval ----  (store low byte of Vval)
          ;; Byte address = Varr + 7 + real_idx.  Vidx and Vval are TAGGED
          ;; fixnums; untag both (>>1).  Clobbers only scratch (x10/x11) — no
          ;; V-phys-reg is touched, matching translate-x64 +op-u8-set+.
          ((= op +op-u8-set+)
           (let* ((parr (ensure-src (vr 0) +a64-x16+))
                  (pidx (ensure-src (vr 1) +a64-x17+))
                  (pval (ensure-src (vr 2) +a64-x9+)))
             (a64-add-reg buf +a64-x10+ parr pidx 2 1)
             ;; Varr + (tagged index ASR 1): one ADD
             (a64-asr-imm buf +a64-x11+ pval 1)               ; x11 = untagged value
             ;; STRB W11, [x10, #7]  = 0x39001C00 | (x10<<5) | 11
             (a64-emit buf (logior #x39001C00 (ash +a64-x10+ 5) +a64-x11+))))

          ;; ---- LOAD Vd, Vaddr, width ----
          ((= op +op-load+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  ;; +WIDTH-TLS-BIT+ (mvm/mvm.lisp): a per-thread-window
                  ;; slot.  Add this thread's delta into x9 — the address
                  ;; register may be a live vreg — or, with threads off,
                  ;; the plain width.
                  (width (logand (vr 2) 3))
                  (pd (or (a64-phys-reg vd) +a64-x17+)))
             (when (and *a64-tls-window* (logtest (vr 2) +width-tls-bit+))
               (a64-load-thread-delta buf +a64-x9+)
               (a64-add-reg buf +a64-x9+ +a64-x9+ pa 0 0)
               (setq pa +a64-x9+))
             (a64-ldr-width buf pd pa 0 width)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- STORE Vaddr, Vs, width ----
          ((= op +op-store+)
           (let ((pa (ensure-src (vr 0) +a64-x16+))
                 (ps (ensure-src (vr 1) +a64-x17+))
                 (width (logand (vr 2) 3)))   ; +WIDTH-TLS-BIT+: see op-load
             (when (and *a64-tls-window* (logtest (vr 2) +width-tls-bit+))
               (a64-load-thread-delta buf +a64-x9+)
               (a64-add-reg buf +a64-x9+ +a64-x9+ pa 0 0)
               (setq pa +a64-x9+))
             (a64-str-width buf ps pa 0 width)))

          ;; ---- FENCE ----
          ((= op +op-fence+)
           (a64-dmb buf #xB))  ; DMB ISH

          ;; ---- CALL target:imm32 ----
          ;; Target operand is the bytecode offset of the called function.
          ;; Look up in mvm-to-native-label (bytecode-offset → label, set during init).
          ((= op +op-call+)
           ;; RAW-ADDR-AUDIT: direct call to a named function.  When the
           ;; target offset resolves to a label, emit BL.  When it
           ;; doesn't (undefined function — see e.g. `(%M arg)` in the
           ;; ANSI tests' macrolet-leaked source), we used to emit zero
           ;; bytes and silently fall through — control-flow continued
           ;; into whatever follow-up IR the compiler emitted, with
           ;; junk in V0.  That worked in baseline only by layout
           ;; coincidence; any address shift moved the fall-through
           ;; into something that wedged.  Now: emit SVC #x0511 so the
           ;; undefined-call traps into the active handler-case (which
           ;; the test wrappers always have armed) instead of running
           ;; off into the next instruction.  Same family as the NIL-
           ;; funcall trap in +op-call-ind+ — undefined direct call is
           ;; just the named-target variant.
           (let* ((target-offset (vr 0))
                  (label (gethash target-offset mvm-to-native-label)))
             (cond
               ;; In-module call: `BL label` (or absolute MOVZ/MOVK x16,VA;
               ;; BLR x16 under the gate long-range flag — unlimited reach for
               ;; the >128MB image).  See a64-emit-call-label.
               (label
                (a64-emit-call-label buf label))
               ;; WS4 aarch64 Stage 3: a JIT out-of-module call (synthetic
               ;; runtime offset).  Emit a RELOCATABLE absolute call — a
               ;; MOVZ/MOVK quad loads the callee's real native address into
               ;; x16, then BLR x16.  The 4 imm16 fields are patched at JIT
               ;; time (rt-table → %mvm-resolve-runtime-fn → address).  BLR
               ;; clobbers x30, restored by the enclosing fn's epilogue (same
               ;; as the BL label path).  Args/nargs are already staged by the
               ;; compiler's preceding IR, exactly as for the label path.
               ((and *aarch64-jit-mode* (>= target-offset #x40000000))
                (a64-emit-jit-extern-target buf target-offset)
                (a64-blr buf +a64-x16+))
               (t
                (format t "~&  AARCH64 CALL: NO LABEL for target-offset=~D — emitting SVC #x0511 trap~%"
                        target-offset)
                (a64-svc buf #x0511)))))

          ;; ---- CALL-IND Vs ----
          ;; Tag-aware indirect call.  If Vs has its low bit set, it's a
          ;; tagged Lisp value (cons, immediate, object, or forward) —
          ;; not a 4-byte-aligned native fn-addr.  BLR on such a value
          ;; branches to data → UDF → sync handler → longjmp/halt.  We
          ;; preempt that by trapping into the handler-case longjmp path
          ;; via TRAP #x0511, which signals "longjmp now" and the kernel
          ;; recovers cleanly through the active handler-case (test FAILs
          ;; rather than wedges).
          ((= op +op-call-ind+)
           ;; ps is a TAGGED function pointer (low nibble = +tag-function+ = 3),
           ;; per TAG-PLAN.md.  Validate the tag, then strip and BLR.
           ;; Any value with low nibble != 3 (cons=1, object=9, NIL, T,
           ;; fixnum, character, ...) takes the bad-callable path which
           ;; SVCs #x0511 — caught by the kernel's sync-exception
           ;; handler and longjmped through the active handler-case.
           ;;
           ;; The previous untagged-fn-ptr check was TBNZ #0 + CBZ,
           ;; which trapped any low-bit-set value (i.e., anything that
           ;; looked Lisp-tagged).  With function tagging that test
           ;; would fire on every legitimate fn-ptr (tag 3 has bit 0
           ;; set), so it's replaced with an explicit AND-nibble +
           ;; CMP-3 + B.NE-bad sequence.
           ;;
           ;; The compile-funcall NIL guard (compiler.lisp) already
           ;; handles NIL via %signal-undefined-function before this
           ;; IR runs, so this trap should only fire on genuinely
           ;; corrupt callables.
           (let* ((ps (ensure-src (vr 0) +a64-x16+))
                  (ok-label (incf *mvm-label-counter*))
                  (bad-label (incf *mvm-label-counter*)))
             ;; Extract low nibble into x17, compare with +tag-function+ (3).
             ;; Load mask via MOVZ (logical-immediate AND on AArch64 has
             ;; a fiddly imm encoding; register-based AND is clearer).
             (a64-movz buf +a64-x17+ #xF 0)
             (a64-and-reg buf +a64-x17+ ps +a64-x17+)
             (a64-cmp-imm buf +a64-x17+ 3)
             (let ((idx (a64-current-index buf)))
               (a64-emit buf (logior #x54000001     ; B.NE cond=0001
                                     (ash 0 5)))    ; placeholder offset
               (a64-add-fixup buf idx bad-label :bcond))
             ;; Valid tagged function pointer: strip the tag and BLR.
             ;;
             ;; Strip into x16, NOT in place.  `ps` is whatever `ensure-src`
             ;; returned, which for an unspilled Vs is a REAL vreg register
             ;; (V0-V3 = x0-x3, V4-V8 = x19-x23).  `SUB ps, ps, #3` therefore
             ;; permanently subtracted 3 from a live virtual register: any
             ;; later use of that vreg saw a corrupt (untagged) function word.
             ;; Writing the register `ensure-src` handed back is the same
             ;; family as #220's :mod, just with the source as its own
             ;; destination.  x16 is IP0 — caller-saved, never a vreg, and
             ;; already this opcode's scratch — so the instruction count is
             ;; unchanged and the ps==x16 case is byte-identical to before.
             (a64-sub-imm buf +a64-x16+ ps 3)
             (let ((idx (a64-current-index buf)))
               (a64-b buf 0)
               (a64-add-fixup buf idx ok-label :b))
             ;; Corrupt callable: SVC #x0511 — caught by the kernel's
             ;; sync-exception handler and longjmped through the
             ;; active handler-case.  compile-funcall already filters
             ;; NIL via %signal-undefined-function, so this trap
             ;; should fire only on genuinely garbage callables.
             (a64-set-label buf bad-label)
             (a64-svc buf #x0511)
             (a64-set-label buf ok-label)
             (a64-blr buf +a64-x16+)))

          ;; ---- RET ----
          ((= op +op-ret+)
           (a64-emit-epilogue buf))

          ;; ---- TAILCALL target:imm32 ----
          ;; Target operand is the bytecode offset of the called function.
          ;; Restore frame, then B (not BL) to target.
          ((= op +op-tailcall+)
           (let* ((target-offset (vr 0))
                  (label (gethash target-offset mvm-to-native-label)))
             (unless (or label (and *aarch64-jit-mode* (>= target-offset #x40000000)))
               ;; no such function: CALL's trap
               (a64-svc buf #x0511))
             (when (or label (and *aarch64-jit-mode* (>= target-offset #x40000000)))
               ;; Deallocate spill/frame-slot area and restore callee-saved regs
               ;; x24/x25/x26 are global state — NOT restored
               (a64-add-imm buf +a64-sp+ +a64-sp+ *a64-locals-bytes*)
               ;; the local registers too: the tail target's prologue would
               ;; otherwise save OUR values and hand them back to our caller
               (a64-emit-local-regs-restore buf)
               (a64-ldp-offset buf +a64-x23+ +a64-xzr+ +a64-sp+ 48)
               (a64-ldp-offset buf +a64-x21+ +a64-x22+ +a64-sp+ 32)
               (a64-ldp-offset buf +a64-x19+ +a64-x20+ +a64-sp+ 16)
               (a64-ldp-post buf +a64-x29+ +a64-x30+ +a64-sp+ +a64-save-area+)
               ;; TAIL JUMP to the target (B, or absolute BR under the gate
               ;; long-range flag — a cross-function tailcall can exceed B's
               ;; +/-128MB reach in the >128MB image; x30 already restored so
               ;; the callee returns to OUR caller).  x16 is dead after the
               ;; frame restore; args stay in x0-x3.
               (if label
                   (a64-emit-call-label buf label t)
                   ;; an out-of-module callee under the runtime JIT: CALL's
                   ;; patched load of x16, jumped to
                   (progn (a64-emit-jit-extern-target buf target-offset)
                          (a64-br buf +a64-x16+))))))

          ;; ---- ALLOC-CONS Vd ----
          ;; Bump-allocate 16 bytes, return untagged pointer in Vd
          ((= op +op-alloc-cons+)
           (let* ((vd (vr 0))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (emit-aarch64-gc-mark-start buf)   ; #160: x24 = new cons base
             (emit-aarch64-gc-mark-cons buf)    ; #160 bug#4: mark it CONS-KIND
             ;; ---- Zero-initialise both words (CRITICAL for GC correctness) ----
             ;; #274 was ported to +op-alloc-obj+ and +op-alloc-array+ but NOT
             ;; here, and cons is the worst place to leave it out: mark-cons has
             ;; just set the CONS-KIND bit, so the collector will scan these two
             ;; words AS car/cdr POINTERS.  Between this opcode and the caller's
             ;; car/cdr stores there is a window — the very next allocation's
             ;; gc-check can collect inside it — where both words hold whatever
             ;; the previous generation (or, on real hardware, uninitialised
             ;; DRAM) left behind, and the collector follows them.  QEMU hides
             ;; part of this by zero-filling guest RAM, but a reused semispace
             ;; is never zero.  Two stores, no cursor needed: offsets 0 and 8
             ;; are both inside STUR's signed 9-bit range.
             (a64-stur buf +a64-xzr+ +a64-x24+ 0)
             (a64-stur buf +a64-xzr+ +a64-x24+ 8)
             (a64-add-imm buf pd +a64-x24+ 1)       ; tagged as a cons, like :cons
             (a64-add-imm buf +a64-x24+ +a64-x24+ 16)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- GC-CHECK ----
          ;; CMP VA, VL; B.LT ok; BRK #1 (GC trap); ok:
          ;; +op-gc-check-n+ shares this arm with +op-gc-check+ so there is no
          ;; second trampoline-selection cond to drift.  The sized form
          ;; prepends `add x16, x24, #nbytes` and compares x16 (the
          ;; POST-allocation pointer) where the unsized form compares x24 —
          ;; that is the whole difference, and it is what makes the check
          ;; size-aware: it fires when the ALLOCATION would cross the limit,
          ;; not merely when the pointer already has.
          ;;
          ;; ★ WHY x16 IS SAFE, AND ONLY HERE.  fuse-gc-checks emits
          ;; :gc-check-n ONLY before :alloc-obj (never :cons — see its
          ;; comment).  aarch64's +op-alloc-obj+ (~3762) begins by loading the
          ;; header immediate into x16 (`a64-load-imm64 buf +a64-x16+
          ;; header-imm`), so anything in x16 is destroyed by the allocation
          ;; regardless — it cannot have been live across this point.  Same
          ;; argument, register-for-register, as RAX on x64.  If
          ;; fuse-gc-checks is ever widened past :alloc-obj, re-establish
          ;; this.
          ;;
          ;; This matters MORE on aarch64 than x64: boot-linux-aarch64.lisp
          ;; has the un-guarded heap shape (~512-byte margin, CLAUDE.md), and
          ;; a big-bignum limb array from :alloc-obj can exceed 512 bytes —
          ;; so on this arch the sized check closes a LIVE overshoot window,
          ;; not a theoretical one.
          ((or (= op +op-gc-check+) (= op +op-gc-check-n+)
               (= op +op-gc-check-r+))
           ;; CMP alloc-ptr (x24) against limit (x25) — or, for the sized
           ;; form, CMP (x24 + nbytes) against x25 via x16.  When below the
           ;; limit (still room) skip the slow path; otherwise call the GC
           ;; trampoline if it's wired up.  Legacy BRK #1 retained as
           ;; a fallback for builds where no trampoline is registered.
           ;;
           ;; Bare-metal puts the heap at low physical addresses
           ;; (0x09000000-0x0F800000) where signed and unsigned compares
           ;; agree, so the historical B.LT (signed) sufficed.  Linux
           ;; userspace puts the mmap'd heap at high addresses
           ;; (~0x7FFF_xxxxxxxx) where the sign bit can flip mid-heap;
           ;; B.LO (unsigned less-than) is the right form there.
           (if (= op +op-gc-check-r+)
               ;; RUNTIME-size form: compute post-alloc pointer from the
               ;; count register.  x16 is dead by the same argument as the -n
               ;; form (every var-size allocator stages its header through x16
               ;; first); the count vreg itself is only READ.
               ;;
               ;; KIND is the count REPRESENTATION, and the split is
               ;; load-bearing (see mvm.lisp +op-gc-check-r+): kind 0 =
               ;; UNTAGGED slot count (array/string — the compiler SAR'd it
               ;; before the check) so NO untag here, LSL #3 only; kind 1 =
               ;; TAGGED byte count (u8) so LSR #1 only.  Untagging an
               ;; already-untagged count halves it and UNDER-checks.
               (let* ((vcount (vr 0))
                      (kind (vr 1))
                      (ps (ensure-src vcount +a64-x16+)))
                 (if (= kind 0)
                     (a64-lsl-imm buf +a64-x16+ ps 3)
                     (a64-lsr-imm buf +a64-x16+ ps 1))
                 (a64-add-imm buf +a64-x16+ +a64-x16+ 32)
                 (a64-add-reg buf +a64-x16+ +a64-x16+ +a64-x24+ 0 0)
                 (a64-cmp-reg buf +a64-x16+ +a64-x25+))
           (if (= op +op-gc-check-n+)
               (let ((nbytes (vr 0)))
                 ;; a64-add-imm is imm12 (<= 4095); a big-bignum limb array
                 ;; can exceed that, so take the load-imm64 + add-reg form
                 ;; there.  x16 is dead here — see the arm comment above.
                 (if (<= nbytes 4095)
                     (a64-add-imm buf +a64-x16+ +a64-x24+ nbytes)
                     (progn
                       (a64-load-imm64 buf +a64-x16+ nbytes)
                       (a64-add-reg buf +a64-x16+ +a64-x24+ +a64-x16+ 0 0)))
                 (a64-cmp-reg buf +a64-x16+ +a64-x25+))
               (progn
                 ;; With threads the trampoline reads the requested end in
                 ;; x16 (STOP-THE-WORLD: a clamped limit), so the no-size
                 ;; form puts x24 there — "fits" is x24 < limit either way.
                 (when *a64-tls-window* (a64-mov-reg buf +a64-x16+ +a64-x24+))
                 (a64-cmp-reg buf +a64-x24+ +a64-x25+))))
           (let ((cc (if *aarch64-linux-mode* +cc-cc+ +cc-lt+)))
             (cond
               ;; Only emit the BL-to-trampoline when BOTH the label is
               ;; bound AND %GC-COLLECT's bytecode offset was found (i.e.
               ;; emit-aarch64-handler-helpers will actually emit the
               ;; trampoline and set its label).  Guarding on the label
               ;; alone produced `undefined label 3` for a module that has
               ;; :gc-check opcodes but no %GC-COLLECT in its function
               ;; table (e.g. the net/actors image, which omits gc.lisp).
               ;; #160 Stage 1: the NATIVE collector needs no %GC-COLLECT
               ;; bytecode offset, so accept it on the label alone.
               ((and *aarch64-gc-trampoline-label*
                     (or *aarch64-gc-native-mcgc*
                         *aarch64-gc-collect-bytecode-offset*))
                (let ((skip-label (incf *mvm-label-counter*)))
                  (let ((idx (a64-current-index buf)))
                    (a64-bcond buf cc 0)
                    (a64-add-fixup buf idx skip-label :bcond))
                  ;; NATIVE MCGC: call via reserved x28 (= trampoline VA, loaded
                  ;; once at boot) — range-unlimited, so the huge ANSI-gate image
                  ;; (~200MB) reaches the tail trampoline (a single BL is ±128MB
                  ;; and overflows there).  ZERO code-size bloat: BLR x28 is one
                  ;; instruction, same as the BL it replaces, and this is the
                  ;; COLD path (only when x24>=x25).  The Lisp-collector
                  ;; (bytecode-offset) path keeps the short-range BL — its x28 is
                  ;; NOT loaded, so BLR would be wrong, and its image fits ±128MB.
                  ;; SAME CAVEAT ON BARE METAL: the x28 load lives in
                  ;; emit-linux-aarch64-entry, so a bare-metal entry never sets it
                  ;; and BLR x28 would be a wild indirect call.  Such targets set
                  ;; *aarch64-gc-trampoline-call-via-bl* and take the BL path,
                  ;; which their ~57MB image reaches easily.  See that defvar.
                  (if (and *aarch64-gc-native-mcgc*
                           (not *aarch64-gc-trampoline-call-via-bl*))
                      (a64-blr buf +a64-x28+)
                      (let ((idx (a64-current-index buf)))
                        (a64-bl buf 0)
                        (a64-add-fixup buf idx *aarch64-gc-trampoline-label* :bl)))
                  (a64-set-label buf skip-label)))
               (t
                (a64-bcond buf cc 2)
                (a64-brk buf 1)))))

          ;; ---- MCGC-COLLECT (no operands) ----
          ;; Page pinning is x64-only; on aarch64 this is a no-op (no page pool).
          ((= op +op-mcgc-collect+)
           (a64-nop buf))

          ;; ---- WRITE-BARRIER Vobj ----
          ;; Mark the card table entry dirty (simplified: just a DMB for now)
          ((= op +op-write-barrier+)
           ;; In a real implementation this would compute the card table
           ;; offset and store a dirty byte. For now, emit a memory barrier.
           (a64-dmb buf #xB))

          ;; ---- SAVE-CTX Vd ----
          ;; Real setjmp semantics for actor context switching.
          ;; Vd holds save area address (untagged by compiler).
          ;; Returns 0 (initial save) or 2 (resumed via restore-ctx).
          ;; Extra callee-saved (x20-x23, x29, x30) are pushed to the stack
          ;; so they're recovered when SP is restored. Only essential state
          ;; (SP, x24, x25, x19, continuation, obj-alloc/limit) goes in save area.
          ;; HOSTED: translate-x64's contract, which the hosted actor layer
          ;; is written against.  Only SP, FP (x29), x19 (V4) and x27 (CENV)
          ;; are live across a switch in AOT code — locals are FP-relative
          ;; frame slots, and the in-image JIT never promotes a local in a
          ;; function that contains SAVE-CONTEXT (*PROMOTE-FORBIDDEN-OPS*).
          ;; So they go in the SAVE AREA and nothing goes on the stack.  The
          ;; bare-metal arm below pushes a register block BELOW the saved SP
          ;; and pops it at once on the save path; everything the save path
          ;; then calls builds its frames over that block, and a resume pops
          ;; the wreckage (measured: YIELD resumed with FP = 0x20).
          ;; Save area: +0x00 SP  +0x08 x29  +0x10 x27  +0x18 x19  +0x28 PC.
          ;; The allocation pointer and limit are not saved: they are shared
          ;; by every fiber on the thread, and a region switch moves them
          ;; explicitly (%GC-REGION-ENTER).
          ((and *aarch64-linux-mode* (= op +op-save-ctx+))
           (let* ((vd (vr 0))
                  (pa (ensure-src vd +a64-x16+)))
             (a64-add-imm buf +a64-x17+ +a64-sp+ 0)          ; mov x17, sp
             (a64-str-unsigned buf +a64-x17+ pa #x00)
             (a64-str-unsigned buf +a64-x29+ pa #x08)
             (a64-str-unsigned buf +a64-x27+ pa #x10)
             (a64-str-unsigned buf +a64-x19+ pa #x18)
             (let ((adr-idx (a64-current-index buf))
                   (done (incf *mvm-label-counter*)))
               (a64-emit buf 0)                              ; ADR x17, cont
               (a64-str-unsigned buf +a64-x17+ pa #x28)
               (a64-movz buf +a64-x0+ 0 0)                   ; first return: 0
               (let ((i (a64-current-index buf)))
                 (a64-b buf 0) (a64-add-fixup buf i done :b))
               (let* ((cont-idx (a64-current-index buf))
                      (byte-off (* (- cont-idx adr-idx) 4)))
                 (setf (aref (a64-buffer-code buf) adr-idx)
                       (logior (ash (logand byte-off 3) 29) (ash #b10000 24)
                               (ash (logand (ash byte-off -2) #x7FFFF) 5) +a64-x17+)))
               (a64-movz buf +a64-x0+ 2 0)                   ; resumed: tagged 1
               (a64-set-label buf done)
               (store-dst +a64-x0+ vd))))

          ((= op +op-save-ctx+)
           (let* ((vd (vr 0))
                  (pa (ensure-src vd +a64-x0+)))
             ;; 1. Push extra callee-saved to stack (64 bytes, 16-byte aligned):
             ;;    x20-x23, FP/LR, and x6/x7 (V9/V10 local registers)
             (a64-stp-pre buf +a64-x20+ +a64-x21+ +a64-sp+ -96)
             (a64-stp-offset buf +a64-x22+ +a64-x23+ +a64-sp+ 16)
             (a64-stp-offset buf +a64-x29+ +a64-x30+ +a64-sp+ 32)
             (a64-stp-offset buf +a64-x6+ +a64-x7+ +a64-sp+ 48)
             (a64-stp-offset buf +a64-x4+ +a64-x5+ +a64-sp+ 64)
             (a64-stp-offset buf +a64-x8+ +a64-xzr+ +a64-sp+ 80)
             ;; 2. Save SP (post-push) to save area [pa+0x00]
             (a64-add-imm buf +a64-x16+ +a64-sp+ 0)   ; MOV x16, SP
             (a64-str-unsigned buf +a64-x16+ pa 0)     ; [pa+0x00] = SP
             ;; 3. Save key registers to save area.
             ;; HOSTED (translate-x64's contract, which the hosted actor layer
             ;; is written against): the allocation pointer and limit are
             ;; GLOBAL state every fiber shares — saving them here and loading
             ;; them in RESTORE-CTX rolls the allocator back and hands the same
             ;; memory out twice.  A region switch moves them explicitly
             ;; (%GC-REGION-ENTER).  Only SP, x19 (V4, x64's RBX) and the
             ;; continuation move; the rest of the callee-saved set is on the
             ;; fiber's own stack (step 1).
             (unless *aarch64-linux-mode*
               (a64-str-unsigned buf +a64-x24+ pa 8)   ; [pa+0x08] = x24 (alloc ptr)
               (a64-str-unsigned buf +a64-x25+ pa 16)) ; [pa+0x10] = x25 (alloc limit)
             (a64-str-unsigned buf +a64-x19+ pa 24)    ; [pa+0x18] = x19 (V4)
             ;; 4. ADR x17 → continuation; store to [pa+0x28]
             (let ((adr-idx (a64-current-index buf)))
               (a64-emit buf 0)                         ; placeholder for ADR x17
               (a64-str-unsigned buf +a64-x17+ pa #x28) ; [pa+0x28] = continuation
               ;; 5. Save per-CPU obj-alloc/obj-limit from TPIDR_EL1 (bare
               ;;    metal's per-CPU object heap; hosted has none — see 3).
               (unless *aarch64-linux-mode*
                 (a64-load-percpu-base buf +a64-x16+ +a64-x17+)
                 (a64-ldr-unsigned buf +a64-x17+ +a64-x16+ #x28)
                 (a64-str-unsigned buf +a64-x17+ pa #x68)  ; [pa+0x68] = obj-alloc
                 (a64-ldr-unsigned buf +a64-x17+ +a64-x16+ #x30)
                 (a64-str-unsigned buf +a64-x17+ pa #x70)) ; [pa+0x70] = obj-limit
               ;; 6. Initial save: return 0
               (a64-movz buf +a64-x0+ 0 0)
               ;; 7. B to pop (skip resume entry)
               (let ((b-idx (a64-current-index buf)))
                 (a64-b buf 0)                           ; placeholder
                 ;; 8. Continuation label — restore-ctx BR's here
                 (let ((cont-idx (a64-current-index buf)))
                   ;; Patch ADR x17, <continuation>
                   ;; ADR: immlo(2)|10000|immhi(19)|Rd(5)
                   (let* ((byte-off (* (- cont-idx adr-idx) 4))
                          (immlo (logand byte-off 3))
                          (immhi (logand (ash byte-off -2) #x7FFFF)))
                     (setf (aref (a64-buffer-code buf) adr-idx)
                           (logior (ash immlo 29)
                                   (ash #b10000 24)
                                   (ash immhi 5)
                                   +a64-x17+)))
                   ;; Resume path: return 2 (tagged fixnum 1)
                   (a64-movz buf +a64-x0+ 2 0)
                   ;; 9. Pop callee-saved (both paths converge here)
                   (let ((pop-idx (a64-current-index buf)))
                     ;; Patch B forward to here
                     (setf (aref (a64-buffer-code buf) b-idx)
                           (logior (ash #b000101 26)
                                   (logand (- pop-idx b-idx) #x3FFFFFF)))
                     (a64-ldr-unsigned buf +a64-x8+ +a64-sp+ 80)
                     (a64-ldp-offset buf +a64-x4+ +a64-x5+ +a64-sp+ 64)
                     (a64-ldp-offset buf +a64-x6+ +a64-x7+ +a64-sp+ 48)
                     (a64-ldp-offset buf +a64-x29+ +a64-x30+ +a64-sp+ 32)
                     (a64-ldp-offset buf +a64-x22+ +a64-x23+ +a64-sp+ 16)
                     (a64-ldp-post buf +a64-x20+ +a64-x21+ +a64-sp+ 96)
                     ;; 10. Store result (x0) into Vd
                     (store-dst +a64-x0+ vd)))))))

          ;; ---- RESTORE-CTX Vd ----
          ;; Real longjmp semantics. Restores registers from save area,
          ;; switches SP, releases scheduler lock, enables interrupts,
          ;; then BR to saved continuation. Never returns.
          ((= op +op-restore-ctx+)
           (let* ((vd (vr 0))
                  (pa (ensure-src vd +a64-x0+)))
             ;; Move addr to x16 (pa may be x19/x24/x25 which get overwritten)
             (a64-mov-reg buf +a64-x16+ pa)
             ;; Load continuation address into x17
             (a64-ldr-unsigned buf +a64-x17+ +a64-x16+ #x28)
             ;; Restore per-CPU obj-alloc/obj-limit via TPIDR_EL1 — bare
             ;; metal only, like x24/x25 below (see SAVE-CTX step 3).
             (unless *aarch64-linux-mode*
               (a64-load-percpu-base buf +a64-x0+ +a64-x1+)
               (a64-ldr-unsigned buf +a64-x1+ +a64-x16+ #x68)
               (a64-str-unsigned buf +a64-x1+ +a64-x0+ #x28)  ; TPIDR+0x28 = obj-alloc
               (a64-ldr-unsigned buf +a64-x1+ +a64-x16+ #x70)
               (a64-str-unsigned buf +a64-x1+ +a64-x0+ #x30)) ; TPIDR+0x30 = obj-limit
             ;; Restore callee-saved from save area
             (a64-ldr-unsigned buf +a64-x19+ +a64-x16+ #x18)
             (when *aarch64-linux-mode*                   ; hosted SAVE-CTX layout
               (a64-ldr-unsigned buf +a64-x29+ +a64-x16+ #x08)
               (a64-ldr-unsigned buf +a64-x27+ +a64-x16+ #x10))
             (unless *aarch64-linux-mode*
               (a64-ldr-unsigned buf +a64-x24+ +a64-x16+ #x08)
               (a64-ldr-unsigned buf +a64-x25+ +a64-x16+ #x10))
             ;; Restore SP from save area (AFTER register loads, SP change is the
             ;; "point of no return" — we're now on the resumed actor's stack)
             (a64-ldr-unsigned buf +a64-x0+ +a64-x16+ 0)
             (a64-add-imm buf +a64-sp+ +a64-x0+ 0)     ; MOV SP, x0
             ;; Release scheduler lock (MUST be after SP switch to prevent
             ;; another CPU from dequeuing this actor while on its stack)
             (when *aarch64-sched-lock-addr*
               ;; Barrier FIRST: the actor's writes must be visible before
               ;; the lock reads free (x86-64's plain store is TSO-ordered).
               (a64-dmb buf #xB)
               (a64-load-real-addr buf +a64-x0+ (conv-real *aarch64-sched-lock-addr*))
               (a64-str-unsigned buf +a64-xzr+ +a64-x0+ 0) ; store 0 → unlock
               ;; Memory barrier — ensure lock release visible to other CPUs
               (a64-dmb buf #xB)
               ;; Enable interrupts — bare metal only: MSR DAIFClr is
               ;; UNDEFINED at EL0 (a hosted image would SIGILL here).
               (unless *aarch64-linux-mode*
                 (a64-msr-daifclr buf #x3)))
             ;; Jump to continuation (save-ctx's resume entry point)
             (a64-br buf +a64-x17+)))

          ;; ---- YIELD ----
          ;; Preemption check point (emitted at end of every loop iteration).
          ;; QEMU virt: SEV+WFE (SEV sets event register, WFE sees it and
          ;; returns immediately — lets QEMU process events).
          ;; QEMU raspi3b: NOP (WFE halts CPU with no wake source).
          ;; WITH THREADS: a loop back-edge POLLS the stop flag, so a thread
          ;; in a long loop still reaches a safepoint.  It does NOT park here:
          ;; a back-edge is not a point where the runtime expects a
          ;; collection, and code written against "only an allocation can
          ;; move an object" (the interpreter's raw register words, above
          ;; all) holds raw object words across one.  It CLAMPS the limit
          ;; instead (EMIT-AARCH64-STW-CLAMP), so the loop's next allocation
          ;; enters the trampoline, which parks there.  See STOP-THE-WORLD.
          ((and (= op +op-yield+) *a64-tls-window* *aarch64-gc-native-mcgc*)
           (emit-aarch64-stw-clamp buf))
          ;; ---- SAFEPOINT ----
          ;; A YIELD in a function that holds no raw word (compiler.lisp
          ;; *PARK-SAFEPOINTS*): hosted with threads it polls like YIELD and,
          ;; when a collection is waiting, PARKS HERE instead of at the next
          ;; allocation, which a non-allocating loop never reaches.  Anywhere
          ;; else (bare metal's preemption clamp, no native trampoline) it is
          ;; exactly YIELD.
          ((and (= op +op-safepoint+) (a64-stw-safepoint-p))
           (emit-aarch64-stw-safepoint buf))
          ((and (= op +op-safepoint+) *a64-tls-window* *aarch64-gc-native-mcgc*)
           (emit-aarch64-stw-clamp buf))
          ((or (= op +op-yield+) (= op +op-safepoint+))
           (if *aarch64-yield-nop*
               (a64-nop buf)
               (progn
                 (a64-emit buf #xD503209F)   ; SEV (send event)
                 (a64-wfe buf))))

          ;; ---- ATOMIC-XCHG Vd, Vaddr, Vs ----
          ;; LDXR/STXR loop for atomic exchange.
          ;; STXR Ws, Xt, [Xn] requires Ws ≠ Xt and Ws ≠ Xn (ARM spec).
          ;;
          ;; The loaded value MUST NOT go straight into `pd`.  Both `pd` and
          ;; `pa` fall back to x16 (pd when Vd spills, pa when Vaddr spills
          ;; — `ensure-src` hands back the scratch), and `pd == pa` also
          ;; holds whenever Vd and Vaddr are the SAME vreg with a physical
          ;; register.  In either case `LDXR pd,[pa]` overwrote the ADDRESS
          ;; with the loaded value, so the STXR on the next line stored
          ;; through a data word — a wild write inside the exclusive monitor
          ;; loop.  Same class as #220's :mod.
          ;;
          ;; Fix: load into x9 and pick the status register as x10.  Neither
          ;; is in *a64-vreg-to-phys* nor an `ensure-src` scratch in this
          ;; opcode, so the ARM Ws ≠ Xt / Ws ≠ Xn constraint holds by
          ;; construction and the old three-way `status` cond (which could
          ;; still pick x0 == a real vreg V0) goes away.  Costs one MOV.
          ((= op +op-atomic-xchg+)
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (ps (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+))
                  (status +a64-x10+)
                  (loop-idx (a64-current-index buf)))
             ;; ORDERING.  x86-64's XCHG is a full barrier and the callers
             ;; (SPIN-LOCK, the futex mutex) were written against that, so
             ;; with real threads a plain LDXR/STXR is not enough: nothing
             ;; would keep the critical section's accesses inside the lock.
             ;; Acquire-exclusive + release-exclusive, then DMB ISH.
             ;; loop: LDAXR x9, [Vaddr]
             (a64-emit buf (logior #xC85FFC00 (ash pa 5) +a64-x9+))
             ;; STLXR W10, Vs, [Vaddr]
             (a64-emit buf (logior #xC800FC00 (ash status 16) (ash pa 5) ps))
             ;; CBNZ W10, loop (32-bit variant, sf=0)
             (let ((back-offset (- loop-idx (a64-current-index buf))))
               (a64-emit buf (logior #x35000000
                                     (ash (logand back-offset #x7FFFF) 5)
                                     status)))
             (a64-dmb buf #xB)                                 ; DMB ISH
             ;; Old value -> Vd, after the loop is done with the address.
             (a64-mov-reg buf pd +a64-x9+)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- IO-READ Vd, port:imm16, width:imm8 ----
          ;; On AArch64, MMIO: load the address (port as MMIO base + offset)
          ;; For bare-metal, port is treated as an absolute MMIO address
          ((= op +op-io-read+)
           (let* ((vd (vr 0))
                  (port (vr 1))
                  (width (vr 2))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-load-imm64 buf +a64-x17+ port)
             (a64-ldr-width buf pd +a64-x17+ 0 width)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- IO-WRITE port:imm16, Vs, width:imm8 ----
          ((= op +op-io-write+)
           (let ((port (vr 0))
                 (ps (ensure-src (vr 1) +a64-x17+))
                 (width (vr 2)))
             (a64-load-imm64 buf +a64-x16+ port)
             (a64-str-width buf ps +a64-x16+ 0 width)))

          ;; ---- HALT ----
          ;; WFI for idle scheduler loop. Wakes on interrupt (SGI/timer).
          ;; Semihosting exit is handled by a separate shutdown() function.
          ((= op +op-halt+)
           (a64-wfi buf))

          ;; ---- CLI (disable interrupts) ----
          ((= op +op-cli+)
           ;; MSR DAIFSet, #0x3  (mask IRQ + FIQ)
           (a64-msr-daifset buf #x3))

          ;; ---- STI (enable interrupts) ----
          ((= op +op-sti+)
           ;; MSR DAIFClr, #0x3  (unmask IRQ + FIQ)
           (a64-msr-daifclr buf #x3))

          ;; ---- PERCPU-REF Vd, offset:imm16 ----
          ;; Read per-CPU data via TPIDR_EL1
          ((= op +op-percpu-ref+)
           (let* ((vd (vr 0))
                  (offset (vr 1))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-load-percpu-base buf +a64-x17+ +a64-x9+)  ; TPIDR_EL1, or the window slot
             ;; LDR Xd, [x17, #offset]
             (if (and (zerop (mod offset 8)) (<= offset (* #xFFF 8)))
                 (a64-ldr-unsigned buf pd +a64-x17+ offset)
                 (progn
                   (a64-load-imm64 buf +a64-x16+ offset)
                   (a64-add-reg buf +a64-x17+ +a64-x17+ +a64-x16+ 0 0)
                   (a64-ldur buf pd +a64-x17+ 0)))
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- PERCPU-SET offset:imm16, Vs ----
          ;;
          ;; The large-offset address temp MUST NOT be x17 — this opcode's
          ;; `ensure-src` scratch IS x17, so `ps` is x17 whenever Vs is a
          ;; spilled vreg (V9-V15).  `load-imm64 x17, offset` then destroyed
          ;; the VALUE, and the STUR wrote the OFFSET into the per-CPU slot.
          ;; Same class as #220's :mod; note the mirror opcode +op-percpu-ref+
          ;; is safe only because its address temp is x17 while it has no
          ;; x17-scratch source at all.
          ;;
          ;; UNREACHABLE in any current image, so this is hardening, not a
          ;; caught bug: `compile-percpu-set` rejects a non-constant offset
          ;; (compiler.lisp), and every first-party call site (net/actors.lisp)
          ;; passes 8/24/32/40/48 — all 8-aligned and <= #xFFF*8 — so the
          ;; `then` arm is taken every time and the emitted bytes of every
          ;; existing image are UNCHANGED by this edit.
          ((= op +op-percpu-set+)
           (let ((offset (vr 0))
                 (ps (ensure-src (vr 1) +a64-x17+)))
             (a64-load-percpu-base buf +a64-x16+ +a64-x9+)
             (if (and (zerop (mod offset 8)) (<= offset (* #xFFF 8)))
                 (a64-str-unsigned buf ps +a64-x16+ offset)
                 (progn
                   (a64-load-imm64 buf +a64-x9+ offset)
                   (a64-add-reg buf +a64-x16+ +a64-x16+ +a64-x9+ 0 0)
                   (a64-stur buf ps +a64-x16+ 0)))))

          ;; ---- FN-ADDR Vd, target:imm32 ----
          ;; Load raw function address. Target is bytecode offset.
          ;;
          ;; Emits a MOVZ + MOVK pair (placeholder imm16=0 in both)
          ;; that loads a 32-bit absolute address.  The patch list
          ;; records the byte offset so cross.lisp can write the
          ;; actual address into the imm16 fields after image
          ;; assembly (when load_addr + native_image_offset +
          ;; target_native_offset is known).
          ;;
          ;; Replaces the original ADR (PC-relative ±1 MB), which
          ;; truncated for any function more than 1 MB from the
          ;; call site — the cause of layout-fragility bugs on
          ;; the 38 MB ANSI build.
          ((= op +op-fn-addr+)
           ;; RAW-ADDR-AUDIT: produces a RAW native function address
           ;; in Vd (low bit 0, no Lisp tag).  Callers must treat the
           ;; value as opaque-and-untagged.  In particular: storing it
           ;; into a closure slot is fine (subtag #x52 obj-set just
           ;; copies the bytes; obj-ref pulls them out for call-ind),
           ;; but storing it via mem-ref :u64 would silently SHL it by
           ;; 1 and any subsequent mem-ref :u64 read would interpret
           ;; the bits as a Lisp fixnum (= addr/2) — same trap the GC
           ;; trampoline metadata stash had.  Any future code that
           ;; flows fn-addr through :u64 storage must apply the
           ;; LSL/ASR-by-1 convention (see emit-aarch64-handler-helpers
           ;; for the canonical example).
           (let* ((vd (vr 0))
                  (target-offset (vr 1))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (cond
               ;; WS5 aarch64 JIT: an IN-MODULE fn-addr under the runtime JIT.
               ;; MUST come before the whole-image clause below — that clause
               ;; defers to apply-aarch64-fn-addr-patches, which the JIT never
               ;; runs, so the site stayed a literal 0 (see
               ;; *aarch64-fn-addr-local-relocs*).  Emit the full 64-bit quad
               ;; and let the JIT driver patch (base + native-offset) | 3.
               ((and *aarch64-jit-mode*
                     (gethash target-offset mvm-to-native-label))
                (let ((movz-byte-off (* (- (a64-current-index buf)
                                           (or *aarch64-translated-start-idx* 0))
                                        4)))
                  (push (cons movz-byte-off target-offset)
                        *aarch64-fn-addr-local-relocs*))
                (a64-movz buf pd 0 0)   ; placeholder addr[15:0]  LSL 0
                (a64-movk buf pd 0 1)   ; placeholder addr[31:16] LSL 16
                (a64-movk buf pd 0 2)   ; placeholder addr[47:32] LSL 32
                (a64-movk buf pd 0 3))  ; placeholder addr[63:48] LSL 48
               ((gethash target-offset mvm-to-native-label)
                ;; Record the byte position of the MOVZ so the patcher
                ;; can find both MOVZ (movz-pos) and MOVK (movz-pos+4).
                ;; Position is RELATIVE to the start of translated code
                ;; (so the patcher's `native-image-offset + movz-byte-pos`
                ;; arithmetic works whether or not the buffer was shared
                ;; with a boot preamble — Phase 2 unification).
                (let ((movz-byte-pos
                       (* (- (a64-current-index buf)
                             (or *aarch64-translated-start-idx* 0))
                          4)))
                  (push (cons movz-byte-pos target-offset)
                        *aarch64-fn-addr-patches*))
                ;; MOVZ/MOVK placeholder for the function's address
                (a64-emit-code-addr-placeholder buf pd))
               ;; WS4 aarch64 Stage 4: a JIT out-of-module #'NAME value-load
               ;; (synthetic runtime offset).  Emit a FULL MOVZ/MOVK quad so the
               ;; complete 64-bit TAGGED fn word fits, and record the site in
               ;; *aarch64-fn-addr-relocs*; the JIT driver resolves it (rt-table
               ;; → %mvm-resolve-runtime-fn → %val->word fn, tagged) and patches
               ;; the 4 imm16 fields.  Without this the whole-image (t) branch
               ;; below would load 0 (a NIL sentinel) for an out-of-module #'fn.
               ((and *aarch64-jit-mode* (>= target-offset #x40000000))
                (let ((movz-byte-off (* (- (a64-current-index buf)
                                           (or *aarch64-translated-start-idx* 0))
                                        4)))
                  (push (cons movz-byte-off target-offset) *aarch64-fn-addr-relocs*))
                (a64-movz buf pd 0 0)   ; placeholder addr[15:0]  LSL 0
                (a64-movk buf pd 0 1)   ; placeholder addr[31:16] LSL 16
                (a64-movk buf pd 0 2)   ; placeholder addr[47:32] LSL 32
                (a64-movk buf pd 0 3))  ; placeholder addr[63:48] LSL 48
               (t
                ;; Unknown target (the compiler's #xFFFFFFF0 undefined-name
                ;; sentinel): load NIL, so that FUNCALL's NIL guard signals
                ;; UNDEFINED-FUNCTION -- translate-x64's contract, and riscv's
                ;; and arm32's.  This loaded 0, a fixnum, which the guard lets
                ;; by and an IF takes for true.
                (a64-mov-reg buf pd +a64-x26+)
                ;; Pad with NOP so all fn-addr sites are 8 bytes.
                (a64-emit buf #xD503201F)))
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- SET-NARGS imm8 ----
          ;; Store the immediate nargs at the fixed convention slot
          ;; 0x10000150 (matches x64).  Callees with &rest read it via
          ;; GET-NARGS to know how many args the caller passed.
          ;; Sequence:
          ;;   mov w16, #nargs
          ;;   mov x17, #0x10000150
          ;;   str w16, [x17]
          ((= op +op-set-nargs+)
           (let ((n (vr 0)))
             (setq *aarch64-last-set-nargs* n)
             (a64-movz buf +a64-x16+ (logand n #xFFFF) 0)
             ;; Per-thread with threads on: x18 is the PROCESS's page.
             (if (and *a64-x18-base* (not *a64-tls-window*))
                 (a64-str32-unsigned buf +a64-x16+ +a64-x18+ #x150)
                 (progn (a64-load-tls-addr buf +a64-x17+ #x10000150 +a64-x9+)
                        (a64-str-width buf +a64-x16+ +a64-x17+ 0 2)))))  ; size=2 = 32-bit STR

          ;; ---- GET-NARGS Vd ----
          ;; Load 32-bit from slot 0x10000150 into Vd, tagged as fixnum.
          ((= op +op-get-nargs+)
           (let* ((vd (vr 0))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (if (and *a64-x18-base* (not *a64-tls-window*))
                 (a64-ldr32-unsigned buf pd +a64-x18+ #x150)
                 (progn (a64-load-tls-addr buf +a64-x17+ #x10000150 +a64-x9+)
                        (a64-ldr-width buf pd +a64-x17+ 0 2)))  ; size=2 = 32-bit LDR (zero-extends)
             (a64-lsl-imm buf pd pd 1)              ; tag as fixnum (shl 1)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- ALLOC-STRING Vd Vcount ----
          ;; Same shape as alloc-array but with subtag #x31 (string).
          ;; tag=9 layout: header(8)+padding(8)+char_slots.
          ;; Header = (count << 8) | #x31.  Tagged = alloc_ptr + 9.
          ;; Total bytes = (count+2)*8 round-up-16 = floor((count+3)/2)*16.
          ((= op +op-alloc-string+)
           (let* ((vd (vr 0))
                  (pcount (ensure-src (vr 1) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (emit-aarch64-gc-mark-start buf)   ; #160: x24 = new string base
             (a64-lsl-imm buf +a64-x16+ pcount 8)
             (a64-movz buf +a64-x9+ #x31 0)
             (a64-orr-reg buf +a64-x16+ +a64-x16+ +a64-x9+)
             (a64-stur buf +a64-x16+ +a64-x24+ 0)
             ;; ---- Zero-initialise the payload (CRITICAL for GC correctness) ----
             ;; Same loop as +op-alloc-array+ (identical size shape: pad word +
             ;; COUNT element words).  x64 deliberately leaves string CONTENT
             ;; unfilled behind *x64-fill-strings*, and i386 mirrored that; we
             ;; fill here anyway, because the Cheney scan is a FLAT word walk
             ;; that does not consult the #x31 subtag — an unwritten content
             ;; word is scanned as a root exactly like an array slot, and a
             ;; string is very often allocated and then filled incrementally.
             ;; If this ever needs to become optional, gate it the way x64
             ;; gates *x64-fill-strings* rather than deleting it.
             ;; x16 held the header (dead) and x9 held the subtag constant
             ;; (dead); pd is written after the loop, so x16 is safe as cursor
             ;; even when pd IS x16.  Must run BEFORE the x17 size calc below,
             ;; which is where pcount would be clobbered if pcount is x17.
             (a64-add-imm buf +a64-x16+ +a64-x24+ 8)             ; cursor
             (a64-add-imm buf +a64-x9+ pcount 1)                 ; words = N+1
             (a64-lsl-imm buf +a64-x9+ +a64-x9+ 3)               ; bytes
             (a64-add-reg buf +a64-x9+ +a64-x16+ +a64-x9+ 0 0)   ; end
             (let ((loop-start (a64-current-index buf)))
               (a64-stur buf +a64-xzr+ +a64-x16+ 0)
               (a64-add-imm buf +a64-x16+ +a64-x16+ 8)
               (a64-cmp-reg buf +a64-x16+ +a64-x9+)
               (a64-bcond buf #b0011 (- loop-start (a64-current-index buf))))
             (a64-add-imm buf +a64-x17+ pcount 3)
             (a64-lsr-imm buf +a64-x17+ +a64-x17+ 1)
             (a64-lsl-imm buf +a64-x17+ +a64-x17+ 4)
             (a64-add-imm buf pd +a64-x24+ 9)
             (a64-add-reg buf +a64-x24+ +a64-x24+ +a64-x17+ 0 0)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- SET-MV-COUNT imm8 ----
          ;; Store tagged fixnum count to slot 0x10000090 (MV-COUNT).
          ;; Tagged value = count<<1 to match compile-values.
          ((= op +op-set-mv-count+)
           (let* ((count (vr 0))
                  (tagged (ash count 1)))
             (a64-load-imm64 buf +a64-x16+ tagged)
             (if (and *a64-x18-base* (not *a64-tls-window*))
                 (a64-str-unsigned buf +a64-x16+ +a64-x18+ #x90)
                 (progn (a64-load-tls-addr buf +a64-x17+ #x10000090 +a64-x9+)
                        (a64-str-unsigned buf +a64-x16+ +a64-x17+ 0)))))

          ;; ---- SET-CENV Vs ----
          ;; Store the closure env-list into the dedicated closure-env
          ;; register x27.  Emitted only by compile-funcall's closure
          ;; path right before the BLR; callee reads x27 via GET-CENV at
          ;; entry.  x27 is callee-saved per AAPCS and is not touched by
          ;; the handler-stack PUSH/POP helpers — so it survives any
          ;; SETJMP/CLEAR-HANDLER BL that may sit between the funcall
          ;; site and the closure body's GET-CENV.
          ((= op +op-set-cenv+)
           (let* ((ps (ensure-src (vr 0) +a64-x16+)))
             (a64-mov-reg buf +a64-x27+ ps)))

          ;; ---- GET-CENV Vd ----
          ;; Snapshot the closure-env register x27 into a local at
          ;; closure body entry.  After this point the env is in a
          ;; frame slot / vreg and x27 is free to be re-set for any
          ;; further closure call.
          ((= op +op-get-cenv+)
           (let* ((vd (vr 0))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             (a64-mov-reg buf pd +a64-x27+)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ============================================================
          ;; IEEE float opcodes (FP64).  Mirror translate-x64.lisp.
          ;;
          ;; Float object layout (#201, width-neutral — see
          ;; docs/i386-float-blocker.md):
          ;;   tagged ptr = raw + 9 (obj tag)
          ;;   [raw + 0]  header = #x460 (count=4 | subtag #x60)
          ;;   [raw + 8]  unused (alignment padding)
          ;;   [raw + 16] slot 0: IEEE bits 63..48, tagged (chunk<<1)
          ;;   [raw + 24] slot 1: IEEE bits 47..32, tagged
          ;;   [raw + 32] slot 2: IEEE bits 31..16, tagged
          ;;   [raw + 40] slot 3: IEEE bits 15..0,  tagged
          ;; OBJ-REF idx*8+7 from the tagged pointer reaches slot i at
          ;; +7/+15/+23/+31.  Object size = align16((4+2)*8) = 48, which is
          ;; exactly what the collector derives from the header count.
          ;;
          ;; Used scratch: x9..x11 (volatile), D0/D1 (FP scratch).
          ;; ============================================================

          ;; A64-FLOAT-LOAD-BITS / A64-FLOAT-STORE-BITS (defined with the FP
          ;; instruction emitters above) do the chunk reassembly and split.

          ;; ---- FADD / FSUB / FMUL / FDIV Vd, Va, Vb ----
          ((or (= op +op-fadd+) (= op +op-fsub+)
               (= op +op-fmul+) (= op +op-fdiv+))
           (let* ((vd (vr 0))
                  (pa (ensure-src (vr 1) +a64-x16+))
                  (pb (ensure-src (vr 2) +a64-x17+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             ;; Load Va float bits → D0
             (a64-float-load-bits buf pa +a64-x9+ +a64-x10+)
             (a64-fmov-d-x buf 0 +a64-x9+)             ; D0 ← Va bits
             ;; Load Vb float bits → D1
             (a64-float-load-bits buf pb +a64-x9+ +a64-x10+)
             (a64-fmov-d-x buf 1 +a64-x9+)             ; D1 ← Vb bits
             ;; Perform op: Dout ← D0 op D1
             (cond ((= op +op-fadd+) (a64-fadd-d buf 0 0 1))
                   ((= op +op-fsub+) (a64-fsub-d buf 0 0 1))
                   ((= op +op-fmul+) (a64-fmul-d buf 0 0 1))
                   (t                (a64-fdiv-d buf 0 0 1)))
             ;; Object-start bit for the box at x24, like every other alloc
             ;; site.  Missing, the collector's scan_word rejected every
             ;; pointer to an FP result as "not an object start" and left it
             ;; pointing into from-space: every double reached the heap this
             ;; way (the reader's 1.5d0 too) and read back as whatever was
             ;; copied over it later.  Here: after the operands are in D0/D1,
             ;; before the result goes to x9 -- gc-set-bit clobbers x9..x13.
             (emit-aarch64-gc-mark-start buf)
             ;; D0 bits → x9
             (a64-fmov-x-d buf +a64-x9+ 0)
             ;; Allocate fresh 4-slot float at x24 (alloc ptr).
             ;; Header = (4<<8)|#x60 = #x460.
             (a64-movz buf +a64-x10+ #x460 0)
             (a64-stur buf +a64-x10+ +a64-x24+ 0)
             ;; Four tagged 16-bit chunks into slots 0..3.
             (a64-float-store-bits buf +a64-x24+ +a64-x9+ +a64-x10+)
             ;; Tagged result = x24 + 9; advance x24 by 48.
             (a64-add-imm buf pd +a64-x24+ 9)
             (a64-add-imm buf +a64-x24+ +a64-x24+ 48)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- ITOF Vd, Vs ----
          ;; Tagged integer (Vs<<1) → freshly-allocated float object.
          ((= op +op-itof+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             ;; Untag: x9 = ps >> 1 (signed)
             (a64-asr-imm buf +a64-x9+ ps 1)
             ;; SCVTF D0, x9
             (a64-scvtf-d-x buf 0 +a64-x9+)
             (emit-aarch64-gc-mark-start buf)   ; see FADD: clobbers x9..x13
             ;; D0 bits → x9
             (a64-fmov-x-d buf +a64-x9+ 0)
             ;; Allocate 4-slot float (same tail as fadd)
             (a64-movz buf +a64-x10+ #x460 0)
             (a64-stur buf +a64-x10+ +a64-x24+ 0)
             (a64-float-store-bits buf +a64-x24+ +a64-x9+ +a64-x10+)
             (a64-add-imm buf pd +a64-x24+ 9)
             (a64-add-imm buf +a64-x24+ +a64-x24+ 48)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- FTOI Vd, Vs ----
          ;; Float object → tagged integer (truncate toward zero).
          ((= op +op-ftoi+)
           (let* ((vd (vr 0))
                  (ps (ensure-src (vr 1) +a64-x16+))
                  (pd (or (a64-phys-reg vd) +a64-x16+)))
             ;; Reassemble float bits → D0
             (a64-float-load-bits buf ps +a64-x9+ +a64-x10+)
             (a64-fmov-d-x buf 0 +a64-x9+)
             ;; FCVTZS x9, D0
             (a64-fcvtzs-x-d buf +a64-x9+ 0)
             ;; Tag as fixnum: x9 << 1
             (a64-lsl-imm buf pd +a64-x9+ 1)
             (unless (a64-phys-reg vd)
               (store-dst pd vd))))

          ;; ---- FCMP Va, Vb ----
          ;; Sets NZCV; subsequent :beq/:blt/:bgt operate on FP flags.
          ((= op +op-fcmp+)
           (let* ((pa (ensure-src (vr 0) +a64-x16+))
                  (pb (ensure-src (vr 1) +a64-x17+)))
             ;; Reassemble Va float bits → D0
             (a64-float-load-bits buf pa +a64-x9+ +a64-x10+)
             (a64-fmov-d-x buf 0 +a64-x9+)
             ;; Reassemble Vb float bits → D1
             (a64-float-load-bits buf pb +a64-x9+ +a64-x10+)
             (a64-fmov-d-x buf 1 +a64-x9+)
             (a64-fcmp-d buf 0 1)))

          ;; ---- Unknown opcode ----
          (t
           ;; Emit a BRK with the opcode as immediate for debugging
           (a64-brk buf op)))))))

;;; ============================================================
;;; Per-fork handler-stack helpers
;;; ============================================================
;;;
;;; Mirrors SBCL's binding stack (BSP) and CCL's catch-frame linked
;;; list: per-fork handler-case state is saved/restored across a
;;; dedicated stack rather than being a single global slot.
;;;
;;; Memory layout (heap, low-1GB identity-mapped on bare metal):
;;;   0x10000180/188/190  = CURRENT handler state (SP / FP / IP)
;;;                          — what SETJMP writes, LONGJMP reads.
;;;   0x10010000          = handler-stack depth (pseudo-BSP).
;;;   0x10010008 + 24*N   = frame N = (saved-SP, saved-FP, saved-IP).
;;;
;;; PUSH (called by SETJMP just before it overwrites slot 180/188/190):
;;;   save current 180/188/190 triple to frame[depth], depth += 1.
;;;
;;; POP (called by CLEAR-HANDLER on normal completion AND by LONGJMP
;;; after it has copied 180/188/190 into scratch — pop discards the
;;; just-restored outer frame from the stack so a future SETJMP doesn't
;;; double-push.  Also called by the boot IRQ entries when an IRQ-caught
;;; wedge skips CLEAR-HANDLER):
;;;   if depth == 0: zero slot 180/188/190 and return.
;;;   else: depth -= 1; reload slot 180/188/190 from frame[depth].
;;;
;;; Both helpers are leaf functions: clobber x9..x13, preserve x30 (LR).

(defun emit-aarch64-code-bounds-init (buf)
  "Emit the boot-stub init block that records code_base and code_end
   into fixed slots 0x10000160 / 0x10000168.  Mirrors the x64 helper
   emit-code-bounds-init in translate-x64.lisp.

   Without this block, functionp's code-range check (cl-eval.lisp)
   sees zero in both slots, short-circuits past the in-code arm, and
   falls through to characterp/stringp/etc. — which can misclassify
   raw fn-addrs (low byte 0x05) as characters and return NIL.

   Records *aarch64-code-base-patch-offset* and -end-patch-offset as
   *byte* offsets so cross.lisp can fill in the actual addresses
   post-link.  Each value loads via MOVZ + MOVK (32-bit absolute,
   same convention as fn-addr patches) into x16, then stores via
   STR through x17 that holds the slot address."
  ;; a64-buffer-position is in 32-bit instruction units; convert to bytes
  ;; so the cross.lisp patcher (which works in bytes) finds the right MOVZ.
  ;; ---- code_base ----
  (setf *aarch64-code-base-patch-offset* (* (a64-buffer-position buf) 4))
  (a64-emit-code-addr-placeholder buf +a64-x16+)   ; placeholder: patched with a code address
  (a64-load-conv-addr buf +a64-x17+ #x10000160)
  (a64-str-unsigned buf +a64-x16+ +a64-x17+ 0)
  ;; ---- code_end ----
  (setf *aarch64-code-end-patch-offset* (* (a64-buffer-position buf) 4))
  (a64-emit-code-addr-placeholder buf +a64-x16+)   ; placeholder: patched with a code address
  (a64-load-conv-addr buf +a64-x17+ #x10000168)
  (a64-str-unsigned buf +a64-x16+ +a64-x17+ 0))

(defun emit-aarch64-handler-va-init (buf)
  "#307.  Emit the boot-stub block that records the handler-stack PUSH and POP
   helpers' absolute VAs into +a64-handler-push-va-slot+ / -pop-va-slot, so a
   RUNTIME-JIT page can reach them (`LDR x16,[slot]; BLR x16') the way baked
   code reaches them by label.

   Same shape, and the same post-link patch convention, as
   emit-aarch64-code-bounds-init: MOVZ (lo16) + MOVK (hi16 lsl 16) into x16,
   STR through x17.  The offsets recorded here are *byte* offsets into the
   unified buffer; cross.lisp::apply-aarch64-handler-va-patches fills the
   immediates once a64-resolve-fixups has placed the helper labels.

   NO-OP WHEN THE HELPERS ARE NOT BEING EMITTED.  emit-aarch64-handler-helpers
   only emits them when both labels are bound, so this block only makes sense
   inside the same dynamic extent; otherwise we leave the slots at their BSS
   zero, which is exactly the `do not JIT a handler frame' state."
  (when (and *aarch64-handler-push-label* *aarch64-handler-pop-label*)
    (setf *aarch64-handler-push-va-patch-offset* (* (a64-buffer-position buf) 4))
    (a64-emit-code-addr-placeholder buf +a64-x16+)   ; placeholder: patched with a code address
    (a64-load-conv-addr buf +a64-x17+ +a64-handler-push-va-slot+)
    (a64-str-unsigned buf +a64-x16+ +a64-x17+ 0)
    (setf *aarch64-handler-pop-va-patch-offset* (* (a64-buffer-position buf) 4))
    (a64-emit-code-addr-placeholder buf +a64-x16+)   ; placeholder: patched with a code address
    (a64-load-conv-addr buf +a64-x17+ +a64-handler-pop-va-slot+)
    (a64-str-unsigned buf +a64-x16+ +a64-x17+ 0)))

;;; ============================================================
;;; WS4-AA64 #160 STAGE 1: NATIVE Cheney GC trampoline
;;; ============================================================
;;; Mirrors x64 emit-gc-trampoline (translate-x64.lisp).  ZERO Lisp allocation
;;; during collection → structurally cannot re-enter the gc-check nor route
;;; through the bignum engine (the Lisp-collector failure classes).  Consumes
;;; the SAME bitmaps Stage-B/a6d12ae built: object-start @0x10000E18 (validated
;;; in scan_word, set on survivors in copy_object).  cons-kind kind-check +
;;; leaf-subtag type-aware skip are STAGE 2.
;;; +a64-x28+ is defined up in the register block (with +a64-x27+ etc.) —
;;; it MUST precede its first use at the :gc-check emission site, because the
;;; MVM compiler folds named constants positionally: a use compiled BEFORE the
;;; defconstant becomes a global-variable read, and defconstant initforms never
;;; run at boot (Limitation #7) → the read yields NIL → (ash NIL 5) inside
;;; a64-blr → infinite BIGNUM-ASH recursion that eats the image (found by the
;;; QEMU RAM-vs-file diff, 2026-08-25).

(defvar *aarch64-gc-limit-guard* 0
  "Alloc-overshoot guard band, in bytes, subtracted from the mutator alloc
   LIMIT register (x25) at GC-trampoline exit.  The gc-check compares the
   alloc pointer BEFORE the allocation, so an object allocated just under the
   limit writes header + zero-init up to its full size PAST it.  On Linux the
   mmap extends past the limit so 0 is safe; bare-metal RPi sets #x800000
   (8 MB) because the upper semispace ends at #x10000000 with the GC config
   page immediately after — see the trampoline-exit comment.  Must exceed the
   largest single allocation (biggest known: the 64K-element a64-buffer code
   array, 512 KB; MODUS_NET_BUFSZ 400 KB).  Build-time (baked trampoline)
   only; the boot stub's initial x25 must apply the same guard itself.")

(defvar *aarch64-gc-native-mcgc* nil
  "WS4-AA64 #160 Stage 1.  When non-nil, emit-aarch64-handler-helpers emits the
   NATIVE Cheney GC trampoline (below) at *aarch64-gc-trampoline-label* instead
   of the Lisp-%gc-collect-calling one.  Default nil → the Lisp path is emitted
   (byte-identical to pre-Stage-1 for gate/bare-metal).")

;;; ============================================================
;;; GC PAUSE INSTRUMENTATION (#286) — metadata slot allocation
;;; ============================================================
;;; The native aarch64 collector timestamps itself with CNTVCT_EL0 and
;;; accumulates six words in the runtime-metadata window.  THESE ADDRESSES ARE
;;; THE ONLY COPY the emitter uses (bare literals at the two emit sites below,
;;; exactly as #x10000E00/E18/E40 and #x10000FD0 already are); the LISP-side
;;; readers live in mvm/gc.lisp as %GC-STAT-* DEFUNs.  Deliberately NOT defined
;;; as defuns here as well: this file is baked into the image for the in-image
;;; JIT and so is gc.lisp, and a duplicate defun name in shared image source is
;;; last-defun-wins (see CLAUDE.md).  Keep the two lists in lock-step.
;;;
;;;   0x10000F20  gc_stat_start   CNTVCT at collection ENTRY (scratch; live
;;;                               only for the duration of one collection)
;;;   0x10000F28  gc_stat_total   sum of pause ticks over all collections
;;;   0x10000F30  gc_stat_max     longest single pause, in ticks
;;;   0x10000F38  gc_stat_last    most recent pause, in ticks
;;;   0x10000F40  gc_stat_bytes   cumulative bytes copied into to-space
;;;   0x10000F48  gc_stat_lastb   bytes copied by the most recent collection
;;;
;;; A SEVENTH word, 0x10000F50, belongs to the same block but is READER-owned:
;;; %GC-STATS-RESET stores %GC-COUNT there so a mean pause can be divided by
;;; the collections the totals actually cover.  The trampoline never touches
;;; it; it is listed here only so nobody claims the address.
;;;
;;; ALL SIX ARE STORED <<1, the same convention as every other word in this
;;; block (0x40..0x60, 0xE00/E18/E40): a raw (mem-ref addr :u64) then reads
;;; them back as a plain fixnum with no shifting in Lisp.  It is also what
;;; makes them SAFE — the collector scans its own stack frame conservatively,
;;; and a <<1 word has an even low nibble, so it can never be mistaken for a
;;; cons (tag 1) or object (tag 9) pointer.
;;;
;;; WHY THIS ADDRESS RANGE.  boot/boot-rpi-cl.lisp documents 0x10000EA8 ..
;;; 0x10001000 as the one free gap in the metadata window.  Taken within it:
;;; 0x10000F00 (+rpi-cl-dtb-ptr-slot+, firmware device-tree pointer, written by
;;; the RPi preamble BEFORE Lisp runs and deliberately not zeroed) and
;;; 0x10000FD0 (*aarch64-jit-constvec-root*, #282) and 0x1000FFF0 (the caller-x30
;;; save slot used by the out-of-module call thunks).  0x10000F20..0x10000F57 is
;;; 16 bytes clear of the constvec root below and 152 clear of the x30 slot
;;; above.  Grep #x10000[EF].. before claiming any other word in this range.
;;;
;;; WHY CNTVCT_EL0 AND NOT CNTPCT_EL0: see +sysreg-cntvct-el0+.  CNTPCT traps
;;; at EL0, and Modus's SIGILL handler swallowed the fault so the read came
;;; back a quiet 0.  CNTVCT reads at EL0/EL1/EL2, which is what lets the SAME
;;; emitted trampoline serve QEMU virt (enters at EL1) and the Pi (EL2).

(defvar *aarch64-gc-stats-enabled* t
  "#286.  When non-nil, emit-aarch64-native-gc-trampoline instruments itself
   with the CNTVCT_EL0 pause timer + copied-bytes counters described above.

   DEFAULTS ON because it is genuinely free: FIVE instructions at collection
   ENTRY and THIRTY at EXIT, once per collection — nothing whatsoever is
   added to the allocation fast path, which is where a collector can actually
   be made slow.  Nothing here allocates, conses, or shifts by a variable
   count (Limitation #8 / BIGNUM-ASH), so it is legal inside the collector.

   Build-time only (the trampoline is baked once); set NIL in a build script
   to get a byte-identical pre-#286 trampoline back.")

(defun a64-ldrb (buf wt xn)
  "LDRB Wt, [Xn, #0]  (assembler-verified 0x39400000|Xn<<5|Wt)."
  (a64-emit buf (logior #x39400000 (ash xn 5) wt)))
(defun a64-strb (buf wt xn)
  "STRB Wt, [Xn, #0]  (0x39000000|Xn<<5|Wt)."
  (a64-emit buf (logior #x39000000 (ash xn 5) wt)))
(defun a64-lslv (buf rd rn rm)
  "LSLV Xd, Xn, Xm  (0x9AC02000|Xm<<16|Xn<<5|Xd)."
  (a64-emit buf (logior #x9AC02000 (ash rm 16) (ash rn 5) rd)))

(defun a64-load-gc-region (buf rd rtmp)
  "RD := the base address of the ACTIVE region's GC control block.  RTMP is
   clobbered; RD and RTMP must differ.

   STAGE 3.  The metadata this collector runs on is PER-REGION (mvm/compiler.lisp's
   +GC-OFF-*+ block): from/to semispaces, size, root-stack base, collection
   count and the saved SP/alloc/limit triple are eight OFFSETS into a 64-byte
   block, and which block is live is the word at +GC-REGION-ADDR+.

   THE POINTER IS STORED RAW on every target — unlike the eight fields, which
   aarch64 stores <<1 so that gc.lisp's halving (mem-ref … :u64) reads them back
   — because mvm/gc.lisp's %GC-SET-REGION writes it as two exact 32-bit halves.
   So this is a plain LDR with no ASR, matching translate-x64's plain
   `mov reg,[abs32]'.

   ZERO MEANS REGION 0.  Nothing writes that word until something creates a
   second region, so on bare metal the unwritten-metadata-reads-as-zero
   assumption this tree already relies on answers `region 0' — whose block is
   the historic one at +GC-REGION-0-BASE+, i.e. the addresses this collector
   used to hard-code."
  ;; GENERAL loader, never the x18 fold: this helper is called from the GC
  ;; trampoline both BEFORE and AFTER x18 is repurposed as the copy loop's
  ;; slot cursor, and from the handler helpers, so x18 cannot be assumed to
  ;; hold the convention base at any call site.
  ;;
  ;; WITH THREADS, the word is per CPU (translate-x64's :RUNTIME form of
  ;; EMIT-LOAD-GC-REGION): once the mode word +GC-REGION-PERCPU-ADDR+ is set,
  ;; the cell is +GC-REGION-ADDR+ + 8*cpu, cpu being per-CPU slot 16 (stored
  ;; tagged, so <<2 is *8).  The mode word is set only after every thread's
  ;; per-CPU pointer is, as on x86-64.
  (if *a64-tls-window*
      (let ((single (incf *mvm-label-counter*))
            (loaded (incf *mvm-label-counter*)))
        (a64-load-real-addr buf rtmp (conv-real +gc-region-percpu-addr+))
        (a64-ldr-width buf rd rtmp 0 2)                       ; u32 mode word
        (a64-cmp-imm buf rd 0)
        (let ((i (a64-current-index buf)))
          (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i single :bcond))
        (a64-load-real-addr buf rd (conv-real +a64-percpu-ptr-addr+))
        (a64-add-thread-delta buf rd rtmp)
        (a64-ldr-unsigned buf rd rd 0)                        ; per-CPU block
        (a64-ldr-unsigned buf rd rd +gc-percpu-cpu-id-off+)   ; cpu, tagged
        (a64-lsl-imm buf rd rd 2)
        (a64-load-real-addr buf rtmp (conv-real +gc-region-addr+))
        (a64-add-reg buf rtmp rtmp rd 0 0)
        (let ((i (a64-current-index buf)))
          (a64-b buf 0) (a64-add-fixup buf i loaded :b))
        (a64-set-label buf single)
        (a64-load-real-addr buf rtmp (conv-real +gc-region-addr+))
        (a64-set-label buf loaded))
      (a64-load-real-addr buf rtmp (conv-real +gc-region-addr+)))
  (a64-ldr-unsigned buf rd rtmp 0)
  (let ((have (incf *mvm-label-counter*)))
    (a64-cmp-imm buf rd 0)
    (let ((i (a64-current-index buf)))
      (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i have :bcond))
    (a64-load-real-addr buf rd (conv-real +gc-region-0-base+))
    (a64-set-label buf have)))

;;; ---- THE COLLECTOR CONCURRENCY PROBE (translate-x64's, ported) ----------
;;;
;;; translate-x64 EMIT-GC-CONCURRENCY-ENTER says what this measures and why it
;;; lives in the trampoline: ENTRY bumps [cur] and, if another collector was
;;; already inside, [witness]; EXIT drops [cur]; a non-zero [barrier] is a spin
;;; budget a lone collector burns waiting for a second (bumping [met] if one
;;; comes).  Same four words, 0x10000EE0..EF8, read by net/hosted-actors-post
;;; %HA-GC-CONC-*.  Only with threads; the atomics are exclusive-monitor loops
;;; so the probe runs on cores without LSE too.  Scratch x9..x13.
(defun a64-emit-atomic-add (buf addr delta)
  "x11 = *ADDR += DELTA (DELTA is +1 or -1), atomically.  x10 = ADDR."
  (a64-load-real-addr buf +a64-x10+ (conv-real addr))
  (let ((loop-idx (a64-current-index buf)))
    (a64-emit buf (logior #xC85FFC00 (ash +a64-x10+ 5) +a64-x11+))    ; LDAXR x11,[x10]
    (if (> delta 0)
        (a64-add-imm buf +a64-x11+ +a64-x11+ delta)
        (a64-sub-imm buf +a64-x11+ +a64-x11+ (- delta)))
    (a64-emit buf (logior #xC800FC00 (ash +a64-x12+ 16) (ash +a64-x10+ 5) +a64-x11+)) ; STLXR w12,x11,[x10]
    (let ((back (- loop-idx (a64-current-index buf))))
      (a64-emit buf (logior #x35000000 (ash (logand back #x7FFFF) 5) +a64-x12+))))) ; CBNZ w12

(defun emit-aarch64-gc-conc-enter (buf)
  (when *a64-tls-window*
    (let ((no-witness (incf *mvm-label-counter*))
          (no-barrier (incf *mvm-label-counter*))
          (spin (incf *mvm-label-counter*))
          (met (incf *mvm-label-counter*)))
      (a64-emit-atomic-add buf #x10000EE0 1)                     ; cur += 1
      (a64-cmp-imm buf +a64-x11+ 2)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i no-witness :bcond))
      (a64-emit-atomic-add buf #x10000EE8 1)                     ; witness += 1
      (a64-set-label buf no-witness)
      (a64-load-real-addr buf +a64-x10+ (conv-real #x10000EF0))
      (a64-ldr-unsigned buf +a64-x13+ +a64-x10+ 0)               ; x13 = spin budget
      (a64-cmp-imm buf +a64-x13+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i no-barrier :bcond))
      (a64-load-real-addr buf +a64-x10+ (conv-real #x10000EE0))
      (a64-set-label buf spin)
      (a64-emit buf (logior #xC8DFFC00 (ash +a64-x10+ 5) +a64-x11+)) ; LDAR x11,[x10]
      (a64-cmp-imm buf +a64-x11+ 2)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i met :bcond))
      (a64-sub-imm buf +a64-x13+ +a64-x13+ 1)
      (a64-cmp-imm buf +a64-x13+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i spin :bcond))
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i no-barrier :b))
      (a64-set-label buf met)
      (a64-emit-atomic-add buf #x10000EF8 1)                     ; met += 1
      (a64-set-label buf no-barrier))))

(defun emit-aarch64-gc-conc-exit (buf)
  (when *a64-tls-window*
    (a64-emit-atomic-add buf #x10000EE0 -1)))

;;; ============================================================
;;; STOP-THE-WORLD FOR REGION 0 (docs/macos-hosting.md, "Stop the world")
;;; ============================================================
;;;
;;; Every thread holds pointers into region 0 — its code, the symbols, the
;;; closures main made for it — and region 0's collector is a MOVING one.  A
;;; collection that forwards those objects without fixing every other thread's
;;; references leaves the threads reading from-space (measured: a worker's
;;; interpreter read its bytecode as STALE-FORWARDED).  So when threads are
;;; armed (%GC-STW-ARM, net/hosted-sync.lisp) a region-0 collection:
;;;   1. takes the STOP FLAG (a word only a collector writes: its token);
;;;   2. waits until every other live thread is PARKED (it entered its GC
;;;      trampoline, i.e. an ALLOCATION, and saved its registers on its stack)
;;;      or SAFE (blocked in a wait wrapped by %GC-SAFE-ENTER/-LEAVE, holding
;;;      no heap pointer in a register);
;;;   3. adds to its roots each such thread's stack window [published SP, stack
;;;      top) and per-thread window (MV buffer, dynamic bindings), and walks
;;;      every other heap that can point into region 0 — the carved thread
;;;      regions up to their parked frontiers, and the lock arena;
;;;   4. collects as usual, then clears the flag.
;;; Threads stop only at ALLOCATIONS, never asynchronously and never at a
;;; loop back-edge.  The single-threaded runtime already assumes an object can
;;; move only where something allocates, and code relies on it: the MVM
;;; interpreter keeps raw object words as fixnums between allocations (mvm/
;;; interp.lisp, REG-GET), invisible to any root scan.  Parking a worker
;;; running interpreted code at a back-edge left those words naming from-space
;;; (measured: a TYPE-ERROR, or a SIGSEGV, in a worker FUNCALLing main's
;;; interpreted closure).  So a back-edge only POLLS: it clamps the thread's
;;; allocation limit to 0 (keeping the real one in the region's saved-limit),
;;; the next allocation enters the trampoline, which parks, restores the limit
;;; and — when the allocation fits — returns without collecting.  A loop that
;;; never allocates therefore holds a region-0 collection up until it does,
;;; or until it blocks in a safe region.
;;;
;;; WHERE THINGS ARE.  Stop flag: the word at 0x10000FC8 (0 = none, else the
;;; collector's token, 2*cpu+2).  The thread table (thread page + 0x13000,
;;; page address in 0x10000DA8):
;;;   +0x50 armed   +0x58 the actor band   +0x60 carved region count
;;;   record i at +0x100+0x80*i: +0x00 state (1 = live), +0x38 window delta,
;;;   +0x68 GC state (0 not participating, 1 parked, 2 safe, 3 running),
;;;   +0x70 published SP,
;;;   +0x78 stack top.  Slot 0 is the main thread.

(defun a64-add-imm-lsl12 (buf rd rn imm12)
  "ADD Xd, Xn, #imm12, LSL #12"
  (a64-emit buf (logior #x91400000 (ash (logand imm12 #xFFF) 10) (ash rn 5) rd)))

(defun a64-ldar (buf rt rn)
  "LDAR Xt, [Xn]"
  (a64-emit buf (logior #xC8DFFC00 (ash rn 5) rt)))

(defun a64-sched-yield (buf)
  "sched_yield(2): x8 = 124, SVC.  Clobbers x0 and x8.  Bare metal has no
   scheduler to yield to: the spin's pause is the YIELD hint, and the loop
   around it re-reads the flag (cores are never preempted, so nobody else
   needs this one off its CPU)."
  (if *aarch64-linux-mode*
      (progn (a64-movz buf +a64-x8+ 124 0)
             (a64-svc buf 0))
      (a64-emit buf #xD503203F)))

(defun a64-stw-table (buf rd skip)
  "Xd = the thread table if stop-the-world is ARMED, else branch to SKIP.
   Uses x16."
  (a64-load-real-addr buf +a64-x16+ (conv-real #x10000DA8))
  (a64-ldr-unsigned buf rd +a64-x16+ 0)
  (a64-cmp-imm buf rd 0)
  (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i skip :bcond))
  (a64-add-imm-lsl12 buf rd rd #x13)
  (a64-ldr-unsigned buf +a64-x16+ rd #x50)
  (a64-cmp-imm buf +a64-x16+ 0)
  (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i skip :bcond)))

(defun a64-stw-token-and-rec (buf table token rec)
  "TOKEN = 2*cpu+2 (this thread's collector token), REC = its thread record.
   Uses x16/x17."
  (a64-load-percpu-base buf token +a64-x16+)
  (a64-ldr-unsigned buf token token +gc-percpu-cpu-id-off+)  ; cpu, tagged = 2*cpu
  (a64-lsl-imm buf rec token 6)                               ; cpu*0x80
  (a64-add-reg buf rec rec table 0 0)
  (a64-add-imm buf rec rec #x100)
  (a64-add-imm buf token token 2))

(defun a64-stw-publish (buf rec state)
  "Publish this thread as STATE (1 parked, 2 safe): its SP, its active
   region's allocation frontier (so a collector can walk that region), then
   the state, released.  Uses x15/x16/x17.
   SAFE: not SP but this function's save area, where its callers' registers
   are.  A safe thread runs, and stores in its own frame, while the collector
   rewrites what is published (translate-x64, EMIT-X64-GC-SAFE-TRAP)."
  (if (eql state 2)
      (a64-add-imm buf +a64-x16+ +a64-x29+ *a64-locals-bytes*)
      (a64-add-imm buf +a64-x16+ +a64-sp+ 0))
  (a64-str-unsigned buf +a64-x16+ rec #x70)
  (a64-load-gc-region buf +a64-x15+ +a64-x16+)
  (a64-lsl-imm buf +a64-x16+ +a64-x24+ 1)
  (a64-str-unsigned buf +a64-x16+ +a64-x15+ +gc-off-saved-alloc+)
  (a64-movz buf +a64-x16+ state 0)
  (a64-dmb buf #xB)
  (a64-str-unsigned buf +a64-x16+ rec #x68))

;;; THE WAITS SLEEP (hosted).  The collector's wait for running threads and a
;;; stopped thread's wait for the collection to end are FUTEX_WAITs, not
;;; sched_yield loops: translate-x64's THE WAITS SLEEP has the protocol and
;;; the thread-table words (+0xC0 CSLEEP, +0xC8 RSLEEP, +0xD0..+0xE8 the
;;; counts); the code below is the same protocol with DMB ISH where x86 has
;;; MFENCE / XCHG.  The syscall is the Linux aarch64 futex (98), which the
;;; Darwin shim turns into os_sync_wait_on_address / os_sync_wake_by_address
;;; (vessel's host/macos/modus-shim.c DX-FUTEX), so macOS hosting takes this path too.
;;; BARE METAL keeps the YIELD-hint spin: there is no kernel to wait in.
(defconstant +a64-stw-csleep-off+ #xC0)
(defconstant +a64-stw-rsleep-off+ #xC8)
(defconstant +a64-stw-csleeps-off+ #xD0)
(defconstant +a64-stw-ctimeouts-off+ #xD8)
(defconstant +a64-stw-wsleeps-off+ #xE0)
(defconstant +a64-stw-wtimeouts-off+ #xE8)
(defconstant +a64-stw-collector-timeout-ns+ 10000000)
(defconstant +a64-stw-waiter-timeout-ns+ 20000000)

(defun a64-stw-bc (buf cc label)
  (let ((i (a64-current-index buf))) (a64-bcond buf cc 0) (a64-add-fixup buf i label :bcond)))

(defun a64-stw-b (buf label)
  (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i label :b)))

(defun a64-stw-table-reg (buf rd)
  "Xd = the thread table (stop-the-world is known to be armed)."
  (a64-load-real-addr buf rd (conv-real #x10000DA8))
  (a64-ldr-unsigned buf rd rd 0)
  (a64-add-imm-lsl12 buf rd rd #x13))

(defun a64-stw-swap (buf old addr new status)
  "OLD := [ADDR], [ADDR] := NEW, atomically (LDAXR/STLXR).  STATUS scratch."
  (let ((again (incf *mvm-label-counter*)))
    (a64-set-label buf again)
    (a64-emit buf (logior #xC85FFC00 (ash addr 5) old))               ; LDAXR old,[addr]
    (a64-emit buf (logior #xC800FC00 (ash status 16) (ash addr 5) new)) ; STLXR ws,new,[addr]
    (a64-cmp-imm buf status 0)
    (a64-stw-bc buf +cc-ne+ again)))

(defun a64-stw-atomic-inc (buf addr tmp status &optional (delta 1))
  "[ADDR] += DELTA (1 or -1), atomically.  TMP, STATUS scratch."
  (let ((again (incf *mvm-label-counter*)))
    (a64-set-label buf again)
    (a64-emit buf (logior #xC85FFC00 (ash addr 5) tmp))
    (if (minusp delta) (a64-sub-imm buf tmp tmp 1) (a64-add-imm buf tmp tmp 1))
    (a64-emit buf (logior #xC800FC00 (ash status 16) (ash addr 5) tmp))
    (a64-cmp-imm buf status 0)
    (a64-stw-bc buf +cc-ne+ again)))

(defun a64-stw-futex (buf op timeout-ns)
  "futex(x0, OP, x2, TIMEOUT-NS ? {0, TIMEOUT-NS} : NULL); result in x0.
   x0 and x2 are the caller's.  Clobbers x0 x1 x3 x8 (x16 on Darwin); with a
   timeout, 16 bytes below SP for the call."
  (a64-movz buf +a64-x1+ op 0)
  (if timeout-ns
      (progn (a64-load-imm64 buf +a64-x3+ timeout-ns)
             (a64-stp-pre buf +a64-xzr+ +a64-x3+ +a64-sp+ -16)     ; {tv_sec 0, tv_nsec}
             (a64-add-imm buf +a64-x3+ +a64-sp+ 0))
      (a64-movz buf +a64-x3+ 0 0))
  (a64-movz buf +a64-x8+ 98 0)
  (a64-svc buf 0)
  (when timeout-ns
    (a64-add-imm buf +a64-sp+ +a64-sp+ 16)))

(defun a64-stw-wake-collector (buf)
  "Right after this thread stored a state that is not RUNNING: if a
   collection holds the flag and its collector may be asleep (CSLEEP), wake
   it.  DMB ISH orders the state store before the flag load.
   Clobbers x0 x1 x2 x3 x8 x11 x12 x15 (x16 on Darwin)."
  (let ((skip (incf *mvm-label-counter*)))
    (a64-dmb buf #xB)
    (a64-load-real-addr buf +a64-x11+ (conv-real +a64-stw-flag-addr+))
    (a64-ldar buf +a64-x12+ +a64-x11+)
    (a64-cmp-imm buf +a64-x12+ 0)
    (a64-stw-bc buf +cc-eq+ skip)
    (a64-stw-table-reg buf +a64-x15+)
    (a64-add-imm buf +a64-x11+ +a64-x15+ +a64-stw-csleep-off+)
    (a64-stw-swap buf +a64-x12+ +a64-x11+ +a64-xzr+ +a64-x0+)
    (a64-cmp-imm buf +a64-x12+ 0)
    (a64-stw-bc buf +cc-eq+ skip)
    (a64-mov-reg buf +a64-x0+ +a64-x11+)
    (a64-movz buf +a64-x2+ 1 0)
    (a64-stw-futex buf 129 nil)                                      ; FUTEX_WAKE_PRIVATE, 1
    (a64-set-label buf skip)))

(defun a64-stw-wait-release (buf)
  "Wait, in FUTEX_WAIT on the stop flag, until it is clear.
   Clobbers x0 x1 x2 x3 x8 x11 x12 x15 (x16 on Darwin)."
  (let ((again (incf *mvm-label-counter*))
        (out (incf *mvm-label-counter*)))
    ;; Counted in as a waiter (RSLEEP, translate-x64's THE WAITS SLEEP has
    ;; why a count), then a full barrier before the flag load.
    (a64-stw-table-reg buf +a64-x15+)
    (a64-add-imm buf +a64-x0+ +a64-x15+ +a64-stw-rsleep-off+)
    (a64-stw-atomic-inc buf +a64-x0+ +a64-x1+ +a64-x3+)
    (a64-dmb buf #xB)
    (a64-set-label buf again)
    (a64-load-real-addr buf +a64-x11+ (conv-real +a64-stw-flag-addr+))
    (a64-ldar buf +a64-x12+ +a64-x11+)
    (a64-cmp-imm buf +a64-x12+ 0)
    (a64-stw-bc buf +cc-eq+ out)
    (a64-add-imm buf +a64-x0+ +a64-x15+ +a64-stw-wsleeps-off+)
    (a64-stw-atomic-inc buf +a64-x0+ +a64-x1+ +a64-x3+)
    (a64-mov-reg buf +a64-x0+ +a64-x11+)
    (a64-mov-reg buf +a64-x2+ +a64-x12+)                             ; the token
    (a64-stw-futex buf 128 +a64-stw-waiter-timeout-ns+)              ; FUTEX_WAIT_PRIVATE
    ;; Timed out with the flag already clear: a wake went missing.
    (a64-add-imm buf +a64-x1+ +a64-x0+ 110)                          ; -ETIMEDOUT?
    (a64-cmp-imm buf +a64-x1+ 0)
    (a64-stw-bc buf +cc-ne+ again)
    (a64-ldar buf +a64-x12+ +a64-x11+)
    (a64-cmp-imm buf +a64-x12+ 0)
    (a64-stw-bc buf +cc-ne+ again)
    (a64-stw-table-reg buf +a64-x15+)
    (a64-add-imm buf +a64-x0+ +a64-x15+ +a64-stw-wtimeouts-off+)
    (a64-stw-atomic-inc buf +a64-x0+ +a64-x1+ +a64-x3+)
    (a64-stw-b buf again)
    (a64-set-label buf out)
    (a64-stw-table-reg buf +a64-x15+)
    (a64-add-imm buf +a64-x0+ +a64-x15+ +a64-stw-rsleep-off+)
    (a64-stw-atomic-inc buf +a64-x0+ +a64-x1+ +a64-x3+ -1)))

(defun emit-aarch64-stw-park (buf park)
  "The PARK subroutine (label PARK): x14 = this thread's record.  Publishes
   the thread as parked and waits for the stop flag to clear.  Registers
   are the caller's to have saved (the trampoline's frame); it clobbers
   x0/x8/x11/x12/x15/x16/x17 and returns with the thread running."
  (if *aarch64-linux-mode*
      ;; HOSTED: sleep (THE WAITS SLEEP).  x1-x4, which the futex calls use,
      ;; are saved BEFORE SP is published, inside the window the collector
      ;; scans.
      (progn
        (a64-set-label buf park)
        (a64-stp-pre buf +a64-x1+ +a64-x2+ +a64-sp+ -16)
        (a64-stp-pre buf +a64-x3+ +a64-x4+ +a64-sp+ -16)
        (a64-stw-publish buf +a64-x14+ 1)
        ;; RUNNING, then the flag once more: another collector may have taken it
        ;; since it was seen clear, and counted this thread as parked.
        (let ((wait (incf *mvm-label-counter*)) (out (incf *mvm-label-counter*)))
          (a64-set-label buf wait)
          (a64-stw-wake-collector buf)
          (a64-stw-wait-release buf)
          (a64-movz buf +a64-x16+ 3 0)                               ; running
          (a64-str-unsigned buf +a64-x16+ +a64-x14+ #x68)
          (a64-dmb buf #xB)
          (a64-load-real-addr buf +a64-x11+ (conv-real +a64-stw-flag-addr+))
          (a64-ldar buf +a64-x12+ +a64-x11+)
          (a64-cmp-imm buf +a64-x12+ 0)
          (a64-stw-bc buf +cc-eq+ out)
          (a64-movz buf +a64-x16+ 1 0)                               ; parked again
          (a64-dmb buf #xB)
          (a64-str-unsigned buf +a64-x16+ +a64-x14+ #x68)
          (a64-stw-b buf wait)
          (a64-set-label buf out))
        (a64-ldp-post buf +a64-x3+ +a64-x4+ +a64-sp+ 16)
        (a64-ldp-post buf +a64-x1+ +a64-x2+ +a64-sp+ 16)
        (a64-ret buf))
  (let ((spin (incf *mvm-label-counter*))
        (out (incf *mvm-label-counter*)))
    (a64-set-label buf park)
    (a64-stw-publish buf +a64-x14+ 1)
    (a64-set-label buf spin)
    (a64-load-real-addr buf +a64-x11+ (conv-real +a64-stw-flag-addr+))
    (a64-ldar buf +a64-x12+ +a64-x11+)
    (a64-cmp-imm buf +a64-x12+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i out :bcond))
    (a64-sched-yield buf)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i spin :b))
    (a64-set-label buf out)
    (a64-movz buf +a64-x16+ 3 0)                                     ; running
    (a64-str-unsigned buf +a64-x16+ +a64-x14+ #x68)
    (a64-dmb buf #xB)
    ;; ... and the flag once more, as above
    (let ((go (incf *mvm-label-counter*)))
      (a64-load-real-addr buf +a64-x11+ (conv-real +a64-stw-flag-addr+))
      (a64-ldar buf +a64-x12+ +a64-x11+)
      (a64-cmp-imm buf +a64-x12+ 0)
      (a64-stw-bc buf +cc-eq+ go)
      (a64-movz buf +a64-x16+ 1 0)                                   ; parked again
      (a64-dmb buf #xB)
      (a64-str-unsigned buf +a64-x16+ +a64-x14+ #x68)
      (a64-stw-b buf spin)
      (a64-set-label buf go))
    (a64-ret buf))))

(defun emit-aarch64-stw-clamp (buf)
  "A loop back-edge's stop-the-world poll.  When a collection wants the world
   stopped: CLAMP the allocation limit to 0, first keeping the real one in
   the active region's saved-limit field (unless already clamped), so this
   thread's next allocation enters the trampoline and parks there.  Uses
   x15-x17 and x9 (scratch everywhere a YIELD is emitted)."
  ;; Hosted: the poll falls through when no stop is asked for, and the clamp is out of line after
  ;; the function (A64-FLUSH-SLOW-TAILS) -- it was inline behind a B.EQ every iteration took.
  (when (and *aarch64-linux-mode* (a64-slow-tails-ok-p buf))
    (let ((slow (incf *mvm-label-counter*)) (done (incf *mvm-label-counter*)))
      (a64-load-conv-addr buf +a64-x16+ +a64-stw-flag-addr+)
      (a64-ldr-width buf +a64-x16+ +a64-x16+ 0 2)
      (a64-cmp-imm buf +a64-x16+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i slow :bcond))
      (push (list slow done nil nil :clamp nil) *a64-slow-tails*)
      (a64-set-label buf done)
      (return-from emit-aarch64-stw-clamp nil)))
  (let ((skip (incf *mvm-label-counter*))
        (clamp (incf *mvm-label-counter*)))
    (a64-load-conv-addr buf +a64-x16+ +a64-stw-flag-addr+)
    (a64-ldr-width buf +a64-x16+ +a64-x16+ 0 2)
    (a64-cmp-imm buf +a64-x16+ 0)
    (if *aarch64-linux-mode*
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i skip :bcond))
        ;; BARE METAL: also PREEMPTION.  A thread slot's time slice ends at the CNTVCT
        ;; deadline in its per-CPU block (+0x3F00, 0 = none: the main thread, the
        ;; schedulers); past it, clamp too, and the collector entry yields the core
        ;; (EMIT-AARCH64-STW-ENTRY) -- at an allocation, the one place a thread can stop.
        (progn
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i clamp :bcond))
          (a64-load-percpu-base buf +a64-x16+ +a64-x17+)
          (a64-ldr-unsigned buf +a64-x15+ +a64-x16+ #x3F00)
          (a64-cmp-imm buf +a64-x15+ 0)
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i skip :bcond))
          (a64-emit buf (logior #xD53BE040 +a64-x17+))                ; MRS x17, CNTVCT_EL0
          (a64-cmp-reg buf +a64-x17+ +a64-x15+)
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i skip :bcond))))
    (a64-set-label buf clamp)
    (a64-cmp-imm buf +a64-x25+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i skip :bcond))
    (a64-load-gc-region buf +a64-x15+ +a64-x16+)
    (a64-lsl-imm buf +a64-x16+ +a64-x25+ 1)
    (a64-str-unsigned buf +a64-x16+ +a64-x15+ +gc-off-saved-limit+)
    (a64-movz buf +a64-x25+ 0 0)
    (a64-set-label buf skip)))

(defun emit-aarch64-stw-clamp-body (buf)
  "EMIT-AARCH64-STW-CLAMP's clamp, the stop flag seen set (hosted): keep the real limit in the
   active region's saved-limit unless already clamped, then clamp x25 to 0."
  (let ((skip (incf *mvm-label-counter*)))
    (a64-cmp-imm buf +a64-x25+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i skip :bcond))
    (a64-load-gc-region buf +a64-x15+ +a64-x16+)
    (a64-lsl-imm buf +a64-x16+ +a64-x25+ 1)
    (a64-str-unsigned buf +a64-x16+ +a64-x15+ +gc-off-saved-limit+)
    (a64-movz buf +a64-x25+ 0 0)
    (a64-set-label buf skip)))

(defun a64-stw-safepoint-p ()
  "Whether :SAFEPOINT parks (EMIT-AARCH64-STW-SAFEPOINT): hosted, threads,
   the native collector reached through x28.  Bare metal keeps YIELD's clamp
   (it also preempts there, and its trampoline is reached by BL)."
  (and *a64-tls-window* *aarch64-gc-native-mcgc* *aarch64-linux-mode*
       *aarch64-gc-trampoline-label*
       (not *aarch64-gc-trampoline-call-via-bl*)))

(defun emit-aarch64-stw-safepoint (buf)
  "A :SAFEPOINT back-edge (compiler.lisp *PARK-SAFEPOINTS*: a function that
   holds no raw word).  The poll is YIELD's -- load the stop flag, compare,
   branch not taken.  With the flag held: clamp x25 exactly as YIELD does
   (EMIT-AARCH64-STW-CLAMP keeps the real limit in the active region's
   saved-limit), then a gc-check of nothing -- x16 = x24, the requested end,
   and BLR x28 into the trampoline.  Its entry (EMIT-AARCH64-STW-ENTRY) parks
   the thread, takes the real limit back and, since nothing was asked for,
   returns at once without a collection of its own (unless the region really
   is full, which the next allocation would collect anyway).  Every mutator
   register is in the trampoline's frame while parked, so the collector
   forwards them.  BLR clobbers x30, as every gc-check's does: the frame
   saved it.  Without this a loop that never allocates held every region-0
   collection up for as long as it ran, and a worker spinning on
   (loop (when *flag* (return)) ...) while main waited on that collection to
   set *flag* hung the process (test/stw-spinning-worker.lisp).
   Uses x15-x17 (scratch at every YIELD)."
  ;; The poll falls through when no stop is asked for -- every iteration of every loop -- and the
  ;; parking code is out of line after the function (A64-FLUSH-SLOW-TAILS): it was inline behind a
  ;; B.EQ the common case took, one of the taken branches that set mill's loops' speed.
  (if (a64-slow-tails-ok-p buf)
      (let ((slow (incf *mvm-label-counter*)) (done (incf *mvm-label-counter*)))
        (a64-load-conv-addr buf +a64-x16+ +a64-stw-flag-addr+)
        (a64-ldr-width buf +a64-x16+ +a64-x16+ 0 2)
        (a64-cmp-imm buf +a64-x16+ 0)
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i slow :bcond))
        (push (list slow done nil nil :stw nil) *a64-slow-tails*)
        (a64-set-label buf done))
      (let ((skip (incf *mvm-label-counter*)))
        (a64-load-conv-addr buf +a64-x16+ +a64-stw-flag-addr+)
        (a64-ldr-width buf +a64-x16+ +a64-x16+ 0 2)
        (a64-cmp-imm buf +a64-x16+ 0)
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i skip :bcond))
        (emit-aarch64-safepoint-park buf)
        (a64-set-label buf skip))))

(defun emit-aarch64-safepoint-park (buf)
  "A :SAFEPOINT's parking, the stop flag seen set: clamp x25 as YIELD does, then a gc-check of
   nothing into the trampoline (see EMIT-AARCH64-STW-SAFEPOINT)."
  (let ((clamped (incf *mvm-label-counter*)))
    (a64-cmp-imm buf +a64-x25+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i clamped :bcond))
    (a64-load-gc-region buf +a64-x15+ +a64-x16+)
    (a64-lsl-imm buf +a64-x16+ +a64-x25+ 1)
    (a64-str-unsigned buf +a64-x16+ +a64-x15+ +gc-off-saved-limit+)
    (a64-movz buf +a64-x25+ 0 0)
    (a64-set-label buf clamped)
    (a64-mov-reg buf +a64-x16+ +a64-x24+)
    (a64-blr buf +a64-x28+)))

(defconstant +a64-stw-r0-count-addr+ #x10005010
  "Per-thread window word: region 0's collection count (its block's
   +GC-OFF-COUNT+) when this thread last STOPPED -- parked or went safe
   (translate-x64's +STW-R0-COUNT-ADDR+, the same window word).  Hosted only.")

(defun a64-r0-count-snapshot (buf v a s)
  "This thread's window word +A64-STW-R0-COUNT-ADDR+ := region 0's collection
   count.  Taken while the thread is still RUNNING, before it publishes that it
   has stopped, so no region-0 collection can come in between.  V, A, S are
   distinct scratch registers."
  (a64-load-real-addr buf v (conv-real #x10000040))
  (a64-ldr-unsigned buf v v +gc-off-count+)
  (a64-load-tls-addr buf a +a64-stw-r0-count-addr+ s)
  (a64-str-unsigned buf v a 0))

(defun emit-aarch64-stw-refresh (buf changed)
  "REGION 0 CAN BE COLLECTED BY ANOTHER THREAD (a worker refilling the lock
   arena, EVACUATING THE LOCK ARENA), which leaves this thread's x24/x25 —
   if region 0 is its active region — in the evacuated semispace.  That
   collector left the new frontier and limit in region 0's block (+0x30/
   +0x38).  Region 0 active and collected since this thread stopped?  Reload
   both and branch to CHANGED.  Uses x10-x12, x15, x16.

   HOSTED: \"collected since\" is region 0's collection count against the
   snapshot this thread took when it stopped (A64-R0-COUNT-SNAPSHOT).  It used
   to be \"x24 outside [from, from+size]\", which a stale x24 passes again
   after TWO flips (translate-x64's EMIT-X64-STW-REFRESH).  BARE METAL keeps
   the range test: a sibling collection there does not write region 0's
   block (EMIT-AARCH64-STW-RELEASE writes it only as the STW collector), so a
   count-triggered reload would read a stale frontier."
  (let ((same (incf *mvm-label-counter*)))
    (a64-load-gc-region buf +a64-x15+ +a64-x16+)
    (a64-load-real-addr buf +a64-x10+ (conv-real #x10000040))
    (a64-cmp-reg buf +a64-x15+ +a64-x10+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i same :bcond))
    (if *aarch64-linux-mode*
        (progn
          (a64-ldr-unsigned buf +a64-x11+ +a64-x15+ +gc-off-count+)
          (a64-load-tls-addr buf +a64-x12+ +a64-stw-r0-count-addr+ +a64-x16+)
          (a64-ldr-unsigned buf +a64-x10+ +a64-x12+ 0)
          (a64-cmp-reg buf +a64-x11+ +a64-x10+)
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i same :bcond))
          (a64-str-unsigned buf +a64-x11+ +a64-x12+ 0))
        (progn
          (a64-ldr-unsigned buf +a64-x11+ +a64-x15+ +gc-off-from-start+)
          (a64-asr-imm buf +a64-x11+ +a64-x11+ 1)
          (a64-ldr-unsigned buf +a64-x12+ +a64-x15+ +gc-off-space-size+)
          (a64-asr-imm buf +a64-x12+ +a64-x12+ 1)
          (a64-add-reg buf +a64-x12+ +a64-x12+ +a64-x11+ 0 0)
          (let ((stale (incf *mvm-label-counter*)))
            (a64-cmp-reg buf +a64-x24+ +a64-x11+)
            (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i stale :bcond))
            (a64-cmp-reg buf +a64-x24+ +a64-x12+)
            (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i same :bcond))
            (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i same :bcond))
            (a64-set-label buf stale))))
    (a64-ldr-unsigned buf +a64-x24+ +a64-x15+ +gc-off-saved-alloc+)
    (a64-asr-imm buf +a64-x24+ +a64-x24+ 1)
    (a64-ldr-unsigned buf +a64-x25+ +a64-x15+ +gc-off-saved-limit+)
    (a64-asr-imm buf +a64-x25+ +a64-x25+ 1)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i changed :b))
    (a64-set-label buf same)))

(defun emit-aarch64-slice-refill (buf early-return skip)
  "A full LOCK-ARENA SLICE takes a fresh chunk of the arena and is never collected: see
   translate-x64's EMIT-X64-SLICE-REFILL.  The end the gc-check wants is its x16, at [sp+128] (x24
   itself when it names no size); it moves with x24, and the check does not compare again."
  (when *aarch64-linux-mode*
    (let ((small (incf *mvm-label-counter*)) (room (incf *mvm-label-counter*)))
      (flet ((bc (cc label) (let ((i (a64-current-index buf))) (a64-bcond buf cc 0) (a64-add-fixup buf i label :bcond)))
             (words-off (rd) (a64-movz buf rd #xBC00 0)))
        (a64-stw-table buf +a64-x9+ skip)
        (a64-load-gc-region buf +a64-x15+ +a64-x16+)
        (a64-ldr-unsigned buf +a64-x10+ +a64-x15+ +gc-off-from-start+)
        (a64-ldr-unsigned buf +a64-x11+ +a64-x15+ +gc-off-to-start+)
        (a64-cmp-reg buf +a64-x10+ +a64-x11+)
        (bc +cc-ne+ skip)
        (a64-asr-imm buf +a64-x10+ +a64-x10+ 1)
        (a64-ldr-unsigned buf +a64-x9+ +a64-x9+ #x58)                 ; the band
        (a64-cmp-imm buf +a64-x9+ 0)
        (bc +cc-eq+ skip)
        (words-off +a64-x11+)
        (a64-add-reg buf +a64-x9+ +a64-x9+ +a64-x11+ 0 0)             ; x9 = the arena's words
        (a64-ldr-unsigned buf +a64-x11+ +a64-x9+ 0)
        (a64-cmp-reg buf +a64-x10+ +a64-x11+)
        (bc +cc-cc+ skip)
        (a64-ldr-unsigned buf +a64-x11+ +a64-x9+ 16)                  ; its end
        (a64-cmp-reg buf +a64-x10+ +a64-x11+)
        (bc +cc-cs+ skip)
        (a64-ldr-unsigned buf +a64-x16+ +a64-sp+ 128)
        (a64-sub-reg buf +a64-x16+ +a64-x16+ +a64-x24+ 0 0)           ; bytes wanted
        (a64-movz buf +a64-x12+ #x10 1)                               ; 1 MB
        (a64-movz buf +a64-x13+ #xE 1)
        (a64-cmp-reg buf +a64-x16+ +a64-x13+)
        (bc +cc-cc+ small)
        (a64-lsr-imm buf +a64-x12+ +a64-x16+ 3)
        (a64-add-reg buf +a64-x12+ +a64-x12+ +a64-x16+ 0 0)
        (a64-movz buf +a64-x13+ #x3 1)
        (a64-add-reg buf +a64-x12+ +a64-x12+ +a64-x13+ 0 0)
        (a64-lsr-imm buf +a64-x12+ +a64-x12+ 16)
        (a64-lsl-imm buf +a64-x12+ +a64-x12+ 16)
        (a64-set-label buf small)
        (a64-ldr-unsigned buf +a64-x10+ +a64-x9+ 8)                   ; its frontier
        (a64-add-reg buf +a64-x13+ +a64-x10+ +a64-x12+ 0 0)
        (a64-cmp-reg buf +a64-x11+ +a64-x13+)
        (bc +cc-cs+ room)
        ;; write(2, the text the BL steps over), exit_group(137)
        (let* ((text (format nil "~%Modus: heap exhausted -- a section under the runtime lock allocated more than the lock arena holds~%"))
               (bytes (map 'vector #'char-code text)) (n (ceiling (length bytes) 4)))
          (a64-emit buf (logior #x94000000 (+ n 1)))
          (dotimes (w n)
            (let ((v 0))
              (dotimes (k 4) (let ((at (+ (* 4 w) k))) (when (< at (length bytes)) (setq v (logior v (ash (aref bytes at) (* 8 k)))))))
              (a64-emit buf v)))
          (a64-mov-reg buf +a64-x1+ +a64-x30+)
          (a64-movz buf +a64-x0+ 2 0)
          (a64-movz buf +a64-x2+ (length bytes) 0)
          (a64-movz buf +a64-x8+ 64 0)
          (a64-emit buf #xD4000001)
          (a64-movz buf +a64-x0+ 137 0)
          (a64-movz buf +a64-x8+ 94 0)
          (a64-emit buf #xD4000001))
        (a64-set-label buf room)
        (a64-str-unsigned buf +a64-x13+ +a64-x9+ 8)
        (a64-mov-reg buf +a64-x24+ +a64-x10+)
        (a64-lsr-imm buf +a64-x11+ +a64-x12+ 4)
        (a64-sub-reg buf +a64-x25+ +a64-x13+ +a64-x11+ 0 0)
        (a64-add-reg buf +a64-x16+ +a64-x16+ +a64-x24+ 0 0)
        (a64-str-unsigned buf +a64-x16+ +a64-sp+ 128)
        (a64-lsl-imm buf +a64-x10+ +a64-x10+ 1)
        (a64-str-unsigned buf +a64-x10+ +a64-x15+ +gc-off-from-start+)
        (a64-str-unsigned buf +a64-x10+ +a64-x15+ +gc-off-to-start+)
        (a64-str-unsigned buf +a64-x10+ +a64-x15+ +gc-off-saved-alloc+)
        (a64-lsl-imm buf +a64-x12+ +a64-x12+ 1)
        (a64-str-unsigned buf +a64-x12+ +a64-x15+ +gc-off-space-size+)
        (a64-lsl-imm buf +a64-x11+ +a64-x25+ 1)
        (a64-str-unsigned buf +a64-x11+ +a64-x15+ +gc-off-saved-limit+)
        (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i early-return :b))))))

(defun emit-aarch64-stw-entry (buf park early-return)
  "Trampoline ENTRY, right after the register save.  With threads armed: a
   thread that finds the stop flag held by another collector parks here.
   Then, if it came only because a back-edge poll CLAMPED its limit (x25 =
   0; a real limit is never 0), it takes the real limit back and, when the
   allocation that brought it here fits under it, returns without a
   collection of its own.  The requested end is the gc-check's x16, saved
   at [sp+128]."
  (when *a64-tls-window*
    (let ((skip (incf *mvm-label-counter*))
          (no-park (incf *mvm-label-counter*))
          (reloaded (incf *mvm-label-counter*))
          (go-on (incf *mvm-label-counter*))
          (fits (incf *mvm-label-counter*)))
      (a64-stw-table buf +a64-x9+ skip)
      (a64-stw-token-and-rec buf +a64-x9+ +a64-x13+ +a64-x14+)
      (a64-load-real-addr buf +a64-x11+ (conv-real +a64-stw-flag-addr+))
      (a64-ldar buf +a64-x12+ +a64-x11+)
      (a64-cmp-imm buf +a64-x12+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i no-park :bcond))
      (a64-cmp-reg buf +a64-x12+ +a64-x13+)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i no-park :bcond))
      (a64-mov-reg buf +a64-x13+ +a64-x24+)                           ; x24 before the park
      (when *aarch64-linux-mode*                  ; park clobbers x15-x17 anyway
        (a64-r0-count-snapshot buf +a64-x15+ +a64-x17+ +a64-x16+))
      (let ((i (a64-current-index buf))) (a64-bl buf 0) (a64-add-fixup buf i park :bl))
      (emit-aarch64-stw-refresh buf reloaded)
      (a64-set-label buf no-park)
      ;; BARE METAL: the time slice is up (EMIT-AARCH64-STW-CLAMP) -- yield the core.
      ;; Every mutator register is in this frame, so the routine (net/bare-threads.lisp
      ;; preempt, its address at 0x10213018) can switch away; when the scheduler runs
      ;; this slot again, x24/x25 are whatever its region says now (a sibling may have
      ;; collected it), so the requested end moves with x24 exactly as after a park.
      (unless *aarch64-linux-mode*
        (let ((nopre (incf *mvm-label-counter*)))
          (a64-load-percpu-base buf +a64-x16+ +a64-x17+)
          (a64-ldr-unsigned buf +a64-x15+ +a64-x16+ #x3F00)
          (a64-cmp-imm buf +a64-x15+ 0)
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i nopre :bcond))
          (a64-emit buf (logior #xD53BE040 +a64-x17+))                ; MRS x17, CNTVCT_EL0
          (a64-cmp-reg buf +a64-x17+ +a64-x15+)
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i nopre :bcond))
          (a64-mov-reg buf +a64-x19+ +a64-x24+)                       ; x24 before (x19 is in the frame)
          (a64-load-imm64 buf +a64-x16+ #x10213018)
          (a64-ldr-unsigned buf +a64-x15+ +a64-x16+ 0)
          (a64-blr buf +a64-x15+)
          (a64-mov-reg buf +a64-x13+ +a64-x19+)
          (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i reloaded :b))
          (a64-set-label buf nopre)))
      (a64-cmp-imm buf +a64-x25+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i skip :bcond))
      (a64-load-gc-region buf +a64-x15+ +a64-x16+)
      (a64-ldr-unsigned buf +a64-x25+ +a64-x15+ +gc-off-saved-limit+)
      (a64-asr-imm buf +a64-x25+ +a64-x25+ 1)
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i fits :b))
      ;; Region 0 moved under us: the gc-check's requested end moves with x24.
      (a64-set-label buf reloaded)
      (a64-ldr-unsigned buf +a64-x16+ +a64-sp+ 128)
      (a64-sub-reg buf +a64-x16+ +a64-x16+ +a64-x13+ 0 0)
      (a64-add-reg buf +a64-x16+ +a64-x16+ +a64-x24+ 0 0)
      (a64-str-unsigned buf +a64-x16+ +a64-sp+ 128)
      (a64-set-label buf fits)
      (a64-ldr-unsigned buf +a64-x16+ +a64-sp+ 128)                  ; requested end
      (a64-cmp-reg buf +a64-x16+ +a64-x25+)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i early-return :bcond))
      (a64-set-label buf skip)
      (emit-aarch64-slice-refill buf early-return go-on)
      (a64-set-label buf go-on))))

;;; The collector keeps its state in a 64-byte frame below the register save
;;; (so its own root window, which starts at SP, includes it harmlessly):
;;;   [sp+0] thread table   [sp+8] token   [sp+16] 1 = this is a STW collection
;;;   [sp+24] loop index    [sp+32] walk bound
(defconstant +a64-stw-frame+ 64)

(defun emit-aarch64-stw-collector-begin (buf park)
  "After the active region is known (x17): if it is REGION 0 and threads are
   armed, take the stop flag and wait until every other live thread is parked
   or safe.  Always allocates the 64-byte STW frame (with threads compiled
   in), marking it active or not."
  (when *a64-tls-window*
    (let ((normal (incf *mvm-label-counter*))
          (acquire (incf *mvm-label-counter*))
          (busy (incf *mvm-label-counter*))
          (acquired (incf *mvm-label-counter*))
          (next (incf *mvm-label-counter*))
          (wait (incf *mvm-label-counter*))
          (ready (incf *mvm-label-counter*))
          (done (incf *mvm-label-counter*)))
      (a64-sub-imm buf +a64-sp+ +a64-sp+ +a64-stw-frame+)
      (a64-str-unsigned buf +a64-xzr+ +a64-sp+ 16)
      (a64-stw-table buf +a64-x9+ normal)
      (a64-load-real-addr buf +a64-x10+ (conv-real #x10000040))   ; region 0
      (a64-cmp-reg buf +a64-x17+ +a64-x10+)
      (if *aarch64-linux-mode*
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i normal :bcond))
          ;; BARE METAL: a core's region is SHARED by the thread slots that run on
          ;; that core as coroutines (net/bare-threads.lisp), so collecting it is
          ;; a SIBLING collection (frame mode 2): no stop flag -- the siblings are
          ;; parked by construction, one core runs one slot -- but their stacks and
          ;; windows are roots, found as the records whose region (+0x40) is this
          ;; slot's.  [sp+56] = that region ([sp+40] is the window scan's).
          (let ((sib (incf *mvm-label-counter*)))
            (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i sib :bcond))
            (a64-stw-token-and-rec buf +a64-x9+ +a64-x13+ +a64-x14+)
            (a64-str-unsigned buf +a64-x9+ +a64-sp+ 0)
            (a64-str-unsigned buf +a64-x13+ +a64-sp+ 8)
            (a64-ldr-unsigned buf +a64-x10+ +a64-x14+ #x40)
            (a64-str-unsigned buf +a64-x10+ +a64-sp+ 56)
            (a64-movz buf +a64-x10+ 2 0)
            (a64-str-unsigned buf +a64-x10+ +a64-sp+ 16)
            (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i normal :b))
            (a64-set-label buf sib)))
      (a64-stw-token-and-rec buf +a64-x9+ +a64-x13+ +a64-x14+)
      (a64-str-unsigned buf +a64-x9+ +a64-sp+ 0)
      (a64-str-unsigned buf +a64-x13+ +a64-sp+ 8)
      ;; ---- take the flag: 0 -> token ----
      (a64-set-label buf acquire)
      (a64-load-real-addr buf +a64-x11+ (conv-real +a64-stw-flag-addr+))
      (a64-emit buf (logior #xC85FFC00 (ash +a64-x11+ 5) +a64-x12+))  ; LDAXR x12,[x11]
      (a64-cmp-imm buf +a64-x12+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i busy :bcond))
      (a64-emit buf (logior #xC800FC00 (ash +a64-x10+ 16) (ash +a64-x11+ 5) +a64-x13+)) ; STLXR w10,x13,[x11]
      (a64-cmp-imm buf +a64-x10+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i acquire :bcond))
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i acquired :b))
      ;; Another collector holds it: be parked for its collection, then try
      ;; again (x9/x13/x14 survive the park).
      (a64-set-label buf busy)
      (a64-emit buf #xD5033F5F)                                      ; CLREX
      (let ((i (a64-current-index buf))) (a64-bl buf 0) (a64-add-fixup buf i park :bl))
      (a64-ldr-unsigned buf +a64-x9+ +a64-sp+ 0)
      (a64-ldr-unsigned buf +a64-x13+ +a64-sp+ 8)
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i acquire :b))
      (a64-set-label buf acquired)
      (a64-dmb buf #xB)
      (a64-movz buf +a64-x10+ 1 0)
      (a64-str-unsigned buf +a64-x10+ +a64-sp+ 16)
      ;; ---- wait for every other live thread ----
      (a64-str-unsigned buf +a64-xzr+ +a64-sp+ 24)                   ; i = 0
      (a64-set-label buf next)
      (a64-ldr-unsigned buf +a64-x10+ +a64-sp+ 24)
      (a64-cmp-imm buf +a64-x10+ 16)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i done :bcond))
      (a64-lsl-imm buf +a64-x14+ +a64-x10+ 7)
      (a64-ldr-unsigned buf +a64-x9+ +a64-sp+ 0)
      (a64-add-reg buf +a64-x14+ +a64-x14+ +a64-x9+ 0 0)
      (a64-add-imm buf +a64-x14+ +a64-x14+ #x100)                    ; x14 = rec i
      (a64-add-imm buf +a64-x10+ +a64-x10+ 1)
      (a64-str-unsigned buf +a64-x10+ +a64-sp+ 24)                   ; i++ (early)
      (a64-lsl-imm buf +a64-x10+ +a64-x10+ 1)                        ; (i+1)*2 = token of i
      (a64-ldr-unsigned buf +a64-x13+ +a64-sp+ 8)
      (a64-cmp-reg buf +a64-x10+ +a64-x13+)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i next :bcond)) ; me
      (a64-set-label buf wait)
      (a64-add-imm buf +a64-x11+ +a64-x14+ #x68)
      (a64-ldar buf +a64-x10+ +a64-x11+)
      (a64-cmp-imm buf +a64-x10+ 3)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i next :bcond)) ; not running
      (if *aarch64-linux-mode*
          ;; HOSTED: sleep until it stops (THE WAITS SLEEP; no spin first,
          ;; see translate-x64).  CSLEEP := 1, a full barrier, the state
          ;; again, then FUTEX_WAIT while CSLEEP still reads 1.  x0 and x8
          ;; are free here (the sched_yield this replaces clobbered them);
          ;; x1-x3 are saved around the call.
          (let ((woke (incf *mvm-label-counter*)))
            (a64-ldr-unsigned buf +a64-x9+ +a64-sp+ 0)               ; table
            (a64-movz buf +a64-x10+ 1 0)
            (a64-str-unsigned buf +a64-x10+ +a64-x9+ +a64-stw-csleep-off+)
            (a64-dmb buf #xB)
            (a64-ldar buf +a64-x10+ +a64-x11+)
            (a64-cmp-imm buf +a64-x10+ 3)
            (a64-stw-bc buf +cc-ne+ next)                            ; it stopped meanwhile
            (a64-stp-pre buf +a64-x1+ +a64-x2+ +a64-sp+ -16)
            (a64-stp-pre buf +a64-x3+ +a64-x8+ +a64-sp+ -16)
            (a64-add-imm buf +a64-x0+ +a64-x9+ +a64-stw-csleeps-off+)
            (a64-stw-atomic-inc buf +a64-x0+ +a64-x1+ +a64-x3+)
            (a64-add-imm buf +a64-x0+ +a64-x9+ +a64-stw-csleep-off+)
            (a64-movz buf +a64-x2+ 1 0)
            (a64-stw-futex buf 128 +a64-stw-collector-timeout-ns+)   ; FUTEX_WAIT_PRIVATE
            ;; Timed out with the thread already stopped: a lost wake.
            (a64-add-imm buf +a64-x1+ +a64-x0+ 110)                  ; -ETIMEDOUT?
            (a64-cmp-imm buf +a64-x1+ 0)
            (a64-stw-bc buf +cc-ne+ woke)
            (a64-ldar buf +a64-x10+ +a64-x11+)
            (a64-cmp-imm buf +a64-x10+ 3)
            (a64-stw-bc buf +cc-eq+ woke)
            (a64-stw-table-reg buf +a64-x9+)
            (a64-add-imm buf +a64-x0+ +a64-x9+ +a64-stw-ctimeouts-off+)
            (a64-stw-atomic-inc buf +a64-x0+ +a64-x1+ +a64-x3+)
            (a64-set-label buf woke)
            (a64-ldp-post buf +a64-x3+ +a64-x8+ +a64-sp+ 16)
            (a64-ldp-post buf +a64-x1+ +a64-x2+ +a64-sp+ 16))
          (a64-sched-yield buf))
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i wait :b))
      (a64-set-label buf done)
      (when *aarch64-linux-mode*
        ;; The world is stopped: nobody needs to wake this collector now.
        (a64-ldr-unsigned buf +a64-x9+ +a64-sp+ 0)
        (a64-str-unsigned buf +a64-xzr+ +a64-x9+ +a64-stw-csleep-off+))
      (emit-aarch64-stw-evac-begin buf)
      (a64-set-label buf normal)
      (a64-set-label buf ready))))

;;; EVACUATING THE LOCK ARENA.  Locked sections allocate in per-CPU slices of
;;; an arena carved off region 0 (net/hosted-sync.lisp, B-LITE), which nothing
;;; used to collect: the arena was immortal and filled up (measured: ~31-95
;;; bytes of garbage per locked INTERN).  A stop-the-world region-0 collection
;;; sees every root, so it can treat the arena's used span as more from-space:
;;; scan_word forwards arena objects into region 0's to-space like any other,
;;; and afterwards the arena is zeroed, its bitmaps cleared, its frontier put
;;; back to its base and every CPU's slice emptied (the next locked section
;;; refills from the base).  NOT while any thread holds the runtime lock: its
;;; allocation pointer is in its slice.  Thread table +0x80 = arena lo, +0x88
;;; = arena hi (0: not evacuating this collection).

(defun emit-aarch64-stw-evac-begin (buf)
  "After the world stops (x9 free, table at [sp+0]): arm arena evacuation
   unless the runtime lock is held or there is no arena in use."
  (let ((skip (incf *mvm-label-counter*)))
    (a64-ldr-unsigned buf +a64-x9+ +a64-sp+ 0)
    (a64-str-unsigned buf +a64-xzr+ +a64-x9+ #x88)
    (a64-load-real-addr buf +a64-x10+ (conv-real #x10000DC0))    ; runtime mutex
    (a64-ldr-width buf +a64-x10+ +a64-x10+ 0 2)
    (a64-cmp-imm buf +a64-x10+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i skip :bcond))
    (a64-ldr-unsigned buf +a64-x11+ +a64-x9+ #x58)                     ; band
    (a64-cmp-imm buf +a64-x11+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i skip :bcond))
    (a64-add-imm-lsl12 buf +a64-x11+ +a64-x11+ #xB)
    (a64-add-imm buf +a64-x11+ +a64-x11+ #xC00)                        ; arena words
    (a64-ldr-unsigned buf +a64-x12+ +a64-x11+ 0)                       ; lo
    (a64-ldr-unsigned buf +a64-x13+ +a64-x11+ 8)                       ; hi (frontier)
    (a64-cmp-imm buf +a64-x12+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i skip :bcond))
    (a64-cmp-reg buf +a64-x13+ +a64-x12+)                               ; hi <= lo: nothing
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i skip :bcond))
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i skip :bcond))
    (a64-str-unsigned buf +a64-x12+ +a64-x9+ #x80)
    (a64-str-unsigned buf +a64-x13+ +a64-x9+ #x88)
    (a64-set-label buf skip)))

(defun a64-zero-range (buf lo hi)
  "Zero [LO, HI) (8-aligned registers, LO advanced).  No other register."
  (let ((loop (incf *mvm-label-counter*)) (done (incf *mvm-label-counter*)))
    (a64-set-label buf loop)
    (a64-cmp-reg buf lo hi)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i done :bcond))
    (a64-str-unsigned buf +a64-xzr+ lo 0)
    (a64-add-imm buf lo lo 8)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i loop :b))
    (a64-set-label buf done)))

(defun emit-aarch64-stw-evac-finish (buf)
  "After the collection, before the flag clears: with the arena evacuated,
   zero it and its two bitmaps' range, rewind its frontier, empty every
   slice.  x9-x17 are free (restored from the register save)."
  (let ((skip (incf *mvm-label-counter*)) (sl (incf *mvm-label-counter*)))
    (a64-ldr-unsigned buf +a64-x9+ +a64-sp+ 0)                         ; table
    (a64-ldr-unsigned buf +a64-x13+ +a64-x9+ #x88)
    (a64-cmp-imm buf +a64-x13+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i skip :bcond))
    (a64-ldr-unsigned buf +a64-x12+ +a64-x9+ #x80)
    ;; the bitmaps: byte range [(lo-pb)>>7, (hi-pb)>>7) in each
    (dolist (cfg (list #x10000E18 #x10000E40))
      (a64-ldr-unsigned buf +a64-x12+ +a64-x9+ #x80)
      (a64-ldr-unsigned buf +a64-x13+ +a64-x9+ #x88)
      (a64-load-real-addr buf +a64-x14+ (conv-real #x10000E00))
      (a64-ldr-unsigned buf +a64-x14+ +a64-x14+ 0) (a64-asr-imm buf +a64-x14+ +a64-x14+ 1)
      (a64-load-real-addr buf +a64-x15+ (conv-real cfg))
      (a64-ldr-unsigned buf +a64-x15+ +a64-x15+ 0) (a64-asr-imm buf +a64-x15+ +a64-x15+ 1)
      (a64-sub-reg buf +a64-x12+ +a64-x12+ +a64-x14+ 0 0) (a64-lsr-imm buf +a64-x12+ +a64-x12+ 7)
      (a64-sub-reg buf +a64-x13+ +a64-x13+ +a64-x14+ 0 0) (a64-lsr-imm buf +a64-x13+ +a64-x13+ 7)
      (a64-add-reg buf +a64-x12+ +a64-x12+ +a64-x15+ 0 0)
      (a64-add-reg buf +a64-x13+ +a64-x13+ +a64-x15+ 0 0)
      (a64-zero-range buf +a64-x12+ +a64-x13+))
    ;; the arena itself
    (a64-ldr-unsigned buf +a64-x12+ +a64-x9+ #x80)
    (a64-ldr-unsigned buf +a64-x13+ +a64-x9+ #x88)
    (a64-zero-range buf +a64-x12+ +a64-x13+)
    ;; frontier back to the base; every slice empty
    (a64-ldr-unsigned buf +a64-x11+ +a64-x9+ #x58)
    (a64-add-imm-lsl12 buf +a64-x11+ +a64-x11+ #xB)
    (a64-add-imm buf +a64-x11+ +a64-x11+ #x800)                        ; slice blocks
    (a64-ldr-unsigned buf +a64-x12+ +a64-x9+ #x80)
    (a64-str-unsigned buf +a64-x12+ +a64-x11+ #x408)                   ; +0xBC08 frontier
    (a64-movz buf +a64-x10+ 16 0)
    (a64-set-label buf sl)
    (a64-str-unsigned buf +a64-xzr+ +a64-x11+ #x30)
    (a64-str-unsigned buf +a64-xzr+ +a64-x11+ #x38)
    (a64-add-imm buf +a64-x11+ +a64-x11+ #x40)
    (a64-sub-imm buf +a64-x10+ +a64-x10+ 1)
    (a64-cmp-imm buf +a64-x10+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i sl :bcond))
    (a64-str-unsigned buf +a64-xzr+ +a64-x9+ #x88)
    (a64-set-label buf skip)))

(defun emit-aarch64-stw-own-window-top (buf)
  "A STW collector's own root window ends at ITS stack top (record +0x78),
   which for the main thread is region 0's stack base anyway, and for a
   worker collecting region 0 is not.  Rewrites x23 (stack_base)."
  (when *a64-tls-window*
    (let ((skip (incf *mvm-label-counter*)))
      (a64-ldr-unsigned buf +a64-x10+ +a64-sp+ 16)
      (a64-cmp-imm buf +a64-x10+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i skip :bcond))
      (a64-ldr-unsigned buf +a64-x9+ +a64-sp+ 0)
      (a64-ldr-unsigned buf +a64-x10+ +a64-sp+ 8)
      (a64-sub-imm buf +a64-x10+ +a64-x10+ 2)
      (a64-lsl-imm buf +a64-x10+ +a64-x10+ 6)
      (a64-add-reg buf +a64-x10+ +a64-x10+ +a64-x9+ 0 0)
      (a64-ldr-unsigned buf +a64-x23+ +a64-x10+ #x178)               ; rec+0x100+0x78
      (a64-set-label buf skip))))

(defun emit-aarch64-mv-extras-clamp (buf)
  "x26 = the extra values a count word claims, at least 1: at most the slots there
   are (+MV-EXTRAS-MAX+; EMIT-X64-MV-EXTRAS-CLAMP)."
  (let ((ok (incf *mvm-label-counter*)) (n (mv-extras-scan-max)))
    (a64-cmp-imm buf +a64-x26+ n)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-le+ 0) (a64-add-fixup buf i ok :bcond))
    (a64-load-imm64 buf +a64-x26+ n)
    (a64-set-label buf ok)))

(defun emit-aarch64-window-root-scan (buf scan-word)
  "Scan the per-thread WINDOW whose block address is in x9: its MV extras
   (count at +0x90, tagged; extras from +0x98) and its dynamic-binding stack
   (see EMIT-AARCH64-DYNBIND-ROOT-SCAN for the layout).  x26/x9 are the loop
   registers (they survive scan_word); uses x10/x11."
  (let ((mvdone (incf *mvm-label-counter*))
        (mvloop (incf *mvm-label-counter*))
        (db-loop (incf *mvm-label-counter*))
        (db-done (incf *mvm-label-counter*))
        (db-inwin (incf *mvm-label-counter*)))
    (a64-str-unsigned buf +a64-x9+ +a64-sp+ 40)                      ; keep the block
    ;; MV extras
    (a64-ldr-unsigned buf +a64-x26+ +a64-x9+ #x90)
    (a64-asr-imm buf +a64-x26+ +a64-x26+ 1)
    (a64-sub-imm buf +a64-x26+ +a64-x26+ 1)
    (a64-cmp-imm buf +a64-x26+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-le+ 0) (a64-add-fixup buf i mvdone :bcond))
    (emit-aarch64-mv-extras-clamp buf)
    (a64-add-imm buf +a64-x9+ +a64-x9+ #x98)
    (a64-set-label buf mvloop)
    (let ((i (a64-current-index buf))) (a64-bl buf 0) (a64-add-fixup buf i scan-word :bl))
    (a64-add-imm buf +a64-x9+ +a64-x9+ 8)
    (a64-sub-imm buf +a64-x26+ +a64-x26+ 1)
    (a64-cmp-imm buf +a64-x26+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-gt+ 0) (a64-add-fixup buf i mvloop :bcond))
    (a64-set-label buf mvdone)
    ;; dynamic bindings -- the MAIN thread's (its window is the low block
    ;; itself) are in its own binding stack (mvm/prelude.lisp, THE MAIN
    ;; THREAD'S BINDING STACK), if it has one
    (a64-ldr-unsigned buf +a64-x9+ +a64-sp+ 40)
    (when *aarch64-linux-mode*         ; hosted only: bare metal has no such stack
     (let ((have (incf *mvm-label-counter*)))
      (a64-load-real-addr buf +a64-x10+ (conv-real #x10000000))
      (a64-cmp-reg buf +a64-x9+ +a64-x10+)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i have :bcond))
      (a64-load-main-dynb-delta buf +a64-x11+)
      (a64-cmp-imm buf +a64-x11+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i db-done :bcond))
      (a64-add-reg buf +a64-x9+ +a64-x9+ +a64-x11+ 0 0)
      (a64-set-label buf have)))
    (a64-ldr-unsigned buf +a64-x26+ +a64-x9+ #xC58)
    (a64-asr-imm buf +a64-x26+ +a64-x26+ 1)
    (a64-cmp-imm buf +a64-x26+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-le+ 0) (a64-add-fixup buf i db-done :bcond))
    (a64-ldr-unsigned buf +a64-x10+ +a64-x9+ #xC60)
    (a64-asr-imm buf +a64-x10+ +a64-x10+ 1)
    (a64-cmp-imm buf +a64-x10+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i db-inwin :bcond))
    (a64-add-imm buf +a64-x9+ +a64-x10+ 8)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i db-loop :b))
    (a64-set-label buf db-inwin)
    (a64-add-imm buf +a64-x9+ +a64-x9+ #xC78)
    (a64-set-label buf db-loop)
    (let ((i (a64-current-index buf))) (a64-bl buf 0) (a64-add-fixup buf i scan-word :bl))
    (a64-add-imm buf +a64-x9+ +a64-x9+ 16)
    (a64-sub-imm buf +a64-x26+ +a64-x26+ 1)
    (a64-cmp-imm buf +a64-x26+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-gt+ 0) (a64-add-fixup buf i db-loop :bcond))
    (a64-set-label buf db-done)))

(defun emit-aarch64-stw-extra-roots (buf scan-word)
  "A STW collection's extra roots, after the collector's own: every other
   live thread's stack window and per-thread window, then every carved
   thread region up to its parked frontier, then the lock arena.  Runs before
   the Cheney walk, so whatever it forwards into to-space is then scanned."
  (when *a64-tls-window*
    (let ((skip (incf *mvm-label-counter*))
          (tloop (incf *mvm-label-counter*))
          (tnext (incf *mvm-label-counter*))
          (sloop (incf *mvm-label-counter*))
          (sdone (incf *mvm-label-counter*))
          (rloop (incf *mvm-label-counter*))
          (rnext (incf *mvm-label-counter*))
          (rdone (incf *mvm-label-counter*))
          (adone (incf *mvm-label-counter*)))
      (a64-ldr-unsigned buf +a64-x10+ +a64-sp+ 16)
      (a64-cmp-imm buf +a64-x10+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i skip :bcond))
      ;; ---- threads ----
      (a64-str-unsigned buf +a64-xzr+ +a64-sp+ 24)
      (a64-set-label buf tloop)
      (a64-ldr-unsigned buf +a64-x10+ +a64-sp+ 24)
      (a64-cmp-imm buf +a64-x10+ 16)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i rloop :bcond))
      (a64-lsl-imm buf +a64-x14+ +a64-x10+ 7)
      (a64-ldr-unsigned buf +a64-x9+ +a64-sp+ 0)
      (a64-add-reg buf +a64-x14+ +a64-x14+ +a64-x9+ 0 0)
      (a64-add-imm buf +a64-x14+ +a64-x14+ #x100)                    ; x14 = rec
      (a64-add-imm buf +a64-x10+ +a64-x10+ 1)
      (a64-str-unsigned buf +a64-x10+ +a64-sp+ 24)
      (a64-lsl-imm buf +a64-x10+ +a64-x10+ 1)
      (a64-ldr-unsigned buf +a64-x13+ +a64-sp+ 8)
      (a64-cmp-reg buf +a64-x10+ +a64-x13+)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i tloop :bcond)) ; me
      (a64-ldr-unsigned buf +a64-x10+ +a64-x14+ #x68)
      (a64-cmp-imm buf +a64-x10+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i tloop :bcond)) ; not participating
      ;; RUNNING is scanned too: a thread that wakes now says so before it looks
      ;; at the flag (translate-x64, EMIT-X64-STW-EXTRA-ROOTS).  No stack
      ;; published yet: a thread being born, holding nothing.
      (a64-ldr-unsigned buf +a64-x10+ +a64-x14+ #x70)
      (a64-cmp-imm buf +a64-x10+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i tloop :bcond))
      ;; Sibling mode (bare metal): only the slots sharing this region.
      (unless *aarch64-linux-mode*
        (let ((same (incf *mvm-label-counter*)))
          (a64-ldr-unsigned buf +a64-x10+ +a64-sp+ 16)
          (a64-cmp-imm buf +a64-x10+ 2)
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i same :bcond))
          (a64-ldr-unsigned buf +a64-x10+ +a64-x14+ #x40)
          (a64-ldr-unsigned buf +a64-x11+ +a64-sp+ 56)
          (a64-cmp-reg buf +a64-x10+ +a64-x11+)
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i tloop :bcond))
          (a64-set-label buf same)))
      ;; its stack window [SP, top)
      (a64-ldr-unsigned buf +a64-x26+ +a64-x14+ #x70)
      (a64-ldr-unsigned buf +a64-x10+ +a64-x14+ #x78)
      (a64-str-unsigned buf +a64-x10+ +a64-sp+ 32)
      (a64-ldr-unsigned buf +a64-x10+ +a64-x14+ #x38)                ; window delta
      (a64-str-unsigned buf +a64-x10+ +a64-sp+ 48)
      (a64-set-label buf sloop)
      (a64-ldr-unsigned buf +a64-x9+ +a64-sp+ 32)
      (a64-cmp-reg buf +a64-x26+ +a64-x9+)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i sdone :bcond))
      (a64-mov-reg buf +a64-x9+ +a64-x26+)
      (let ((i (a64-current-index buf))) (a64-bl buf 0) (a64-add-fixup buf i scan-word :bl))
      (a64-add-imm buf +a64-x26+ +a64-x26+ 8)
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i sloop :b))
      (a64-set-label buf sdone)
      ;; its per-thread window
      (a64-load-real-addr buf +a64-x9+ (conv-real #x10000000))
      (a64-ldr-unsigned buf +a64-x10+ +a64-sp+ 48)
      (a64-add-reg buf +a64-x9+ +a64-x9+ +a64-x10+ 0 0)
      (emit-aarch64-window-root-scan buf scan-word)
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i tloop :b))
      ;; ---- carved thread regions [from, parked frontier) ----
      (a64-set-label buf rloop)
      (unless *aarch64-linux-mode*                     ; sibling mode: stacks only
        (a64-ldr-unsigned buf +a64-x10+ +a64-sp+ 16)
        (a64-cmp-imm buf +a64-x10+ 2)
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i skip :bcond)))
      (a64-str-unsigned buf +a64-xzr+ +a64-sp+ 24)
      (a64-set-label buf rnext)
      (a64-ldr-unsigned buf +a64-x10+ +a64-sp+ 24)
      (a64-ldr-unsigned buf +a64-x9+ +a64-sp+ 0)
      (a64-ldr-unsigned buf +a64-x11+ +a64-x9+ #x60)                 ; region count
      (a64-cmp-reg buf +a64-x10+ +a64-x11+)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i rdone :bcond))
      (a64-ldr-unsigned buf +a64-x11+ +a64-x9+ #x58)                 ; band
      (a64-add-imm-lsl12 buf +a64-x11+ +a64-x11+ #xA)                ; + 0xA000
      (a64-lsl-imm buf +a64-x12+ +a64-x10+ 6)
      (a64-add-reg buf +a64-x11+ +a64-x11+ +a64-x12+ 0 0)            ; rcb
      (a64-add-imm buf +a64-x10+ +a64-x10+ 1)
      (a64-str-unsigned buf +a64-x10+ +a64-sp+ 24)
      (a64-ldr-unsigned buf +a64-x26+ +a64-x11+ +gc-off-from-start+)
      (a64-asr-imm buf +a64-x26+ +a64-x26+ 1)
      (a64-cmp-imm buf +a64-x26+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i rnext :bcond))
      (a64-ldr-unsigned buf +a64-x12+ +a64-x11+ +gc-off-saved-alloc+)
      (a64-asr-imm buf +a64-x12+ +a64-x12+ 1)
      (a64-str-unsigned buf +a64-x12+ +a64-sp+ 32)
      (emit-aarch64-object-walk buf scan-word (list :sp 32))
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i rnext :b))
      (a64-set-label buf rdone)
      ;; ---- the lock arena [base, frontier) — band + 0xBC00 / 0xBC08 ----
      ;; (a root set only when this collection is NOT evacuating it)
      (a64-ldr-unsigned buf +a64-x9+ +a64-sp+ 0)
      (a64-ldr-unsigned buf +a64-x11+ +a64-x9+ #x88)
      (a64-cmp-imm buf +a64-x11+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i adone :bcond))
      (a64-ldr-unsigned buf +a64-x11+ +a64-x9+ #x58)
      (a64-add-imm-lsl12 buf +a64-x11+ +a64-x11+ #xB)
      (a64-add-imm buf +a64-x11+ +a64-x11+ #xC00)
      (a64-ldr-unsigned buf +a64-x26+ +a64-x11+ 0)
      (a64-cmp-imm buf +a64-x26+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i adone :bcond))
      (a64-ldr-unsigned buf +a64-x12+ +a64-x11+ 8)
      (a64-str-unsigned buf +a64-x12+ +a64-sp+ 32)
      (emit-aarch64-object-walk buf scan-word (list :sp 32))
      (a64-set-label buf adone)
      (a64-set-label buf skip))))

;;; GENERATIONAL GC, STAGE 1 (docs/generational-gc.md): an OLD SPACE that every
;;; region-0 collection SCANS and never COPIES.  Five low-block words, stored
;;; <<1 like the region fields (so a conservative scan reads even fixnums):
;;;   #x10000CC0 old_lo, #x10000CC8 old_hi -- [old_lo, old_hi) is old; old_hi 0
;;;              means there is none (every image until (GC-TENURE) runs);
;;;   #x10000C88/C90/C98 a TENURE REQUEST: the young from/to/size region 0
;;;              takes once this collection's survivors have become the old
;;;              space.  (#x10000CE0.. is the card table, +GC-CARD-BASE-ADDR+.)
;;; Only region 0 has an old space: a core heap or carved region never tenures.
(defconstant +gc-old-lo-addr+ #x10000CC0)
(defconstant +gc-old-hi-addr+ #x10000CC8)
(defconstant +gc-tenure-req-addr+ #x10000C88)

(defun emit-aarch64-old-space-walk (buf scan-word)
  "Region 0 only, and only once (GC-TENURE) has made an old space.  With a
   card table (+GC-CARD-BASE-ADDR+ non-zero): scan the DIRTY cards only
   (EMIT-AARCH64-OLD-CARD-SCAN).  Without one: walk all of [old_lo, old_hi)
   object by object and SCAN_WORD every pointer slot -- correct with no
   barrier at all, because everything old is looked at.  scan_word leaves an
   old pointer alone because it is outside from-space.  Either way the state
   lives in a frame of its own below the STW frame; nothing here addresses
   that frame."
  (let ((skip (incf *mvm-label-counter*))
        (cards (incf *mvm-label-counter*)))
    (a64-load-gc-region buf +a64-x16+ +a64-x17+)
    (a64-load-real-addr buf +a64-x10+ (conv-real #x10000040))
    (a64-cmp-reg buf +a64-x16+ +a64-x10+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i skip :bcond))
    (a64-load-real-addr buf +a64-x16+ (conv-real +gc-old-hi-addr+))
    (a64-ldr-unsigned buf +a64-x9+ +a64-x16+ 0)
    (a64-asr-imm buf +a64-x9+ +a64-x9+ 1)
    (a64-cmp-imm buf +a64-x9+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i skip :bcond))
    (a64-load-real-addr buf +a64-x16+ (conv-real +gc-card-base-addr+))
    (a64-ldr-unsigned buf +a64-x10+ +a64-x16+ 0)
    (a64-cmp-imm buf +a64-x10+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i cards :bcond))
    ;; no card table: the whole old space
    (a64-load-real-addr buf +a64-x16+ (conv-real +gc-old-lo-addr+))
    (a64-ldr-unsigned buf +a64-x26+ +a64-x16+ 0)
    (a64-asr-imm buf +a64-x26+ +a64-x26+ 1)
    (a64-sub-imm buf +a64-sp+ +a64-sp+ 16)
    (a64-str-unsigned buf +a64-x9+ +a64-sp+ 0)
    (emit-aarch64-object-walk buf scan-word (list :sp 0))
    (a64-add-imm buf +a64-sp+ +a64-sp+ 16)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i skip :b))
    (a64-set-label buf cards)
    (emit-aarch64-old-card-scan buf scan-word)
    (a64-set-label buf skip)))

(defun a64-card-young-check (buf)
  "After SCAN_WORD on the slot at x23: x4 := 1 if the slot now holds a
   pointer into to-space [x22, x22+x25) -- the young survivors -- or, threaded,
   into the lock arena, so its card must stay dirty.  Clobbers x10/x11, and
   x16/x17 threaded."
  (let ((no (incf *mvm-label-counter*)))
    (a64-ldr-unsigned buf +a64-x10+ +a64-x23+ 0)
    (a64-and-reg buf +a64-x11+ +a64-x10+ +a64-x5+)
    (a64-cmp-imm buf +a64-x11+ 1)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i no :bcond))
    (a64-sub-reg buf +a64-x11+ +a64-x10+ +a64-x22+ 0 0)
    (a64-cmp-reg buf +a64-x11+ +a64-x25+)
    (if (not *a64-tls-window*)
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i no :bcond))
        ;; A pointer into the LOCK ARENA is young too: a collection that found
        ;; the runtime lock held did not evacuate it, and the next one that
        ;; does moves the object -- through this slot only if its card is
        ;; still dirty (translate-x64's EMIT-X64-OLD-CARD-SCAN).  Arena words:
        ;; base +0, end +0x10, their raw address at 0x10000D98 (0 = none).
        (let ((young (incf *mvm-label-counter*)))
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i young :bcond))
          (a64-load-real-addr buf +a64-x16+ (conv-real #x10000D98))
          (a64-ldr-unsigned buf +a64-x16+ +a64-x16+ 0)
          (a64-cmp-imm buf +a64-x16+ 0)
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i no :bcond))
          (a64-ldr-unsigned buf +a64-x17+ +a64-x16+ 0)
          (a64-cmp-reg buf +a64-x10+ +a64-x17+)
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i no :bcond))
          (a64-ldr-unsigned buf +a64-x17+ +a64-x16+ #x10)
          (a64-cmp-reg buf +a64-x10+ +a64-x17+)
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i no :bcond))
          (a64-set-label buf young)))
    (a64-movz buf +a64-x4+ 1 0)
    (a64-set-label buf no)))

(defun a64-card-scan-slot (buf scan-word)
  "SCAN_WORD the slot at x23 if it can hold a pointer, then the young check."
  (let ((skip (incf *mvm-label-counter*)))
    (a64-ldr-unsigned buf +a64-x10+ +a64-x23+ 0)
    (a64-and-reg buf +a64-x11+ +a64-x10+ +a64-x5+)
    (a64-cmp-imm buf +a64-x11+ 1)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i skip :bcond))
    (a64-mov-reg buf +a64-x9+ +a64-x23+)
    (let ((i (a64-current-index buf))) (a64-bl buf 0) (a64-add-fixup buf i scan-word :bl))
    (a64-card-young-check buf)
    (a64-set-label buf skip)))

(defun emit-aarch64-old-card-scan (buf scan-word)
  "Scan the old space's DIRTY cards (x9 = old_hi on entry).  For each dirty
   card: start at the object the crossing table says covers its first byte,
   walk objects up to the card's end, and SCAN_WORD only the pointer slots
   that lie INSIDE the card (a big vector with one dirty card costs one card).
   A card none of whose slots points into to-space afterwards is cleaned.
   x0 card bytes, x1 card, x4 young flag -- saved at entry, untouched by
   scan_word/copy_object (x2/x3/x8 are promotion's, see
   EMIT-AARCH64-PROMO-SETUP).  Frame: [sp] card start, [sp+8] card end,
   [sp+16] slot limit, [sp+24] old_hi, [sp+32] cards in use, [sp+40] area,
   [sp+48] crossing."
  (let ((l-card (incf *mvm-label-counter*)) (single (incf *mvm-label-counter*))
        (endok (incf *mvm-label-counter*)) (l-obj (incf *mvm-label-counter*))
        (objdone (incf *mvm-label-counter*)) (next (incf *mvm-label-counter*))
        (done (incf *mvm-label-counter*)) (is-cons (incf *mvm-label-counter*))
        (cskip (incf *mvm-label-counter*)) (nextobj (incf *mvm-label-counter*))
        (u8sz (incf *mvm-label-counter*)) (f32sz (incf *mvm-label-counter*))
        (havesz (incf *mvm-label-counter*)) (lo-ok (incf *mvm-label-counter*))
        (hi-ok (incf *mvm-label-counter*)) (sloop (incf *mvm-label-counter*)))
    (a64-sub-imm buf +a64-sp+ +a64-sp+ 64)
    (a64-str-unsigned buf +a64-x9+ +a64-sp+ 24)
    (a64-load-real-addr buf +a64-x12+ (conv-real +gc-card-base-addr+))
    (a64-ldp-offset buf +a64-x0+ +a64-x13+ +a64-x12+ 0)     ; card bytes, area
    (a64-str-unsigned buf +a64-x13+ +a64-sp+ 40)
    (a64-ldr-unsigned buf +a64-x14+ +a64-x12+ 24)            ; crossing
    (a64-str-unsigned buf +a64-x14+ +a64-sp+ 48)
    (a64-sub-reg buf +a64-x14+ +a64-x9+ +a64-x13+ 0 0)
    (a64-add-imm buf +a64-x14+ +a64-x14+ 511)
    (a64-lsr-imm buf +a64-x14+ +a64-x14+ 9)                  ; cards in use
    (a64-str-unsigned buf +a64-x14+ +a64-sp+ 32)
    (a64-movz buf +a64-x1+ 0 0)
    (a64-set-label buf l-card)
    (a64-ldr-unsigned buf +a64-x13+ +a64-sp+ 32)
    (a64-cmp-reg buf +a64-x1+ +a64-x13+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i done :bcond))
    ;; eight clean cards at once
    (a64-add-imm buf +a64-x10+ +a64-x1+ 8)
    (a64-cmp-reg buf +a64-x10+ +a64-x13+)
    (let ((i (a64-current-index buf))) (a64-bcond buf #x8 0) (a64-add-fixup buf i single :bcond)) ; HI
    (a64-add-reg buf +a64-x11+ +a64-x0+ +a64-x1+ 0 0)
    (a64-ldr-unsigned buf +a64-x10+ +a64-x11+ 0)
    (a64-load-imm64 buf +a64-x12+ #x0101010101010101)
    (a64-cmp-reg buf +a64-x10+ +a64-x12+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i single :bcond))
    (a64-add-imm buf +a64-x1+ +a64-x1+ 8)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i l-card :b))
    (a64-set-label buf single)
    (a64-add-reg buf +a64-x11+ +a64-x0+ +a64-x1+ 0 0)
    (a64-ldrb buf +a64-x10+ +a64-x11+)
    (a64-cmp-imm buf +a64-x10+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i next :bcond))
    ;; ---- a dirty card ----
    (a64-lsl-imm buf +a64-x10+ +a64-x1+ 9)
    (a64-ldr-unsigned buf +a64-x13+ +a64-sp+ 40)
    (a64-add-reg buf +a64-x10+ +a64-x13+ +a64-x10+ 0 0)      ; card start
    (a64-str-unsigned buf +a64-x10+ +a64-sp+ 0)
    (a64-add-imm buf +a64-x11+ +a64-x10+ 512)
    (a64-ldr-unsigned buf +a64-x12+ +a64-sp+ 24)
    (a64-cmp-reg buf +a64-x11+ +a64-x12+)
    (let ((i (a64-current-index buf))) (a64-bcond buf #x9 0) (a64-add-fixup buf i endok :bcond)) ; LS
    (a64-mov-reg buf +a64-x11+ +a64-x12+)
    (a64-set-label buf endok)
    (a64-str-unsigned buf +a64-x11+ +a64-sp+ 8)              ; card end (<= old_hi)
    (a64-movz buf +a64-x4+ 0 0)
    (a64-lsl-imm buf +a64-x12+ +a64-x1+ 2)
    (a64-ldr-unsigned buf +a64-x13+ +a64-sp+ 48)
    (a64-add-reg buf +a64-x12+ +a64-x13+ +a64-x12+ 0 0)
    (a64-ldr32-unsigned buf +a64-x12+ +a64-x12+ 0)
    (a64-lsl-imm buf +a64-x12+ +a64-x12+ 4)
    (a64-ldr-unsigned buf +a64-x13+ +a64-sp+ 40)
    (a64-add-reg buf +a64-x26+ +a64-x13+ +a64-x12+ 0 0)      ; covering object
    (a64-set-label buf l-obj)
    (a64-ldr-unsigned buf +a64-x9+ +a64-sp+ 8)
    (a64-cmp-reg buf +a64-x26+ +a64-x9+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i objdone :bcond))
    ;; cons?  (the object walk's test)
    (a64-sub-reg buf +a64-x11+ +a64-x26+ +a64-x27+ 0 0)
    (a64-lsr-imm buf +a64-x12+ +a64-x11+ 7) (a64-add-reg buf +a64-x12+ +a64-x7+ +a64-x12+ 0 0)
    (a64-lsr-imm buf +a64-x11+ +a64-x11+ 4)
    (a64-and-reg buf +a64-x11+ +a64-x11+ +a64-x5+)
    (a64-ldrb buf +a64-x14+ +a64-x12+)
    (a64-lslv buf +a64-x15+ +a64-x6+ +a64-x11+)
    (a64-ands-reg buf +a64-xzr+ +a64-x14+ +a64-x15+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i is-cons :bcond))
    ;; headered object: its size (the object walk's arithmetic)
    (a64-ldr-unsigned buf +a64-x13+ +a64-x26+ 0)
    (a64-lsl-imm buf +a64-x14+ +a64-x13+ 56) (a64-lsr-imm buf +a64-x14+ +a64-x14+ 56)
    (a64-lsr-imm buf +a64-x15+ +a64-x13+ 8)
    (a64-lsl-imm buf +a64-x16+ +a64-x15+ 3)
    (a64-cmp-imm buf +a64-x14+ #x11)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i u8sz :bcond))
    (a64-cmp-imm buf +a64-x14+ #x13)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i u8sz :bcond))
    (a64-cmp-imm buf +a64-x14+ #x12)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i f32sz :bcond))
    (a64-cmp-imm buf +a64-x14+ #x15)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i f32sz :bcond))
    (a64-cmp-imm buf +a64-x14+ #x17)                     ; u32 vector: 4 bytes/element
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i f32sz :bcond))
    (a64-add-imm buf +a64-x9+ +a64-x16+ 16)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i havesz :b))
    (a64-set-label buf f32sz)
    (a64-lsl-imm buf +a64-x15+ +a64-x15+ 2)
    (a64-set-label buf u8sz)
    (a64-add-imm buf +a64-x9+ +a64-x15+ 16)
    (a64-set-label buf havesz)
    (a64-add-imm buf +a64-x9+ +a64-x9+ 15) (a64-lsr-imm buf +a64-x9+ +a64-x9+ 4) (a64-lsl-imm buf +a64-x9+ +a64-x9+ 4)
    (a64-add-reg buf +a64-x24+ +a64-x26+ +a64-x9+ 0 0)       ; next object
    (dolist (st (list #x10 #x11 #x12 #x13 #x14 #x15 #x16 #x17 #x18 #x31 #x60 #x64 #x65 #x66))
      (a64-cmp-imm buf +a64-x14+ st)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i nextobj :bcond)))
    ;; slots [max(obj+16, card start), min(obj+16+count*8, card end))
    (a64-add-imm buf +a64-x23+ +a64-x26+ 16)
    (a64-ldr-unsigned buf +a64-x10+ +a64-sp+ 0)
    (a64-cmp-reg buf +a64-x23+ +a64-x10+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i lo-ok :bcond))
    (a64-mov-reg buf +a64-x23+ +a64-x10+)
    (a64-set-label buf lo-ok)
    (a64-add-imm buf +a64-x17+ +a64-x26+ 16)
    (a64-add-reg buf +a64-x17+ +a64-x17+ +a64-x16+ 0 0)
    (a64-ldr-unsigned buf +a64-x10+ +a64-sp+ 8)
    (a64-cmp-reg buf +a64-x17+ +a64-x10+)
    (let ((i (a64-current-index buf))) (a64-bcond buf #x9 0) (a64-add-fixup buf i hi-ok :bcond)) ; LS
    (a64-mov-reg buf +a64-x17+ +a64-x10+)
    (a64-set-label buf hi-ok)
    (a64-str-unsigned buf +a64-x17+ +a64-sp+ 16)
    (a64-set-label buf sloop)
    (a64-ldr-unsigned buf +a64-x10+ +a64-sp+ 16)
    (a64-cmp-reg buf +a64-x23+ +a64-x10+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i nextobj :bcond))
    (a64-card-scan-slot buf scan-word)
    (a64-add-imm buf +a64-x23+ +a64-x23+ 8)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i sloop :b))
    (a64-set-label buf nextobj)
    (a64-mov-reg buf +a64-x26+ +a64-x24+)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i l-obj :b))
    ;; a cons: 16 bytes inside one card, so it is in this card or wholly before it
    (a64-set-label buf is-cons)
    (a64-ldr-unsigned buf +a64-x10+ +a64-sp+ 0)
    (a64-cmp-reg buf +a64-x26+ +a64-x10+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i cskip :bcond))
    (a64-mov-reg buf +a64-x23+ +a64-x26+)
    (a64-card-scan-slot buf scan-word)
    (a64-add-imm buf +a64-x23+ +a64-x26+ 8)
    (a64-card-scan-slot buf scan-word)
    (a64-set-label buf cskip)
    (a64-add-imm buf +a64-x26+ +a64-x26+ 16)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i l-obj :b))
    ;; the card is clean unless a slot still points at a young object
    (a64-set-label buf objdone)
    (a64-cmp-imm buf +a64-x4+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i next :bcond))
    (a64-movz buf +a64-x10+ 1 0)
    (a64-add-reg buf +a64-x11+ +a64-x0+ +a64-x1+ 0 0)
    (a64-strb buf +a64-x10+ +a64-x11+)
    (a64-set-label buf next)
    (a64-add-imm buf +a64-x1+ +a64-x1+ 1)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i l-card :b))
    (a64-set-label buf done)
    (a64-add-imm buf +a64-sp+ +a64-sp+ 64)))

;;; ---- STAGE 3: PROMOTION AND THE MAJOR COLLECTION ----
;;; The card vector (GC-TENURE) starts with 128 bytes of META, RAW words, then
;;; the card bytes (+GC-CARD-BASE-ADDR+ points there) and the crossing table:
;;;   +0  capacity (cards)          +32 promotion failures
;;;   +8  area size (bytes)         +40 major collections done
;;;   +16 survivor mark             +48 bytes promoted
;;;   +24 major state               +56 promotion on (0/1)
;;;   +64 RESERVE: a major is due when the old area's room falls below
;;;       max(reserve, 2 x a collection's young survivors); 0 = 4 MB
;;;       (GC-GEN-RESERVE's default adds what the lock arena can bring)
;;; The vector is old, so a MAJOR moves it: #x10000D88 holds it TAGGED and is a
;;; fixed root, and the meta is found through it, never through a raw address.
;;;
;;; PROMOTION BY AGE.  A from-space object below the SURVIVOR MARK (the end of
;;; what the previous collection copied into this semispace) has survived once;
;;; surviving again, it is copied to the old space's bump pointer instead of
;;; to-space.  Registers for the whole collection: x3 = the mark (0 = promote
;;; nothing), x8 = old bump, x2 = the old area's end.  No room -> it stays young
;;; and a major is requested.
;;;
;;; PROMOTION BY LACK OF ROOM.  A stop-the-world collection copies the lock
;;; arena's live objects (up to 64 MB) into a young half after region 0's own,
;;; and a half can be smaller than that: "heap exhausted" with the old area
;;; nearly empty (test/gc-tenure-arena.lisp).  So a tenured region 0 starts a
;;; collection with HALF of the young half as to-space (x25), and what does not
;;; fit goes to the old area, whatever its age and with promotion off too
;;; (EMIT-AARCH64-YOUNG-FULL); only when the old area has no room either is the
;;; other half of the half used.  Nothing is stopped or begun again for it, and
;;; the test is the room check that every copy makes anyway.  (x86-64 compares
;;; only when all is copied, and needs a gap between the halves and a second
;;; pass: EMIT-X64-MAJOR-STEP.)
;;;
;;; THE LAYOUT.  One semispace is the old area, meta+8 bytes of it; the other
;;; holds the young pair from its start.  A major swaps the two; the area's size
;;; and the halves' stay as GC-TENURE made them.
;;;
;;; MAJOR STATE: 0 idle; 1 major requested; 4 un-tenure requested (the same
;;; collection, ending without an old space: save-image).  At entry 1 -> 7 and
;;; 4 -> 10, and phase 1 promotes EVERYTHING young (x3 = from_end).  If that runs
;;; out of room: 7 -> 3, 10 -> 6, and the next collection retries (3 -> 1,
;;; 6 -> 4).  Otherwise phase 2 (7 -> 2, 10 -> 5): the roots again, and the whole
;;; old area copied into the other semispace, now empty -- one semispace's room,
;;; the limit the collector always had.  Then 2: re-tenure there, young cut from
;;; the old area; 5: no old space at all.
(defconstant +gc-card-root-addr+ #x10000D88)

(defun a64-load-gen-meta (buf rd skip)
  "RD := the card vector's meta (its data), or branch to SKIP when there is none."
  (a64-load-real-addr buf rd (conv-real +gc-card-root-addr+))
  (a64-ldr-unsigned buf rd rd 0)
  (a64-cmp-imm buf rd 0)
  (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i skip :bcond))
  (a64-add-imm buf rd rd 7))

(defun a64-branch-unless-region-0 (buf skip)
  "Clobbers x10, x16, x17."
  (a64-load-gc-region buf +a64-x16+ +a64-x17+)
  (a64-load-real-addr buf +a64-x10+ (conv-real #x10000040))
  (a64-cmp-reg buf +a64-x16+ +a64-x10+)
  (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i skip :bcond)))

(defun a64-store-word (buf addr val-reg scratch)
  "[ADDR] := VAL-REG (raw), ADDR a low-block constant."
  (a64-load-real-addr buf scratch (conv-real addr))
  (a64-str-unsigned buf val-reg scratch 0))

(defun a64-load-word (buf rd addr)
  (a64-load-real-addr buf rd (conv-real addr))
  (a64-ldr-unsigned buf rd rd 0))

(defun a64-clip-to-gen-ceiling (buf reg base meta scratch)
  "REG := the meta's CEILING word (+72) when that lies inside (BASE, REG): the
   end of a range starting at BASE, clipped.  A ceiling of 0, or one at or below
   BASE (the staging page is not inside this range), changes nothing.  The
   ceiling is the lowest address of something region 0's span holds that is NOT
   heap -- the board's I/O staging pages at the top of the upper semispace,
   which the mutator's limit guard has always kept allocation below.  Promotion
   and a major's phase 2 copy UP TO a bound rather than behind an allocation, so
   they need the ceiling stated (GC-TENURE sets it).  SCRATCH is clobbered."
  (let ((skip (incf *mvm-label-counter*)))
    (a64-ldr-unsigned buf scratch meta 72)
    (a64-cmp-reg buf scratch base)
    (let ((i (a64-current-index buf))) (a64-bcond buf #x9 0) (a64-add-fixup buf i skip :bcond)) ; LS: 0 or <= base
    (a64-cmp-reg buf reg scratch)
    (let ((i (a64-current-index buf))) (a64-bcond buf #x9 0) (a64-add-fixup buf i skip :bcond)) ; LS
    (a64-mov-reg buf reg scratch)
    (a64-set-label buf skip)))

(defun emit-aarch64-promo-setup (buf)
  "x3 / x8 / x2 for this collection (see above); all 0 unless region 0 has a
   card table.  With one, x25 := half of the young half, the to-space that is
   used before the old area is (EMIT-AARCH64-MAJOR-CLEAR-SIZE puts it back)."
  (let ((done (incf *mvm-label-counter*)) (all (incf *mvm-label-counter*))
        (bump (incf *mvm-label-counter*)))
    (a64-movz buf +a64-x3+ 0 0)
    (a64-movz buf +a64-x8+ 0 0)
    (a64-movz buf +a64-x2+ 0 0)
    (a64-branch-unless-region-0 buf done)
    (a64-load-gen-meta buf +a64-x12+ done)
    (a64-load-word buf +a64-x13+ +gc-card-base-addr+)
    (a64-cmp-imm buf +a64-x13+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i done :bcond))
    (a64-ldr-unsigned buf +a64-x14+ +a64-x12+ 24)            ; major state
    (a64-cmp-imm buf +a64-x14+ 1)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i all :bcond))
    (a64-cmp-imm buf +a64-x14+ 4)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i all :bcond))
    (a64-ldr-unsigned buf +a64-x15+ +a64-x12+ 56)            ; promotion on?
    (a64-cmp-imm buf +a64-x15+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i bump :bcond)) ; x3 = 0
    (a64-ldr-unsigned buf +a64-x3+ +a64-x12+ 16)             ; survivor mark
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i bump :b))
    (a64-set-label buf all)                                  ; phase 1 of a major
    (a64-add-imm buf +a64-x14+ +a64-x14+ 6)
    (a64-str-unsigned buf +a64-x14+ +a64-x12+ 24)
    ;; EVERYTHING: the mark is all ones, not from_end.  A threaded stop-the-world
    ;; collection also evacuates the LOCK ARENA, which sits at the top of a
    ;; semispace -- above from_end when that is the lower one -- and phase 2
    ;; copies the old area over the whole young semispace, so anything phase 1
    ;; left young is overwritten.  Measured: majors with two live threads lost
    ;; data 3 runs of 3 (a 5000-entry list came back 454 long; a worker's
    ;; TYPE-ERROR); with no threads, or minors with threads, 0 of 6.
    (a64-emit buf #xAA3F03E3)                                ; MVN x3, xzr
    (a64-set-label buf bump)
    (a64-load-word buf +a64-x8+ +gc-old-hi-addr+)
    (a64-asr-imm buf +a64-x8+ +a64-x8+ 1)
    (a64-load-real-addr buf +a64-x13+ (conv-real +gc-card-base-addr+))
    (a64-ldr-unsigned buf +a64-x13+ +a64-x13+ 8)             ; area
    (a64-ldr-unsigned buf +a64-x15+ +a64-x12+ 8)             ; area size
    (a64-add-reg buf +a64-x2+ +a64-x13+ +a64-x15+ 0 0)
    (a64-clip-to-gen-ceiling buf +a64-x2+ +a64-x13+ +a64-x12+ +a64-x16+)
    (a64-lsr-imm buf +a64-x25+ +a64-x25+ 1)
    (a64-set-label buf done)
    ;; x17 is the ACTIVE REGION's base for the root window code that follows;
    ;; the region test above used it as scratch.
    (a64-load-gc-region buf +a64-x17+ +a64-x16+)))

(defun emit-aarch64-promo-fail (buf)
  "copy_object found no room in the old area: promote nothing more this
   collection, and ask for a major (or abort the one in phase 1).  x16/x17."
  (let ((out (incf *mvm-label-counter*)) (abort (incf *mvm-label-counter*))
        (store (incf *mvm-label-counter*)))
    (a64-movz buf +a64-x3+ 0 0)
    (a64-load-gen-meta buf +a64-x16+ out)
    (a64-ldr-unsigned buf +a64-x17+ +a64-x16+ 32)
    (a64-add-imm buf +a64-x17+ +a64-x17+ 1)
    (a64-str-unsigned buf +a64-x17+ +a64-x16+ 32)            ; failures
    (a64-ldr-unsigned buf +a64-x17+ +a64-x16+ 24)
    (a64-cmp-imm buf +a64-x17+ 7)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i abort :bcond))
    (a64-cmp-imm buf +a64-x17+ 10)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i abort :bcond))
    (a64-cmp-imm buf +a64-x17+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i out :bcond))
    (a64-movz buf +a64-x17+ 1 0)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i store :b))
    (a64-set-label buf abort)
    (a64-sub-imm buf +a64-x17+ +a64-x17+ 4)
    (a64-set-label buf store)
    (a64-str-unsigned buf +a64-x17+ +a64-x16+ 24)
    (a64-set-label buf out)))

(defun emit-aarch64-young-full (buf havesize)
  "copy_object found no room for the x15 bytes at x11 in to-space [x22, x22 +
   x25).  A tenured region 0 (x8 /= 0) has more: the old area, and when that is
   full too the rest of the young half.  Either way back to HAVESIZE, where the
   destination is chosen, with a mark that promotes everything from here on: if
   it does not fit there EMIT-AARCH64-PROMO-FAIL counts it, takes the mark away
   and asks for a major.  Falls through when there is no more room.  x16/x17."
  (let ((old-full (incf *mvm-label-counter*)) (promote (incf *mvm-label-counter*))
        (none (incf *mvm-label-counter*)))
    (a64-cmp-imm buf +a64-x8+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i none :bcond))
    (a64-add-reg buf +a64-x16+ +a64-x8+ +a64-x15+ 0 0)
    (a64-cmp-reg buf +a64-x16+ +a64-x2+)
    (let ((i (a64-current-index buf))) (a64-bcond buf #x9 0) (a64-add-fixup buf i promote :bcond)) ; LS
    (a64-set-label buf old-full)
    (a64-load-word buf +a64-x17+ (+ #x10000040 +gc-off-space-size+))
    (a64-asr-imm buf +a64-x17+ +a64-x17+ 1)
    (a64-cmp-reg buf +a64-x25+ +a64-x17+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i none :bcond))
    (a64-mov-reg buf +a64-x25+ +a64-x17+)
    (a64-set-label buf promote)
    (a64-emit buf #xAA3F03E3)                                ; MVN x3, xzr
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i havesize :b))
    (a64-set-label buf none)))

(defun emit-aarch64-cheney (buf scan-word)
  "The Cheney scan over BOTH destinations: to-space [x22, x21) and what was
   promoted this collection [old_hi at entry, x8), until neither grows.
   Cursors x0 / x1."
  (let ((l (incf *mvm-label-counter*)) (nopromo (incf *mvm-label-counter*))
        (go-on (incf *mvm-label-counter*)))
    (a64-mov-reg buf +a64-x0+ +a64-x22+)
    (a64-movz buf +a64-x1+ 0 0)
    (a64-cmp-imm buf +a64-x8+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i nopromo :bcond))
    (a64-load-word buf +a64-x1+ +gc-old-hi-addr+)
    (a64-asr-imm buf +a64-x1+ +a64-x1+ 1)
    (a64-set-label buf nopromo)
    (a64-set-label buf l)
    (a64-mov-reg buf +a64-x26+ +a64-x0+)
    (emit-aarch64-object-walk buf scan-word +a64-x21+)
    (a64-mov-reg buf +a64-x0+ +a64-x26+)
    (a64-mov-reg buf +a64-x26+ +a64-x1+)
    (emit-aarch64-object-walk buf scan-word +a64-x8+)
    (a64-mov-reg buf +a64-x1+ +a64-x26+)
    (a64-cmp-reg buf +a64-x0+ +a64-x21+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i l :bcond))
    (a64-cmp-reg buf +a64-x1+ +a64-x8+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i l :bcond))
    (a64-set-label buf go-on)))

(defun emit-aarch64-obj-size-at-x26 (buf)
  "x9 := the aligned size of the object at x26 (16 for a cons).  x10-x16."
  (let ((cons (incf *mvm-label-counter*)) (u8sz (incf *mvm-label-counter*))
        (f32sz (incf *mvm-label-counter*)) (havesz (incf *mvm-label-counter*))
        (done (incf *mvm-label-counter*)))
    (a64-sub-reg buf +a64-x11+ +a64-x26+ +a64-x27+ 0 0)
    (a64-lsr-imm buf +a64-x12+ +a64-x11+ 7) (a64-add-reg buf +a64-x12+ +a64-x7+ +a64-x12+ 0 0)
    (a64-lsr-imm buf +a64-x11+ +a64-x11+ 4)
    (a64-and-reg buf +a64-x11+ +a64-x11+ +a64-x5+)
    (a64-ldrb buf +a64-x14+ +a64-x12+)
    (a64-lslv buf +a64-x15+ +a64-x6+ +a64-x11+)
    (a64-ands-reg buf +a64-xzr+ +a64-x14+ +a64-x15+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i cons :bcond))
    (a64-ldr-unsigned buf +a64-x13+ +a64-x26+ 0)
    (a64-lsl-imm buf +a64-x14+ +a64-x13+ 56) (a64-lsr-imm buf +a64-x14+ +a64-x14+ 56)
    (a64-lsr-imm buf +a64-x15+ +a64-x13+ 8)
    (a64-lsl-imm buf +a64-x16+ +a64-x15+ 3)
    (a64-cmp-imm buf +a64-x14+ #x11)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i u8sz :bcond))
    (a64-cmp-imm buf +a64-x14+ #x13)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i u8sz :bcond))
    (a64-cmp-imm buf +a64-x14+ #x12)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i f32sz :bcond))
    (a64-cmp-imm buf +a64-x14+ #x15)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i f32sz :bcond))
    (a64-cmp-imm buf +a64-x14+ #x17)                     ; u32 vector: 4 bytes/element
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i f32sz :bcond))
    (a64-add-imm buf +a64-x9+ +a64-x16+ 16)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i havesz :b))
    (a64-set-label buf f32sz)
    (a64-lsl-imm buf +a64-x15+ +a64-x15+ 2)
    (a64-set-label buf u8sz)
    (a64-add-imm buf +a64-x9+ +a64-x15+ 16)
    (a64-set-label buf havesz)
    (a64-add-imm buf +a64-x9+ +a64-x9+ 15) (a64-lsr-imm buf +a64-x9+ +a64-x9+ 4) (a64-lsl-imm buf +a64-x9+ +a64-x9+ 4)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i done :b))
    (a64-set-label buf cons)
    (a64-movz buf +a64-x9+ 16 0)
    (a64-set-label buf done)))

(defun emit-aarch64-crossing-fill (buf dirty)
  "For the objects in [x26, x23): their crossing entries, and their cards --
   DIRTY (0) every card an object overlaps, or CLEAN (1) every card whose
   first byte one covers.  x0 cards, x1 crossing, x4 area.  x9-x16, x24."
  (let ((l (incf *mvm-label-counter*)) (done (incf *mvm-label-counter*))
        (cl (incf *mvm-label-counter*)) (cdone (incf *mvm-label-counter*))
        (kl (incf *mvm-label-counter*)) (kdone (incf *mvm-label-counter*)))
    (a64-set-label buf l)
    (a64-cmp-reg buf +a64-x26+ +a64-x23+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i done :bcond))
    (emit-aarch64-obj-size-at-x26 buf)
    (a64-add-reg buf +a64-x24+ +a64-x26+ +a64-x9+ 0 0)       ; next
    (a64-sub-reg buf +a64-x10+ +a64-x26+ +a64-x4+ 0 0)       ; offset in area
    (a64-lsr-imm buf +a64-x11+ +a64-x10+ 4)                  ; crossing value
    (a64-add-reg buf +a64-x12+ +a64-x10+ +a64-x9+ 0 0)
    (a64-sub-imm buf +a64-x12+ +a64-x12+ 1)
    (a64-lsr-imm buf +a64-x12+ +a64-x12+ 9)                  ; last card
    ;; cards
    (if dirty
        (a64-lsr-imm buf +a64-x13+ +a64-x10+ 9)              ; first overlapped
        (progn (a64-add-imm buf +a64-x13+ +a64-x10+ 511)
               (a64-lsr-imm buf +a64-x13+ +a64-x13+ 9)))     ; first covered start
    (a64-movz buf +a64-x16+ (if dirty 0 1) 0)
    (a64-set-label buf kl)
    (a64-cmp-reg buf +a64-x13+ +a64-x12+)
    (let ((i (a64-current-index buf))) (a64-bcond buf #x8 0) (a64-add-fixup buf i kdone :bcond)) ; HI
    (a64-add-reg buf +a64-x14+ +a64-x0+ +a64-x13+ 0 0)
    (a64-strb buf +a64-x16+ +a64-x14+)
    (a64-add-imm buf +a64-x13+ +a64-x13+ 1)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i kl :b))
    (a64-set-label buf kdone)
    ;; crossing: every card whose first byte this object covers
    (a64-add-imm buf +a64-x13+ +a64-x10+ 511)
    (a64-lsr-imm buf +a64-x13+ +a64-x13+ 9)
    (a64-set-label buf cl)
    (a64-cmp-reg buf +a64-x13+ +a64-x12+)
    (let ((i (a64-current-index buf))) (a64-bcond buf #x8 0) (a64-add-fixup buf i cdone :bcond)) ; HI
    (a64-lsl-imm buf +a64-x14+ +a64-x13+ 2)
    (a64-add-reg buf +a64-x14+ +a64-x1+ +a64-x14+ 0 0)
    (a64-str32-unsigned buf +a64-x11+ +a64-x14+ 0)
    (a64-add-imm buf +a64-x13+ +a64-x13+ 1)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i cl :b))
    (a64-set-label buf cdone)
    (a64-mov-reg buf +a64-x26+ +a64-x24+)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i l :b))
    (a64-set-label buf done)))

(defun a64-load-card-words (buf)
  "x0 := card bytes, x4 := area, x1 := crossing (from +GC-CARD-BASE-ADDR+)."
  (a64-load-real-addr buf +a64-x13+ (conv-real +gc-card-base-addr+))
  (a64-ldr-unsigned buf +a64-x0+ +a64-x13+ 0)
  (a64-ldr-unsigned buf +a64-x4+ +a64-x13+ 8)
  (a64-ldr-unsigned buf +a64-x1+ +a64-x13+ 24))

(defun emit-aarch64-promo-finish (buf)
  "After a collection that could promote (x8 /= 0): the promoted objects
   [old_hi at entry, x8) get crossing entries and DIRTY cards (they were
   scanned, but whether they still point at young objects is the next
   collection's question), old_hi := x8, the survivor mark := x21, and a major
   is requested when the old area's room is below max(reserve, 2 x this
   collection's young survivors) -- with promotion off, only if something was
   promoted for lack of room."
  (let ((skip (incf *mvm-label-counter*)) (nomajor (incf *mvm-label-counter*))
        (big (incf *mvm-label-counter*)))
    (a64-cmp-imm buf +a64-x8+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i skip :bcond))
    (a64-load-card-words buf)
    (a64-load-word buf +a64-x26+ +gc-old-hi-addr+)
    (a64-asr-imm buf +a64-x26+ +a64-x26+ 1)
    (a64-sub-reg buf +a64-x17+ +a64-x8+ +a64-x26+ 0 0)       ; bytes promoted
    (a64-mov-reg buf +a64-x23+ +a64-x8+)
    (emit-aarch64-crossing-fill buf t)
    (a64-lsl-imm buf +a64-x12+ +a64-x8+ 1)
    (a64-store-word buf +gc-old-hi-addr+ +a64-x12+ +a64-x13+)
    (a64-load-gen-meta buf +a64-x12+ skip)
    (a64-ldr-unsigned buf +a64-x13+ +a64-x12+ 48)
    (a64-add-reg buf +a64-x13+ +a64-x13+ +a64-x17+ 0 0)
    (a64-str-unsigned buf +a64-x13+ +a64-x12+ 48)
    (a64-str-unsigned buf +a64-x21+ +a64-x12+ 16)            ; survivor mark
    (a64-ldr-unsigned buf +a64-x13+ +a64-x12+ 24)
    (a64-cmp-imm buf +a64-x13+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i nomajor :bcond))
    (a64-ldr-unsigned buf +a64-x13+ +a64-x12+ 56)            ; promotion on, or any done?
    (a64-orr-reg buf +a64-x13+ +a64-x13+ +a64-x17+)
    (a64-cmp-imm buf +a64-x13+ 0)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i nomajor :bcond))
    (a64-sub-reg buf +a64-x14+ +a64-x21+ +a64-x22+ 0 0)
    (a64-lsl-imm buf +a64-x14+ +a64-x14+ 1)                  ; 2 x survivors
    (a64-ldr-unsigned buf +a64-x15+ +a64-x12+ 64)            ; reserve
    (let ((have (incf *mvm-label-counter*)))
      (a64-cmp-imm buf +a64-x15+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i have :bcond))
      (a64-load-imm64 buf +a64-x15+ #x400000)
      (a64-set-label buf have))
    (a64-cmp-reg buf +a64-x14+ +a64-x15+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i big :bcond))
    (a64-mov-reg buf +a64-x14+ +a64-x15+)
    (a64-set-label buf big)
    (a64-sub-reg buf +a64-x15+ +a64-x2+ +a64-x8+ 0 0)        ; room
    (a64-cmp-reg buf +a64-x15+ +a64-x14+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i nomajor :bcond))
    (a64-movz buf +a64-x13+ 1 0)
    (a64-str-unsigned buf +a64-x13+ +a64-x12+ 24)
    (a64-set-label buf nomajor)
    (a64-set-label buf skip)))

(defun emit-aarch64-major-clear-size (buf)
  "x25 := the from-space's size, for the bitmap clear and what follows.  In phase
   2 that is the whole old area; else a young half, of which
   EMIT-AARCH64-PROMO-SETUP left x25 a half."
  (let ((skip (incf *mvm-label-counter*)) (yes (incf *mvm-label-counter*)))
    ;; without a card table x25 was never changed
    (a64-branch-unless-region-0 buf skip)
    (a64-load-gen-meta buf +a64-x12+ skip)
    (a64-load-word buf +a64-x25+ (+ #x10000040 +gc-off-space-size+))
    (a64-asr-imm buf +a64-x25+ +a64-x25+ 1)
    (a64-ldr-unsigned buf +a64-x13+ +a64-x12+ 24)
    (a64-cmp-imm buf +a64-x13+ 2)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i yes :bcond))
    (a64-cmp-imm buf +a64-x13+ 5)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i skip :bcond))
    (a64-set-label buf yes)
    (a64-ldr-unsigned buf +a64-x25+ +a64-x12+ 8)
    (a64-set-label buf skip)))

(defun emit-aarch64-major-step (buf reenter)
  "End of a region-0 collection: advance the major state (see above).
   Phase 1 done -> set up phase 2 and run the collection again from REENTER.
   Phase 2 done -> re-tenure (or un-tenure) and set the young pair."
  (let ((skip (incf *mvm-label-counter*)) (retry (incf *mvm-label-counter*))
        (ph2 (incf *mvm-label-counter*)) (fin (incf *mvm-label-counter*))
        (finun (incf *mvm-label-counter*)) (ylo (incf *mvm-label-counter*)))
    (a64-branch-unless-region-0 buf skip)
    (a64-load-gen-meta buf +a64-x12+ skip)
    (a64-ldr-unsigned buf +a64-x13+ +a64-x12+ 24)
    (dolist (c (list (cons 3 retry) (cons 6 retry) (cons 7 ph2) (cons 10 ph2)
                     (cons 2 fin) (cons 5 finun)))
      (a64-cmp-imm buf +a64-x13+ (car c))
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i (cdr c) :bcond)))
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i skip :b))
    (a64-set-label buf retry)
    (a64-sub-imm buf +a64-x13+ +a64-x13+ 2)
    (a64-str-unsigned buf +a64-x13+ +a64-x12+ 24)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i skip :b))
    ;; ---- phase 2: from = the old area, to = the other semispace, whole ----
    (a64-set-label buf ph2)
    ;; It must FIT: the old space (all of it may be live) into the other
    ;; semispace; it does unless a ceiling is in the way.  Running out of room
    ;; halfway through a copy cannot be undone, so a major that might not fit is
    ;; not started: state 0, one more failure.
    (a64-load-word buf +a64-x10+ +gc-old-hi-addr+)
    (a64-asr-imm buf +a64-x10+ +a64-x10+ 1)
    (a64-load-real-addr buf +a64-x11+ (conv-real +gc-card-base-addr+))
    (a64-ldr-unsigned buf +a64-x11+ +a64-x11+ 8)
    (a64-sub-reg buf +a64-x10+ +a64-x10+ +a64-x11+ 0 0)       ; old bytes
    ;; room = min(Ylo + the area's size, ceiling) - Ylo, Ylo = min(x19, x22)
    (let ((lo (incf *mvm-label-counter*)))
      (a64-mov-reg buf +a64-x15+ +a64-x19+)
      (a64-cmp-reg buf +a64-x22+ +a64-x19+)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i lo :bcond))
      (a64-mov-reg buf +a64-x15+ +a64-x22+)
      (a64-set-label buf lo))
    (a64-ldr-unsigned buf +a64-x11+ +a64-x12+ 8)
    (a64-add-reg buf +a64-x11+ +a64-x11+ +a64-x15+ 0 0)
    (a64-clip-to-gen-ceiling buf +a64-x11+ +a64-x15+ +a64-x12+ +a64-x16+)
    (a64-sub-reg buf +a64-x11+ +a64-x11+ +a64-x15+ 0 0)
    (a64-cmp-reg buf +a64-x10+ +a64-x11+)
    (let ((fits (incf *mvm-label-counter*)))
      (let ((i (a64-current-index buf))) (a64-bcond buf #x9 0) (a64-add-fixup buf i fits :bcond)) ; LS
      (a64-str-unsigned buf +a64-xzr+ +a64-x12+ 24)
      (a64-ldr-unsigned buf +a64-x13+ +a64-x12+ 32)
      (a64-add-imm buf +a64-x13+ +a64-x13+ 1)
      (a64-str-unsigned buf +a64-x13+ +a64-x12+ 32)
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i skip :b))
      (a64-set-label buf fits))
    (a64-sub-imm buf +a64-x13+ +a64-x13+ 5)
    (a64-str-unsigned buf +a64-x13+ +a64-x12+ 24)
    (a64-mov-reg buf +a64-x14+ +a64-x19+)                    ; Ylo = min(x19, x22)
    (a64-cmp-reg buf +a64-x22+ +a64-x19+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i ylo :bcond))
    (a64-mov-reg buf +a64-x14+ +a64-x22+)
    (a64-set-label buf ylo)
    (a64-load-real-addr buf +a64-x13+ (conv-real +gc-card-base-addr+))
    (a64-ldr-unsigned buf +a64-x19+ +a64-x13+ 8)             ; from = area
    (a64-ldr-unsigned buf +a64-x10+ +a64-x12+ 8)
    (a64-add-reg buf +a64-x20+ +a64-x19+ +a64-x10+ 0 0)      ; area end
    (a64-mov-reg buf +a64-x22+ +a64-x14+)
    (a64-mov-reg buf +a64-x21+ +a64-x14+)
    (a64-mov-reg buf +a64-x25+ +a64-x10+)                    ; to-space: as big
    (a64-str-unsigned buf +a64-xzr+ +a64-x13+ 0)             ; cards off
    (a64-store-word buf +gc-old-hi-addr+ +a64-xzr+ +a64-x13+) ; no old walk
    (a64-movz buf +a64-x3+ 0 0)
    (a64-movz buf +a64-x8+ 0 0)
    (a64-movz buf +a64-x2+ 0 0)
    (a64-load-gc-region buf +a64-x17+ +a64-x16+)            ; x17: the region, as at entry
    (a64-ldr-unsigned buf +a64-x23+ +a64-x17+ +gc-off-stack-base+)
    (a64-asr-imm buf +a64-x23+ +a64-x23+ 1)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i reenter :b))
    ;; ---- phase 2 done, MAJOR: [x22, x21) is the new old space ----
    (a64-set-label buf fin)
    (a64-load-real-addr buf +a64-x16+ (conv-real #x10000040))
    (a64-ldr-unsigned buf +a64-x11+ +a64-x16+ +gc-off-space-size+)
    (a64-asr-imm buf +a64-x11+ +a64-x11+ 1)                  ; a young half's size
    (a64-ldr-unsigned buf +a64-x10+ +a64-x12+ 8)             ; the area's
    (a64-str-unsigned buf +a64-x19+ +a64-x12+ 16)            ; mark: nothing young
    (a64-str-unsigned buf +a64-xzr+ +a64-x12+ 24)
    (a64-ldr-unsigned buf +a64-x13+ +a64-x12+ 40)
    (a64-add-imm buf +a64-x13+ +a64-x13+ 1)
    (a64-str-unsigned buf +a64-x13+ +a64-x12+ 40)            ; majors
    (a64-add-imm buf +a64-x0+ +a64-x12+ 128)                 ; card bytes
    (a64-ldr-unsigned buf +a64-x13+ +a64-x12+ 0)
    (a64-add-reg buf +a64-x1+ +a64-x0+ +a64-x13+ 0 0)        ; crossing
    (a64-mov-reg buf +a64-x4+ +a64-x22+)                     ; area
    (a64-load-real-addr buf +a64-x13+ (conv-real +gc-card-base-addr+))
    (a64-str-unsigned buf +a64-x22+ +a64-x13+ 8)
    (a64-lsr-imm buf +a64-x14+ +a64-x10+ 9)
    (a64-str-unsigned buf +a64-x14+ +a64-x13+ 16)
    (a64-str-unsigned buf +a64-x1+ +a64-x13+ 24)
    (a64-lsl-imm buf +a64-x14+ +a64-x22+ 1)
    (a64-store-word buf +gc-old-lo-addr+ +a64-x14+ +a64-x13+)
    (a64-lsl-imm buf +a64-x14+ +a64-x21+ 1)
    (a64-store-word buf +gc-old-hi-addr+ +a64-x14+ +a64-x13+)
    (a64-mov-reg buf +a64-x2+ +a64-x11+)                     ; keep the half
    (a64-mov-reg buf +a64-x26+ +a64-x22+)
    (a64-mov-reg buf +a64-x23+ +a64-x21+)
    ;; CLEAN, unless a lock arena is live and this collection did NOT evacuate
    ;; it (the runtime lock was held): old slots still name arena objects, and
    ;; the next evacuating collection must visit them (translate-x64's
    ;; EMIT-X64-MAJOR-STEP has the chain).  x9/x10 scratch.
    (if (not *a64-tls-window*)
        (emit-aarch64-crossing-fill buf nil)
        (let ((clean (incf *mvm-label-counter*)) (filled (incf *mvm-label-counter*)))
          (a64-load-real-addr buf +a64-x9+ (conv-real #x10000D98))
          (a64-ldr-unsigned buf +a64-x9+ +a64-x9+ 0)
          (a64-cmp-imm buf +a64-x9+ 0)
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i clean :bcond))
          (a64-load-real-addr buf +a64-x9+ (conv-real #x10000DA8))
          (a64-ldr-unsigned buf +a64-x9+ +a64-x9+ 0)
          (a64-cmp-imm buf +a64-x9+ 0)
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i clean :bcond))
          (a64-add-imm-lsl12 buf +a64-x9+ +a64-x9+ #x13)
          (a64-ldr-unsigned buf +a64-x10+ +a64-x9+ #x88)
          (a64-cmp-imm buf +a64-x10+ 0)
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i clean :bcond))
          (emit-aarch64-crossing-fill buf t)
          (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i filled :b))
          (a64-set-label buf clean)
          (emit-aarch64-crossing-fill buf nil)
          (a64-set-label buf filled)))
    (a64-store-word buf +gc-card-base-addr+ +a64-x0+ +a64-x13+) ; cards on
    (a64-mov-reg buf +a64-x22+ +a64-x19+)                    ; young from = old area
    (a64-add-reg buf +a64-x19+ +a64-x19+ +a64-x2+ 0 0)       ; young to
    (a64-mov-reg buf +a64-x25+ +a64-x2+)
    (a64-mov-reg buf +a64-x21+ +a64-x22+)
    (a64-movz buf +a64-x2+ 0 0)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i skip :b))
    ;; ---- phase 2 done, UN-TENURE: one ordinary semispace pair again ----
    (a64-set-label buf finun)
    (a64-str-unsigned buf +a64-xzr+ +a64-x12+ 24)
    (a64-store-word buf +gc-old-lo-addr+ +a64-xzr+ +a64-x13+)
    (a64-store-word buf +gc-old-hi-addr+ +a64-xzr+ +a64-x13+)
    (a64-store-word buf +gc-card-base-addr+ +a64-xzr+ +a64-x13+)
    (a64-store-word buf +gc-card-root-addr+ +a64-xzr+ +a64-x13+)
    (a64-load-real-addr buf +a64-x16+ (conv-real #x10000040))
    (a64-ldr-unsigned buf +a64-x25+ +a64-x12+ 8)             ; size = the area's
    (a64-lsl-imm buf +a64-x14+ +a64-x25+ 1)
    (a64-str-unsigned buf +a64-x14+ +a64-x16+ +gc-off-space-size+)
    (a64-set-label buf skip)))

(defun emit-aarch64-tenure (buf)
  "Region 0 only, when a TENURE REQUEST is pending and names the from-space
   this collection is reclaiming (x19) -- a request computed before some other
   collection flipped the semispaces is stale and ignored, GC-TENURE retries.
   The survivors just copied, [to_start x22, free x21), become the old space;
   region 0 continues with the requested young pair, which GC-TENURE carved
   out of the semispace this collection just reclaimed (its bitmaps already
   cleared above).  Done HERE, not from Lisp, so the new frontier reaches every
   other region-0 thread through the STW release like any collection's."
  (let ((no (incf *mvm-label-counter*)))
    (a64-load-gc-region buf +a64-x16+ +a64-x17+)
    (a64-load-real-addr buf +a64-x10+ (conv-real #x10000040))
    (a64-cmp-reg buf +a64-x16+ +a64-x10+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i no :bcond))
    (a64-load-real-addr buf +a64-x16+ (conv-real +gc-tenure-req-addr+))
    (a64-ldr-unsigned buf +a64-x9+ +a64-x16+ 0)
    (a64-asr-imm buf +a64-x9+ +a64-x9+ 1)              ; x9 = young from
    (a64-cmp-reg buf +a64-x9+ +a64-x19+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i no :bcond))
    (a64-ldr-unsigned buf +a64-x10+ +a64-x16+ 8)
    (a64-asr-imm buf +a64-x10+ +a64-x10+ 1)            ; x10 = young to
    (a64-ldr-unsigned buf +a64-x11+ +a64-x16+ 16)
    (a64-asr-imm buf +a64-x11+ +a64-x11+ 1)            ; x11 = young size
    (a64-str-unsigned buf +a64-xzr+ +a64-x16+ 0)       ; request taken
    ;; the SIZE field: the swap writes from and to but never the size (an
    ;; ordinary collection does not change it).  Left at the old size, the
    ;; next collection's from_end reached over the old space and copied it.
    (a64-load-real-addr buf +a64-x16+ (conv-real #x10000040))
    (a64-lsl-imm buf +a64-x12+ +a64-x11+ 1)
    (a64-str-unsigned buf +a64-x12+ +a64-x16+ +gc-off-space-size+)
    (a64-load-real-addr buf +a64-x16+ (conv-real +gc-old-lo-addr+))
    (a64-lsl-imm buf +a64-x12+ +a64-x22+ 1)
    (a64-str-unsigned buf +a64-x12+ +a64-x16+ 0)
    (a64-load-real-addr buf +a64-x16+ (conv-real +gc-old-hi-addr+))
    (a64-lsl-imm buf +a64-x12+ +a64-x21+ 1)
    (a64-str-unsigned buf +a64-x12+ +a64-x16+ 0)
    ;; the swap below writes from := x22, to := x19, and builds the limit from
    ;; x22 + x25; the mutator's frontier is x21.
    (a64-mov-reg buf +a64-x22+ +a64-x9+)
    (a64-mov-reg buf +a64-x19+ +a64-x10+)
    (a64-mov-reg buf +a64-x25+ +a64-x11+)
    (a64-mov-reg buf +a64-x21+ +a64-x9+)
    (a64-set-label buf no)))

(defun emit-aarch64-stw-release (buf)
  "End of a collection: a STW collector clears the stop flag (released);
   the frame goes either way."
  (when *a64-tls-window*
    (let ((skip (incf *mvm-label-counter*)))
      (a64-ldr-unsigned buf +a64-x10+ +a64-sp+ 16)
      (a64-cmp-imm buf +a64-x10+ 1)                   ; 0 none, 2 sibling (bare)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i skip :bcond))
      (emit-aarch64-stw-evac-finish buf)
      ;; Region 0's new frontier and limit, for a thread whose x24/x25 were in
      ;; it while another thread collected (EMIT-AARCH64-STW-REFRESH).
      (a64-load-real-addr buf +a64-x11+ (conv-real #x10000040))
      (a64-lsl-imm buf +a64-x12+ +a64-x24+ 1)
      (a64-str-unsigned buf +a64-x12+ +a64-x11+ +gc-off-saved-alloc+)
      (a64-lsl-imm buf +a64-x12+ +a64-x25+ 1)
      (a64-str-unsigned buf +a64-x12+ +a64-x11+ +gc-off-saved-limit+)
      ;; The collector's own x24 IS the new frontier: nothing to reload.
      (when *aarch64-linux-mode*
        (a64-r0-count-snapshot buf +a64-x12+ +a64-x11+ +a64-x10+))
      (a64-load-real-addr buf +a64-x11+ (conv-real +a64-stw-flag-addr+))
      (a64-dmb buf #xB)
      (a64-str-unsigned buf +a64-xzr+ +a64-x11+ 0)
      (when *aarch64-linux-mode*
        ;; Wake every waiter if any may be asleep (THE WAITS SLEEP): the flag
        ;; store, a full barrier, the waiter count.  x0-x3/x8 saved.
        (let ((nowake (incf *mvm-label-counter*)))
          (a64-dmb buf #xB)
          (a64-ldr-unsigned buf +a64-x12+ +a64-sp+ 0)                ; table (before the pushes)
          (a64-add-imm buf +a64-x12+ +a64-x12+ +a64-stw-rsleep-off+)
          (a64-stp-pre buf +a64-x0+ +a64-x1+ +a64-sp+ -16)
          (a64-stp-pre buf +a64-x2+ +a64-x3+ +a64-sp+ -16)
          (a64-stp-pre buf +a64-x8+ +a64-x9+ +a64-sp+ -16)
          (a64-ldr-unsigned buf +a64-x10+ +a64-x12+ 0)               ; waiters?
          (a64-cmp-imm buf +a64-x10+ 0)
          (a64-stw-bc buf +cc-eq+ nowake)
          (a64-mov-reg buf +a64-x0+ +a64-x11+)
          (a64-load-imm64 buf +a64-x2+ #x7FFFFFFF)
          (a64-stw-futex buf 129 nil)                                ; FUTEX_WAKE_PRIVATE, all
          (a64-set-label buf nowake))
        (a64-ldp-post buf +a64-x8+ +a64-x9+ +a64-sp+ 16)
        (a64-ldp-post buf +a64-x2+ +a64-x3+ +a64-sp+ 16)
        (a64-ldp-post buf +a64-x0+ +a64-x1+ +a64-sp+ 16))
      (a64-set-label buf skip)
      (a64-add-imm buf +a64-sp+ +a64-sp+ +a64-stw-frame+))))

(defun emit-aarch64-object-walk (buf scan-word bound)
  "Walk objects from the cursor x26 up to the register BOUND, type-aware,
   calling SCAN-WORD on every pointer-bearing slot (see the Cheney scan in
   EMIT-AARCH64-NATIVE-GC-TRAMPOLINE, which is this with BOUND = x21, the
   growing free pointer).  x23/x24/x26 are the loop state.  BOUND is x21, or
   (:SP OFF) for a fixed end kept in the frame — every scratch register is
   scan_word's or copy_object's."
  (let ((cloop (incf *mvm-label-counter*))
        (cdone (incf *mvm-label-counter*))
        (is-cons (incf *mvm-label-counter*))
        (leafskip (incf *mvm-label-counter*))
        (u8sz2 (incf *mvm-label-counter*))
        (f32sz2 (incf *mvm-label-counter*))
        (haveslots (incf *mvm-label-counter*))
        (sloop (incf *mvm-label-counter*))
        (sdone2 (incf *mvm-label-counter*)))
    (a64-set-label buf cloop)
    (if (integerp bound)
        (a64-cmp-reg buf +a64-x26+ bound)             ; cursor >= bound → done
        (progn                                        ; (:sp OFF): a fixed end
          (a64-ldr-unsigned buf +a64-x9+ +a64-sp+ (cadr bound))
          (a64-cmp-reg buf +a64-x26+ +a64-x9+)))
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i cdone :bcond))
    ;; cons-kind check for cursor: conskind base @0x10000E40 (<<1)
    (a64-mov-reg buf +a64-x10+ +a64-x7+)
    (a64-sub-reg buf +a64-x11+ +a64-x26+ +a64-x27+ 0 0)  ; cursor - page_base
    (a64-lsr-imm buf +a64-x12+ +a64-x11+ 7) (a64-add-reg buf +a64-x12+ +a64-x10+ +a64-x12+ 0 0) ; byte addr
    (a64-lsr-imm buf +a64-x11+ +a64-x11+ 4)              ; granule
    (a64-and-reg buf +a64-x11+ +a64-x11+ +a64-x5+) ; bit idx
    (a64-ldrb buf +a64-x14+ +a64-x12+)
    (a64-lslv buf +a64-x15+ +a64-x6+ +a64-x11+)  ; mask
    (a64-ands-reg buf +a64-xzr+ +a64-x14+ +a64-x15+)     ; TST
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i is-cons :bcond)) ; set → cons
    ;; headered object
    (a64-ldr-unsigned buf +a64-x13+ +a64-x26+ 0)         ; x13 = header
    (a64-lsl-imm buf +a64-x14+ +a64-x13+ 56) (a64-lsr-imm buf +a64-x14+ +a64-x14+ 56) ; x14 = subtag
    (a64-lsr-imm buf +a64-x15+ +a64-x13+ 8)              ; x15 = count
    (a64-lsl-imm buf +a64-x16+ +a64-x15+ 3)              ; x16 = count*8
    (a64-add-imm buf +a64-x23+ +a64-x26+ 16)             ; x23 = slot cursor (obj+16)
    (a64-cmp-imm buf +a64-x14+ #x11)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i u8sz2 :bcond))
    (a64-cmp-imm buf +a64-x14+ #x13)                     ; narrow string: bytes too
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i u8sz2 :bcond))
    (a64-cmp-imm buf +a64-x14+ #x12)                     ; f32-vector: 4 bytes/lane
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i f32sz2 :bcond))
    (a64-cmp-imm buf +a64-x14+ #x15)                     ; 32-bit string: 4 bytes/char
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i f32sz2 :bcond))
    (a64-cmp-imm buf +a64-x14+ #x17)                     ; u32 vector: 4 bytes/element
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i f32sz2 :bcond))
    (a64-add-imm buf +a64-x9+ +a64-x16+ 16)              ; general: count*8+16
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i haveslots :b))
    (a64-set-label buf f32sz2)
    (a64-lsl-imm buf +a64-x15+ +a64-x15+ 2)              ; count*4
    (a64-set-label buf u8sz2)
    (a64-add-imm buf +a64-x9+ +a64-x15+ 16)              ; u8: 16+count(bytes)
    (a64-set-label buf haveslots)
    (a64-add-imm buf +a64-x9+ +a64-x9+ 15) (a64-lsr-imm buf +a64-x9+ +a64-x9+ 4) (a64-lsl-imm buf +a64-x9+ +a64-x9+ 4) ; align16
    (a64-add-reg buf +a64-x24+ +a64-x26+ +a64-x9+ 0 0)   ; x24 = next object pos (preserved)
    (a64-add-reg buf +a64-x26+ +a64-x23+ +a64-x16+ 0 0)  ; x26 = slot_end = obj+16+count*8
    ;; NOT #x30: a BIG bignum is a 2-slot #x30 whose slot 1 POINTS AT its limb
    ;; array (cl-eval.lisp %MAKE-BB, sentinel -1 in slot 0); skipped as a leaf,
    ;; that array was never forwarded and the bignum read garbage once its
    ;; from-space was reused -- natrium's *P25519* after a tarball install on the
    ;; Pi (INTEGER-LENGTH never returned).  A small bignum's two slots are tagged
    ;; fixnums, safe to scan.  x64 made the same fix in 9d0790c.
    (dolist (st (list #x10 #x11 #x12 #x13 #x14 #x15 #x16 #x17 #x18 #x31 #x60 #x64 #x65 #x66))
      (a64-cmp-imm buf +a64-x14+ st)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i leafskip :bcond)))
    ;; pointer-bearing: scan slots [x23 .. slot_end=x26)
    (a64-set-label buf sloop)
    (a64-cmp-reg buf +a64-x23+ +a64-x26+)
    (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i sdone2 :bcond))
    ;; Only a word tagged 1 or 9 -- (word & 7) = 1 -- can be a pointer; anything else
    ;; (fixnums, characters, raw data) is decided here, not in a BL/RET to scan_word
    ;; per word, which was most of a collection: 16 ns a fixnum slot on a Pi Zero.
    (let ((skip (incf *mvm-label-counter*)))
      (a64-ldr-unsigned buf +a64-x10+ +a64-x23+ 0)
      (a64-and-reg buf +a64-x11+ +a64-x10+ +a64-x5+)
      (a64-cmp-imm buf +a64-x11+ 1)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i skip :bcond))
      (a64-mov-reg buf +a64-x9+ +a64-x23+)
      (let ((i (a64-current-index buf))) (a64-bl buf 0) (a64-add-fixup buf i scan-word :bl))
      (a64-set-label buf skip))
    (a64-add-imm buf +a64-x23+ +a64-x23+ 8)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i sloop :b))
    (a64-set-label buf sdone2)
    (a64-set-label buf leafskip)
    (a64-mov-reg buf +a64-x26+ +a64-x24+)                ; advance to next object
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i cloop :b))
    ;; cons: scan car @cursor, cdr @cursor+8
    (a64-set-label buf is-cons)
    (dolist (off '(0 8))                                 ; car, cdr: the same inline tag test
      (let ((skip (incf *mvm-label-counter*)))
        (a64-ldr-unsigned buf +a64-x10+ +a64-x26+ off)
        (a64-and-reg buf +a64-x11+ +a64-x10+ +a64-x5+)
        (a64-cmp-imm buf +a64-x11+ 1)
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i skip :bcond))
        (a64-add-imm buf +a64-x9+ +a64-x26+ off)
        (let ((i (a64-current-index buf))) (a64-bl buf 0) (a64-add-fixup buf i scan-word :bl))
        (a64-set-label buf skip)))
    (a64-add-imm buf +a64-x26+ +a64-x26+ 16)
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i cloop :b))
    (a64-set-label buf cdone)))

(defun emit-aarch64-native-gc-trampoline (buf)
  "Native Cheney copying collector.  Layout: label → B main → [scan_word] →
   [copy_object] → main.  GC registers (all mutator regs saved in a 240B frame):
     x19=from_start x20=from_end x21=free_ptr x22=to_start x23=stack_base
     x25=space_size x26=loop_var x27=page_base x28=obj_bitmap_base ; x9..x17=scratch
   All GC metadata (0x40..0x58) + bitmap config (0xE00/0xE18) are stored value<<1,
   so LOAD+ASR#1 recovers raw and STORE writes <<1.  x24/x25 (mutator VA/VL) are
   set to the new alloc-ptr / limit at exit; all other regs restored."
  (a64-set-label buf *aarch64-gc-trampoline-label*)
  (let ((scan-word (incf *mvm-label-counter*))
        (copy-obj  (incf *mvm-label-counter*))
        (main      (incf *mvm-label-counter*))
        (park      (incf *mvm-label-counter*))
        (reenter   (incf *mvm-label-counter*))
        (early-return (incf *mvm-label-counter*))
        (co-full (incf *mvm-label-counter*))
        (young-full (incf *mvm-label-counter*)))
    ;; entry: jump over the subroutines to main
    (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i main :b))

    (a64-tramp-mark 1)
    ;; ============ SUBROUTINE scan_word (x9 = ADDRESS of word) ============
    (a64-set-label buf scan-word)
    (a64-ldr-unsigned buf +a64-x10+ +a64-x9+ 0)       ; x10 = value
    (a64-lsr-imm buf +a64-x12+ +a64-x10+ 4)
    (a64-lsl-imm buf +a64-x12+ +a64-x12+ 4)            ; x12 = raw = val & ~15
    (a64-sub-reg buf +a64-x11+ +a64-x10+ +a64-x12+ 0 0) ; x11 = tag = val - raw
    (let ((maybe (incf *mvm-label-counter*))
          (sret  (incf *mvm-label-counter*)))
      (a64-cmp-imm buf +a64-x11+ 1)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i maybe :bcond))
      (a64-cmp-imm buf +a64-x11+ 9)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i maybe :bcond))
      (a64-ret buf)                                    ; not a pointer
      (a64-set-label buf maybe)
      ;; in from-space?  from_start(x19) <= raw(x12) < from_end(x20) — or,
      ;; during a stop-the-world collection that EVACUATES THE LOCK ARENA, in
      ;; [arena lo, arena hi) (thread table +0x80/+0x88; see
      ;; EMIT-AARCH64-STW-EVAC-BEGIN).
      (let ((arena (incf *mvm-label-counter*))
            (validate (incf *mvm-label-counter*)))
        (a64-cmp-reg buf +a64-x12+ +a64-x19+)
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i (if *a64-tls-window* arena sret) :bcond)) ; raw<from_start
        (a64-cmp-reg buf +a64-x12+ +a64-x20+)
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i (if *a64-tls-window* arena sret) :bcond)) ; raw>=from_end
        (when *a64-tls-window*
          (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i validate :b))
          (a64-set-label buf arena)
          (a64-load-real-addr buf +a64-x13+ (conv-real +a64-stw-flag-addr+))
          (a64-ldr-unsigned buf +a64-x13+ +a64-x13+ 0)
          (a64-cmp-imm buf +a64-x13+ 0)
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i sret :bcond))
          (a64-load-real-addr buf +a64-x13+ (conv-real #x10000DA8))
          (a64-ldr-unsigned buf +a64-x13+ +a64-x13+ 0)
          (a64-add-imm-lsl12 buf +a64-x13+ +a64-x13+ #x13)
          (a64-ldr-unsigned buf +a64-x14+ +a64-x13+ #x80)
          (a64-ldr-unsigned buf +a64-x15+ +a64-x13+ #x88)
          (a64-cmp-reg buf +a64-x12+ +a64-x14+)
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i sret :bcond))
          (a64-cmp-reg buf +a64-x12+ +a64-x15+)
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i sret :bcond)))
        (a64-set-label buf validate))
      ;; object-start bitmap validate: gran=(raw-page)>>4 ; byte=objbmp+gran>>3 ; bit=gran&7
      (a64-sub-reg buf +a64-x13+ +a64-x12+ +a64-x27+ 0 0)
      (a64-lsr-imm buf +a64-x14+ +a64-x13+ 7)
      (a64-add-reg buf +a64-x14+ +a64-x28+ +a64-x14+ 0 0)  ; byte addr
      (a64-lsr-imm buf +a64-x13+ +a64-x13+ 4)              ; granule
      (a64-and-reg buf +a64-x13+ +a64-x13+ +a64-x5+) ; bit idx
      (a64-ldrb buf +a64-x15+ +a64-x14+)
      (a64-lslv buf +a64-x16+ +a64-x6+ +a64-x13+)    ; mask=1<<bit
      (a64-ands-reg buf +a64-xzr+ +a64-x15+ +a64-x16+)     ; TST byte & mask
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i sret :bcond)) ; obj-start bit clear → skip
      ;; ---- CONS-KIND cross-check (x64-parity: emit-mcgc-cons-kind-or-jump) ----
      ;; A tag-9 (object) candidate whose target is a CONS (cons-kind bit SET), or a
      ;; tag-1 (cons) candidate whose target is NOT a cons (cons-kind CLEAR), is a
      ;; conservative FALSE POSITIVE (raw/unboxed data in a pointer-bearing object —
      ;; e.g. a stored hash in a hash-table backing array — that merely aliases a
      ;; live object start).  REJECT it (don't copy).  Without this, a tag-9 value
      ;; aliasing a cons is copied via copy_object's OBJECT path → the cons's CAR is
      ;; read as a header → astronomical count → the copy loop runs off the mapped
      ;; heap → SIGSEGV (WS4-AA64 #160 root cause).  conskind base @0x10000E40 (<<1);
      ;; scratch x13..x17; preserves x9(word-addr)/x10(value)/x11(tag)/x12(raw).
      (a64-mov-reg buf +a64-x14+ +a64-x7+)
      (a64-sub-reg buf +a64-x13+ +a64-x12+ +a64-x27+ 0 0)          ; raw - page_base
      (a64-lsr-imm buf +a64-x15+ +a64-x13+ 7) (a64-add-reg buf +a64-x15+ +a64-x14+ +a64-x15+ 0 0) ; x15 = conskind byte addr
      (a64-lsr-imm buf +a64-x13+ +a64-x13+ 4)                      ; granule
      (a64-and-reg buf +a64-x13+ +a64-x13+ +a64-x5+)  ; x13 = bit idx
      (a64-ldrb buf +a64-x16+ +a64-x15+)                           ; x16 = conskind byte
      (a64-lslv buf +a64-x17+ +a64-x6+ +a64-x13+)     ; x17 = mask = 1<<bit
      (let ((ck-tag1 (incf *mvm-label-counter*)) (ck-done (incf *mvm-label-counter*)))
        (a64-cmp-imm buf +a64-x11+ 1)                              ; tag == 1 (cons)?
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i ck-tag1 :bcond))
        ;; tag == 9 (object): REJECT if cons-kind bit SET (a tag-9 value → a cons)
        (a64-ands-reg buf +a64-xzr+ +a64-x16+ +a64-x17+)
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i sret :bcond))
        (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i ck-done :b))
        (a64-set-label buf ck-tag1)
        ;; tag == 1 (cons): REJECT if cons-kind bit CLEAR (a tag-1 value → a non-cons)
        (a64-ands-reg buf +a64-xzr+ +a64-x16+ +a64-x17+)
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i sret :bcond))
        (a64-set-label buf ck-done))
      ;; copy + update the word (save x9 word-addr + x30 across the nested BL)
      (a64-stp-pre buf +a64-x9+ +a64-x30+ +a64-sp+ -16)
      (let ((i (a64-current-index buf))) (a64-bl buf 0) (a64-add-fixup buf i copy-obj :bl)) ; x10 tagged → x10 new
      (a64-ldp-post buf +a64-x9+ +a64-x30+ +a64-sp+ 16)
      (a64-str-unsigned buf +a64-x10+ +a64-x9+ 0)         ; [word] = new ptr
      (a64-set-label buf sret)
      (a64-ret buf))

    (a64-tramp-mark 2)
    ;; ============ SUBROUTINE copy_object (x10 = tagged; → x10 = new; advances x21) ============
    ;; STAGE 3: the size first, THEN the destination -- the old space's bump
    ;; pointer x8 when the object is below the survivor mark x3 and fits before
    ;; x2 (PROMOTION), else to-space at x21 -- then one copy loop for both.
    (a64-set-label buf copy-obj)
    (a64-lsr-imm buf +a64-x11+ +a64-x10+ 4)
    (a64-lsl-imm buf +a64-x11+ +a64-x11+ 4)              ; x11 = raw src
    (a64-sub-reg buf +a64-x12+ +a64-x10+ +a64-x11+ 0 0)  ; x12 = tag (1 or 9)
    (a64-ldr-unsigned buf +a64-x13+ +a64-x11+ 0)         ; x13 = first word (car/header)
    (a64-lsr-imm buf +a64-x14+ +a64-x13+ 4)
    (a64-lsl-imm buf +a64-x14+ +a64-x14+ 4)
    (a64-sub-reg buf +a64-x14+ +a64-x13+ +a64-x14+ 0 0)  ; x14 = first-word tag
    (let ((co-fwd  (incf *mvm-label-counter*))
          (co-cons (incf *mvm-label-counter*))
          (co-done (incf *mvm-label-counter*))
          (oloop   (incf *mvm-label-counter*))
          (odone   (incf *mvm-label-counter*))
          (havesize (incf *mvm-label-counter*))
          (young   (incf *mvm-label-counter*))
          (pfail   (incf *mvm-label-counter*))
          (chosen  (incf *mvm-label-counter*))
          (notcons (incf *mvm-label-counter*)))
      ;; A FORWARD is nibble 15 AND names a copy made THIS collection: in
      ;; to-space [x22, x21), the old area's promotions [old_hi at entry, x8),
      ;; or (a major's phase 2, chased at co-fwd) from-space [x19, x20).  The
      ;; nibble alone is not enough: a cons's car is a value slot and the
      ;; interpreter keeps RAW words as values, so an odd raw car ending in #xF
      ;; was taken for a forward and its cons never copied
      ;; (test/gc-raw-car.lisp; translate-x64's EMIT-X64-FWD-TEST).  x16/x17
      ;; are free here (set before their next use).
      (let ((notfwd (incf *mvm-label-counter*)) (not-to (incf *mvm-label-counter*))
            (not-old (incf *mvm-label-counter*)))
        (flet ((br (cc lbl)
                 (let ((i (a64-current-index buf))) (a64-bcond buf cc 0) (a64-add-fixup buf i lbl :bcond))))
          (a64-cmp-imm buf +a64-x14+ 15)
          (br +cc-ne+ notfwd)
          (a64-lsr-imm buf +a64-x16+ +a64-x13+ 4)
          (a64-lsl-imm buf +a64-x16+ +a64-x16+ 4)          ; x16 = the named address
          (a64-cmp-reg buf +a64-x16+ +a64-x22+)
          (br +cc-cc+ not-to)
          (a64-cmp-reg buf +a64-x16+ +a64-x21+)
          (br +cc-cc+ co-fwd)
          (a64-set-label buf not-to)
          (a64-cmp-imm buf +a64-x8+ 0)
          (br +cc-eq+ not-old)
          (a64-load-word buf +a64-x17+ +gc-old-hi-addr+)
          (a64-asr-imm buf +a64-x17+ +a64-x17+ 1)
          (a64-cmp-reg buf +a64-x16+ +a64-x17+)
          (br +cc-cc+ not-old)
          (a64-cmp-reg buf +a64-x16+ +a64-x8+)
          (br +cc-cc+ co-fwd)
          (a64-set-label buf not-old)
          (a64-cmp-reg buf +a64-x16+ +a64-x19+)
          (br +cc-cc+ notfwd)
          (a64-cmp-reg buf +a64-x16+ +a64-x20+)
          (br +cc-cc+ co-fwd)
          (a64-set-label buf notfwd)))
      (a64-mov-reg buf +a64-x14+ +a64-x12+)              ; x14 = tag, kept to the end
      (a64-cmp-imm buf +a64-x12+ 1)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i co-cons :bcond))
      ;; ---- object: size = align16((count+2)*8), EXCEPT u8-vector (#x11) whose
      ;;      header count is in BYTES → size = align16(16 + count). ----
      (a64-lsr-imm buf +a64-x15+ +a64-x13+ 8)            ; x15 = count
      (a64-lsl-imm buf +a64-x9+ +a64-x13+ 56) (a64-lsr-imm buf +a64-x9+ +a64-x9+ 56) ; x9 = subtag
      (a64-cmp-imm buf +a64-x9+ #x11)
      (let ((u8sz (incf *mvm-label-counter*)) (hadsz (incf *mvm-label-counter*))
            (f32sz (incf *mvm-label-counter*)))
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i u8sz :bcond))
        (a64-cmp-imm buf +a64-x9+ #x13)                  ; narrow string: bytes too
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i u8sz :bcond))
        (a64-cmp-imm buf +a64-x9+ #x12)                  ; f32-vector: 4 bytes/lane
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i f32sz :bcond))
        (a64-cmp-imm buf +a64-x9+ #x15)                  ; 32-bit string: 4 bytes/char
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i f32sz :bcond))
        (a64-cmp-imm buf +a64-x9+ #x17)                     ; u32 vector: 4 bytes/element
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i f32sz :bcond))
        (a64-lsl-imm buf +a64-x15+ +a64-x15+ 3) (a64-add-imm buf +a64-x15+ +a64-x15+ 16) ; (count+2)*8 = count*8+16
        (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i hadsz :b))
        (a64-set-label buf f32sz)
        (a64-lsl-imm buf +a64-x15+ +a64-x15+ 2)          ; f32: count*4 bytes, then the u8 formula
        (a64-set-label buf u8sz)
        (a64-add-imm buf +a64-x15+ +a64-x15+ 16)         ; u8: 16 + count(bytes)
        (a64-set-label buf hadsz))
      (a64-add-imm buf +a64-x15+ +a64-x15+ 15)
      (a64-lsr-imm buf +a64-x15+ +a64-x15+ 4)
      (a64-lsl-imm buf +a64-x15+ +a64-x15+ 4)            ; size aligned16
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i havesize :b))
      (a64-set-label buf co-cons)
      (a64-movz buf +a64-x15+ 16 0)
      (a64-set-label buf havesize)
      ;; ---- the destination: x12 := dest_start, bump the one chosen ----
      (a64-cmp-reg buf +a64-x11+ +a64-x3+)               ; below the survivor mark?
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i young :bcond))
      (a64-add-reg buf +a64-x16+ +a64-x8+ +a64-x15+ 0 0)
      (a64-cmp-reg buf +a64-x16+ +a64-x2+)
      (let ((i (a64-current-index buf))) (a64-bcond buf #x8 0) (a64-add-fixup buf i pfail :bcond)) ; HI
      (a64-mov-reg buf +a64-x12+ +a64-x8+)               ; PROMOTE
      (a64-mov-reg buf +a64-x8+ +a64-x16+)
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i chosen :b))
      (a64-set-label buf pfail)
      (emit-aarch64-promo-fail buf)
      (a64-set-label buf young)
      (emit-aarch64-gc-room-check buf +a64-x15+ young-full)
      (a64-mov-reg buf +a64-x12+ +a64-x21+)
      (a64-add-reg buf +a64-x21+ +a64-x21+ +a64-x15+ 0 0)
      (a64-set-label buf chosen)
      ;; ---- copy x15 bytes, 16 a step (every object is 16-aligned and a
      ;;      multiple of 16 long) ----
      (a64-add-reg buf +a64-x9+ +a64-x11+ +a64-x15+ 0 0) ; x9 = src end
      (a64-mov-reg buf +a64-x16+ +a64-x11+)              ; x16 = src ptr
      (a64-mov-reg buf +a64-x13+ +a64-x12+)              ; x13 = dest ptr
      (a64-set-label buf oloop)
      (a64-cmp-reg buf +a64-x16+ +a64-x9+)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i odone :bcond))
      (a64-ldp-post buf +a64-x15+ +a64-x17+ +a64-x16+ 16)                ; LDP x15,x17,[x16],#16
      (a64-emit buf (logior #xA8800000 (ash 2 15) (ash +a64-x17+ 10) (ash +a64-x13+ 5) +a64-x15+)) ; STP x15,x17,[x13],#16
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i oloop :b))
      (a64-set-label buf odone)
      (a64-add-imm buf +a64-x17+ +a64-x12+ 15) (a64-str-unsigned buf +a64-x17+ +a64-x11+ 0) ; fwd ptr
      (a64-add-reg buf +a64-x10+ +a64-x12+ +a64-x14+ 0 0) ; new tagged = dest | tag
      ;; set object-start bit for dest_start (x12), scratch x13..x17
      (a64-sub-reg buf +a64-x13+ +a64-x12+ +a64-x27+ 0 0)
      (a64-lsr-imm buf +a64-x14+ +a64-x13+ 7) (a64-add-reg buf +a64-x14+ +a64-x28+ +a64-x14+ 0 0)
      (a64-lsr-imm buf +a64-x13+ +a64-x13+ 4)
      (a64-and-reg buf +a64-x13+ +a64-x13+ +a64-x5+)
      (a64-ldrb buf +a64-x15+ +a64-x14+)
      (a64-lslv buf +a64-x16+ +a64-x6+ +a64-x13+)
      (a64-orr-reg buf +a64-x15+ +a64-x15+ +a64-x16+) (a64-strb buf +a64-x15+ +a64-x14+)
      ;; a cons: ALSO the CONS-KIND bit, so the type-aware scans classify the
      ;; copy as a cons.  x10 holds the RETURN value -- not clobbered; x9 is the
      ;; base and x13..x17 the bit math.
      (a64-lsr-imm buf +a64-x13+ +a64-x10+ 4)            ; tag = x10 & 15 (not & 7:
      (a64-lsl-imm buf +a64-x13+ +a64-x13+ 4)            ; an object's 9 is 1 there)
      (a64-sub-reg buf +a64-x13+ +a64-x10+ +a64-x13+ 0 0)
      (a64-cmp-imm buf +a64-x13+ 1)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i notcons :bcond))
      (a64-mov-reg buf +a64-x9+ +a64-x7+)
      (a64-sub-reg buf +a64-x13+ +a64-x12+ +a64-x27+ 0 0)
      (a64-lsr-imm buf +a64-x14+ +a64-x13+ 7) (a64-add-reg buf +a64-x14+ +a64-x9+ +a64-x14+ 0 0)
      (a64-lsr-imm buf +a64-x13+ +a64-x13+ 4)
      (a64-and-reg buf +a64-x13+ +a64-x13+ +a64-x5+)
      (a64-ldrb buf +a64-x15+ +a64-x14+)
      (a64-lslv buf +a64-x16+ +a64-x6+ +a64-x13+)
      (a64-orr-reg buf +a64-x15+ +a64-x15+ +a64-x16+) (a64-strb buf +a64-x15+ +a64-x14+)
      (a64-set-label buf notcons)
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i co-done :b))
      ;; ---- already forwarded: x13 = new|15 ----
      (a64-set-label buf co-fwd)
      (a64-lsr-imm buf +a64-x14+ +a64-x13+ 4) (a64-lsl-imm buf +a64-x14+ +a64-x14+ 4) ; new addr
      (a64-add-reg buf +a64-x10+ +a64-x14+ +a64-x12+ 0 0) ; new | orig tag
      ;; A forward INTO THIS COLLECTION'S FROM-SPACE [x19, x20) is a major's
      ;; phase-1 promotion seen from phase 2 (from = the old area): chase it,
      ;; or the slot keeps an address phase 2 hands to the young pair
      ;; (translate-x64's EMIT-X64-GEN-COPY-OBJECT).  Never true otherwise.
      (when *a64-tls-window*
        (a64-cmp-reg buf +a64-x14+ +a64-x19+)
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i co-done :bcond))
        (a64-cmp-reg buf +a64-x14+ +a64-x20+)
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i co-done :bcond))
        (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i copy-obj :b)))
      (a64-set-label buf co-done)
      (a64-ret buf)
      ;; ---- to-space is full: the old area's room, if there is one ----
      (a64-set-label buf young-full)
      (emit-aarch64-young-full buf havesize)
      (a64-set-label buf co-full)
      (emit-aarch64-gc-exhausted buf))

    (a64-tramp-mark 3)
    ;; ============ SUBROUTINE park (stop-the-world; x14 = this thread's record) ============
    (when *a64-tls-window* (emit-aarch64-stw-park buf park))
    ;; ============ MAIN BODY ============
    (a64-set-label buf main)
    ;; save mutator regs (same 240B frame as the Lisp trampoline)
    (a64-stp-pre    buf +a64-x0+  +a64-x1+  +a64-sp+ -240)
    (a64-stp-offset buf +a64-x2+  +a64-x3+  +a64-sp+ 16)
    (a64-stp-offset buf +a64-x4+  +a64-x5+  +a64-sp+ 32)
    (a64-stp-offset buf +a64-x6+  +a64-x7+  +a64-sp+ 48)
    (a64-stp-offset buf +a64-x8+  +a64-x9+  +a64-sp+ 64)
    (a64-stp-offset buf +a64-x10+ +a64-x11+ +a64-sp+ 80)
    (a64-stp-offset buf +a64-x12+ +a64-x13+ +a64-sp+ 96)
    (a64-stp-offset buf +a64-x14+ +a64-x15+ +a64-sp+ 112)
    (a64-stp-offset buf +a64-x16+ +a64-x17+ +a64-sp+ 128)
    ;; slot 144 (once x18's) keeps x24 as it was before the collection: see THE
    ;; REQUEST MUST FIT below.
    (a64-str-unsigned buf +a64-x19+ +a64-sp+ 152)
    (a64-str-unsigned buf +a64-x20+ +a64-sp+ 160)
    (a64-str-unsigned buf +a64-x21+ +a64-sp+ 168)
    (a64-str-unsigned buf +a64-x22+ +a64-sp+ 176)
    (a64-str-unsigned buf +a64-x23+ +a64-sp+ 184)
    (a64-str-unsigned buf +a64-x26+ +a64-sp+ 192)
    (a64-str-unsigned buf +a64-x27+ +a64-sp+ 200)
    (a64-str-unsigned buf +a64-x29+ +a64-sp+ 208)
    (a64-str-unsigned buf +a64-x30+ +a64-sp+ 216)
    ;; Preserve the caller's x28 (= trampoline VA, the reserved gc-check call
    ;; register) in free frame slot 224 — the collector reuses x28 as the
    ;; object-start bitmap base below, so it MUST be restored before RET or the
    ;; next gc-check's BLR x28 would jump to the bitmap base.
    (a64-str-unsigned buf +a64-x28+ +a64-sp+ 224)
    ;; STOP-THE-WORLD: park for another thread's region-0 collection, and a
    ;; safepoint poll that found nothing to do returns here.
    (emit-aarch64-stw-entry buf park early-return)
    (a64-str-unsigned buf +a64-x24+ +a64-sp+ 144)
    ;; THIS THREAD IS COLLECTING (A FAULT INSIDE A COLLECTION STOPS THE
    ;; PROCESS): from here to the release the heap is not one a handler may
    ;; resume on.  x16/x17 are saved scratch.
    (when (a64-fault-rec-p)
      (a64-load-tls-addr buf +a64-x16+ +a64-fault-rec-gc-addr+ +a64-x17+)
      (a64-movz buf +a64-x17+ 1 0)
      (a64-str-unsigned buf +a64-x17+ +a64-x16+ 0))
    (emit-aarch64-gc-conc-enter buf)
    (a64-tramp-mark 31)
    ;; ---- #286 PAUSE TIMER: stamp collection ENTRY ----
    ;; Placed AFTER the register save (so x9/x16 are free scratch) and BEFORE
    ;; the metadata load, i.e. it brackets the whole collection including the
    ;; stack scan.  Stored <<1 at 0x10000F20 so the word is an even fixnum and
    ;; the conservative stack/root scan can never read it as a pointer.
    ;; No ISB: this measures a millisecond-scale pause, so speculative slop
    ;; around the counter read is far below the noise floor and an ISB would
    ;; be the only part of this that costs anything.
    (when *aarch64-gc-stats-enabled*
      (a64-mrs buf +a64-x9+ +sysreg-cntvct-el0+)
      (a64-lsl-imm buf +a64-x9+ +a64-x9+ 1)
      (a64-load-real-addr buf +a64-x16+ (conv-real (a64-gc-stat-addr #x10000F20)))
      (a64-str-unsigned buf +a64-x9+ +a64-x16+ 0))
    ;; load GC metadata (all stored <<1 → ASR #1 to raw)
    ;; STAGE 3: THE ACTIVE REGION, not region 0.  Every field below is an
    ;; OFFSET into the control block of whichever region is active (x17), which
    ;; is what stage 1 flagged and left undone here because there is no way to
    ;; boot an aarch64 image where this is written.  ZERO MEANS REGION 0, so a
    ;; single-region image — which is every aarch64 image today — loads exactly
    ;; the addresses this code used to hard-code.  The two bitmap CONFIG words
    ;; are not region fields and keep their absolute addresses.
    (a64-tramp-mark 32)
    (a64-load-gc-region buf +a64-x17+ +a64-x16+)
    ;; STOP-THE-WORLD: a region-0 collection with threads armed stops them.
    (emit-aarch64-stw-collector-begin buf park)
    ;; TEST ONLY (test/fault-in-gc.lisp): window word +0x5630 non-zero makes
    ;; this collection read address 8 -- a memory fault in the middle of a
    ;; collection, with the world stopped for a region-0 one.  Cleared first,
    ;; so it fires once.  x9/x10 are saved scratch; x17 is the region.
    (when (a64-fault-rec-p)
      (a64-load-tls-addr buf +a64-x9+ +a64-fault-rec-gc-test-addr+ +a64-x10+)
      (a64-ldr-unsigned buf +a64-x10+ +a64-x9+ 0)
      (let ((skip (a64-current-index buf)))
        (a64-emit buf 0)                                ; CBZ x10, skip
        (a64-str-unsigned buf +a64-xzr+ +a64-x9+ 0)
        (a64-movz buf +a64-x9+ 8 0)
        (a64-ldr-unsigned buf +a64-x9+ +a64-x9+ 0)      ; the fault
        (setf (aref (a64-buffer-code buf) skip)
              (logior #xB4000000 (ash (logand (- (a64-current-index buf) skip) #x7FFFF) 5) +a64-x10+))))
    (a64-tramp-mark 33)
    (flet ((load-abs (rd addr) (a64-load-real-addr buf +a64-x16+ (conv-real addr))
                     (a64-ldr-unsigned buf rd +a64-x16+ 0) (a64-asr-imm buf rd rd 1))
           (load-fld (rd off) (a64-ldr-unsigned buf rd +a64-x17+ off)
                     (a64-asr-imm buf rd rd 1)))
      (load-fld +a64-x19+ +gc-off-from-start+)          ; from_start
      (load-fld +a64-x22+ +gc-off-to-start+)            ; to_start
      (a64-mov-reg buf +a64-x21+ +a64-x22+)             ; free_ptr = to_start
      (load-fld +a64-x25+ +gc-off-space-size+)          ; space_size
      (a64-add-reg buf +a64-x20+ +a64-x19+ +a64-x25+ 0 0) ; from_end = from_start+space_size
      (load-fld +a64-x23+ +gc-off-stack-base+)          ; stack_base
      (load-abs +a64-x27+ #x10000E00)                   ; page_base
      (load-abs +a64-x28+ #x10000E18))                  ; obj-bitmap base
    ;; Constants of the bitmap math for the whole collection, in registers the entry
    ;; saved (x0-x17 are restored at exit; x0/x8 are left alone, the STW park's
    ;; sched_yield clobbers them): x5 = 7, x6 = 1, x7 = cons-kind bitmap base.  They
    ;; were rebuilt -- and the base RELOADED from 0x10000E40 -- per word and object.
    (a64-movz buf +a64-x5+ 7 0)
    (a64-movz buf +a64-x6+ 1 0)
    (a64-load-real-addr buf +a64-x7+ (conv-real #x10000E40))
    (a64-ldr-unsigned buf +a64-x7+ +a64-x7+ 0)
    (a64-asr-imm buf +a64-x7+ +a64-x7+ 1)
    ;; GENERATIONAL STAGE 3: promotion registers x3/x8/x2 for this collection.
    (emit-aarch64-promo-setup buf)
    ;; A major's phase 2 runs the collection again from here, with new
    ;; geometry (EMIT-AARCH64-MAJOR-STEP).
    (a64-set-label buf reenter)
    (emit-aarch64-stw-own-window-top buf)
    (a64-tramp-mark 4)
    ;; ---- scan THIS REGION'S ROOT WINDOW: [x26, stack_base) ----
    ;; STAGE 2, ported here by stage 3 — until now this collector started the
    ;; scan at the live SP unconditionally, i.e. it assumed every region it
    ;; could ever collect was the RUNNING one.  Same two cases translate-x64's
    ;; trampoline has branched on since stage 2:
    ;;   saved_sp == 0  RUNNING — the low end is the live SP, which is AT the
    ;;                  register-save frame (the stp block above), so the whole
    ;;                  saved register file is inside the window.  %gc-region-init
    ;;                  writes 0 here, so this is what a single-region image gets
    ;;                  and it is byte-for-byte the old behaviour.
    ;;   saved_sp != 0  PARKED — this region's actor was switched off its OWN
    ;;                  stack and the switch recorded that SP.  The window is
    ;;                  capped by SIZE (+GC-MAX-PARKED-WINDOW+) because that low
    ;;                  end came from memory: over the cap, or inverted (the SUB
    ;;                  wraps to a huge unsigned value), it collapses to EMPTY
    ;;                  rather than walking unmapped pages.
    (let ((sp-live (incf *mvm-label-counter*))
          (sp-ready (incf *mvm-label-counter*)))
      (a64-ldr-unsigned buf +a64-x26+ +a64-x17+ +gc-off-saved-sp+)
      (a64-asr-imm buf +a64-x26+ +a64-x26+ 1)
      (a64-cmp-imm buf +a64-x26+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i sp-live :bcond))
      (a64-sub-reg buf +a64-x9+ +a64-x23+ +a64-x26+ 0 0)   ; stack_base - saved_sp
      (a64-load-imm64 buf +a64-x10+ +gc-max-parked-window+)
      (a64-cmp-reg buf +a64-x10+ +a64-x9+)                 ; cap ? window
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i sp-ready :bcond))
      (a64-mov-reg buf +a64-x26+ +a64-x23+)                ; bogus window -> empty
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i sp-ready :b))
      (a64-set-label buf sp-live)
      (a64-add-imm buf +a64-x26+ +a64-sp+ 0)               ; running: the live SP
      (a64-set-label buf sp-ready))
    (let ((sloop (incf *mvm-label-counter*))
          (sdone (incf *mvm-label-counter*)))
      (a64-set-label buf sloop)
      (a64-cmp-reg buf +a64-x26+ +a64-x23+)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i sdone :bcond))
      (a64-mov-reg buf +a64-x9+ +a64-x26+)
      (let ((i (a64-current-index buf))) (a64-bl buf 0) (a64-add-fixup buf i scan-word :bl))
      (a64-add-imm buf +a64-x26+ +a64-x26+ 8)
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i sloop :b))
      (a64-set-label buf sdone))
    (a64-tramp-mark 5)
    ;; ---- fixed global roots ----
    (flet ((scan-fixed (addr) (a64-load-real-addr buf +a64-x9+ (conv-real addr))
                       (let ((i (a64-current-index buf))) (a64-bl buf 0) (a64-add-fixup buf i scan-word :bl))))
      (scan-fixed #x10000FA0)      ; global-cell cache vector (%GV-REF-FILL)
      (scan-fixed #x10000FB0)      ; static-literal vector (compile-quote)
      (scan-fixed #x10000080)      ; globals hash-table
      (scan-fixed #x10000088)      ; symbol intern table
      (scan-fixed #x10000148)      ; keyword intern table
      (scan-fixed #x10000170)      ; package-by-hash table
      ;; #282 JIT constant-vector root.  Emitted li-const loads read the pool
      ;; object through this word, so it MUST be forwarded like any other root
      ;; — otherwise the vector is collected out from under running JIT'd code
      ;; and the indirection is worse than the baked form it replaced.  Scanned
      ;; unconditionally: an unset root reads 0, whose tag is neither 1 nor 9,
      ;; so scan_word returns immediately.  Keep in lock-step with the emit
      ;; site's *aarch64-jit-constvec-root*.
      (scan-fixed #x10000FD0)
      ;; The generational card vector (GC-TENURE): old, so a MAJOR moves it.
      (scan-fixed +gc-card-root-addr+))
    (a64-tramp-mark 6)
    ;; ---- MV region: count-1 extras from 0x98 ----
    ;; count = [0x90]>>1; extras = count-1.  SIGNED guard, mirroring x64's JLE
    ;; (a b.eq-only one let a zeroed/garbage count run extras=-1 as a runaway
    ;; scan): skip if extras<=0 (count 0/1); and at most +MV-EXTRAS-MAX+ of them,
    ;; so a stale/uninit MV-count can't drive a wild scan off into unmapped memory.
    ;; THIS thread's MV buffer: the collector runs on the thread that hit its
    ;; own limit, so the delta register names the right window.
    (a64-load-real-addr buf +a64-x16+ (conv-real #x10000090))
    (a64-add-thread-delta buf +a64-x16+ +a64-x9+)
    (a64-ldr-unsigned buf +a64-x26+ +a64-x16+ 0)        ; tagged count
    (a64-asr-imm buf +a64-x26+ +a64-x26+ 1)             ; raw count
    (a64-sub-imm buf +a64-x26+ +a64-x26+ 1)             ; extras = count-1
    (let ((mvloop (incf *mvm-label-counter*))
          (mvdone (incf *mvm-label-counter*)))
      (a64-cmp-imm buf +a64-x26+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-le+ 0) (a64-add-fixup buf i mvdone :bcond)) ; extras<=0
      (emit-aarch64-mv-extras-clamp buf)
      (a64-load-real-addr buf +a64-x9+ (conv-real #x10000098))
      (a64-add-thread-delta buf +a64-x9+ +a64-x16+)
      (a64-set-label buf mvloop)
      (a64-cmp-imm buf +a64-x26+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-le+ 0) (a64-add-fixup buf i mvdone :bcond))
      (let ((i (a64-current-index buf))) (a64-bl buf 0) (a64-add-fixup buf i scan-word :bl))
      (a64-add-imm buf +a64-x9+ +a64-x9+ 8)
      (a64-sub-imm buf +a64-x26+ +a64-x26+ 1)
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i mvloop :b))
      (a64-set-label buf mvdone))
    (emit-aarch64-dynbind-root-scan buf scan-word)
    (a64-tramp-mark 7)
    ;; ---- Cheney scan: OBJECT-BY-OBJECT, TYPE-AWARE ----
    ;; #160 PIECE 1: walk to-space object-by-object (cursor x26; next-obj x24;
    ;; slot cursor x23 — all preserved across scan_word/copy_object).  x23 held
    ;; stack_base, dead once the root window above is scanned.  It is NOT x18:
    ;; Darwin's kernel zeroes x18 on preemption (docs/macos-hosting.md), and a
    ;; cursor zeroed mid-object would scan from address 0.  The
    ;; cons-kind bitmap (@0x10000E40) says whether the granule at the cursor is a
    ;; cons (scan car+cdr) or a headered object (read subtag).  LEAF subtags
    ;; (string #x10/#x31, u8 #x11, u64 #x14, sap #x16, floats -- NOT bignum #x30, whose
    ;; big form points at its limbs; floats #x60/#x64/#x65/#x66) carry RAW payload → copy but DO NOT scan their slots
    ;; as pointers (so a leaf data word aliasing a from-space start is never
    ;; rewritten — the residual gap the word-by-word scan had).  #x61 = mvm-module
    ;; is NOT a leaf (pointer slots) so it is scanned.  Object size mirrors
    ;; copy_object: u8 = align16(16+count[bytes]); else align16((count+2)*8).
    ;; STOP-THE-WORLD: the other threads' stacks and windows, and every other
    ;; heap that can point into region 0 — before the walk, which scans
    ;; whatever they forward.
    (emit-aarch64-stw-extra-roots buf scan-word)
    (emit-aarch64-old-space-walk buf scan-word)
    ;; to-space AND this collection's promotions (stage 3)
    (emit-aarch64-cheney buf scan-word)
    (a64-tramp-mark 8)
    (emit-aarch64-major-clear-size buf)
    ;; ---- clear reclaimed (old from_start = x19) object-start bitmap range ----
    ;; dest = obj_bitmap(x28) + (x19-page_base)>>7 ; count = space_size(x25)>>7 bytes.
    ;; #160 FIX: the per-semispace byte count is NOT 8-aligned — space_size =
    ;; midpoint-alloc_start is NOT a power of 2 — so a pure u64 store loop
    ;; overshoots up to 7 bytes into the NEXT semispace's bitmap, clearing that
    ;; semispace's objects' object-start bits.  The next GC then REJECTS those
    ;; (now-live) objects as non-starts → root/chain references silently break
    ;; (the walked=1 bug).  Clear BYTE-EXACT: u64 only while a full 8 bytes fit
    ;; (x9 < end-7), then STRB the 0-7 byte tail.  (Mirrors x64's REP STOSB.)
    (a64-sub-reg buf +a64-x9+ +a64-x19+ +a64-x27+ 0 0)
    (a64-lsr-imm buf +a64-x9+ +a64-x9+ 7)
    (a64-add-reg buf +a64-x9+ +a64-x28+ +a64-x9+ 0 0)   ; x9 = dest
    (a64-lsr-imm buf +a64-x10+ +a64-x25+ 7)             ; x10 = byte count
    (a64-add-reg buf +a64-x10+ +a64-x9+ +a64-x10+ 0 0)  ; x10 = dest end (exclusive)
    (a64-sub-imm buf +a64-x11+ +a64-x10+ 7)             ; x11 = end-7 (last safe u64 start+1)
    (let ((zloop (incf *mvm-label-counter*))
          (zbyte (incf *mvm-label-counter*))
          (zdone (incf *mvm-label-counter*)))
      (a64-set-label buf zloop)
      (a64-cmp-reg buf +a64-x9+ +a64-x11+)              ; x9 >= end-7 → done with u64
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i zbyte :bcond))
      (a64-str-unsigned buf +a64-xzr+ +a64-x9+ 0)       ; store 8 zero bytes (fits)
      (a64-add-imm buf +a64-x9+ +a64-x9+ 8)
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i zloop :b))
      (a64-set-label buf zbyte)
      (a64-cmp-reg buf +a64-x9+ +a64-x10+)              ; byte tail: while x9 < end
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i zdone :bcond))
      (a64-strb buf +a64-xzr+ +a64-x9+)                 ; store 1 zero byte
      (a64-add-imm buf +a64-x9+ +a64-x9+ 1)
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i zbyte :b))
      (a64-set-label buf zdone))
    (a64-tramp-mark 9)
    ;; ---- ALSO byte-exact clear the reclaimed CONS-KIND bitmap range ----
    ;; (else stale cons-kind bits in the reclaimed semispace would misclassify a
    ;; future object-start as a cons in the type-aware walk.)  Same range/method.
    (a64-load-real-addr buf +a64-x12+ (conv-real #x10000E40)) (a64-ldr-unsigned buf +a64-x12+ +a64-x12+ 0) (a64-asr-imm buf +a64-x12+ +a64-x12+ 1) ; x12 = conskind base
    (a64-sub-reg buf +a64-x9+ +a64-x19+ +a64-x27+ 0 0)
    (a64-lsr-imm buf +a64-x9+ +a64-x9+ 7)
    (a64-add-reg buf +a64-x9+ +a64-x12+ +a64-x9+ 0 0)   ; x9 = dest (conskind)
    (a64-lsr-imm buf +a64-x10+ +a64-x25+ 7)             ; x10 = byte count
    (a64-add-reg buf +a64-x10+ +a64-x9+ +a64-x10+ 0 0)  ; x10 = dest end (exclusive)
    (a64-sub-imm buf +a64-x11+ +a64-x10+ 7)             ; x11 = end-7
    (let ((zloop2 (incf *mvm-label-counter*))
          (zbyte2 (incf *mvm-label-counter*))
          (zdone2b (incf *mvm-label-counter*)))
      (a64-set-label buf zloop2)
      (a64-cmp-reg buf +a64-x9+ +a64-x11+)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i zbyte2 :bcond))
      (a64-str-unsigned buf +a64-xzr+ +a64-x9+ 0)
      (a64-add-imm buf +a64-x9+ +a64-x9+ 8)
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i zloop2 :b))
      (a64-set-label buf zbyte2)
      (a64-cmp-reg buf +a64-x9+ +a64-x10+)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i zdone2b :bcond))
      (a64-strb buf +a64-xzr+ +a64-x9+)
      (a64-add-imm buf +a64-x9+ +a64-x9+ 1)
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i zbyte2 :b))
      (a64-set-label buf zdone2b))
    (emit-aarch64-promo-finish buf)
    (emit-aarch64-tenure buf)
    (emit-aarch64-major-step buf reenter)
    (a64-tramp-mark 10)
    ;; ---- swap metadata (store <<1), IN THE ACTIVE REGION'S BLOCK ----
    ;; x17 was the region base at entry but the scan subroutines use it as
    ;; scratch, so it is resolved again here rather than kept live across the
    ;; whole collection.  It cannot have changed: nothing switches regions
    ;; inside a collection.
    (a64-load-gc-region buf +a64-x16+ +a64-x17+)
    (a64-lsl-imm buf +a64-x9+ +a64-x22+ 1)              ; new from_start = to_start
    (a64-str-unsigned buf +a64-x9+ +a64-x16+ +gc-off-from-start+)
    (a64-lsl-imm buf +a64-x9+ +a64-x19+ 1)              ; new to_start = old from_start
    (a64-str-unsigned buf +a64-x9+ +a64-x16+ +gc-off-to-start+)
    ;; x24 = free_ptr ; x25 = new from_start(to_start x22) + space_size(x25)
    ;; minus the ALLOC-OVERSHOOT GUARD BAND (*aarch64-gc-limit-guard*, 0 on
    ;; Linux where the mmap already ends 16MB past the limit).  The gc-check
    ;; compares x24 BEFORE the alloc, so a large object allocated just under
    ;; the limit writes header+zero-init up to its full size PAST the limit.
    ;; On bare metal the upper semispace ends at #x10000000 with the GC config
    ;; page immediately after — a 64K-element a64-buffer allocated near the
    ;; top zeroed space_size/bitmap-bases/MV slots and the next collection ran
    ;; on garbage geometry (caught by watchpoint on #x10000050, 2026-08-25;
    ;; both the "MAP-PRODUCT over the config page" corruption and the
    ;; bitmap-on exception storm were this).  Keeping the guard in the LIMIT
    ;; REGISTER (not the metadata) means scan/copy bounds still use the true
    ;; semispace end, and any alloc smaller than the guard stays inside RAM.
    (a64-mov-reg buf +a64-x24+ +a64-x21+)
    ;; HOSTED LINUX: the guard above was 0 there because the mmap ends 16 MB
    ;; past the UPPER semispace -- but the two semispaces are ADJACENT, so with
    ;; x25 at the very end of the LOWER one, an allocation that passed the
    ;; check runs into the to-space the next collection copies survivors into,
    ;; over the straddling object's tail (measured on x64, translate-x64's
    ;; LIMIT HEADROOM note: a field element overwritten by a cons; fixed there
    ;; in fcb5a4a).  Stop min(16 MB, space_size/16) short of each semispace's
    ;; end -- SCALED, because a carved per-thread region can be 16 MB and a
    ;; flat 16 MB would put its limit at its start.  x25 holds space_size here;
    ;; x9/x10 are dead scratch (see the pause-timer note below).  Bare metal
    ;; keeps its flat *AARCH64-GC-LIMIT-GUARD* (8 MB on the CL images), which
    ;; already covers both semispaces.
    (if *aarch64-linux-mode*
        (let ((capped (incf *mvm-label-counter*)))
          (a64-lsr-imm buf +a64-x9+ +a64-x25+ 4)              ; x9 = space_size/16
          (a64-load-imm64-general buf +a64-x10+ #x1000000)    ; cap: 16 MB
          (a64-cmp-reg buf +a64-x9+ +a64-x10+)
          (let ((i (a64-current-index buf)))
            (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i capped :bcond))
          (a64-mov-reg buf +a64-x9+ +a64-x10+)
          (a64-set-label buf capped)
          (a64-add-reg buf +a64-x25+ +a64-x22+ +a64-x25+ 0 0)
          (a64-sub-reg buf +a64-x25+ +a64-x25+ +a64-x9+ 0 0))
        (progn
          (when (and (boundp '*aarch64-gc-limit-guard*)
                     (integerp *aarch64-gc-limit-guard*)
                     (> *aarch64-gc-limit-guard* 0))
            (a64-load-imm64-general buf +a64-x9+ *aarch64-gc-limit-guard*)
            ;; BARE SMP (the per-thread window is on): a core's own region is
            ;; 8 MB a semispace, so a flat 8 MB guard would put its limit at its
            ;; start.  min(guard, space_size/4): region 0's 56 MB keeps 8 MB.
            (when *a64-tls-window*
              (let ((capped (incf *mvm-label-counter*)))
                (a64-lsr-imm buf +a64-x10+ +a64-x25+ 2)          ; x10 = space_size/4
                (a64-cmp-reg buf +a64-x10+ +a64-x9+)
                (let ((i (a64-current-index buf)))
                  (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i capped :bcond))
                (a64-mov-reg buf +a64-x9+ +a64-x10+)
                (a64-set-label buf capped))))
          (a64-add-reg buf +a64-x25+ +a64-x22+ +a64-x25+ 0 0)
          (when (and (boundp '*aarch64-gc-limit-guard*)
                     (integerp *aarch64-gc-limit-guard*)
                     (> *aarch64-gc-limit-guard* 0))
            (a64-sub-reg buf +a64-x25+ +a64-x25+ +a64-x9+ 0 0))))
    ;; gc_count += 1 (stored <<1 → += 2), IN THIS REGION
    (a64-ldr-unsigned buf +a64-x9+ +a64-x16+ +gc-off-count+)
    (a64-add-imm buf +a64-x9+ +a64-x9+ 2)
    (a64-str-unsigned buf +a64-x9+ +a64-x16+ +gc-off-count+)
    (a64-tramp-mark 11)
    ;; ---- #286 PAUSE TIMER + SURVIVOR BYTES: close out this collection ----
    ;; MUST stay here, before the register restore: x21 (free_ptr) and x22
    ;; (to_start) are still live and their difference is exactly the number of
    ;; bytes copy_object copied into to-space this cycle, i.e. the SURVIVORS —
    ;; free, because the collector already knows it.  x9/x10/x11/x12/x16 are
    ;; dead scratch here (every one of them is reloaded from the frame two
    ;; instructions further down); x24/x25 hold the new mutator alloc-ptr and
    ;; limit and are NOT touched.
    ;;
    ;; Deltas are computed on the <<1 values directly: (end<<1)-(start<<1) =
    ;; delta<<1, so no untag/retag round-trip is needed anywhere, and every
    ;; word written stays an even fixnum.  Wrap is a non-issue — 2^62 ticks is
    ;; ~2000 years at the 62.5 MHz QEMU virt counter.
    (when *aarch64-gc-stats-enabled*
      (a64-mrs buf +a64-x9+ +sysreg-cntvct-el0+)
      (a64-lsl-imm buf +a64-x9+ +a64-x9+ 1)               ; x9  = end<<1
      (a64-load-real-addr buf +a64-x16+ (conv-real (a64-gc-stat-addr #x10000F20)))
      (a64-ldr-unsigned buf +a64-x10+ +a64-x16+ 0)        ; x10 = start<<1
      (a64-sub-reg buf +a64-x11+ +a64-x9+ +a64-x10+ 0 0)  ; x11 = pause<<1
      ;; gc_stat_last = pause
      (a64-load-real-addr buf +a64-x16+ (conv-real (a64-gc-stat-addr #x10000F38)))
      (a64-str-unsigned buf +a64-x11+ +a64-x16+ 0)
      ;; gc_stat_total += pause
      (a64-load-real-addr buf +a64-x16+ (conv-real (a64-gc-stat-addr #x10000F28)))
      (a64-ldr-unsigned buf +a64-x10+ +a64-x16+ 0)
      (a64-add-reg buf +a64-x10+ +a64-x10+ +a64-x11+ 0 0)
      (a64-str-unsigned buf +a64-x10+ +a64-x16+ 0)
      ;; gc_stat_max = max(gc_stat_max, pause)   [unsigned; both operands <<1]
      (a64-load-real-addr buf +a64-x16+ (conv-real (a64-gc-stat-addr #x10000F30)))
      (a64-ldr-unsigned buf +a64-x10+ +a64-x16+ 0)
      (let ((nomax (incf *mvm-label-counter*)))
        (a64-cmp-reg buf +a64-x10+ +a64-x11+)
        (let ((i (a64-current-index buf)))
          (a64-bcond buf +cc-cs+ 0) (a64-add-fixup buf i nomax :bcond)) ; max >= pause
        (a64-str-unsigned buf +a64-x11+ +a64-x16+ 0)
        (a64-set-label buf nomax))
      ;; survivors = free_ptr(x21) - to_start(x22)
      (a64-sub-reg buf +a64-x12+ +a64-x21+ +a64-x22+ 0 0)
      (a64-lsl-imm buf +a64-x12+ +a64-x12+ 1)             ; x12 = bytes<<1
      ;; gc_stat_lastb = survivors
      (a64-load-real-addr buf +a64-x16+ (conv-real (a64-gc-stat-addr #x10000F48)))
      (a64-str-unsigned buf +a64-x12+ +a64-x16+ 0)
      ;; gc_stat_bytes += survivors
      (a64-load-real-addr buf +a64-x16+ (conv-real (a64-gc-stat-addr #x10000F40)))
      (a64-ldr-unsigned buf +a64-x10+ +a64-x16+ 0)
      (a64-add-reg buf +a64-x10+ +a64-x10+ +a64-x12+ 0 0)
      (a64-str-unsigned buf +a64-x10+ +a64-x16+ 0))
    (a64-tramp-mark 12)
    ;; ...and it is consistent again.  x16/x17 are restored below.
    (when (a64-fault-rec-p)
      (a64-load-tls-addr buf +a64-x16+ +a64-fault-rec-gc-addr+ +a64-x17+)
      (a64-str-unsigned buf +a64-xzr+ +a64-x16+ 0))
    (emit-aarch64-stw-release buf)
    (emit-aarch64-gc-conc-exit buf)
    ;; ---- THE REQUEST MUST FIT (translate-x64's HEAP EXHAUSTED checks) ----
    ;; The gc-check goes on to the allocation when this returns; it does not
    ;; compare again.  So a request that still does not fit ran past the limit:
    ;; off the end of the heap, or into the semispace the next collection copies
    ;; into (test/heap-exhausted-a64.lisp).  With threads compiled in every
    ;; gc-check has the end it wants in x16 (x24 itself when it names no size),
    ;; so the bytes wanted are the saved x16 less the saved x24.  x21/x22 still
    ;; describe the space just filled; COPY_OBJECT's message says the rest, with
    ;; the room below the limit as the semispace.  Bare metal keeps its guard
    ;; band and is not checked here.
    (when (and *a64-tls-window* *aarch64-linux-mode*)
      (let ((fits (incf *mvm-label-counter*)))
        (a64-ldr-unsigned buf +a64-x15+ +a64-sp+ 128)
        (a64-ldr-unsigned buf +a64-x9+ +a64-sp+ 144)
        (a64-sub-reg buf +a64-x15+ +a64-x15+ +a64-x9+ 0 0)     ; bytes wanted
        (a64-add-reg buf +a64-x9+ +a64-x24+ +a64-x15+ 0 0)
        (a64-cmp-reg buf +a64-x9+ +a64-x25+)
        (let ((i (a64-current-index buf))) (a64-bcond buf +cc-cc+ 0) (a64-add-fixup buf i fits :bcond))
        (a64-sub-reg buf +a64-x25+ +a64-x25+ +a64-x22+ 0 0)
        (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i co-full :b))
        (a64-set-label buf fits)))
    (a64-set-label buf early-return)                    ; (entered no probe)
    ;; ---- restore mutator regs + RET ----
    (a64-ldr-unsigned buf +a64-x28+ +a64-sp+ 224)   ; restore trampoline VA into x28
    (a64-ldr-unsigned buf +a64-x30+ +a64-sp+ 216)
    (a64-ldr-unsigned buf +a64-x29+ +a64-sp+ 208)
    (a64-ldr-unsigned buf +a64-x27+ +a64-sp+ 200)
    (a64-ldr-unsigned buf +a64-x26+ +a64-sp+ 192)
    (a64-ldr-unsigned buf +a64-x23+ +a64-sp+ 184)
    (a64-ldr-unsigned buf +a64-x22+ +a64-sp+ 176)
    (a64-ldr-unsigned buf +a64-x21+ +a64-sp+ 168)
    (a64-ldr-unsigned buf +a64-x20+ +a64-sp+ 160)
    (a64-ldr-unsigned buf +a64-x19+ +a64-sp+ 152)
    (a64-ldp-offset buf +a64-x16+ +a64-x17+ +a64-sp+ 128)
    (a64-ldp-offset buf +a64-x14+ +a64-x15+ +a64-sp+ 112)
    (a64-ldp-offset buf +a64-x12+ +a64-x13+ +a64-sp+ 96)
    (a64-ldp-offset buf +a64-x10+ +a64-x11+ +a64-sp+ 80)
    (a64-ldp-offset buf +a64-x8+  +a64-x9+  +a64-sp+ 64)
    (a64-ldp-offset buf +a64-x6+  +a64-x7+  +a64-sp+ 48)
    (a64-ldp-offset buf +a64-x4+  +a64-x5+  +a64-sp+ 32)
    (a64-ldp-offset buf +a64-x2+  +a64-x3+  +a64-sp+ 16)
    (a64-ldp-post buf +a64-x0+ +a64-x1+ +a64-sp+ 240)
    (a64-ret buf)))

(defun a64-load-main-dynb-delta (buf rd)
  "RD := the main thread's binding-stack segment delta: [#x10000D60] with its
   flag byte cleared, 0 when main has none (mvm/prelude.lisp, THE MAIN
   THREAD'S BINDING STACK; translate-x64's EMIT-MAIN-DYNB-SEG).  The word is
   the exact machine word (net/hosted-sync.lisp %DYNB-MAIN-SET-WORD)."
  (a64-load-real-addr buf rd (conv-real #x10000D60))
  (a64-ldr-unsigned buf rd rd 0)
  (a64-lsr-imm buf rd rd 8)
  (a64-lsl-imm buf rd rd 8))

;;; THIS THREAD's dynamic-binding stack as a precise root set — the AArch64
;;; twin of translate-x64's EMIT-DYNBIND-ROOT-SCAN, which says why a binding
;;; made on a worker lives in the thread's own block and why that makes its
;;; value words roots the collector must forward.  Same layout (mvm/prelude.lisp,
;;; PER-THREAD DYNAMIC BINDINGS): blk+0xC58 tagged depth, blk+0xC60 tagged
;;; extension-stack base (0 = in-window entries from blk+0xC70), 16-byte
;;; [key][value] entries.  The main thread's delta is 0: its bindings are in
;;; its own binding stack (mvm/prelude.lisp, THE MAIN THREAD'S BINDING STACK),
;;; the same layout, whose delta #x10000D60 holds with a flag byte -- and in
;;; log mode those entries hold the values main's shallow bindings replaced,
;;; live objects too.  0 there (no stack): nothing.  With threads off nothing
;;; is emitted.
;;; x9 (slot address) and x26 (count) survive scan_word, as the MV loop needs.
(defun emit-aarch64-dynbind-root-scan (buf scan-word)
  (when *a64-tls-window*
    (let ((db-loop (incf *mvm-label-counter*))
          (db-done (incf *mvm-label-counter*))
          (db-have (incf *mvm-label-counter*))
          (db-inwin (incf *mvm-label-counter*)))
      (a64-load-thread-delta buf +a64-x10+)
      (a64-cmp-imm buf +a64-x10+ 0)
      (if *aarch64-linux-mode*
          (progn
            (let ((i (a64-current-index buf))) (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i db-have :bcond))
            ;; delta 0 = the main thread: its binding stack, if it has one
            (a64-load-main-dynb-delta buf +a64-x10+)
            (a64-cmp-imm buf +a64-x10+ 0)
            (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i db-done :bcond)))
          ;; bare metal: main has no binding stack (its DRAM word need not be zero)
          (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i db-done :bcond)))
      (a64-set-label buf db-have)
      (a64-load-real-addr buf +a64-x9+ (conv-real #x10000000))
      (a64-add-reg buf +a64-x9+ +a64-x9+ +a64-x10+ 0 0)      ; x9 = this thread's block
      (a64-ldr-unsigned buf +a64-x26+ +a64-x9+ #xC58)
      (a64-asr-imm buf +a64-x26+ +a64-x26+ 1)                ; depth
      (a64-cmp-imm buf +a64-x26+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-le+ 0) (a64-add-fixup buf i db-done :bcond))
      (a64-ldr-unsigned buf +a64-x10+ +a64-x9+ #xC60)
      (a64-asr-imm buf +a64-x10+ +a64-x10+ 1)                ; extension stack
      (a64-cmp-imm buf +a64-x10+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-eq+ 0) (a64-add-fixup buf i db-inwin :bcond))
      (a64-add-imm buf +a64-x9+ +a64-x10+ 8)                 ; &entry0.value
      (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i db-loop :b))
      (a64-set-label buf db-inwin)
      (a64-add-imm buf +a64-x9+ +a64-x9+ #xC78)              ; &entry0.value
      (a64-set-label buf db-loop)
      (let ((i (a64-current-index buf))) (a64-bl buf 0) (a64-add-fixup buf i scan-word :bl))
      (a64-add-imm buf +a64-x9+ +a64-x9+ 16)
      (a64-sub-imm buf +a64-x26+ +a64-x26+ 1)
      (a64-cmp-imm buf +a64-x26+ 0)
      (let ((i (a64-current-index buf))) (a64-bcond buf +cc-gt+ 0) (a64-add-fixup buf i db-loop :bcond))
      (a64-set-label buf db-done))))

;;; ------------------------------------------------------------------
;;; THE HANDLER-FRAME STACK HAS NO SILENT CEILING (AArch64)
;;; ------------------------------------------------------------------
;;;
;;; The AArch64 twin of translate-x64's section of the same name (read that
;;; one first).  Every CATCH / UNWIND-PROTECT / HANDLER-CASE / cross-unit
;;; BLOCK keeps one 24-byte frame (saved SP, FP, IP) while its body runs.
;;; The frames start at window +0x10008, and the window ends at +0x11000: 170
;;; frames.  There was NO bound check at all, so frame 170 and up were stored
;;; past the window -- on a threaded hosted image straight into the NEXT
;;; thread's window block (its multiple-value slots, armed handler, self slot,
;;; dynamic-binding words, guard words and, deeper, its own frame stack).
;;; Measured on the Pi 5 before this: a worker 200 deep made its neighbour's
;;; HANDLER-CASE receive a MEMORY-FAULT-ERROR instead of its own ERROR, and
;;; 400 deep killed the process (SIGSEGV).
;;;
;;; HOSTED (Linux, and macOS through the host shim's syscall translation):
;;; frames 0..169 stay in the window (the fast path: the old code plus one
;;; compare); frame 170 and up go to a per-window EXTENSION that the push
;;; helper reserves on first use (mmap MAP_NORESERVE, +A64-HSTACK-EXT-FRAMES+
;;; frames, pages touched on demand), its address in window word +0x5600 --
;;; the same word x86-64 uses, free on AArch64 too (the AArch64 window's
;;; words are +0x0..+0xC6F, +0x5000..+0x5060, +0x5600..+0x5627 (with the fault
;;; record, THE FAULT RECORD IS PER THREAD), +0xFF00..+0xFFF7 and the frame
;;; stack), and covered by every window block (0x11000 bytes).
;;; %TLS-PREPARE-BLOCK keeps it, so a reused block reuses its reservation.
;;; Past the extension, or when the reservation is refused, the push is
;;; LOUD: it records #x0F0F at 0x10000CB0 and longjmps to the armed frame --
;;; the one enclosing the form whose push failed -- which receives a
;;; HANDLER-STACK-EXHAUSTED (a STORAGE-CONDITION) from %TAKE-PENDING-FAULT.
;;; The failed frame was never stored, so the stack stays balanced and every
;;; enclosing cleanup runs.  Window word +0x5608 is a test-only lower limit
;;; on extension frames (x86-64's, likewise cleared by %TLS-PREPARE-BLOCK).
;;;
;;; BARE METAL has no mmap.  Its windows are 0x20000 apart (the Zero's
;;; per-record windows at 0x10400000 + i*0x20000; main's at 0x10000000 with
;;; nothing else below 0x10020000), so the frames may run to window +0x20000:
;;; +A64-HSTACK-BARE-FRAMES+.  The next push is the same loud overflow
;;; instead of a store into whatever follows.
;;;
;;; Frames hold no Lisp objects (raw SP / FP / IP), so no collector scans
;;; them and the extension needs no root scan.
;;; (The geometry constants are defined with THE PER-THREAD WINDOW, AARCH64:
;;; the fault stub's inline pop uses them too.)

(defun a64-hstack-bcond (buf cc label)
  (let ((i (a64-current-index buf))) (a64-bcond buf cc 0) (a64-add-fixup buf i label :bcond)))

(defun a64-hstack-cbz (buf reg label)
  (let ((i (a64-current-index buf)))
    (a64-emit buf (logior #xB4000000 reg))
    (a64-add-fixup buf i label :cbz)))

(defun a64-hstack-b (buf label)
  (let ((i (a64-current-index buf))) (a64-b buf 0) (a64-add-fixup buf i label :b)))

(defun a64-hstack-frame-addr (buf rd base index)
  "RD := BASE + INDEX*24 (two shifted-register adds; RD /= INDEX)."
  (a64-add-reg buf rd base index 0 4)
  (a64-add-reg buf rd rd index 0 3))

(defun a64-hstack-slots (buf rd scratch)
  "RD := THIS thread's armed-frame slots (0x10000180)."
  (a64-load-real-addr buf rd (conv-real #x10000180))
  (a64-add-thread-delta buf rd scratch))

(defun a64-hstack-ext-word (buf rd scratch addr)
  "RD := the address of THIS thread's window word ADDR (+0x5600 / +0x5608)."
  (a64-load-real-addr buf rd (conv-real addr))
  (a64-add-thread-delta buf rd scratch))

(defun a64-hstack-copy (buf from to)
  "[TO+0..16] := [FROM+0..16] through x13."
  (dolist (off '(0 8 16))
    (a64-ldr-unsigned buf +a64-x13+ from off)
    (a64-str-unsigned buf +a64-x13+ to off)))

(defun emit-aarch64-hstack-overflow (buf)
  "The loud end of a push that cannot store its frame (entered by branch from
   inside the push helper).  Record #x0F0F for %TAKE-PENDING-FAULT -- the
   channel a hardware fault uses, since this code cannot allocate a
   condition -- and LONGJMP to the armed frame exactly as TRAP #x0511 does:
   take its SP / FP / IP, pop (which uncovers the frame below it), resume
   there with x0 = T.  The pop touches only x9..x13 (and the call x16 under
   the absolute in-module call mode), so x14 / x15 / x17 carry the target
   across it.  Nothing armed cannot happen at a push this deep, but
   if it does, BRK: a stop, never a branch through a zero frame."
  ;; THIS thread's record when threaded (THE FAULT RECORD IS PER THREAD).
  (a64-load-fault-code-addr buf +a64-x13+ +a64-x12+)
  (a64-movz buf +a64-x12+ +a64-hstack-overflow-code+ 0)
  (if (a64-fault-rec-p)
      (a64-str-unsigned buf +a64-x12+ +a64-x13+ 0)      ; STR x12: the whole word
      (a64-str-width buf +a64-x12+ +a64-x13+ 0 2))      ; STR w12
  (a64-hstack-slots buf +a64-x12+ +a64-x13+)
  (a64-ldr-unsigned buf +a64-x14+ +a64-x12+ 0)
  (a64-ldr-unsigned buf +a64-x15+ +a64-x12+ 8)
  (a64-ldr-unsigned buf +a64-x17+ +a64-x12+ 16)
  (let ((armed (incf *mvm-label-counter*)))
    (let ((i (a64-current-index buf)))
      (a64-emit buf (logior #xB5000000 +a64-x14+))      ; CBNZ x14, armed
      (a64-add-fixup buf i armed :cbz))
    (a64-brk buf +a64-hstack-overflow-code+)
    (a64-set-label buf armed))
  (a64-emit-call-label buf *aarch64-handler-pop-label*)
  (a64-add-imm buf +a64-sp+ +a64-x14+ 0)                ; mov sp, x14
  (a64-mov-reg buf +a64-x29+ +a64-x15+)
  (a64-load-imm64 buf +a64-x0+ #xDEAD1009)
  (a64-br buf +a64-x17+))

(defun emit-aarch64-hstack-reserve (buf have-ext overflow)
  "Hosted, first push past the window on this window: reserve the extension.
   mmap(0, frames*24, PROT_READ|PROT_WRITE,
        MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0); on success store its
   address in the window word and continue at HAVE-EXT with it in x11, on
   -errno go to OVERFLOW.  The syscall's argument registers (live values of
   the caller) are saved and restored; x9 / x10 survive SVC (only x0 changes,
   on Darwin too -- the shim's stub preserves everything else; A64-SVC itself
   keeps x30 and uses x16, which is dead at every helper call)."
  (a64-stp-pre buf +a64-x0+ +a64-x1+ +a64-sp+ -64)
  (a64-stp-offset buf +a64-x2+ +a64-x3+ +a64-sp+ 16)
  (a64-stp-offset buf +a64-x4+ +a64-x5+ +a64-sp+ 32)
  (a64-stp-offset buf +a64-x8+ +a64-x9+ +a64-sp+ 48)
  (a64-movz buf +a64-x0+ 0 0)
  (a64-load-imm64 buf +a64-x1+ (* 24 +a64-hstack-ext-frames+))
  (a64-movz buf +a64-x2+ 3 0)                           ; PROT_READ|PROT_WRITE
  (a64-movz buf +a64-x3+ #x4022 0)                      ; PRIVATE|ANON|NORESERVE
  (a64-movn buf +a64-x4+ 0 0)                           ; fd -1
  (a64-movz buf +a64-x5+ 0 0)
  (a64-movz buf +a64-x8+ 222 0)                         ; mmap
  (a64-svc buf 0)
  (a64-mov-reg buf +a64-x11+ +a64-x0+)
  (a64-ldp-offset buf +a64-x8+ +a64-x9+ +a64-sp+ 48)
  (a64-ldp-offset buf +a64-x4+ +a64-x5+ +a64-sp+ 32)
  (a64-ldp-offset buf +a64-x2+ +a64-x3+ +a64-sp+ 16)
  (a64-ldp-post buf +a64-x0+ +a64-x1+ +a64-sp+ 64)
  (a64-movn buf +a64-x12+ #xFFF 0)                      ; -4096
  (a64-cmp-reg buf +a64-x11+ +a64-x12+)
  (a64-hstack-bcond buf #x8 overflow)                   ; B.HI: -errno, refused
  (a64-hstack-ext-word buf +a64-x12+ +a64-x13+ +a64-hstack-ext-addr+)
  (a64-str-unsigned buf +a64-x11+ +a64-x12+ 0)
  (a64-hstack-b buf have-ext))

(defun emit-aarch64-handler-push-pop (buf)
  "The push and pop helpers.  Both are leaves that touch only x9..x13 on
   every path that returns (the first push past the window also makes a
   syscall, saving what it needs); the overflow path does not return.
     push: frame[depth] := [0x10000180..190], depth += 1
     pop:  depth = 0: zero 0x10000180..190;  else depth -= 1,
           [0x10000180..190] := frame[depth]
   frame[i] = window +0x10008 + i*24 for i below the window capacity, and
   (hosted) [+0x5600] + (i - 170)*24 above it.  See THE HANDLER-FRAME STACK
   HAS NO SILENT CEILING (AArch64) above."
  (let* ((hosted *aarch64-linux-mode*)
         (cap (if hosted +a64-hstack-win-frames+ +a64-hstack-bare-frames+))
         (ext (incf *mvm-label-counter*))
         (have-ext (incf *mvm-label-counter*))
         (reserve (incf *mvm-label-counter*))
         (overflow (incf *mvm-label-counter*))
         (store (incf *mvm-label-counter*)))
    ;; ---- PUSH helper ----
    (a64-set-label buf *aarch64-handler-push-label*)
    (a64-load-real-addr buf +a64-x9+ (conv-real #x10010000))
    (a64-add-thread-delta buf +a64-x9+ +a64-x10+)       ; THIS thread's stack
    (a64-ldr-unsigned buf +a64-x10+ +a64-x9+ 0)         ; depth
    ;; SIGNED: a real depth is never negative, and the minimal QEMU-virt image
    ;; (boot-aarch64 EMIT-AARCH64-ENTRY: MMU off, so the window is the PCIe
    ;; MMIO hole, whose reads come back all ones, and SETJMP's landing points
    ;; x18 there too) reads its depth as -1.  Its frame stack never held
    ;; anything; a signed test leaves that image as it was (arch-ladder r19)
    ;; instead of sending its first push to the overflow.
    (a64-cmp-imm buf +a64-x10+ cap)
    (a64-hstack-bcond buf +cc-ge+ (if hosted ext overflow))
    ;; window frame: x11 = &depth + 8 + depth*24
    (a64-add-imm buf +a64-x11+ +a64-x9+ 8)
    (a64-hstack-frame-addr buf +a64-x11+ +a64-x11+ +a64-x10+)
    (a64-set-label buf store)
    (a64-hstack-slots buf +a64-x12+ +a64-x13+)
    (a64-hstack-copy buf +a64-x12+ +a64-x11+)
    (a64-add-imm buf +a64-x10+ +a64-x10+ 1)
    (a64-str-unsigned buf +a64-x10+ +a64-x9+ 0)
    (a64-ret buf)
    (when hosted
      ;; extension frame: x11 = [ext] + (depth - 170)*24
      (a64-set-label buf ext)
      (a64-hstack-ext-word buf +a64-x11+ +a64-x12+ +a64-hstack-ext-addr+)
      (a64-ldr-unsigned buf +a64-x11+ +a64-x11+ 0)
      (a64-hstack-cbz buf +a64-x11+ reserve)
      (a64-set-label buf have-ext)
      (a64-sub-imm buf +a64-x12+ +a64-x10+ +a64-hstack-win-frames+)
      (a64-movz buf +a64-x13+ (ash +a64-hstack-ext-frames+ -16) 1)
      (a64-cmp-reg buf +a64-x12+ +a64-x13+)
      (a64-hstack-bcond buf +cc-cs+ overflow)
      ;; the test-only lower limit, when one is set
      (let ((no-limit (incf *mvm-label-counter*)))
        (a64-hstack-ext-word buf +a64-x13+ +a64-x11+ +a64-hstack-ext-limit-addr+)
        (a64-ldr-unsigned buf +a64-x13+ +a64-x13+ 0)
        (a64-hstack-cbz buf +a64-x13+ no-limit)
        (a64-cmp-reg buf +a64-x12+ +a64-x13+)
        (a64-hstack-bcond buf +cc-cs+ overflow)
        (a64-set-label buf no-limit))
      ;; x11 was the delta scratch above: reload the extension base
      (a64-hstack-ext-word buf +a64-x11+ +a64-x13+ +a64-hstack-ext-addr+)
      (a64-ldr-unsigned buf +a64-x11+ +a64-x11+ 0)
      (a64-hstack-frame-addr buf +a64-x11+ +a64-x11+ +a64-x12+)
      (a64-hstack-b buf store)
      (a64-set-label buf reserve)
      (emit-aarch64-hstack-reserve buf have-ext overflow))
    (a64-set-label buf overflow)
    (emit-aarch64-hstack-overflow buf))
  ;; ---- POP helper ----
  (let ((nz (incf *mvm-label-counter*))
        (ext (incf *mvm-label-counter*))
        (load (incf *mvm-label-counter*)))
    (a64-set-label buf *aarch64-handler-pop-label*)
    (a64-load-real-addr buf +a64-x9+ (conv-real #x10010000))
    (a64-add-thread-delta buf +a64-x9+ +a64-x10+)       ; THIS thread's stack
    (a64-ldr-unsigned buf +a64-x10+ +a64-x9+ 0)
    (let ((i (a64-current-index buf)))
      (a64-emit buf (logior #xB5000000 +a64-x10+))      ; CBNZ x10, nz
      (a64-add-fixup buf i nz :cbz))
    ;; depth == 0: zero 0x180/188/190 and return
    (a64-hstack-slots buf +a64-x12+ +a64-x13+)
    (a64-str-unsigned buf +a64-xzr+ +a64-x12+ 0)
    (a64-str-unsigned buf +a64-xzr+ +a64-x12+ 8)
    (a64-str-unsigned buf +a64-xzr+ +a64-x12+ 16)
    (a64-ret buf)
    ;; depth > 0: decrement, restore from frame[new depth]
    (a64-set-label buf nz)
    (a64-sub-imm buf +a64-x10+ +a64-x10+ 1)
    (a64-str-unsigned buf +a64-x10+ +a64-x9+ 0)
    (when *aarch64-linux-mode*
      (a64-cmp-imm buf +a64-x10+ +a64-hstack-win-frames+)
      (a64-hstack-bcond buf +cc-ge+ ext))                ; signed, as the push's
    (a64-add-imm buf +a64-x11+ +a64-x9+ 8)
    (a64-hstack-frame-addr buf +a64-x11+ +a64-x11+ +a64-x10+)
    (a64-set-label buf load)
    (a64-hstack-slots buf +a64-x12+ +a64-x13+)
    (a64-hstack-copy buf +a64-x11+ +a64-x12+)
    (a64-ret buf)
    (when *aarch64-linux-mode*
      ;; extension frame (the push that stored it reserved the extension)
      (a64-set-label buf ext)
      (a64-hstack-ext-word buf +a64-x11+ +a64-x12+ +a64-hstack-ext-addr+)
      (a64-ldr-unsigned buf +a64-x11+ +a64-x11+ 0)
      (a64-sub-imm buf +a64-x12+ +a64-x10+ +a64-hstack-win-frames+)
      (a64-hstack-frame-addr buf +a64-x11+ +a64-x11+ +a64-x12+)
      (a64-hstack-b buf load))))

(defun emit-aarch64-handler-helpers (buf)
  "If *aarch64-handler-push-label* / *aarch64-handler-pop-label* are
   bound (non-nil), emit the push and pop helpers into BUF and set
   those labels at the entry points.  No-op otherwise — non-unified
   callers don't pay for this."
  (when (and *aarch64-handler-push-label* *aarch64-handler-pop-label*)
    (a64-tramp-mark 13)
    (emit-aarch64-handler-push-pop buf))
  ;; ---- GC trampoline ----
  ;; Called by +op-gc-check+ when x24 (alloc ptr) >= x25 (alloc limit).
  ;; Saves caller-saved regs, stashes x24/x25/pre-entry-SP into GC
  ;; metadata slots, invokes %gc-collect, reloads x24/x25 from the
  ;; (updated) metadata, restores caller regs, RETs.
  ;;
  ;; Frame layout (240 bytes, 16-byte aligned).  Saves ALL non-SP
  ;; integer regs except x24/x25 (which are the GC's input, not preserved)
  ;; and x28 (unused by Modus codegen) so any caller-saved or
  ;; Modus-global register that %gc-collect's compiled body touches
  ;; round-trips intact through the trampoline:
  ;;   [sp+  0..  7] x0   [sp+  8.. 15] x1   (STP pair)
  ;;   [sp+ 16.. 23] x2   [sp+ 24.. 31] x3
  ;;   [sp+ 32.. 39] x4   [sp+ 40.. 47] x5
  ;;   [sp+ 48.. 55] x6   [sp+ 56.. 63] x7
  ;;   [sp+ 64.. 71] x8   [sp+ 72.. 79] x9
  ;;   [sp+ 80.. 87] x10  [sp+ 88.. 95] x11
  ;;   [sp+ 96..103] x12  [sp+104..111] x13
  ;;   [sp+112..119] x14  [sp+120..127] x15
  ;;   [sp+128..135] x16  [sp+136..143] x17
  ;;   [sp+144..151] x18  [sp+152..159] x19
  ;;   [sp+160..167] x20  [sp+168..175] x21
  ;;   [sp+176..183] x22  [sp+184..191] x23
  ;;   [sp+192..199] x26  [sp+200..207] x27
  ;;   [sp+208..215] x29 (FP) [sp+216..223] x30 (LR)
  ;;   [sp+224..239] padding (2 slots)
  ;; WS4-AA64 #160 Stage 1: when *aarch64-gc-native-mcgc*, emit the NATIVE
  ;; Cheney collector at the trampoline label (no Lisp %gc-collect needed);
  ;; otherwise the Lisp-%gc-collect-calling trampoline below (unchanged).
  ;; Runtime JIT pages call the BAKED trampoline through x28 (via-bl off), so
  ;; a per-page copy is dead code: ~1 ms and a few KB per page (measured
  ;; 2026-09-03, 269 of 302 pages), emitted against runtime flag values that
  ;; need not match the baked ones.  Emit it only where it can be called.
  (when (and *aarch64-gc-native-mcgc* *aarch64-gc-trampoline-label*
             (not (and *aarch64-jit-mode*
                       (not *aarch64-gc-trampoline-call-via-bl*))))
    (a64-runtime-mark buf "<runtime: native collector>")
    (emit-aarch64-native-gc-trampoline buf))
  (when (and (not *aarch64-gc-native-mcgc*)
             *aarch64-gc-trampoline-label*
             *aarch64-gc-collect-bytecode-offset*)
    (a64-set-label buf *aarch64-gc-trampoline-label*)
    ;; Save x0..x17 as nine STP pairs (also allocates 240-byte frame
    ;; via the first pair's pre-index).
    (a64-stp-pre    buf +a64-x0+  +a64-x1+  +a64-sp+ -240)
    (a64-stp-offset buf +a64-x2+  +a64-x3+  +a64-sp+ 16)
    (a64-stp-offset buf +a64-x4+  +a64-x5+  +a64-sp+ 32)
    (a64-stp-offset buf +a64-x6+  +a64-x7+  +a64-sp+ 48)
    (a64-stp-offset buf +a64-x8+  +a64-x9+  +a64-sp+ 64)
    (a64-stp-offset buf +a64-x10+ +a64-x11+ +a64-sp+ 80)
    (a64-stp-offset buf +a64-x12+ +a64-x13+ +a64-sp+ 96)
    (a64-stp-offset buf +a64-x14+ +a64-x15+ +a64-sp+ 112)
    (a64-stp-offset buf +a64-x16+ +a64-x17+ +a64-sp+ 128)
    ;; Save x18 (platform reg used for some traps), x19..x23 (AAPCS
    ;; callee-saved — Modus's vreg spill slots), x26 (NIL), x27 (CENV),
    ;; x29 (FP), x30 (LR).  x28 is not defined as a constant and is
    ;; unused by Modus codegen, so we skip it.
    (a64-str-unsigned buf +a64-x18+ +a64-sp+ 144)
    (a64-str-unsigned buf +a64-x19+ +a64-sp+ 152)
    (a64-str-unsigned buf +a64-x20+ +a64-sp+ 160)
    (a64-str-unsigned buf +a64-x21+ +a64-sp+ 168)
    (a64-str-unsigned buf +a64-x22+ +a64-sp+ 176)
    (a64-str-unsigned buf +a64-x23+ +a64-sp+ 184)
    (a64-str-unsigned buf +a64-x26+ +a64-sp+ 192)
    (a64-str-unsigned buf +a64-x27+ +a64-sp+ 200)
    (a64-str-unsigned buf +a64-x29+ +a64-sp+ 208)
    (a64-str-unsigned buf +a64-x30+ +a64-sp+ 216)
    ;; RAW-ADDR-AUDIT: the trampoline writes RAW byte addresses (x24,
    ;; x25, SP+240) but %gc-collect reads them via (mem-ref ADDR :u64)
    ;; which treats the loaded bits as a Lisp value (low-bit-0 fixnum
    ;; = value/2).  To keep the round-trip lossless we LSL by 1 before
    ;; STR and ASR by 1 after LDR — that way the bytes deposited at
    ;; 0x10000068/70/78 match what mem-ref :u64 will reconstruct as the
    ;; raw byte address back in Lisp.  Without this the trampoline
    ;; "succeeds" (we even see %gc-collect's '12345' progress markers)
    ;; and *then* the runtime silently corrupts itself.  Any future
    ;; raw-address slot that's read on both the native and Lisp sides
    ;; needs the same SHL/ASR-by-1 dance — see also
    ;; reference_aarch64_gc_trampoline.md for the original debugging.
    ;;
    ;; STAGE 3: ALL THREE SLOTS BELONG TO THE ACTIVE REGION, NOT REGION 0.
    ;; This shim used to write 0x10000068/70/78 — region 0's saved_sp / alloc /
    ;; limit — no matter which region the %gc-collect it is about to call was
    ;; going to evacuate.  x16 now holds the active region's control block for
    ;; all three (ZERO MEANS REGION 0, so a single-region image writes exactly
    ;; the three addresses it always did).
    (a64-load-gc-region buf +a64-x16+ +a64-x17+)
    ;; Stash x24 (alloc ptr) → region+0x30.  %gc-collect reads this
    ;; via (mem-ref ADDR :u64) and treats the result as a Lisp
    ;; integer.  Modus tags fixnums by SHL 1, so the stored 64-bit
    ;; word must already be SHL'd: we LSL x24 by 1 before storing,
    ;; and on the way back out (after %gc-collect) we ASR by 1.
    (a64-lsl-imm buf +a64-x17+ +a64-x24+ 1)       ; x17 = x24 << 1 (Lisp-tagged)
    (a64-str-unsigned buf +a64-x17+ +a64-x16+ +gc-off-saved-alloc+)
    ;; Stash x25 (alloc limit) → region+0x38 (same SHL convention).
    (a64-lsl-imm buf +a64-x17+ +a64-x25+ 1)
    (a64-str-unsigned buf +a64-x17+ +a64-x16+ +gc-off-saved-limit+)
    ;; Stash CURRENT SP → region+0x28, AND ONLY IF THAT FIELD SAYS RUNNING.
    ;; The trampoline's register-save area at [sp, sp+232) IS a root region:
    ;; any tagged pointer in x0..x23/x26/x27 that's now sitting on the stack
    ;; must be forwarded by the GC scan or its restore at trampoline exit
    ;; uncovers a stale pre-GC pointer.  Pre-GC bug: we used SP+240
    ;; here, which skipped past the saved-reg frame and missed roots
    ;; — the kernel "worked" until a saved closure pointer landed in
    ;; the saved-reg frame and the post-GC restore handed it back as
    ;; a forwarding-tagged value, which then took funcall to a stale
    ;; object and wedged the runtime.  Stored SHL'd to match
    ;; (mem-ref :u64)'s tagging convention on the Lisp side.
    ;;
    ;; THIS SHIM IS THE ONLY COLLECTOR ENTRY POINT IN THE TREE THAT WRITES
    ;; +0x28 (translate-x64's trampoline holds RBP and translate-i386 holds ESP,
    ;; so both only READ it), and that is why it is the only one that has to
    ;; put back what it found.  Two separate requirements, both live:
    ;;
    ;;   RUNNING (field = 0).  The field must be given the live SP, because the
    ;;   Lisp %gc-collect this is about to call reads the window's low end out
    ;;   of memory and has no other way to learn it.
    ;;
    ;;   PARKED (field != 0).  The field must NOT be touched: it holds the SP
    ;;   the context switch recorded on that actor's OWN stack, and clobbering
    ;;   it hands the collector the wrong stack and drops every root the parked
    ;;   actor holds.  This case IS reachable — %gc-collect-here collects the
    ;;   ACTIVE region, and gc.lisp's stage-1/2/3 selftests deliberately make a
    ;;   region active WHILE parked and collect it from there.
    ;;
    ;; AND THE FIELD MUST BE RESTORED ON THE WAY OUT.  A conditional write with
    ;; no restore satisfies both requirements above and is still WRONG, because
    ;; nothing else ever clears the field: %gc-collect only reads it into a
    ;; local, and the tail of this shim only reloads x24/x25.  So the first
    ;; collection leaves the live SP behind FOREVER, and the second one takes
    ;; the PARKED branch on a value that is not a parked SP at all — it scans
    ;; [SP-of-the-FIRST-collection, stack_base).  Stacks grow down, so a deeper
    ;; second collection (the normal case: GC triggers from arbitrary alloc
    ;; sites at arbitrary depths) gets a window starting ABOVE its own live
    ;; frames, missing every one of them INCLUDING the register-save area at
    ;; [sp, sp+232) that the block above just filled.  Those roots are never
    ;; forwarded, from-space is reclaimed under them, and the heap is silently
    ;; corrupted from the second collection onward.
    ;;
    ;; MEASURED, on a bare-metal shim-path RPi image under QEMU: two forced
    ;; collections of one carved region, the second 200 frames deeper, with a
    ;; 2000-link chain rooted ONLY by the deep frame's own local.  Without the
    ;; restore, saved_sp read 0x07FFE028 after the FIRST collection and the
    ;; second collection left 16 live bytes — the whole chain uncopied — where
    ;; the correct answer is 32016.  test/region-gc-depth.lisp is that probe.
    ;;
    ;; So: stash the ORIGINAL in the frame's spare slot, install the live SP
    ;; only if the original said RUNNING, and put the original back after the
    ;; call.  The shim then leaves no trace, exactly as translate-x64 does by
    ;; never writing at all — and it is correct whether the region it collects
    ;; is running or parked.
    (a64-ldr-unsigned buf +a64-x17+ +a64-x16+ +gc-off-saved-sp+)
    (a64-str-unsigned buf +a64-x17+ +a64-sp+ 224)   ; frame slot 224 = spare
    (let ((sp-done (incf *mvm-label-counter*)))
      (a64-cmp-imm buf +a64-x17+ 0)
      (let ((i (a64-current-index buf)))
        (a64-bcond buf +cc-ne+ 0) (a64-add-fixup buf i sp-done :bcond))
      ;; LSL encodes reg 31 as XZR, so (lsl x17, sp, 1) produced (lsl x17, xzr, 1)
      ;; = 0, and every GC stored saved_rsp = 0.  Move SP to x17 via ADD-IMM
      ;; (which encodes reg 31 as SP) FIRST, then shift.  Diagnosed via gdb
      ;; watchpoint on 0x10000068 (2026-05-17): str x17, [x16] preceded by
      ;; lsl x17, xzr, #1 — caught the offending instruction.
      (a64-add-imm buf +a64-x17+ +a64-sp+ 0)      ; mov x17, sp
      (a64-lsl-imm buf +a64-x17+ +a64-x17+ 1)     ; x17 = SP << 1
      (a64-str-unsigned buf +a64-x17+ +a64-x16+ +gc-off-saved-sp+)
      (a64-set-label buf sp-done))
    ;; Set NARGS = 0 for the %gc-collect call (the ABI puts nargs at
    ;; raw u32 slot 0x10000150; only matters if the callee has an
    ;; arity check, but emit it for parity with the standard call
    ;; sequence).
    (a64-load-tls-addr buf +a64-x17+ #x10000150 +a64-x16+)
    (a64-movz buf +a64-x16+ 0 0)
    ;; STUR w16, [x17] — 32-bit store; reuse a64-emit raw.
    (a64-emit buf (logior #xB8000010                ; STUR Wt, [Xn, #imm9]
                          (ash 0 12)                ; imm9 = 0
                          (ash 17 5)                ; Rn = x17
                          16))                      ; Rt = w16
    ;; Call %gc-collect via fn-addr-patched MOVZ+MOVK+BLR.  The
    ;; cross-link patcher will fill in the imm16 fields once
    ;; %gc-collect's native-offset is known.
    ;;
    ;; The patcher (apply-aarch64-fn-addr-patches in cross.lisp) ORs
    ;; the loaded vaddr with +tag-function+ (3) per TAG-PLAN.md.  We
    ;; SUB-3 here to strip the tag before BLR — same convention as
    ;; +op-call-ind+.  Without this strip, BLR targets a tagged
    ;; misaligned address and faults with sync exception when GC
    ;; first triggers.  Diagnosed via gdb at T:13637 wedge:
    ;; ELR_EL1=FAR_EL1=(gc-collect-entry|3), entry-4 handler reached
    ;; HALT loop because slot 180/1C0 were both unarmed at that
    ;; inter-test moment.
    (let ((movz-byte-pos
           (* (- (a64-current-index buf)
                 (or *aarch64-translated-start-idx* 0))
              4)))
      (push (cons movz-byte-pos *aarch64-gc-collect-bytecode-offset*)
            *aarch64-fn-addr-patches*))
    (a64-emit-code-addr-placeholder buf +a64-x16+)   ; placeholder: patched with a code address
    (a64-sub-imm buf +a64-x16+ +a64-x16+ 3)   ; strip +tag-function+
    (a64-blr buf +a64-x16+)
    ;; Reload x24, x25 from (now-updated) metadata OF THE ACTIVE REGION.
    ;; %gc-collect wrote these via (setf (mem-ref ADDR :u64) FREE-PTR) — and
    ;; since Lisp fixnums are stored SHL'd in registers, :u64 emits
    ;; the SHL'd 64-bit pattern.  ASR by 1 to recover the raw address.
    ;; The base is resolved again because x16 is scratch across the call;
    ;; %gc-collect does not switch regions, so it is the same block.
    (a64-load-gc-region buf +a64-x16+ +a64-x17+)
    (a64-ldr-unsigned buf +a64-x24+ +a64-x16+ +gc-off-saved-alloc+)
    (a64-asr-imm buf +a64-x24+ +a64-x24+ 1)
    (a64-ldr-unsigned buf +a64-x25+ +a64-x16+ +gc-off-saved-limit+)
    (a64-asr-imm buf +a64-x25+ +a64-x25+ 1)
    ;; PUT BACK WHAT WE FOUND at +0x28 — see the long note at the write above.
    ;; Restoring a 0 is what keeps the NEXT collection's window fresh; restoring
    ;; a parked SP is what keeps a parked actor's root window intact.  The
    ;; region cannot have changed: %gc-collect does not switch regions.
    (a64-ldr-unsigned buf +a64-x17+ +a64-sp+ 224)
    (a64-str-unsigned buf +a64-x17+ +a64-x16+ +gc-off-saved-sp+)
    ;; Restore caller-saved regs and frame.
    (a64-ldr-unsigned buf +a64-x30+ +a64-sp+ 216)
    (a64-ldr-unsigned buf +a64-x29+ +a64-sp+ 208)
    (a64-ldr-unsigned buf +a64-x27+ +a64-sp+ 200)
    (a64-ldr-unsigned buf +a64-x26+ +a64-sp+ 192)
    (a64-ldr-unsigned buf +a64-x23+ +a64-sp+ 184)
    (a64-ldr-unsigned buf +a64-x22+ +a64-sp+ 176)
    (a64-ldr-unsigned buf +a64-x21+ +a64-sp+ 168)
    (a64-ldr-unsigned buf +a64-x20+ +a64-sp+ 160)
    (a64-ldr-unsigned buf +a64-x19+ +a64-sp+ 152)
    (a64-ldr-unsigned buf +a64-x18+ +a64-sp+ 144)
    (a64-ldp-offset buf +a64-x16+ +a64-x17+ +a64-sp+ 128)
    (a64-ldp-offset buf +a64-x14+ +a64-x15+ +a64-sp+ 112)
    (a64-ldp-offset buf +a64-x12+ +a64-x13+ +a64-sp+ 96)
    (a64-ldp-offset buf +a64-x10+ +a64-x11+ +a64-sp+ 80)
    (a64-ldp-offset buf +a64-x8+  +a64-x9+  +a64-sp+ 64)
    (a64-ldp-offset buf +a64-x6+  +a64-x7+  +a64-sp+ 48)
    (a64-ldp-offset buf +a64-x4+  +a64-x5+  +a64-sp+ 32)
    (a64-ldp-offset buf +a64-x2+  +a64-x3+  +a64-sp+ 16)
    (a64-ldp-post buf +a64-x0+ +a64-x1+ +a64-sp+ 240)
    (a64-ret buf)))

;;; ============================================================
;;; Main Translation Entry Point
;;; ============================================================

(defun translate-mvm-to-aarch64 (bytecode function-table)
  "Translate MVM bytecode to AArch64 native code.
   BYTECODE is a vector of (unsigned-byte 8) containing MVM instructions.
   FUNCTION-TABLE is a hash table mapping function index → MVM byte offset,
   or NIL if translation is for a single function body.

   Returns (values a64-buffer fn-offset-map) where fn-offset-map maps
   MVM bytecode offset → native byte offset for each function entry point.

   The translation proceeds in multiple passes:
     1. Decode all MVM instructions
     2. Build byte-offset → label mapping for branch targets
     3. Emit prologue
     4. Translate each instruction, recording native label positions
     5. Emit epilogue
     6. Resolve all branch fixups (skipped if appending into a shared
        buffer; caller resolves once after all emit)."
  ;; Reset the li-const patch list for a fresh module translation
  ;; (single-function translations — function-table nil — must not
  ;; drop a pending module's patches).
  (when function-table
    (setf *aarch64-li-const-patches* nil)
    ;; #282: the constvec high-water mark is per-module for the same reason.
    (setf *aarch64-li-constvec-max* -1))
  ;; WS4 aarch64 Stage 3/4: fresh JIT call-reloc + fn-addr-reloc lists per module
  ;; (only populated under *aarch64-jit-mode*; nil otherwise so image-build
  ;; codegen is unchanged).
  (setf *aarch64-call-relocs* nil)
  (setf *aarch64-jit-adrp-fixups* nil)
  (setf *aarch64-call-reloc-nargs* nil)
  (setf *aarch64-last-set-nargs* nil)
  (setf *aarch64-fn-addr-relocs* nil)
  (setf *aarch64-fn-addr-local-relocs* nil)
  (a64-slot-cache-flush)   ; never inherit a previous translation's state
  (setq *a64-ssg-label* nil *a64-card-label* nil)
  (setq *a64-mark-start-label* nil *a64-mark-cons-label* nil *a64-cold-stubs* nil)
  (let* ((buf (or *aarch64-translate-into-buf* (make-a64-buffer)))
         ;; Index (instruction units) where translated code starts within
         ;; buf.  Zero when buf is a fresh one; non-zero when we're
         ;; appending into a pre-filled boot buffer.  fn-entry-offsets
         ;; are stored RELATIVE TO THIS START so existing downstream code
         ;; (kernel-image-entry-point arithmetic, JMP/B emission, etc.)
         ;; doesn't have to know whether the buffer was shared.
         (translated-start-idx (a64-buffer-position buf))
         ;; *aarch64-translated-start-idx* is SETQ'd in the body below, NOT
         ;; LET*-bound here.  op-fn-addr (a deep callee) reads it to record each
         ;; fn-addr patch site RELATIVE to the translated region.  IN-IMAGE a
         ;; compiled LET of a special does not reach that deep callee (same
         ;; limitation as the :into-buf / genarith bugs), so it read the global
         ;; (NIL->0), mis-recorded absolute byte-positions, and
         ;; apply-aarch64-fn-addr-patches double-counted the boot preamble ->
         ;; nested-lambda closure code-slots left unpatched (0 -> OR-3 -> 0x3 ->
         ;; blr 0 -> SIGSEGV on funcall).  A global SETQ reaches the callee
         ;; in-image.  Byte-neutral host-side: the LET* already propagated there
         ;; and nothing reads the var after the translate returns.
         (limit (length bytecode))
         (mvm-to-native-label (make-hash-table :test 'equal))
         ;; Track function entry positions: bytecode-offset → native-byte-offset
         (fn-entry-offsets (make-hash-table :test 'eql))
         (fn-bc-offsets (make-hash-table :test 'eql))
         ;; targets of backward branches (loop headers), aligned to 16 bytes in pass 1
         (loop-headers (make-hash-table :test 'eql))
         ;; function entry -> its slots' register homes (%A64-HOMES-PLAN)
         (fn-homes (make-hash-table :test 'eql))
         (align-loops (not (equal (and (fboundp (quote %ira-env)) (funcall (quote %ira-env) "MODUS_ALIGN_LOOPS"))
                                  "0"))))

    ;; Expose to trap-time code (op-fn-addr patch-site recorder) via a global
    ;; SETQ, not a LET* binding — see the note at translated-start-idx above.
    (setq *aarch64-translated-start-idx* translated-start-idx)

    ;; Pre-register function entry points in the label table
    (when function-table
      (maphash (lambda (func-idx mvm-offset)
                 (let ((label (incf *mvm-label-counter*)))
                   (setf (gethash (list :func func-idx) mvm-to-native-label) label)
                   (setf (gethash mvm-offset mvm-to-native-label) label)
                   ;; Remember this bytecode offset is a function entry
                   (setf (gethash mvm-offset fn-bc-offsets) t)))
               function-table))

    ;; Pre-pass: register labels for ALL branch targets (including backward branches),
    ;; and note LOOP HEADERS for alignment below: the target of a backward BR that follows a
    ;; SAFEPOINT or YIELD -- the front end ends every loop's back edge that way.  Not every
    ;; backward branch: an out-of-line slow path branching back into a loop's body is one too, and
    ;; padding its target put NOPs in the middle of the hot path.
    (setq *a64-homes* nil)
    (let ((prev-op nil) (pos 0) (homes-on (and function-table (a64-homes-on-p))) (st nil) (st-at 0))
    (loop
      (when (and st (or (>= pos limit) (gethash pos fn-bc-offsets)))
        (let ((h (%a64-homes-plan st))) (when h (setf (gethash st-at fn-homes) h)))
        (setq st nil))
      (when (>= pos limit) (return nil))
      (when (and homes-on (gethash pos fn-bc-offsets)) (setq st (%a64-homes-start) st-at pos))
      (let* ((insn (%a64-decode-one bytecode pos))
             (op (decoded-mvm-insn-opcode insn))
             (operands (decoded-mvm-insn-operands insn)))
        (when st (%a64-homes-note st insn))
        (setq pos (+ pos (decoded-mvm-insn-size insn)))
        (when (and (>= op #x40) (<= op #x48))  ; BR through BNNULL
          (let* ((off-idx (if (or (= op #x47) (= op #x48)) 1 0))  ; BNULL/BNNULL have Vs first
                 (mvm-offset (nth off-idx operands))
                 (target-byte (+ (decoded-mvm-insn-offset insn)
                                 (decoded-mvm-insn-size insn)
                                 mvm-offset)))
            (when (and (<= target-byte (decoded-mvm-insn-offset insn))
                       (= op +op-br+)
                       (or (eql prev-op +op-safepoint+) (eql prev-op +op-yield+)))
              (setf (gethash target-byte loop-headers) t))
            (unless (gethash target-byte mvm-to-native-label)
              (setf (gethash target-byte mvm-to-native-label)
                    (incf *mvm-label-counter*)))))
        (setq prev-op op))))

    ;; Pass 1: Translate all instructions
    (setq *a64-slow-tails* nil *a64-fn-start-idx* (a64-current-index buf))
    (let ((skip 0) (win (%a64-window-new bytecode)))
    (loop
     (when (null (svref win 0)) (return nil))
     (let* ((tail (svref win 0)) (insn (car tail)))
      (if (> skip 0)
          ;; consumed by a shared cold call (A64-COLD-CALL-MATCH)
          (decf skip)
      (let ((mvm-off (decoded-mvm-insn-offset insn)))
        ;; the previous function's out-of-line overflow calls go before this one begins
        (when (gethash mvm-off fn-bc-offsets)
          (a64-flush-slow-tails buf)
          (setq *a64-homes* (gethash mvm-off fn-homes))
          (setq *a64-fn-start-idx* (a64-current-index buf)))
        ;; Function-entry alignment.  Fn pointers are tagged with
        ;; +tag-function+ (3) at LI-FUNC patch time (see cross.lisp
        ;; apply-aarch64-fn-addr-patches), and CALL-IND strips with
        ;; SUB-3 before BLR.  For the OR-3 to produce a clean tag
        ;; the raw native address must have low nibble 0, i.e.,
        ;; 16-byte aligned.
        ;;
        ;; The final native VA of an entry is
        ;;   load-addr + native-image-offset + target-native-offset
        ;;     = load-addr + translated-start-idx*4
        ;;                 + (current-index - translated-start-idx)*4
        ;;     = load-addr + current-index*4
        ;; Both supported load-addrs (QEMU virt 0x40080000, RPi
        ;; 0x80000) are 16-byte aligned, so the constraint reduces
        ;; to (current-index mod 4) == 0.  Pad with NOPs.
        ;;
        ;; Exception: Linux/AArch64 (ELF wrap) prepends 120 bytes of
        ;; ELF header before the native bytes — so the runtime VA is
        ;; (load + 120 + native_offset).  120 mod 16 = 8, which means
        ;; we need (native_offset mod 16 = 8) to land VAs on 16.
        ;; *aarch64-fn-align-offset* (defaults to 0 = legacy bare-metal)
        ;; carries that offset into the alignment loop.
        (when (gethash mvm-off fn-bc-offsets)
          (loop while (/= 0 (mod (+ (* (a64-current-index buf) 4)
                                    *aarch64-fn-align-offset*)
                                 16))
                do (a64-emit buf #xD503201F)))  ; NOP
        ;; LOOP HEADERS ON 16 BYTES.  Apple cores fetch and predict in aligned blocks: mill's
        ;; broadcast-add loop ran 1.41 or 1.85 ns an element depending only on whether its first
        ;; instruction sat on an 8-byte boundary -- each NOP of code added anywhere before it
        ;; flipped it (docs/ir-rework.md).  The padding runs once, on the way in; the back edge
        ;; lands after it.  MODUS_ALIGN_LOOPS=0 turns it off.
        (when (and align-loops (gethash mvm-off loop-headers) (not (gethash mvm-off fn-bc-offsets)))
          (a64-slot-cache-flush)
          (loop while (/= 0 (mod (+ (* (a64-current-index buf) 4) *aarch64-fn-align-offset*) 16))
                do (a64-emit buf #xD503201F)))  ; NOP
        ;; If this MVM offset has a label assigned (branch target),
        ;; record the native position for it now
        (let ((label (gethash mvm-off mvm-to-native-label)))
          (when label
            (a64-set-label buf label)))
        ;; THE CALL PAD.  A direct BL lands on the label above; the function
        ;; OBJECT (fn-entry-offsets, so every #'NAME and the symbol-function
        ;; table) is 16 bytes on, past four inert instructions.  Redefining a
        ;; kernel function at run time rewrites only these 16 bytes, into a
        ;; jump to NAME's late-binding thunk (%KERNEL-REDIRECT, mvm-eval), so
        ;; every direct caller sees the new definition while a caller holding
        ;; the OLD object still runs the old code.  ORR X17,XZR,X17 and not
        ;; NOP so the patcher can tell a pad from alignment padding (<= 3
        ;; NOPs).  Runtime-JIT code is late-bound through linkage cells and
        ;; has no pad.
        ;; The fourth is MOVZ X17,#(#x5200+N) instead when callers may pre-pack
        ;; this function's &rest list after N required arguments
        ;; (*fn-prepack-req*).
        (when (and (not *aarch64-no-call-pad*) (not *aarch64-jit-mode*)
                   (gethash mvm-off fn-bc-offsets))
          (dotimes (i 3) (a64-emit buf #xAA1103F1))
          (let ((pre (and *fn-prepack-req* (gethash mvm-off *fn-prepack-req*))))
            (a64-emit buf (if (and pre (< pre 256))
                              (logior #xD2800011 (ash (+ #x5200 pre) 5))
                              #xAA1103F1))))
        ;; Record native position for function entries.  Subtract
        ;; translated-start-idx so offsets stay relative to the start
        ;; of the translated region (whether or not buf was shared
        ;; with a boot preamble).
        (when (gethash mvm-off fn-bc-offsets)
          (setf (gethash mvm-off fn-entry-offsets)
                (* (- (a64-current-index buf) translated-start-idx) 4)))
        ;; A BOUNDS CHECK as one unsigned compare (A64-BOUNDS-CHECK-MATCH): the length load and the
        ;; CMP as written -- the length register stays written, the emitter promises that -- then
        ;; B.HS in place of BLT ... BGE.  The four instructions after this one are consumed.
        (let ((bad (a64-bounds-check-match tail mvm-to-native-label)))
          (when bad
            (translate-mvm-insn (third tail) buf mvm-to-native-label)
            (translate-mvm-insn (fourth tail) buf mvm-to-native-label)
            (let ((idx (a64-current-index buf)))
              (a64-bcond buf +cc-cs+ 0)
              (a64-add-fixup buf idx bad :bcond))
            (setq skip 4)))
        ;; Translate the instruction -- or, at a cold call, its shared stub
        (if (> skip 0)
            nil
        (multiple-value-bind (count target key)
            (and *a64-cold-stubs-on*
                 (gethash mvm-off mvm-to-native-label)
                 (not (gethash mvm-off fn-bc-offsets))
                 (a64-cold-call-match tail mvm-to-native-label fn-bc-offsets))
          (if count
              (progn (a64-emit-cold-call-site buf tail count target key mvm-to-native-label)
                     (setq skip (- count 1)))
              (translate-mvm-insn insn buf mvm-to-native-label)))))))
     (%a64-window-advance win bytecode)))

    ;; Any labels pointing to the end of the bytecode stream
    (let ((end-offset (length bytecode)))
      (let ((label (gethash end-offset mvm-to-native-label)))
        (when label
          (a64-set-label buf label))))

    ;; If we're emitting into a shared buffer AND handler-stack labels
    ;; are bound, append the push/pop helpers after all translated code.
    ;; They sit at the tail of native-code (past kernel-main and every
    ;; defun) so adding them doesn't shift any fn-entry-offset.  At
    ;; Phase 3(a) these are dead code — no trap BLs to them yet.
    (when *aarch64-translate-into-buf*
      (a64-runtime-mark buf "<runtime: handler helpers>")
      (emit-aarch64-handler-helpers buf))

    ;; The shared-store guard, when a store in this unit called it.
    (when *a64-ssg-label*
      (a64-runtime-mark buf "<runtime: shared-store guard>")
      (a64-emit-shared-store-guard-sub buf *a64-ssg-label*)
      (setq *a64-ssg-label* nil))
    ;; The card-marking barrier, when a store in this unit called it.
    (when *a64-card-label*
      (if (and *aarch64-translate-into-buf* (not *aarch64-jit-mode*))
          (unless (cdr *a64-card-image-label*)         ; the image's one copy
            (a64-runtime-mark buf "<runtime: card barrier>")
            (a64-emit-card-mark-sub buf *a64-card-label*)
            (setf (cdr *a64-card-image-label*) t))
          (a64-emit-card-mark-sub buf *a64-card-label*))
      (setq *a64-card-label* nil))
    ;; The GC bitmap marks, when an allocation in this unit called them.
    (a64-emit-mark-subs buf)

    ;; Pass 2: Resolve all branch fixups.  Skip if we're appending into
    ;; a shared buffer — the caller will resolve once after appending
    ;; its own emit (e.g. handler-stack helpers, IRQ vector BLs to those
    ;; helpers from boot code).
    (unless *aarch64-translate-into-buf*
      (a64-resolve-fixups buf))

    (values buf fn-entry-offsets)))

(defun translate-mvm-function (bytecode)
  "Translate a single MVM function body to AArch64 native code.
   Wraps the translated code with prologue and epilogue.
   Returns the native bytes as a (vector (unsigned-byte 8))."
  (let* ((buf (make-a64-buffer)))
    ;; Emit prologue
    (a64-emit-prologue buf)
    ;; Translate the body
    (let* ((body-buf (translate-mvm-to-aarch64 bytecode nil))
           (body-code (a64-buffer-code body-buf))
           (body-len (a64-buffer-position body-buf)))
      ;; Copy body instructions into our buffer
      (dotimes (i body-len)
        (a64-emit buf (aref body-code i))))
    ;; Emit epilogue
    (a64-emit-epilogue buf)
    ;; Convert to bytes
    (a64-buffer-to-bytes buf)))

;;; ============================================================
;;; Multi-function Translation
;;; ============================================================

(defun translate-mvm-image (bytecode function-table)
  "Translate an entire MVM image (multiple functions) to AArch64.
   FUNCTION-TABLE maps function-index → (mvm-byte-offset . arity).

   Returns a byte vector of AArch64 machine code with each function
   preceded by its prologue and followed by its epilogue.

   Also returns as a second value a hash table mapping
   function-index → native-byte-offset."
  ;; Reset fn-addr + li-const patch lists at start of each image
  ;; translation.  Patches accumulated here are applied by cross.lisp
  ;; after image assembly; see *aarch64-fn-addr-patches* docstring.
  (setf *aarch64-fn-addr-patches* nil)
  (setf *aarch64-li-const-patches* nil)
  (setf *aarch64-inmodule-call-patches* nil)
  (let* ((buf (make-a64-buffer))
         (func-offsets (make-hash-table :test 'eql))
         (mvm-to-native-label (make-hash-table :test 'equal))
         ;; Collect function entries sorted by offset
         (func-entries nil))

    ;; Build sorted list of (func-idx mvm-offset arity)
    (maphash (lambda (idx info)
               (let ((off (if (consp info) (car info) info))
                     (arity (if (consp info) (cdr info) 0)))
                 (push (list idx off arity) func-entries)))
             function-table)
    (setf func-entries (sort func-entries #'< :key #'second))

    ;; Pre-assign labels for function entries
    (dolist (entry func-entries)
      (destructuring-bind (func-idx mvm-off arity) entry
        (declare (ignore arity))
        (let ((label (incf *mvm-label-counter*)))
          (setf (gethash (list :func func-idx) mvm-to-native-label) label)
          (setf (gethash mvm-off mvm-to-native-label) label))))

    ;; Decode all MVM instructions
    (let ((all-insns (decode-mvm-stream bytecode)))

      ;; Translate all instructions with prologues at function boundaries
      (let ((func-offsets-set (make-hash-table :test 'eql)))
        (dolist (entry func-entries)
          (setf (gethash (second entry) func-offsets-set) (first entry)))

        (dolist (insn all-insns)
          (let* ((mvm-off (decoded-mvm-insn-offset insn))
                 (func-idx (gethash mvm-off func-offsets-set)))
            ;; Emit prologue at function entry points
            (when func-idx
              (let ((label (gethash (list :func func-idx) mvm-to-native-label)))
                (when label
                  (a64-set-label buf label)))
              (setf (gethash func-idx func-offsets)
                    (* (a64-current-index buf) 4))
              (a64-emit-prologue buf))

            ;; Set label if this offset is a branch target
            (let ((label (gethash mvm-off mvm-to-native-label)))
              (when (and label (not func-idx))
                (a64-set-label buf label)))

            ;; Translate the instruction
            ;; Special handling: MVM-RET becomes epilogue
            (if (= (decoded-mvm-insn-opcode insn) +op-ret+)
                (a64-emit-epilogue buf)
                (translate-mvm-insn insn buf mvm-to-native-label))))))

    ;; Handle labels pointing past the last instruction
    (let ((end-offset (length bytecode)))
      (let ((label (gethash end-offset mvm-to-native-label)))
        (when label
          (a64-set-label buf label))))

    ;; The GC bitmap mark subroutines its allocations called.
    (a64-emit-mark-subs buf)
    ;; Resolve fixups
    (a64-resolve-fixups buf)

    (values (a64-buffer-to-bytes buf) func-offsets)))

;;; ============================================================
;;; Target Descriptor Installation
;;; ============================================================

(defun install-aarch64-translator ()
  "Install the AArch64 translator into the target descriptor.
   Sets the translate-fn, emit-prologue, and emit-epilogue slots
   on *target-aarch64*."
  (setf (target-translate-fn *target-aarch64*)
        #'translate-mvm-to-aarch64)
  (setf (target-emit-prologue *target-aarch64*)
        (lambda (target buf)
          (declare (ignore target))
          (a64-emit-prologue buf)))
  (setf (target-emit-epilogue *target-aarch64*)
        (lambda (target buf)
          (declare (ignore target))
          (a64-emit-epilogue buf)))
  :aarch64)

;;; ============================================================
;;; Diagnostic: Disassemble Native Buffer
;;; ============================================================

(defun a64-disassemble-buffer (buf &key (start 0) (end nil))
  "Print a hex dump of the AArch64 instruction buffer for debugging."
  (let* ((code (a64-buffer-code buf))
         (limit (or end (a64-buffer-position buf))))
    (loop for i from start below limit
          do (format t "  ~4,'0X: ~8,'0X~%" (* i 4) (aref code i)))))

(defun a64-instruction-count (buf)
  "Return the number of instructions in the buffer."
  (a64-buffer-position buf))

(defun a64-code-size (buf)
  "Return the total code size in bytes."
  (* (a64-buffer-position buf) 4))
