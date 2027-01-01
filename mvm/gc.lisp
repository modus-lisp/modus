;;;; gc.lisp - Cheney Copying Garbage Collector for MVM
;;;;
;;;; Implements a semi-space copying collector using the Cheney algorithm.
;;;; The heap is split into two equal semispaces. When one fills up, live
;;;; objects are copied to the other semispace and the roles swap.
;;;;
;;;; This file is compiled by MVM and included in builds that need GC.
;;;; The collector must NOT allocate any heap memory — it uses only
;;;; mem-ref / mem-set for raw memory access and fixed-address metadata.
;;;;
;;;; GC metadata layout — a REGION CONTROL BLOCK, 64 bytes, one per heap region
;;;; (offsets from the ACTIVE region's base; see %gc-region below):
;;;;   +0x00: from_start  (byte address of current from-space start)
;;;;   +0x08: to_start    (byte address of current to-space start)
;;;;   +0x10: space_size  (size of each semispace in bytes)
;;;;   +0x18: stack_base  (top of the stack this region's roots live on)
;;;;   +0x20: gc_count    (collections performed IN THIS REGION)
;;;;   +0x28: root_sp     (low end of this region's root window; 0 = RUNNING)
;;;;   +0x30: saved_r12   (this region's parked alloc ptr)
;;;;   +0x38: saved_r14   (this region's parked alloc limit)
;;;;
;;;; STAGE 2 — A REGION'S ROOTS ARE ITS OWN.  The conservative stack scan runs
;;;; over [root_sp, stack_base), and BOTH ends are region fields, so collecting
;;;; region N examines N's roots and nothing else.  root_sp = 0 means "this
;;;; region's actor is the one RUNNING": the roots are on the live machine
;;;; stack, whose SP the collector entry point already holds (x64's trampoline
;;;; in RBP, below every pushed register; aarch64's shim writes it into this
;;;; field before calling %gc-collect).  Non-zero means PARKED: the actor was
;;;; switched off another stack, the switch spilled its registers there, and
;;;; this is the SP it recorded — see %gc-region-park / %gc-region-switch.
;;;;
;;;; STAGE 3 — A REGION IS A PROPERTY OF AN ACTOR.  Three things, none of which
;;;; changes a single-region image:
;;;;   1. The ACTIVE-REGION WORD stops being one word: it is the CPU-0 entry of
;;;;      a per-CPU array based at the historic address (%gc-region-cell, gated
;;;;      by a BSS word that is zero everywhere).
;;;;   2. An ACTOR NAMES ITS REGION by pointer, in its own struct at +0x68 —
;;;;      ZERO MEANS REGION 0, so an actor that owns no region is exactly the
;;;;      actor of today.  net/actors.lisp's YIELD and RECEIVE call
;;;;      %gc-region-switch with the SP save-context just recorded.
;;;;   3. The aarch64 and i386 collectors READ THE ACTIVE REGION instead of
;;;;      region 0, and aarch64's shim writes the live SP into the ACTIVE
;;;;      region's +0x28 — and only when that field says RUNNING, so it can no
;;;;      longer overwrite a parked window (translate-x64 has branched on that
;;;;      since stage 2; aarch64 did not, and would have broken the parked
;;;;      encoding the moment it grew a second region).
;;;;
;;;; REENTRANCY — WHAT A COLLECTION OWNS, AND WHAT IT SHARES
;;;;
;;;; Two CPUs may now be inside a collection at the same time, each collecting
;;;; ITS OWN region.  Everything a collection writes therefore has to be either
;;;; (a) private to that collection, or (b) provably disjoint from what the
;;;; other one writes.  The inventory, so nobody has to rediscover it:
;;;;
;;;;   PRIVATE, per collection
;;;;     the eight control-block fields   — per REGION, and a region has one
;;;;                                        owner (stage 3)
;;;;     the scratch block (3 words)      — per CPU, resolved once in
;;;;                                        %gc-collect and threaded down as
;;;;                                        SC.  It used to be three FIXED
;;;;                                        SHARED addresses; see the SCRATCH
;;;;                                        BLOCK comment below.
;;;;     from/to/size/free-ptr/scan-ptr   — arguments and locals
;;;;
;;;;   SHARED, and each needs its own argument
;;;;     the globals root set             — see %gc-scan-globals
;;;;     the object-start / cons-kind bitmaps — one pair for the whole heap;
;;;;                                        disjoint per region only under an
;;;;                                        ALIGNMENT rule (%gc-region-init)
;;;;
;;;; NOTE WHICH COLLECTOR THIS FILE IS.  %gc-collect is the LISP collector.  It
;;;; is what runs on the aarch64 SHIM path (translate-aarch64's register-saving
;;;; trampoline CALLs it) and on any target with no native arm.  x86-64 —
;;;; hosted and bare — and i386 run a NATIVE collector instead
;;;; (translate-x64's emit-gc-trampoline, translate-i386's), which keeps every
;;;; per-collection value in REGISTERS and so was already private per CPU.  The
;;;; bitmaps and the globals root set are shared by BOTH.
;;;;
;;;; WHAT IS NOT PARTITIONED, said plainly: %gc-scan-globals.  The globals
;;;; alist, the symbol/keyword/package intern tables and the multiple-value
;;;; extras are ONE shared set of slots that every region scans, because any
;;;; region's actor can store its own object into a global.  Scanning them
;;;; while collecting region N is a no-op for anything that does not point into
;;;; N's from-space, so it is conservative-safe; it is simply not per-region,
;;;; and it is the one root set stage 2 does not split.
;;;;
;;;; Region 0's block is at 0x10000040, so those eight fields still have the
;;;; addresses every boot descriptor writes.  See mvm/compiler.lisp's
;;;; +GC-REGION-0-BASE+ / +GC-REGION-ADDR+ / +GC-OFF-*+ block, which OWNS these
;;;; numbers; mvm/build-checks.lisp fails the build if the literals here drift
;;;; from it.
;;;;
;;;; Tag encoding (64-bit words):
;;;;   xxx0 = fixnum (shift by 1) — not a pointer, skip
;;;;   0001 = cons — pointer to 16-byte car/cdr pair
;;;;   1001 = object — pointer to header + slots
;;;;   0101 = immediate (char, nil, bool) — skip
;;;;   1111 = forward — GC forwarding pointer (new address | 15)

(in-package :modus.mvm)

;;; ============================================================
;;; The ACTIVE REGION and its control block
;;; ============================================================
;;;
;;; A "region" is one Cheney heap: two semispaces plus the bookkeeping needed to
;;; flip them.  Which region the collector and the mutator are working in is one
;;; word at 0x10000F08, holding the RAW byte address of that region's 64-byte
;;; control block.
;;;
;;; ZERO MEANS REGION 0 (block at 0x10000040).  No boot descriptor writes the
;;; word: on Linux the ELF BSS is zero-filled, and on bare metal this tree
;;; already depends on unwritten metadata slots reading as zero (that is exactly
;;; how %gc-bitmap-base below degrades to the pre-#160 behaviour).  So an image
;;; that never creates a second region behaves precisely as it did before
;;; regions existed, on every target, with no boot-time initialisation to get
;;; wrong on a target that cannot be booted here.
;;;
;;; THE POINTER IS AN EXACT MACHINE WORD, not a metadata word.  The eight FIELDS
;;; are read with (mem-ref … :u64), whose per-target halving convention the
;;; block comment below documents at length — aarch64/i386 store them SHL'd so
;;; that load reads back the raw value; x64 stores them raw and reads them in
;;; native asm.  The region POINTER has only one native reader (translate-x64's
;;; trampoline, a plain `mov reg,[abs32]`), so it is stored raw and read here as
;;; two exact :u32 halves.  Everything that touches it uses these two functions.
;;;
;;; STAGE 3 — AND IT IS NO LONGER *ONE* WORD.  A single active-region word is
;;; one collecting thread by construction, which is the shape stage 1 removed
;;; from the metadata block and stage 2 removed from the root set.  The word is
;;; now the CPU-0 entry of a per-CPU array:
;;;
;;;     this CPU's active-region word  =  0x10000F08 + 8*cpu_id
;;;
;;; %GC-REGION-CELL is the one place that arithmetic happens, and it is GATED.
;;; A per-CPU read means GS: (x64) / FS: (i386) / TPIDR_EL1 (aarch64), and on
;;; hosted Linux the GS base is 0, so an unguarded per-CPU read is a SIGSEGV at
;;; absolute address 16.  The gate is the word at 0x10000FF8, which is ZERO in
;;; every image ever built — nothing writes it — and zero means "the active
;;; region is the single word at 0x10000F08", i.e. the pre-stage-3 code
;;; verbatim, at the pre-stage-3 address.  The gate's native twin is
;;; translate-x64's *X64-GC-REGION-PERCPU* flag, also off.  See mvm/compiler.lisp
;;; (+GC-REGION-PERCPU-ADDR+ / +GC-PERCPU-CPU-ID-OFF+ / +GC-REGION-MAX-CPUS+),
;;; which owns all three numbers.

(defun %gc-region-percpu-p ()
  "Non-zero if the active region is stored PER CPU rather than in one word.
   Zero — the BSS default, and the answer in every image built so far."
  (mem-ref #x10000FF8 :u32))

(defun %gc-region-cell ()
  "Raw byte address of THIS CPU's active-region word.  0x10000F08 unless
   per-CPU storage has been deliberately turned on, and 0x10000F08 for CPU 0
   even then, so the historic word keeps its historic address.

   The :CPU-ID slot is read TAGGED (percpu-ref yields the machine word, and
   that slot holds a tagged fixnum), so the value IS the CPU number."
  (if (= (mem-ref #x10000FF8 :u32) 0)
      (%conv-addr #x10000F08)
      (+ (%conv-addr #x10000F08) (* (percpu-ref 16) 8))))

(defun %gc-region ()
  "Raw byte address of the ACTIVE region's control block; 0 means region 0."
  (let ((cell (%gc-region-cell)))
    (let ((lo (mem-ref cell :u32))
          (hi (mem-ref (+ cell 4) :u32)))
      (if (= hi 0)
          (if (= lo 0) (%conv-addr #x10000040) lo)
          (+ (* (* hi 65536) 65536) lo)))))

(defun %gc-set-region (base)
  "Publish BASE as the active region's control block.  Stored as two exact
   32-bit halves for the reason given above."
  (let ((cell (%gc-region-cell)))
    (let* ((hi (ash (ash base -16) -16))
           (lo (- base (* (* hi 65536) 65536))))
      (setf (mem-ref cell :u32) lo)
      (setf (mem-ref (+ cell 4) :u32) hi))))

(defun %gc-region-0 () (%conv-addr #x10000040))

;;; ============================================================
;;; GC Metadata Field Accessors
;;; ============================================================
;;; Field addresses are (active region base + field offset).  To use with
;;; mem-ref the value is shifted left by 1 (tagged as fixnum); mem-ref :u64
;;; does SHR 1 to get the real address.
;;;
;;; %gc-region returns a Lisp integer whose value IS the raw byte address, so
;;; (mem-ref (+ (%gc-region) OFF) :u64) addresses exactly what the literal
;;; (mem-ref #x100000xx :u64) used to address whenever region 0 is active.

;;; %gc-saved-rsp is the LOW END OF THIS REGION'S ROOT WINDOW (see the header
;;; block).  Its old name is kept because the field is unchanged and every
;;; boot descriptor and translator still spells it that way; what changed in
;;; stage 2 is that reading it is how the collector learns whose stack to scan.

(defun %gc-from-start ()   (mem-ref (+ (%gc-region) #x00) :u64))
(defun %gc-to-start ()     (mem-ref (+ (%gc-region) #x08) :u64))
(defun %gc-space-size ()   (mem-ref (+ (%gc-region) #x10) :u64))
(defun %gc-stack-base ()   (mem-ref (+ (%gc-region) #x18) :u64))
(defun %gc-stack-base-0 ()
  "Region 0's stack base: the PROCESS's initial stack, where argv and envp
   live.  %GC-STACK-BASE answers for the active region, which in an actor is
   the actor's own stack, so argv/envp walks from there read garbage."
  (mem-ref (+ (%gc-region-0) #x18) :u64))
(defun %gc-count-raw ()    (mem-ref (+ (%gc-region) #x20) :u64))
(defun %gc-count ()
  "Collections of the active region since boot, as a real integer on every target.
   The field is stored SHL'd by one on some targets and raw on others (x64's
   collector bumps it with a native INC), and the bare :u64 load %GC-COUNT-RAW
   does is only right on the first kind: on x64 an odd count came back as a
   pointer, and printing (%GC-STATS) after one collection was a MEMORY-FAULT.
   Reads through %GC-META-READ instead, in the scale %GC-META-SCALE measures.
   Mutator only; the collector's own increment uses %GC-COUNT-RAW."
  (%gc-meta-read (+ (%gc-region) #x20) (%gc-meta-scale)))
(defun %gc-epoch ()
  "A value that CHANGES at every collection of the active region and is ALWAYS
   a genuine fixnum -- for callers that only need 'has a GC happened since?'.
   %GC-COUNT is not that: its :u64 load hands the raw field back as a TAGGED
   value, so where the count is stored raw (x64, i386) an odd count reads as a
   bogus pointer.  On i386 a count of 9 read as `an object at address 0', and
   %MEXP-MEMO-SYNC's EQL on it faulted -- the ninth collection of any i386
   image died.  The low 32 bits via :u32 are exact everywhere (count on
   x64/i386, count<<1 on aarch64's shifted metadata; both move every GC)."
  (mem-ref (+ (%gc-region) #x20) :u32))
(defun %gc-saved-rsp ()    (mem-ref (+ (%gc-region) #x28) :u64))
(defun %gc-saved-r12 ()    (mem-ref (+ (%gc-region) #x30) :u64))
(defun %gc-saved-r14 ()    (mem-ref (+ (%gc-region) #x38) :u64))

(defun %gc-set-from-start (v)  (setf (mem-ref (+ (%gc-region) #x00) :u64) v))
(defun %gc-set-to-start (v)    (setf (mem-ref (+ (%gc-region) #x08) :u64) v))
(defun %gc-set-count (v)       (setf (mem-ref (+ (%gc-region) #x20) :u64) v))
(defun %gc-set-r12 (v)         (setf (mem-ref (+ (%gc-region) #x30) :u64) v))
(defun %gc-set-r14 (v)         (setf (mem-ref (+ (%gc-region) #x38) :u64) v))

;;; ============================================================
;;; GC PAUSE STATISTICS (#286)
;;; ============================================================
;;; Read side of the counters the NATIVE AARCH64 Cheney trampoline maintains
;;; (mvm/translate-aarch64.lisp, *aarch64-gc-stats-enabled*, default on).  The
;;; collector timestamps itself with CNTVCT_EL0 at entry and exit and folds the
;;; delta into three words; it also records free_ptr - to_start, which is
;;; exactly the bytes it copied, i.e. the SURVIVORS of that collection.
;;;
;;; SLOT MAP — keep in lock-step with the emitter's copy, which uses bare
;;; literals at the emit sites.  All six live in the 0x10000EA8..0x10001000 gap
;;; boot/boot-rpi-cl.lisp documents, clear of 0x10000F00 (RPi DTB pointer),
;;; 0x10000FD0 (JIT constvec root) and 0x1000FFF0 (call-thunk x30 save):
;;;
;;;   0x10000F20  start   CNTVCT at collection entry (collector scratch)
;;;   0x10000F28  total   sum of pause ticks
;;;   0x10000F30  max     longest single pause, ticks
;;;   0x10000F38  last    most recent pause, ticks
;;;   0x10000F40  bytes   cumulative bytes copied (survivors)
;;;   0x10000F48  lastb   bytes copied by the most recent collection
;;;   0x10000F50  base    %GC-COUNT at the last %GC-STATS-RESET (READER-owned;
;;;                       the collector never touches this one)
;;;
;;; WHY 0x10000F50 EXISTS.  The five collector words are resettable but
;;; %GC-COUNT is not — it is the shared cross-target counter and mvm-eval keys
;;; its JIT re-bake on it, so zeroing it would be a correctness change, not a
;;; measurement one.  Without a base, a mean computed after a reset divides
;;; ticks-since-reset by collections-since-BOOT and reads low by exactly that
;;; ratio.  Measured on QEMU virt 2026-08-31: 88042 us over 1 collection
;;; reported as a 1693 us mean because the divisor was 52.
;;;
;;; Every word is stored <<1 by the collector, the same convention as the
;;; 0x40..0x60 block, so a plain (mem-ref addr :u64) reads back the value as a
;;; fixnum with no shifting here.  Ticks, not nanoseconds: the collector must
;;; not divide (and must not allocate), so the scaling is the reader's job —
;;; see %GC-PAUSE-MS below, which needs (cntfrq) and therefore lives in
;;; mvm/cl-fileio.lisp rather than in this allocation-free file.
;;;
;;; ONLY the native aarch64 trampoline writes these.  On x64/i386 the words are
;;; readable (the metadata window is mapped well past 0x10001000 on both) and
;;; read 0, meaning "not instrumented on this target" — NOT "no collections".
;;; %GC-COUNT is the portable one.
;;;
;;; WITH THREADS (the :A64-THREADS layout) the words move to 0x1000FF00..FF30:
;;; 0x10000F20..F58 are CPU 3..10's cells in the per-CPU active-region table.
;;; See translate-aarch64.lisp A64-GC-STAT-ADDR, which the emitter uses.

(defun %gc-stat-total-ticks () (mem-ref (%layout-if :a64-threads #x1000FF08 #x10000F28) :u64))
(defun %gc-stat-max-ticks   () (mem-ref (%layout-if :a64-threads #x1000FF10 #x10000F30) :u64))
(defun %gc-stat-last-ticks  () (mem-ref (%layout-if :a64-threads #x1000FF18 #x10000F38) :u64))
(defun %gc-stat-total-bytes () (mem-ref (%layout-if :a64-threads #x1000FF20 #x10000F40) :u64))
(defun %gc-stat-last-bytes  () (mem-ref (%layout-if :a64-threads #x1000FF28 #x10000F48) :u64))
(defun %gc-stat-base-count  () (mem-ref (%layout-if :a64-threads #x1000FF30 #x10000F50) :u64))

(defun %gc-stat-count ()
  "Collections COVERED by the current tick/byte totals, i.e. since the last
   %GC-STATS-RESET.  This — not %GC-COUNT — is the correct divisor for a mean
   pause.  Before any reset the base is 0 and this equals %GC-COUNT."
  (- (%gc-count) (%gc-stat-base-count)))

(defun %gc-stats-reset ()
  "Zero the pause/survivor counters and re-base the collection count.  Lets a
   caller measure ONE workload instead of everything since boot.  Safe to call
   at any time: the collector only ever reads 0x10000F20 between its own entry
   and exit, and a reset in that window is impossible from Lisp.

   %GC-COUNT itself is deliberately NOT zeroed — it is the shared cross-target
   counter and mvm-eval keys its JIT re-bake on it.  0x10000F50 records where
   it stood instead, which is what makes %GC-STAT-COUNT honest."
  (setf (mem-ref (%layout-if :a64-threads #x1000FF30 #x10000F50) :u64) (%gc-count))
  (setf (mem-ref (%layout-if :a64-threads #x1000FF00 #x10000F20) :u64) 0)
  (setf (mem-ref (%layout-if :a64-threads #x1000FF08 #x10000F28) :u64) 0)
  (setf (mem-ref (%layout-if :a64-threads #x1000FF10 #x10000F30) :u64) 0)
  (setf (mem-ref (%layout-if :a64-threads #x1000FF18 #x10000F38) :u64) 0)
  (setf (mem-ref (%layout-if :a64-threads #x1000FF20 #x10000F40) :u64) 0)
  (setf (mem-ref (%layout-if :a64-threads #x1000FF28 #x10000F48) :u64) 0)
  t)

(defun %gc-stats ()
  "GC statistics as a plist:
     (:COUNT n :SINCE-RESET n :TOTAL-TICKS n :MAX-TICKS n :LAST-TICKS n
      :TOTAL-BYTES n :LAST-BYTES n)
   :COUNT is collections since boot; :SINCE-RESET is how many the tick and byte
   totals actually cover, and is the divisor to use for a mean.  Ticks are
   CNTVCT_EL0 ticks; divide by (cntfrq) for seconds, or call %GC-PAUSE-MS.
   Conses — call it from the mutator, never from the collector."
  (list :count        (%gc-count)
        :since-reset  (%gc-stat-count)
        :total-ticks  (%gc-stat-total-ticks)
        :max-ticks    (%gc-stat-max-ticks)
        :last-ticks   (%gc-stat-last-ticks)
        :total-bytes  (%gc-stat-total-bytes)
        :last-bytes   (%gc-stat-last-bytes)))

;;; ============================================================
;;; Tag Checking Helpers
;;; ============================================================

(defun %gc-is-fixnum (val)
  "Check if VAL is a fixnum (tag bit 0 = 0)."
  (= (logand val 1) 0))

(defun %gc-is-cons (val)
  "Check if VAL is a cons pointer (low 4 bits = 0001)."
  (= (logand val 15) 1))

(defun %gc-is-object (val)
  "Check if VAL is an object pointer (low 4 bits = 1001)."
  (= (logand val 15) 9))

(defun %gc-is-forward (val)
  "Check if VAL is a forwarding pointer (low 4 bits = 1111).
   SUPERSEDED inside the collector by %gc-is-forward-lo, which tests the low
   32-bit half and so can never see a promoted word at all.
   #160/linux: guard on FIXNUMP first.  %gc-read64 returns the raw 64-bit word
   as a Lisp integer; a word >= most-positive-fixnum (2^62) — common on Linux
   where the stack/heap hold high-bit machine words — is a BIGNUM, and
   (logand bignum 15) routes through GENERIC-LOGAND (%BB-LIMBS-LIST) which
   ALLOCATES → re-trips the gc-check → recursive %gc-collect.  A forwarding
   pointer is always a to-space address (~2^47, fixnum), so a non-fixnum word is
   never a forwarding pointer — skip it allocation-free."
  (if (fixnump val) (= (logand val 15) 15) nil))

(defun %gc-is-pointer (val)
  "Check if VAL is a heap pointer (cons or object).
   SUPERSEDED inside the collector by %gc-is-pointer-lo / %gc-cand-addr.
   #160/linux: guard on FIXNUMP first (see %gc-is-forward).  A genuine cons/
   object pointer into the heap (address ~2^47) is fixnum-range; a raw word that
   promoted to a BIGNUM (>= 2^62) is never such a pointer, and running
   (logand bignum 15) here would ALLOCATE (GENERIC-LOGAND) during collection —
   the recursive-GC bug.  Skip non-fixnum words allocation-free."
  (if (fixnump val)
      (let ((tag (logand val 15)))
        (if (= tag 1) t
            (if (= tag 9) t nil)))
      nil))

(defun %gc-is-immediate (val)
  "Check if VAL is an immediate (fixnum or immediate constant)."
  (let ((tag (logand val 1)))
    (if (= tag 0) t           ; fixnum
        (= (logand val 15) 5))))  ; immediate

;;; ============================================================
;;; Address Helpers
;;; ============================================================
;;; Raw addresses are untagged. To read/write memory at a raw address
;;; using mem-ref, we need to convert: tagged_addr = raw_addr * 2.
;;; mem-ref does SHR 1 internally to get the real address.

;;; ------------------------------------------------------------
;;; EXACT machine-word access — the :u64 HALVING DEFECT and its fix
;;; ------------------------------------------------------------
;;; *** MEASURED (aarch64 bare metal, 2026-08; originally seen on i386):
;;; (mem-ref A :u64) does NOT return the machine word at A.  memory-width-code
;;; returns needs-tag NIL for :u64, so the loaded word is left in the vreg
;;; UNTAGGED and every later Lisp operation reads it as a TAGGED value — the
;;; integer you get back is word/2.  Proven against physical memory with gdb:
;;; 0x10000040 (from_start) physically holds 0x12000000 while the collector
;;; must and does use 0x09000000.
;;;
;;; This is NOT an i386-only footnote (the old docstring here claimed x64 and
;;; aarch64 "use native trampolines instead" — FALSE for aarch64: its GC
;;; trampoline is a register-saving shim that CALLS this Lisp %gc-collect, so
;;; every bare-metal Pi/virt image runs this code).  Two consequences:
;;;
;;;   - A cons/object pointer word has low nibble 1 or 9, i.e. is ODD.  Halved,
;;;     it lands as a POINTER, not a fixnum, so (fixnump val) is false and
;;;     %gc-is-pointer / %gc-is-forward returned NIL for exactly the words a
;;;     collector exists to forward.  The candidate was rejected BEFORE the
;;;     object-start gate was ever consulted — %gc-forward-slot logged 0
;;;     declines while roots went unforwarded (164 dead-space pointers left on
;;;     the live stack after GC#1, 55 after GC#2).
;;;   - Header decoding was off by the same factor: a header with true count 5
;;;     and subtag #x32 decoded as count 2, subtag #x99.  (There are no
;;;     compensating shifts anywhere in this file, so fixing the read also
;;;     fixes header decoding — a real behavioural change, not a no-op.)
;;;
;;; THE FIX.  :u32 IS tagged (SHL 1 after a zero-extending load) and 32 bits
;;; always fit a 64-bit target's fixnum, so a :u32 load is EXACT.  Read and
;;; write machine words as two exact 32-bit halves, little-endian (lo at +0,
;;; hi at +4 — every target running this collector is LE).
;;;
;;; ALLOCATION-FREE BY CONSTRUCTION.  %gc-collect must not allocate: a bignum
;;; built here re-trips :gc-check and re-enters the collector (observable as
;;; the phase trace printing "1234" forever with no "5").  So NO caller ever
;;; materialises a 64-bit word: predicates take the LO half, word-to-word moves
;;; go through %gc-move-word, header fields come from %gc-header-count, and the
;;; single place halves are combined is %gc-cand-addr — which first REJECTS any
;;; word with hi > 65535 (>= 2^48), a range no supported heap occupies, so the
;;; combine is always fixnum-range.  All shift counts are <= 30 and all
;;; literals < 2^24, so nothing routes through BIGNUM-ASH and nothing overflows
;;; a 30-bit fixnum target either.

(defun %gc-word-lo (raw-addr)
  "Bits 0..31 of the machine word at byte address RAW-ADDR.  EXACT."
  (mem-ref raw-addr :u32))

(defun %gc-word-hi (raw-addr)
  "Bits 32..63 of the machine word at byte address RAW-ADDR.  EXACT."
  (mem-ref (+ raw-addr 4) :u32))

(defun %gc-set-halves (raw-addr lo hi)
  "Store the machine word whose halves are LO/HI at byte address RAW-ADDR."
  (setf (mem-ref raw-addr :u32) lo)
  (setf (mem-ref (+ raw-addr 4) :u32) hi))

(defun %gc-move-word (src-addr dst-addr)
  "Copy one machine word SRC-ADDR → DST-ADDR bit-exactly, without ever
   materialising it as a Lisp integer (so it cannot promote to a bignum)."
  (let ((lo (mem-ref src-addr :u32))
        (hi (mem-ref (+ src-addr 4) :u32)))
    (setf (mem-ref dst-addr :u32) lo)
    (setf (mem-ref (+ dst-addr 4) :u32) hi)))

(defun %gc-store-tagged (raw-addr addr tag)
  "Store the machine word (ADDR | TAG) at byte address RAW-ADDR, as halves.
   ADDR is a 16-byte-aligned raw byte address (always a Lisp fixnum here — it
   is one of our own heap addresses); TAG is its low nibble (1 cons / 9 object
   / 15 forwarding).  The high half is derived with two 16-bit shifts rather
   than (ash addr -32) because compile-ash inlines :sar only for counts <= 30 —
   a count of 32 would route through BIGNUM-ASH, which allocates."
  (let* ((hi (ash (ash addr -16) -16))
         (lo (- addr (* (* hi 65536) 65536))))
    (setf (mem-ref raw-addr :u32) (logior lo tag))
    (setf (mem-ref (+ raw-addr 4) :u32) hi)))

(defun %gc-header-count (lo hi)
  "Element count from an object header whose halves are LO/HI.  The count is
   the header word >> 8, so it is (hi << 24) | (lo >> 8).  16777216 = 2^24 is
   below every supported target's fixnum ceiling."
  (if (= hi 0)
      (ash lo -8)
      (+ (* hi 16777216) (ash lo -8))))

(defun %gc-is-forward-lo (lo)
  "T if the machine word whose low half is LO is a forwarding pointer.
   Only the low nibble matters, so the high half is irrelevant."
  (= (logand lo 15) 15))

(defun %gc-fwd-target-ok (lo hi sc free-ptr)
  "T if the forwarding word with halves LO/HI names a copy made THIS collection: to-space
   below FREE-PTR.  A cons's car can be an odd RAW word -- the interpreter keeps raw machine
   words as values -- and the nibble alone took one for a forward and never copied the cons
   (the native collectors' fix; test/gc-raw-car.lisp).  No allocation: the address is
   composed only when HI is small, as %GC-CAND-ADDR does."
  (if (> hi 65535)
      nil
      (let ((addr (if (= hi 0)
                      (logand lo (lognot 15))
                      (+ (* (* hi 65536) 65536) (logand lo (lognot 15))))))
        (if (< addr (- (%gc-to-end sc) (%gc-space-size)))
            nil
            (< addr free-ptr)))))

(defun %gc-is-pointer-lo (lo)
  "T if the machine word whose low half is LO carries a cons (1) or object (9)
   tag.  Only the low nibble matters."
  (let ((tag (logand lo 15)))
    (if (= tag 1) t (if (= tag 9) t nil))))

(defun %gc-cand-addr (lo hi from-start from-size)
  "Tag-stripped byte address of the candidate machine word (LO,HI) when it is a
   cons/object pointer INTO [FROM-START, FROM-START+FROM-SIZE); NIL otherwise.
   This is the ONLY place the two halves are combined, and it rejects
   hi > 65535 first: a word >= 2^48 is never a Modus heap pointer on any
   supported target (bare metal sits below 2^32; hosted mmap heaps around
   0x7dac_xxxx_xxxx have hi ~ 0x7dac), and combining one would build a BIGNUM —
   an allocation inside the collector, which re-enters it.  Supersedes
   %gc-in-space, which took an already-materialised word."
  (if (%gc-is-pointer-lo lo)
      (if (> hi 65535)
          nil
          (let ((addr (if (= hi 0)
                          (logand lo (lognot 15))
                          (+ (* (* hi 65536) 65536) (logand lo (lognot 15))))))
            (if (< addr from-start)
                nil
                (if (>= addr (+ from-start from-size)) nil addr))))
      nil))

;;; ------------------------------------------------------------
;;; PER-COLLECTION WORKING STATE — the SCRATCH BLOCK
;;; ------------------------------------------------------------
;;; A collection needs three words of working memory that CANNOT be Lisp
;;; locals, because each of them holds an arbitrary MACHINE WORD and
;;; materialising one as a Lisp integer can promote it to a BIGNUM — an
;;; allocation, inside the collector, which re-enters the collector (see the
;;; EXACT machine-word block above, and %gc-bit-mask's measured recursion):
;;;
;;;   +0x00  the forwarded value %GC-FORWARD-SLOT / %GC-STORE-TAGGED /
;;;          %GC-MOVE-WORD hand between %GC-COPY-OBJECT and its caller, ONCE
;;;          PER FORWARDED SLOT
;;;   +0x08  tmp-free, the copying allocator's next free pointer
;;;   +0x10  to-end, the bound %GC-COPY-OBJECT's overrun guard reads
;;;   +0x18  reserved (pads the block to 32, so a per-CPU array of them keeps
;;;          every entry on its own 32-byte boundary)
;;;
;;; UNTIL NATIVE THREADS THESE WERE THREE FIXED, SHARED ADDRESSES —
;;; 0x10000100 / 0x10000108 / 0x10000110 — with no per-region or per-thread
;;; copy anywhere.  That is exactly one collecting thread by construction: two
;;; collections at once each clobber the other's forwarded value on EVERY
;;; forwarded slot, and each moves the other's free pointer.  It is the reason
;;; net/hosted-actors-post.lisp carried a global collection lock.
;;;
;;; THE BLOCK IS NOW ADDRESSED PER CPU, and it is threaded through the
;;; collector as an ARGUMENT (`SC') rather than read from a literal, so that
;;; "which scratch block" is resolved ONCE per collection, in %GC-COLLECT, and
;;; every function below it is explicitly a function of the collection it is
;;; part of.  That is not decoration: it is what makes the data-flow auditable
;;; — grep for `#x10000100' and you will find only this comment.
;;;
;;; ZERO MEANS THE HISTORIC BLOCK.  %GC-SCRATCH-CFG is a BSS word that no image
;;; writes unless something deliberately installs a per-CPU array, so a
;;; single-threaded image — every bare-metal image, and hosted x64 until the
;;; actor bring-up runs — resolves to 0x10000100 and behaves exactly as it did
;;; before this existed.  Same degradation story as %GC-BITMAP-BASE and the
;;; active-region cell, and for the same reason: there is no boot-time
;;; initialisation to get wrong on a target that cannot be booted here.
;;;
;;; AND IT IS DOUBLE-GATED.  Indexing per CPU means reading the :CPU-ID slot
;;; through GS:/FS:/TPIDR_EL1, which SIGSEGVs where no per-CPU base has been
;;; installed.  So the per-CPU form is taken only when the config word is
;;; non-zero AND the active-region per-CPU gate (0x10000FF8) is on — the same
;;; word %GC-REGION-CELL branches on, so the scratch block and the active
;;; region can never disagree about whether this image has per-CPU storage.

(defun %gc-scratch-cfg () (mem-ref #x10000EC8 :u64))

(defun %gc-scratch-init (base)
  "Install BASE as the base of a per-CPU array of 32-byte GC scratch blocks
   (+GC-REGION-MAX-CPUS+ = 16 entries, so 512 bytes).  The memory is the
   CALLER's — a carved band, BSS, anything it owns and nothing else uses.
   BASE = 0 restores the historic single shared block at 0x10000100.
   Returns BASE."
  (setf (mem-ref #x10000EC8 :u64) base)
  base)

(defun %gc-scratch-cell ()
  "Raw byte address of THIS CPU's 32-byte GC scratch block.  0x10000100 —
   the historic address — unless a per-CPU array has been installed AND the
   per-CPU gate is on.  See the block comment above."
  (let ((b (mem-ref #x10000EC8 :u64)))
    (if (= b 0)
        (%conv-addr #x10000100)
        (if (= (mem-ref #x10000FF8 :u32) 0)
            b
            (+ b (* (percpu-ref 16) 32))))))

(defun %gc-tmp-free (sc)      (mem-ref (+ sc 8) :u64))
(defun %gc-set-tmp-free (sc v) (setf (mem-ref (+ sc 8) :u64) v))

;; TO-SPACE END, published by %gc-collect before any copying.  %gc-copy-object
;; needs it to refuse a copy that would run off the top of to-space; it only
;; receives the FROM-space geometry, and deriving to_end from it is fragile.
(defun %gc-to-end (sc)      (mem-ref (+ sc 16) :u64))
(defun %gc-set-to-end (sc v) (setf (mem-ref (+ sc 16) :u64) v))

(defun %gc-read64 (raw-addr)
  "DIAGNOSTIC ONLY — DO NOT CALL FROM INSIDE %gc-collect.
   Returns the EXACT machine word at RAW-ADDR (composed from the two faithful
   :u32 halves).  It is kept out of the collector because a word >= 2^62
   promotes to a BIGNUM, i.e. allocates.  Historically this was
   (mem-ref raw-addr :u64), which silently returned word/2 — see the block
   comment above."
  (let ((lo (mem-ref raw-addr :u32))
        (hi (mem-ref (+ raw-addr 4) :u32)))
    (if (= hi 0) lo (+ (* (* hi 65536) 65536) lo))))

(defun %gc-write64 (raw-addr val)
  "DIAGNOSTIC ONLY — DO NOT CALL FROM INSIDE %gc-collect.
   Writes VAL as the EXACT machine word at RAW-ADDR.  Historically this was
   (setf (mem-ref raw-addr :u64) val), which deposited val*2; read and write
   scaled together, so a round trip through the pair proved nothing (see the
   probe-discipline note in the commit message)."
  (let* ((hi (ash (ash val -16) -16))
         (lo (- val (* (* hi 65536) 65536))))
    (setf (mem-ref raw-addr :u32) lo)
    (setf (mem-ref (+ raw-addr 4) :u32) hi)))

(defun %gc-in-space (ptr space-start space-size)
  "SUPERSEDED by %gc-cand-addr (which works on halves and never materialises a
   word).  Kept for out-of-tree diagnostics.  Check if tagged pointer PTR
   points into the space starting at SPACE-START with size SPACE-SIZE."
  (let ((raw-addr (logand ptr (lognot 15))))
    ;; raw-addr has tag bits cleared but is still in the 'divided by 2'
    ;; pointer space. For cons (tag 1): addr = ptr - 1 → ptr & ~15.
    ;; For object (tag 9): addr = ptr - 9 → ptr & ~15.
    ;; These addresses are byte addresses already (MVM pointers ARE
    ;; byte addresses with tag bits in the low 4 bits).
    (if (< raw-addr space-start) nil
        (if (>= raw-addr (+ space-start space-size)) nil t))))

;;; ============================================================
;;; WS4-AA64 #160: Object-start bitmap (conservative-root validation)
;;; ============================================================
;;; 1 bit / 16-byte granule.  page_base (fixed heap base) at 0x10000E00,
;;; bitmap_base at 0x10000E18 — both stored value<<1 by %gc-bitmap-init so
;;; (mem-ref :u64) reads back the raw address.  The bit records that a granule
;;; is a REAL object start; %gc-forward-slot / %gc-scan-copied gate
;;; %gc-copy-object on it, so a false conservative root (a bignum limb / scratch
;;; word that merely looks like a from-space cons/object pointer, but lands
;;; mid-object) is NOT copied — killing the forward-pointer-stamp corruption
;;; class.  Native alloc sites (translate-aarch64 emit-aarch64-gc-mark-start)
;;; set the bit for mutator allocations; %gc-copy-object sets it for GC
;;; survivors (so the post-swap from-space has valid bits); %gc-collect clears
;;; the reclaimed from-space range after each swap.  When bitmap_base = 0
;;; (uninitialised: bare-metal, x64-dead path) EVERY predicate degrades to the
;;; pre-bitmap behaviour, so this whole mechanism is inert unless
;;; %gc-bitmap-init has run.

(defun %gc-bitmap-page-base () (mem-ref #x10000E00 :u64))
(defun %gc-bitmap-base ()      (mem-ref #x10000E18 :u64))
;; #160 bug#4: the CONS-KIND bitmap (a second object-start-sized bitmap, 1 bit /
;; 16-byte granule) records which starts are 16-byte CONS cells (car/cdr, no
;; header) vs headered OBJECTS.  %gc-scan-copied uses it to walk to-space
;; object-by-object and scan each object's slots by TYPE — instead of the old
;; conservative every-word scan that forwarded false-positive data words
;; (bignum limbs, float IEEE bits) and corrupted runtime structures.  Base at
;; config 0x10000E40 (past the x64 MCGC config block, which ends at 0x10000E38).
(defun %gc-cons-bitmap-base () (mem-ref #x10000E40 :u64))

(defun %gc-bitmap-init ()
  "Reserve the object-start AND cons-kind bitmaps.  page_base = the fixed heap
   base (from_start BEFORE any collection = the lowest object address); each
   bitmap = an 8 MB zero-filled PROT_RW mmap (covers a 1 GB heap span at 1 bit /
   16 bytes).  MUST run in kernel-main BEFORE any instrumented allocation (else a
   native alloc-site bit-set would write through a garbage base).  Non-allocating
   (mmap result + config addresses are fixnums)."
  (setf (mem-ref #x10000E00 :u64) (%gc-from-start))
  ;; One bit per 16-byte granule, so a bitmap covers 128x its size: 8 MB for
  ;; 1 GB of heap — every image before threads came to AArch64.  A layout with
  ;; a bigger heap (:HEAP-SIZE; the threaded AArch64 CLI maps 1808 MB) gets
  ;; bitmaps to match: an 8 MB map there ran off its end at the first object
  ;; past 1 GB and the collector read the neighbouring mapping as bits.
  (setf (mem-ref #x10000E18 :u64) (%gc-bitmap-map (%gc-bitmap-bytes)))
  (setf (mem-ref #x10000E40 :u64) (%gc-bitmap-map (%gc-bitmap-bytes))))

(defun %gc-bitmap-bytes ()
  "Bytes per GC bitmap: 1/128 of the heap mapping (1 GB unless the hosted
   layout says otherwise), rounded up to 16 KB so it is whole pages anywhere."
  (let ((heap (%layout :heap-size #x40000000)))
    (* (ash (+ (ash heap -7) 16383) -14) 16384)))

(defun %gc-bitmap-map (size)
  "SIZE bytes of zeroed memory for a GC bitmap.  Data, written on every
   allocation.  Everywhere but Darwin it comes from the exec-page primitive
   (inside the JIT arena, as it always has).  On Darwin the arena is MAP_JIT:
   a thread sees it writable OR executable, never both, and the host shim
   flips the mode on each fault — so a bitmap there would flip twice per
   allocation.  A plain RW mapping instead (mmap, x86-64 number 9)."
  (if (= (%layout :darwin 0) 0)
      (%mmap-exec-page size)
      (syscall6 9 0 size 3 #x22 -1 0)))

(defun %gc-bit-mask (bit)
  "1 << BIT for BIT in 0..7, as a CONSTANT-ONLY dispatch.

   MUST NOT be written (ash 1 bit).  compile-ash routes a VARIABLE shift count
   — of ANY magnitude — to a runtime BIGNUM-ASH call (see compile-ash's final
   `t' arm), and BIGNUM-ASH's positive-count path conses: %any-to-limbs builds
   a sign/limb list and %make-bb allocates the result.  Every caller of this
   function runs INSIDE %gc-collect, where the alloc pointer is still at/over
   the limit, so ONE cons re-trips :gc-check and re-enters the collector.

   MEASURED (RPi bare metal, #160 bitmaps on, Lisp-side collector): unbounded
   %gc-collect recursion.  The phase trace printed '1' 1835 times with no '2'
   — re-entry from the first %gc-is-start inside %gc-scan-stack — then, once
   the recursion had driven SP below %gc-collect's own 0x07200000 window check,
   '1S2' 12600 times (stack scan skipped, so re-entry moved to the first
   %gc-is-start inside %gc-scan-globals).  SP finally ran 115 MB down from
   0x08000000 into the image at 0x011F7960, overwrote code, and the sync-fault
   reporter caught the resulting undefined instruction (ESR EC=0, FAR=0).

   This is the invariant already stated for the word-access layer above (\"all
   shift counts are <= 30 ... so nothing routes through BIGNUM-ASH\").  The
   bitmap helpers were written for the targets whose collector is the NATIVE
   trampoline (*aarch64-gc-native-mcgc*, x64 gc_trampoline), where they are
   dead code and the shift is a hand-written LSLV — so nothing exercised them
   until an image running the LISP collector turned the bitmaps on."
  (if (= bit 0) 1
      (if (= bit 1) 2
          (if (= bit 2) 4
              (if (= bit 3) 8
                  (if (= bit 4) 16
                      (if (= bit 5) 32
                          (if (= bit 6) 64
                              128))))))))

(defun %gc-mark-start (raw-addr)
  "Set the object-start bit for the object whose raw byte address is RAW-ADDR."
  (let ((bmp (%gc-bitmap-base)))
    (if (= bmp 0)
        nil
        (let* ((gran (ash (- raw-addr (%gc-bitmap-page-base)) -4))
               (byte-addr (+ bmp (ash gran -3)))
               (bit (logand gran 7)))
          (setf (mem-ref byte-addr :u8)
                (logior (mem-ref byte-addr :u8) (%gc-bit-mask bit)))))))

(defun %gc-is-start (raw-addr)
  "T if RAW-ADDR is a recorded object start.  When the bitmap is off
   (bitmap_base = 0) returns T unconditionally — the pre-#160 behaviour."
  (let ((bmp (%gc-bitmap-base)))
    (if (= bmp 0)
        t
        (let* ((gran (ash (- raw-addr (%gc-bitmap-page-base)) -4))
               (byte-addr (+ bmp (ash gran -3)))
               (bit (logand gran 7)))
          (if (= (logand (mem-ref byte-addr :u8) (%gc-bit-mask bit)) 0) nil t)))))

(defun %gc-mark-cons (raw-addr)
  "Set the CONS-KIND bit for the 16-byte cons whose raw byte address is RAW-ADDR
   (in addition to its object-start bit).  Only conses set this bit; headered
   objects leave it clear, so %gc-scan-copied classifies cons vs object."
  (let ((bmp (%gc-cons-bitmap-base)))
    (if (= bmp 0)
        nil
        (let* ((gran (ash (- raw-addr (%gc-bitmap-page-base)) -4))
               (byte-addr (+ bmp (ash gran -3)))
               (bit (logand gran 7)))
          (setf (mem-ref byte-addr :u8)
                (logior (mem-ref byte-addr :u8) (%gc-bit-mask bit)))))))

(defun %gc-is-cons-granule (raw-addr)
  "T if RAW-ADDR is a recorded CONS start (cons-kind bit set)."
  (let ((bmp (%gc-cons-bitmap-base)))
    (if (= bmp 0)
        nil
        (let* ((gran (ash (- raw-addr (%gc-bitmap-page-base)) -4))
               (byte-addr (+ bmp (ash gran -3)))
               (bit (logand gran 7)))
          (if (= (logand (mem-ref byte-addr :u8) (%gc-bit-mask bit)) 0) nil t)))))

(defun %gc-leaf-subtag-p (subtag)
  "T if an object of SUBTAG has a RAW-DATA payload (no Lisp pointers) — the
   to-space scan must NOT forward its slots.  Enumerated leaves: string #x10 and #x31,
   u8-vector #x11, u64-vector #x14, sap #x16, and every float (NOT bignum
   #x30: a big bignum's slot 1 is its limb-array pointer)
   flavor (#x60 double / #x64 single / #x65 short / #x66 long; #x60 also =
   mvm-bytecode, likewise raw).  Everything else (simple-vector/array/ratio/
   struct/hash/symbol/function/closure/module/…) is pointer-bearing — scan it.
   See compiler.lisp's float-subtag note: floats live at #x60/#x64..#x66 and
   #x61..#x63 are NON-float pointer-bearing objects, so they are NOT leaves."
  (if (= subtag #x10) t
   ;; the wide string: character codes only (see translate-x64's leaf skip)
   (if (= subtag #x31) t
   (if (= subtag #x11) t
   (if (= subtag #x13) t
   (if (= subtag #x15) t
   (if (= subtag #x12) t
   (if (= subtag #x17) t
   (if (= subtag #x18) t
    (if (= subtag #x14) t
     (if (= subtag #x16) t
      ;; NOT bignum #x30: a big bignum's slot 1 points at its limb array
      ;; (cl-eval.lisp %MAKE-BB); small ones hold tagged fixnums.  Both safe to
      ;; scan, and the big one must be (x64 9d0790c; aarch64 the same fix).
      (if nil t
       (if (= subtag #x60) t
        (if (= subtag #x64) t
         (if (= subtag #x65) t
          (if (= subtag #x66) t
           nil))))))))))))))))

(defun %gc-clear-bitmap-range (range-start size)
  "Zero the object-start AND cons-kind bitmap bits for [RANGE-START,
   RANGE-START+SIZE) — the reclaimed from-space after a swap — so stale bits
   can't falsely accept/classify garbage next cycle.  Clears u64-at-a-time over
   the interior then a byte tail; stays WITHIN the exact byte range (the
   per-semispace bitmap boundary at size/128 is not 8-aligned, so over-clearing
   would erase the sibling's live bits)."
  (let ((bmp (%gc-bitmap-base))
        (cbmp (%gc-cons-bitmap-base)))
    (if (= bmp 0)
        nil
        (let* ((off (ash (- range-start (%gc-bitmap-page-base)) -7))
               (base (+ bmp off))
               (cbase (+ cbmp off))
               (nbytes (ash size -7))
               (nq (ash nbytes -3))
               (i 0))
          (loop
            (when (>= i nq) (return nil))
            (setf (mem-ref (+ base (* i 8)) :u64) 0)
            (setf (mem-ref (+ cbase (* i 8)) :u64) 0)
            (setq i (+ i 1)))
          (let ((j (* nq 8)))
            (loop
              (when (>= j nbytes) (return nil))
              (setf (mem-ref (+ base j) :u8) 0)
              (setf (mem-ref (+ cbase j) :u8) 0)
              (setq j (+ j 1))))))))

;;; ============================================================
;;; Object Copying
;;; ============================================================

(defun %gc-copy-object (raw-addr tag from-start from-size free-ptr sc)
  "Copy the object at byte address RAW-ADDR from from-space to to-space.
   TAG is its tag nibble (1 = cons, 9 = headered object); RAW-ADDR is already
   tag-stripped and range-checked by %gc-cand-addr — the caller never has to
   materialise the 64-bit word, which is what keeps this allocation-free.
   FREE-PTR is the current free pointer in to-space (raw byte address).
   SC is THIS COLLECTION's scratch block (%gc-scratch-cell), passed down from
   %gc-collect so that two collections on two CPUs never share these words.

   Result stored at:
     SC+0x00: the new tagged value, as an EXACT machine word (two halves)
     SC+0x08: new free pointer (raw byte address, mem-ref :u64 convention)"
  (cond
    ;; Cons cell (tag = 1)
    ((= tag 1)
     (let ((car-lo (%gc-word-lo raw-addr))
           (car-hi (%gc-word-hi raw-addr)))
       (if (if (%gc-is-forward-lo car-lo) (%gc-fwd-target-ok car-lo car-hi sc free-ptr) nil)
           ;; Already forwarded — the from-space word IS (new-addr | 15);
           ;; hand back (new-addr | 1), high half untouched.
           (progn
             (%gc-set-halves sc
                             (logior (logand car-lo (lognot 15)) 1) car-hi)
             (%gc-set-tmp-free sc free-ptr))
           ;; Copy car and cdr to to-space — exact word moves, no Lisp value
           ;; ever formed (a stack/heap word can be any 64 bits).
           (if (> (+ free-ptr 16) (%gc-to-end sc))
               ;; TO-SPACE OVERRUN GATE (see the object path below).
               (progn
                 (%gc-store-tagged sc raw-addr 1)
                 (%gc-set-tmp-free sc free-ptr))
           (progn
             (%gc-move-word raw-addr free-ptr)
             (%gc-move-word (+ raw-addr 8) (+ free-ptr 8))
             ;; Leave forwarding pointer in from-space
             (%gc-store-tagged raw-addr free-ptr 15)
             ;; #160: record the survivor's start bit in to-space (valid
             ;; from-space bits for the NEXT cycle after the swap).
             (%gc-mark-start free-ptr)
             ;; #160 bug#4: it's a CONS — record the cons-kind bit too so
             ;; the to-space object-by-object scan classifies it (16 bytes,
             ;; scan car+cdr) rather than reading car as an object header.
             (%gc-mark-cons free-ptr)
             ;; Return results
             (%gc-store-tagged sc free-ptr 1)
             (%gc-set-tmp-free sc (+ free-ptr 16)))))))
    ;; Object (tag = 9)
    ((= tag 9)
     (let ((hdr-lo (%gc-word-lo raw-addr))
           (hdr-hi (%gc-word-hi raw-addr)))
       ;; a forward only if it names a copy made THIS collection, as for a cons (above): no
       ;; subtag ends in #xF today, so the nibble alone is right only by that coincidence
       (if (if (%gc-is-forward-lo hdr-lo) (%gc-fwd-target-ok hdr-lo hdr-hi sc free-ptr) nil)
           ;; Already forwarded
           (progn
             (%gc-set-halves sc
                             (logior (logand hdr-lo (lognot 15)) 9) hdr-hi)
             (%gc-set-tmp-free sc free-ptr))
           ;; Copy header + all element slots
           (let ((count (%gc-header-count hdr-lo hdr-hi)))
             ;; Total size: (count + 2) * 8, aligned to 16
             ;; +2 for header word + padding word
             (let ((total-bytes (logand (+ (* (+ count 2) 8) 15) (lognot 15)))
                   (i 0))
               ;; MEMORY-SAFETY GATES.  No live object can be larger than the
               ;; semispace it was allocated in, so a computed size above
               ;; FROM-SIZE means this candidate is not an object at all and its
               ;; "header" is data.  DECLINE it instead of running the copy loop.
               ;;
               ;; This became reachable the moment the :u64 halving defect above
               ;; was fixed: before, %gc-is-pointer rejected every real pointer
               ;; so nothing was ever copied.  On a target WITHOUT the #160
               ;; object-start bitmap (bare-metal aarch64 — %gc-bitmap-init is
               ;; mmap-only and *aarch64-gc-bitmap-enabled* is nil, so
               ;; %gc-is-start degrades to T) a false conservative stack root is
               ;; the only thing standing between the collector and a wild copy.
               ;; MEASURED on the RPi image: a root pointing at a word
               ;; #xDEAD1009 (low nibble 9 — object-shaped) decoded to
               ;; count = 14593296, and the copy loop walked off DRAM into a
               ;; synchronous external abort (ESR #x97000010, FAR #x6F6F7BA5).
               ;; Declining leaves the slot pointing into the reclaimed
               ;; semispace, which is the pre-bitmap conservative-collector risk
               ;; and strictly better than scribbling over memory.  Where the
               ;; bitmap IS on these gates never fire: a real object always fits,
               ;; lies wholly inside its own semispace, and its copy fits in
               ;; to-space.  Three invariants, all provable, all cheap:
               ;;   (1) total-bytes <= from-size
               ;;   (2) raw-addr + total-bytes <= from-start + from-size
               ;;   (3) free-ptr  + total-bytes <= to_end
               ;; WHY (3) IS NOT OPTIONAL, measured and DETERMINISTIC (identical
               ;; trace on two runs of the same image): with only (1), a false
               ;; root near the top of the upper semispace copied past
               ;; 0x10000000 — and the GC METADATA BLOCK begins at 0x10000040,
               ;; so the collector overwrote its own from_start/saved_rsp.  The
               ;; tell is the phase trace turning from "12345" into "1S2345":
               ;; saved_rsp stopped passing %gc-collect's own window check, the
               ;; STACK SCAN was skipped, and the image died two collections
               ;; later.  What makes these roots false is visible in
               ;; compiler.lisp: +t-value+ is #xDEAD1009 and +nil-value+ is
               ;; #xDEAD0001 — the IMMEDIATES T and NIL carry low nibbles 9 and
               ;; 1, i.e. object and cons tags.  They are out of heap range so
               ;; %gc-cand-addr rejects them directly, but a stack word pointing
               ;; at a slot that HOLDS one lands mid-object, and the "header"
               ;; read there is #xDEAD1009 -> count 14593296.  That is exactly
               ;; what the #160 object-start bitmap exists to reject; it is not
               ;; wired up on bare-metal aarch64 (%gc-bitmap-init is mmap-only,
               ;; *aarch64-gc-bitmap-enabled* defaults nil), so until it is,
               ;; these three invariants are the only thing standing between a
               ;; false root and memory corruption.
               ;; TO-SPACE OVERRUN GATE.  MEASURED consequence of NOT having
               ;; it on the RPi image: the top semispace ends at 0x10000000 and
               ;; the GC METADATA BLOCK starts at 0x10000040, so a copy that
               ;; overruns to-space lands directly on from_start/saved_rsp — the
               ;; collector overwrites its own root-scan geometry.  The tell is
               ;; the phase trace turning into "1S2345": saved_rsp no longer
               ;; passes %gc-collect's own window check, so the STACK SCAN IS
               ;; SKIPPED and every stack root is dropped.
               (if (if (> total-bytes from-size) t
                       (if (> (+ raw-addr total-bytes) (+ from-start from-size)) t
                           (> (+ free-ptr total-bytes) (%gc-to-end sc))))
                   (progn
                     (%gc-store-tagged sc raw-addr 9)
                     (%gc-set-tmp-free sc free-ptr))
                   (progn
                     ;; Copy all bytes (word by word)
                     (loop
                       (when (>= i total-bytes) (return nil))
                       (%gc-move-word (+ raw-addr i) (+ free-ptr i))
                       (setq i (+ i 8)))
                     ;; Leave forwarding pointer in old location
                     (%gc-store-tagged raw-addr free-ptr 15)
                     ;; #160: record the survivor's start bit in to-space.
                     (%gc-mark-start free-ptr)
                     ;; Return results
                     (%gc-store-tagged sc free-ptr 9)
                     (%gc-set-tmp-free sc (+ free-ptr total-bytes)))))))))
    ;; Not a pointer — unreachable (callers gate on %gc-cand-addr, which only
    ;; admits tags 1 and 9); return the value unchanged so the caller's
    ;; write-back is a no-op.
    (t
     (%gc-store-tagged sc raw-addr tag)
     (%gc-set-tmp-free sc free-ptr))))

;;; ============================================================
;;; Root Scanning
;;; ============================================================

(defun %gc-forward-slot (raw-slot-addr from-start from-size free-ptr sc)
  "Process one root slot at raw byte address RAW-SLOT-ADDR.
   If it contains a pointer into from-space, copy the object and
   update the slot. Returns the new free pointer.
   SC is this collection's scratch block; see the block comment on
   %GC-SCRATCH-CELL for why it is an argument and not a literal.

   THE SLOT IS ONLY REWRITTEN WHEN ITS VALUE POINTS INTO *THIS* REGION'S
   FROM-SPACE.  That single fact is what makes a SHARED root set (the globals
   below) safe to scan from two collectors at once — see the GLOBALS ROOT SET
   UNDER CONCURRENT COLLECTION analysis in the header."
  (let* ((lo (%gc-word-lo raw-slot-addr))
         (hi (%gc-word-hi raw-slot-addr))
         (addr (%gc-cand-addr lo hi from-start from-size)))
    (if addr
        ;; #160: only copy a candidate that is a RECORDED object start.
        ;; A false root (looks like a from-space pointer but lands
        ;; mid-object) is left untouched — no forward-pointer stamp.
        (if (%gc-is-start addr)
            (progn
              (%gc-copy-object addr (logand lo 15)
                               from-start from-size free-ptr sc)
              ;; Update the slot with the new pointer (exact word move)
              (%gc-move-word sc raw-slot-addr)
              ;; Return new free pointer
              (%gc-tmp-free sc))
            free-ptr)
        free-ptr)))

(defun %gc-scan-stack (rsp-val stack-base from-start from-size free-ptr sc)
  "Scan the stack for root pointers. The stack grows downward,
   so RSP is the lowest address and STACK-BASE is the highest.
   Each 8-byte word on the stack is checked as a potential tagged value.

   WIDTH BUG (measured, WS5/i386): the +8 step is the 64-bit word size baked
   in.  On a 32-bit target the stack is 4-byte-word granular, so this examines
   only every OTHER word and half the roots are never even looked at.  The
   same 64-bit shape is baked into %gc-copy-object (cdr at +8, size
   (count+2)*8) and %gc-scan-copied (slots at +16+i*8); on i386 the cdr is at
   +4, the size is align16((count+1)*4) and slot i is at +4+i*4.  Both need to
   come from the target word size, not from a literal."
  (let ((addr rsp-val)
        (fp free-ptr))
    (loop
      (when (>= addr stack-base) (return fp))
      (setq fp (%gc-forward-slot addr from-start from-size fp sc))
      (setq addr (+ addr 8)))))

;;; ============================================================
;;; THE GLOBALS ROOT SET UNDER CONCURRENT COLLECTION
;;; ============================================================
;;;
;;; THE QUESTION.  %gc-scan-globals forwards a SHARED set of slots — the
;;; globals alist head, the symbol / keyword / package intern table heads, the
;;; live multiple-value extras — that EVERY region scans, because any region's
;;; actor can store its own object into a global.  Forwarding REWRITES those
;;; slots.  Two collectors running at once therefore both walk the same list of
;;; addresses and both may write to them.  Does that race?
;;;
;;; THE ANSWER, FOR TWO COLLECTORS: NO, AND IT ALREADY DID NOT.  The argument
;;; is four steps and each one is a property of code in this file:
;;;
;;;   1. %GC-FORWARD-SLOT WRITES A SLOT ONLY WHEN ITS VALUE POINTS INTO *THIS*
;;;      REGION'S FROM-SPACE.  The write is guarded by %gc-cand-addr, which
;;;      returns NIL unless the word carries a cons or object tag AND its
;;;      tag-stripped address lies in [from-start, from-start+from-size) — the
;;;      geometry of the region being collected, passed down from %gc-collect.
;;;      Every other slot is read and left alone.  (translate-x64's scan_word
;;;      is the same three tests against RBX/RCX, and the same guard.)
;;;   2. TWO REGIONS' FROM-SPACES ARE DISJOINT ADDRESS RANGES.  That is what a
;;;      region IS, and since the alignment invariant above it is disjoint at
;;;      1024-byte granularity rather than merely by construction.
;;;   3. A MACHINE WORD DENOTES ONE ADDRESS, so it lies in at most one region's
;;;      from-space.
;;;   4. Therefore for any given slot at most ONE of the running collectors
;;;      writes it, and two concurrent collectors' writes to this shared root
;;;      set are DISJOINT.  No lock is needed and none was needed.
;;;
;;; THE READ SIDE, which step 4 does not cover on its own.  Collector B READS
;;; every slot, including ones collector A is rewriting.  What B may observe:
;;;   - on the NATIVE path (translate-x64's `mov [rsi], rax'), a single
;;;     naturally-aligned 8-byte store, which x86-64 guarantees is not torn.  B
;;;     sees either the old value (a pointer into A's FROM-space) or the new one
;;;     (a pointer into A's TO-space).  Both are addresses in region A, so both
;;;     fail B's step-1 test and B declines.  AIRTIGHT.
;;;   - on the LISP path (%gc-move-word, TWO 32-bit stores), B may observe a
;;;     word with one half old and one half new.  The two addresses are both in
;;;     region A; if the heap lies inside a single 4 GiB window their HIGH
;;;     halves are equal, no mixture is observable, and the argument is
;;;     unchanged.  %GC-HEAP-WINDOW-UNIFORM-P measures that rather than assuming
;;;     it.  Outside such a window a mixed word could name an arbitrary address,
;;;     which could fall in B's from-space, and B would then forward it and
;;;     destroy A's update.  NOTE THAT NO TARGET IS IN THIS POSITION TODAY: the
;;;     Lisp collector runs on the aarch64 shim path and on no target that has
;;;     a second thread.  It is a precondition for whoever builds one, not a
;;;     live defect, and the honest fix if it ever is one is a single 64-bit
;;;     store primitive, not a lock.
;;;
;;; AND THAT WINDOW IS NOT SOMETHING HOSTED LINUX RELIABLY GIVES YOU.
;;; MEASURED on hosted x86-64, 40 fresh processes: region 0 had both
;;; semispaces inside one 4 GiB window in 26 of them.  The heap is a ~1.8 GB
;;; mmap and ASLR places it where it likes, so it straddles a 4 GiB boundary
;;; about a third of the time.  So this is not a precondition that can simply
;;; be assumed on a hosted target — anyone making the LISP collector
;;; concurrent must add the 64-bit store rather than lean on the layout.  It
;;; costs nothing today because hosted x86-64 runs the NATIVE collector,
;;; whose slot rewrite is one naturally-aligned 8-byte store.
;;;
;;; THE OTHER HAZARD, WHICH IS REAL AND IS NOT THE COLLECTOR'S TO FIX: A
;;; MUTATOR ON THREAD B STORING TO A GLOBAL WHILE THREAD A'S COLLECTOR SCANS
;;; IT.  The isolation invariant constrains the VALUES in these slots (no actor
;;; holds a pointer into another's region), and says NOTHING about the SLOTS,
;;; which are shared.  So:
;;;   - A reads slot S, copies the object it names, and writes the forwarded
;;;     pointer back.  If B stored a new value into S in between, A's write-back
;;;     DESTROYS it — a lost update, and not a benign one: B's object is now
;;;     unreferenced and A's is referenced by a slot B thought it had reused.
;;;   - Symmetrically, B's store can land between A's read and A's write and be
;;;     silently overwritten.
;;; Making the collector reentrant does not touch this, and cannot: it needs a
;;; write barrier, per-thread globals, or a stop-the-world handshake, and all
;;; three are larger than a GC pass.
;;;
;;; AND IT IS ALREADY BROKEN WITHOUT ANY COLLECTOR IN THE PICTURE, which is the
;;; reason it is out of scope rather than merely deferred.  EVERY slot in this
;;; root set is an unsynchronised shared mutable structure under SMP: the
;;; globals alist head is push-updated by every new global, the symbol, keyword
;;; and package tables are hash tables mutated by INTERN, and the
;;; multiple-value buffer at 0x10000090/0x10000098 is ONE buffer for all CPUs —
;;; two threads returning multiple values clobber each other's extras whether or
;;; not anything is collecting.  net/cooperative-atomics.lisp states this in
;;; full and concludes UNUSABLE UNDER SMP.
;;;
;;; SO THE SCOPE RULE, which the threaded tests enforce and state: a threaded
;;; workload must not INTERN, EVAL, FORMAT or otherwise mutate the shared
;;; runtime tables.  What it may do — arithmetic, raw memory, message passing,
;;; and CONSING, which is what per-region heaps are for — touches none of them.
;;; Within that rule the globals root set is safe to scan from two collectors at
;;; once, by the four-step argument above.

(defun %gc-heap-window-uniform-p (rcb)
  "1 if the region at RCB has both semispaces inside ONE 4 GiB window — i.e.
   from_start, to_start and both ends share the same bits 32..63.  That is the
   condition under which the LISP collector's two-halves slot rewrite cannot be
   observed torn by another collector (see the READ SIDE above); 0 otherwise.
   DIAGNOSTIC: allocates, and must not be called from inside %gc-collect.

   The high half is taken with TWO 16-bit shifts, not (ash x -32) and not
   (floor x 4294967296): compile-ash inlines :sar only for counts <= 30, and a
   2^32 literal is a BIGNUM on a 30-bit-fixnum target — and this file is
   compiled for i386 as well."
  (let* ((k (%gc-meta-scale))
         (f (%gc-meta-read rcb k))
         (tt (%gc-meta-read (+ rcb #x08) k))
         (s (%gc-meta-read (+ rcb #x10) k))
         (hf (ash (ash f -16) -16)))
    (if (= hf (ash (ash (+ f s) -16) -16))
        (if (= hf (ash (ash tt -16) -16))
            (if (= hf (ash (ash (+ tt s) -16) -16)) 1 0)
            0)
        0)))

(defun %gc-scan-globals (from-start from-size free-ptr sc)
  "Scan the global variable alist for root pointers.
   The alist head is at 0x10000080. Each entry is (name-hash . value).
   We need to forward the alist spine (cons cells) and the values.

   THIS IS THE SHARED ROOT SET, and it is safe to scan from two collectors at
   once — see THE GLOBALS ROOT SET UNDER CONCURRENT COLLECTION above, which is
   the argument in full, including the one hazard (a concurrent MUTATOR) that
   it does not cover and cannot."
  ;; The global-cell cache vector: compiled special reads load their cell
  ;; through it (prelude %GV-REF-FILL), so it is a root like any other.
  (let ((fp (%gc-forward-slot (%conv-addr #x10000FA0) from-start from-size free-ptr sc)))
    ;; The static-literal vector (compile-quote, docs/static-literals.md
    ;; phase 2): cached quoted symbols are loaded through it.
    (setq fp (%gc-forward-slot (%conv-addr #x10000FB0) from-start from-size fp sc))
    ;; The globals alist head pointer itself
    (setq fp (%gc-forward-slot (%conv-addr #x10000080) from-start from-size fp sc))
    ;; The symbol intern table head pointer
    (setq fp (%gc-forward-slot (%conv-addr #x10000088) from-start from-size fp sc))
    ;; The keyword intern table (0x10000148) and package-by-hash table
    ;; (0x10000170) are ALSO heap roots — both are hash-tables interned
    ;; into during runtime EVAL.  Missing them stranded keywords/symbols
    ;; in dead from-space after a collection, faulting the next deref.
    ;; (This mirrors the x64 inline trampoline fix in translate-x64.lisp;
    ;; keep the two root sets in sync.)
    (setq fp (%gc-forward-slot (%conv-addr #x10000148) from-start from-size fp sc))
    (setq fp (%gc-forward-slot (%conv-addr #x10000170) from-start from-size fp sc))
    ;; NOTE: the pre-interned signal-condition symbols at 0xCA0/0xCA8/0xCB0
    ;; (%init-signal-symbols) are deliberately NOT scanned: they are
    ;; interned native MVM symbols already forwarded via the symbol intern
    ;; table at 0x10000088, and double-forwarding them regressed the x64
    ;; ASDF gauntlet (form 44 -> 36, byte-size-matched padding reached 44).
    ;; Keep the x64 trampoline and this Lisp-side scan in sync — see the
    ;; matching note in emit-gc-trampoline (translate-x64.lisp).
    ;; Multiple-value return buffer extras at 0x10000098+.  MV-COUNT at
    ;; 0x10000090 is a tagged fixnum; the live extras are (count-1) words
    ;; from 0x10000098.  These can hold heap pointers (secondary values)
    ;; read after an allocating step (e.g. %values-list conses each
    ;; element), so a collection mid-read strands the unread extras.
    ;; Scan exactly count-1 words, only when count>=2.
    ;; MV-COUNT is a TAGGED FIXNUM machine word (count<<1); its low half alone
    ;; is exact for any plausible count.  Historically this read the halved
    ;; :u64 value and shifted again, yielding count/2 — the extras scan was
    ;; silently short by half.
    (let ((count (ash (%gc-word-lo (%conv-addr +mv-count-addr+)) -1)))
      (when (>= count 2)
        (let ((i 0))
          (loop
            (when (>= i (- count 1)) (return))
            (setq fp (%gc-forward-slot (+ (%conv-addr +mv-values-addr+) (* i 8))
                                       from-start from-size fp sc))
            (setq i (+ i 1))))))
    fp))

;;; ============================================================
;;; Cheney Scan Loop
;;; ============================================================

(defun %gc-scan-copied (scan-start free-ptr from-start from-size sc)
  "Cheney scan loop, TYPE-AWARE (#160 bug#4).  Walk to-space OBJECT-BY-OBJECT
   from SCAN-START to the (growing) free pointer.  At each object start use the
   CONS-KIND bitmap to classify:
     - CONS (cons-kind bit set): a 16-byte car/cdr pair — forward BOTH words,
       advance 16.
     - OBJECT (tag 9, header at start): read header → count + subtag.  If the
       subtag is a LEAF (%gc-leaf-subtag-p: string/u8/u64/sap/bignum/float),
       DO NOT scan its raw-data payload; else forward each of its COUNT slots
       (which start at start+16 after the header+padding words).  Advance by the
       object's aligned size = align16((count+2)*8).
   This replaces the old conservative every-word scan, which forwarded
   false-positive DATA words (bignum limbs, float IEEE bits) that happened to
   look like from-space pointers at a real object start — corrupting runtime
   structures (the GETHASH/SYMBOL-VALUE type-error recursion).  If the bitmaps
   are off (bitmap_base=0), fall back to the old word-by-word conservative scan
   (bare-metal / uninstrumented builds keep working).
   SCAN-START / FREE-PTR: raw byte addresses.  Returns the final free pointer."
  (let ((scan scan-start)
        (fp free-ptr))
    (if (= (%gc-bitmap-base) 0)
        ;; -- Legacy conservative word-by-word scan (bitmaps disabled) --
        (progn
          (loop
            (when (>= scan fp) (return nil))
            (let* ((lo (%gc-word-lo scan))
                   (hi (%gc-word-hi scan))
                   (addr (%gc-cand-addr lo hi from-start from-size)))
              (when addr
                (%gc-copy-object addr (logand lo 15) from-start from-size fp sc)
                (%gc-move-word sc scan)
                (setq fp (%gc-tmp-free sc))))
            (setq scan (+ scan 8)))
          fp)
        ;; -- Type-aware object-by-object walk (bitmaps on) --
        (progn
          (loop
            (when (>= scan fp) (return nil))
            (if (%gc-is-cons-granule scan)
                ;; CONS: forward car (scan) and cdr (scan+8); 16 bytes.
                (progn
                  (setq fp (%gc-forward-slot scan from-start from-size fp sc))
                  (setq fp (%gc-forward-slot (+ scan 8)
                                             from-start from-size fp sc))
                  (setq scan (+ scan 16)))
                ;; OBJECT: header at scan.
                (let* ((hdr-lo (%gc-word-lo scan))
                       (hdr-hi (%gc-word-hi scan))
                       (count (%gc-header-count hdr-lo hdr-hi))
                       (subtag (logand hdr-lo #xFF))
                       (total-bytes (logand (+ (* (+ count 2) 8) 15)
                                            (lognot 15))))
                  ;; Pointer-bearing objects: forward each of the COUNT slots
                  ;; (slot i at scan + 16 + i*8 — header word + padding word
                  ;; precede slot0).  Leaf objects: skip the raw payload.
                  (unless (%gc-leaf-subtag-p subtag)
                    (let ((i 0))
                      (loop
                        (when (>= i count) (return nil))
                        (setq fp (%gc-forward-slot (+ scan (+ 16 (* i 8)))
                                                   from-start from-size fp sc))
                        (setq i (+ i 1)))))
                  ;; Guard against a zero/garbage size stalling the walk.
                  (setq scan (+ scan (if (< total-bytes 16) 16 total-bytes))))))
          fp))))

;;; ============================================================
;;; Main Collector Entry Point
;;; ============================================================

(defun %gc-collect ()
  "Cheney copying garbage collector.
   Called from the GC trampoline when R12 >= R14.

   IT COLLECTS THE ACTIVE REGION AND SCANS ONLY THAT REGION'S ROOTS.  Every
   number below — both semispaces, the size, and BOTH ENDS OF THE ROOT WINDOW —
   is read out of the active region's control block.  There is no global
   stack_base and no second region's window in this function.

   THE WINDOW IS [saved-rsp, stack-base), and the two cases collapse into one
   read here (stage 2, see the header block):
     - RUNNING actor: the target's collector entry point wrote the live SP into
       this region's +0x28 on the way in (translate-aarch64's shim does exactly
       that, which is the caller this Lisp collector actually has), so the field
       already names the live stack — registers included, they were spilled
       below it.
     - PARKED actor: nothing overwrote +0x28, so it still holds the SP the
       context switch recorded (%gc-region-park), naming that actor's own
       stack.
   Either way the collector reads one field and asks no questions about which
   thread it is on.  translate-x64's native trampoline has to make the same
   choice explicitly because it has a live RBP in hand and no shim to write the
   field; it branches on saved_sp = 0.

   ITS PER-COLLECTION WORKING STATE IS RESOLVED ONCE, HERE.  SC — this CPU's
   32-byte scratch block — is read at entry and threaded through every function
   below as an argument, so a collection on another CPU cannot touch the words
   this one hands between %gc-copy-object and its callers.  See the SCRATCH
   BLOCK comment above %GC-SCRATCH-CELL.

   This function must NOT allocate any heap memory."
  (let ((from-start (%gc-from-start))
        (to-start (%gc-to-start))
        (space-size (%gc-space-size))
        (stack-base (%gc-stack-base))
        (sc (%gc-scratch-cell))
        (saved-rsp (%gc-saved-rsp)))
    (write-char-serial 49)  ; '1' — got metadata
    ;; Sanity-check: saved-rsp must be in the valid stack window
    ;; (between guard at 0x07200000 and stack-base at 0x08000000 for
    ;; the AArch64 ANSI build).  If it's 0 or otherwise bogus, a
    ;; longjmp earlier zeroed the slot — scanning from 0 would walk
    ;; 128 MB of unrelated memory, eventually hitting the guard page
    ;; (or worse, corrupting random objects).  Skip the stack scan
    ;; in that case; we'll get a less-precise GC but it won't
    ;; runaway.  Print 'S' to mark the skip.
    ;;
    ;; STAGE 3 REPLACES THE ABSOLUTE FLOOR WITH A SIZE BOUND, which is what
    ;; stage 2 said this line was waiting for.  The floor used to be
    ;; 0x07200000 — the bare-metal AArch64 stack guard, i.e. a property of the
    ;; ONE stack that ONE target has — so a PARKED window living on any other
    ;; stack below it was silently dropped.  Now that aarch64's shim is
    ;; region-aware and only writes +0x28 when the region is RUNNING, a
    ;; non-zero value here can be a genuine parked SP on an actor's own 64 KB
    ;; stack anywhere in memory, and an address test cannot tell it from
    ;; garbage.  A SIZE test can, and it is exactly what translate-x64's
    ;; trampoline has used since stage 2: the window may not exceed
    ;; +GC-MAX-PARKED-WINDOW+ (16 MB, two orders above an actor stack and above
    ;; a default 8 MB pthread stack), and it may not be inverted or empty.
    ;; Over the cap, or zero, or above stack_base, the window collapses to
    ;; EMPTY rather than walking unmapped pages — the same conservative answer
    ;; the floor gave, reached by a rule that is not one board's memory map.
    ;;
    ;; ON THE SHIPPING AARCH64 SHAPE THIS IS THE SAME TEST.  Its live SP sits a
    ;; few KB below stack_base = 0x08000000, so it passed the floor and it
    ;; passes the cap; 0 and >= stack_base are rejected by both.  What changes
    ;; is only that a window low in memory is now scanned instead of dropped.
    (when (or (= saved-rsp 0)
              (>= saved-rsp stack-base)
              (> (- stack-base saved-rsp) #x1000000))
      (write-char-serial 83)  ; 'S' — stack-scan skipped
      (setq saved-rsp stack-base))
    ;; The free pointer in to-space starts at to_start
    ;; Publish to-space's end so %gc-copy-object can refuse an overrunning
    ;; copy (the metadata block sits immediately above the heap — see the gate
    ;; in %gc-copy-object).
    (%gc-set-to-end sc (+ to-start space-size))
    (let ((free-ptr to-start))
      ;; Step 1: Copy roots from the stack
      (setq free-ptr (%gc-scan-stack saved-rsp stack-base
                                      from-start space-size free-ptr sc))
      (write-char-serial 50)  ; '2' — stack scanned
      ;; Step 2: Copy roots from globals
      (setq free-ptr (%gc-scan-globals from-start space-size free-ptr sc))
      (write-char-serial 51)  ; '3' — globals scanned
      ;; Step 3: Cheney scan loop — process all copied objects
      (setq free-ptr (%gc-scan-copied to-start free-ptr
                                       from-start space-size sc))
      (write-char-serial 52)  ; '4' — scan done
      ;; Step 4: Swap semispaces
      (%gc-set-from-start to-start)
      (%gc-set-to-start from-start)
      ;; #160: clear the reclaimed (old from-space) bitmap range so stale
      ;; start-bits can't falsely accept garbage on the next cycle.  Survivors'
      ;; bits were set in to-space by %gc-copy-object (now the new from-space).
      (%gc-clear-bitmap-range from-start space-size)
      ;; Step 5: Update alloc pointer and limit
      (%gc-set-r12 free-ptr)
      (%gc-set-r14 (%gc-guarded-limit to-start space-size))
      ;; Step 6: Increment GC count
      (%gc-set-count (+ (%gc-count-raw) 1))
      (write-char-serial 53)  ; '5' — done
      )))

;;; ============================================================
;;; GC Initialization
;;; ============================================================

(defun %gc-init (heap-start heap-size stack-base)
  "Initialize the GC metadata.
   HEAP-START: raw byte address of heap start (after globals area).
   HEAP-SIZE: total heap size in bytes (both semispaces).
   STACK-BASE: raw byte address of stack base (highest address).

   Splits the heap into two equal semispaces."
  (let ((space-size (ash heap-size -1)))  ; half the total heap
    (%gc-set-from-start heap-start)
    (%gc-set-to-start (+ heap-start space-size))
    (setf (mem-ref (+ (%gc-region) #x10) :u64) space-size)  ; space_size
    (setf (mem-ref (+ (%gc-region) #x18) :u64) stack-base)  ; stack_base
    (%gc-set-count 0)))

;;; ============================================================
;;; REGIONS — creating them, moving between them, collecting one
;;; ============================================================
;;;
;;; Everything above this line reads and writes THE ACTIVE region.  What follows
;;; is the small amount of machinery needed to have more than one.
;;;
;;; THE STORAGE CONVENTION, AND WHY IT IS DERIVED RATHER THAN CONFIGURED.
;;; A control-block FIELD is not simply a machine word: aarch64 and i386 store
;;; the eight fields SHL'd by one, so that gc.lisp's (mem-ref … :u64) — which
;;; halves, see the block comment above — reads the raw value back, while x64
;;; stores them raw because its reader is native assembly.  A new region's block
;;; must be written in whichever convention THIS target's collector reads, and
;;; gc.lisp is one shared file compiled for all of them.  %gc-meta-scale does
;;; not guess: the mutator's allocation pointer always lies inside the active
;;; region's from-space, so the reading of from_start/space_size that brackets
;;; it is the right one.  One measurement, no per-target knob to get wrong.

(defun %gc-meta-scale ()
  "1 if this target stores GC metadata fields raw, 2 if SHL'd.  See above."
  (let ((r (%gc-region)))
    (let ((f (%gc-read64 r))
          (s (%gc-read64 (+ r #x10)))
          (va (get-alloc-ptr)))
      (if (< va f) 2 (if (>= va (+ f s)) 2 1)))))

(defun %gc-meta-read (addr k)
  "Field at raw byte address ADDR, in scale K (from %gc-meta-scale)."
  (let ((w (%gc-read64 addr)))
    (if (= k 1) w (ash w -1))))

(defun %gc-meta-write (addr v k)
  "Store V into the field at raw byte address ADDR, in scale K."
  (%gc-write64 addr (if (= k 1) v (* v 2))))

(defun %gc-word-of (v addr)
  "V's MACHINE WORD, as an integer, via the scratch word at raw address ADDR.
   The only way to look at a pointer as a number from Lisp: a :u64 store writes
   the register verbatim, and the two-halves read is exact.  Used to record
   where an object was before a collection and where it is after."
  (setf (mem-ref addr :u64) v)
  (%gc-read64 addr))

;;; ------------------------------------------------------------
;;; THE REGION ALIGNMENT INVARIANT — why 1024, and why it is CHECKED
;;; ------------------------------------------------------------
;;; ONE PAIR OF BITMAPS COVERS THE WHOLE HEAP: object-start and cons-kind, 8 MB
;;; each, 1 bit per 16-byte granule, indexed from page_base.  Regions are
;;; DISJOINT ADDRESS RANGES, so their BITS are disjoint by construction, and
;;; that is where the reasoning used to stop.  It is not enough, because bits
;;; are not what hardware writes.
;;;
;;; THE WIDEST UNLOCKED READ-MODIFY-WRITE ANY IMPLEMENTATION PERFORMS ON THESE
;;; MAPS IS translate-x64's `BTS [base], idx' AT 64-BIT OPERAND SIZE — emitted
;;; at every allocation site (emit-mcgc-set-start-bit, the cons-kind
;;; subroutine) and at every survivor copy (emit-mcgc-set-copy-bit).  By the
;;; Intel definition, BT/BTS with a memory base and a REGISTER bit offset
;;; accesses the unit at `base + (OperandSize/8) * (BitOffset DIV OperandSize)'
;;; — for 64-bit operands, the EIGHT-BYTE unit at base + 8*(idx >> 6).  Eight
;;; bitmap bytes is 8 * 128 = 1024 HEAP BYTES.  And it carries no LOCK prefix,
;;; because it is on the allocation fast path.
;;;
;;; So if two regions' boundary falls INSIDE one of those units, the two share
;;; a read-modify-write word: thread B allocating in its region can read the
;;; unit, and write back a copy that does not contain the survivor bit thread
;;; A's collector set in the other half a moment earlier.  A LOST START BIT is
;;; not a benign loss — %gc-forward-slot and scan_word both REJECT a candidate
;;; whose granule is not a recorded start, so the object is silently not
;;; forwarded and every reference to it is left pointing into the reclaimed
;;; semispace.
;;;
;;; The Lisp collector's own %gc-mark-start / %gc-mark-cons do a BYTE
;;; read-modify-write, which would need only 128; the CLEAR after a swap
;;; (%gc-clear-bitmap-range, and translate-x64's `rep stosb') is byte-exact and
;;; likewise needs 128.  1024 is the maximum over implementations, so it is the
;;; invariant: every region's FROM-space start, TO-space start and semispace
;;; SIZE must be a multiple of 1024 RELATIVE TO page_base.
;;;
;;; MEASURED, BEFORE IT WAS ENFORCED: hosted x86-64.  Region 0's space_size is
;;; 939523584 bytes = 512 mod 1024, and net/hosted-actors.lisp derived each
;;; carved region's TO-space by adding that size to a page-aligned from-side
;;; offset — so both carved regions' to-spaces were 512-aligned and their
;;; shared boundary sat exactly in the middle of a BTS unit.  The from-spaces
;;; were fine (their offsets are 4096-multiples).  It was invisible because
;;; every collection was serialized behind the global collection lock.

(defun %gc-bitmap-page-base-exact ()
  "page_base as an EXACT byte address.  %gc-bitmap-page-base reads it with
   (mem-ref … :u64), which HALVES — right on the targets whose %gc-bitmap-init
   wrote the word through the doubling (setf (mem-ref … :u64) …), wrong on x64
   where boot ASSEMBLY stores it raw.  That is the same split the eight
   control-block fields have, and it has the same answer: the config word
   follows THIS TARGET's metadata convention, so read it in that scale."
  (%gc-meta-read (%conv-addr #x10000E00) (%gc-meta-scale)))

(defun %gc-region-align-check (from to size)
  "0 if a region with semispaces at FROM and TO, each SIZE bytes, satisfies the
   1024-byte bitmap alignment invariant above; otherwise a bitmask naming what
   is wrong: 1 = from-space start, 2 = to-space start, 4 = size.

   Answers 0 when the bitmaps are OFF (bitmap_base = 0): no bitmap, no shared
   read-modify-write word, nothing to align.  Congruence is tested against
   page_base's own low bits rather than by subtraction, so it is correct even
   for a region below page_base (which is itself a bug, but not this one's)."
  ;; THE UNIT IS PER TARGET.  1024 heap bytes is x86-64's 64-bit BTS.  AArch64
  ;; sets and clears these bits a BYTE at a time (translate-aarch64's LDRB/STRB
  ;; in EMIT-AARCH64-GC-SET-BIT; the collector's clears are byte-exact at a
  ;; region's edges), and one bitmap byte covers 128 heap bytes.
  (if (= (%gc-bitmap-base) 0)
      0
      (let* ((m (%layout-if :a64-threads 127 1023))
             (p (logand (%gc-bitmap-page-base-exact) m))
             (v 0))
        (if (= (logand from m) p) 0 (setq v (+ v 1)))
        (if (= (logand to m) p)   0 (setq v (+ v 2)))
        (if (= (logand size m) 0) 0 (setq v (+ v 4)))
        v)))

;;; THE VIOLATION LEDGER.  %gc-region-init cannot REFUSE a misaligned carve —
;;; it is called from callers that have already committed the memory, and
;;; failing there would turn a latent race into an immediate crash on targets
;;; that are fine.  So it RECORDS: a count of regions initialised with a
;;; violation, and the mask of the LAST one, at two BSS words that are zero in
;;; every image until something violates the rule.  A test asserts the count is
;;; zero; that is what makes this a checked invariant rather than a comment.
(defun %gc-region-align-violations () (%gc-read64 (%conv-addr #x10000ED0)))
(defun %gc-region-align-last ()       (%gc-read64 (%conv-addr #x10000ED8)))
(defun %gc-region-align-reset ()
  (%gc-write64 (%conv-addr #x10000ED0) 0)
  (%gc-write64 (%conv-addr #x10000ED8) 0)
  0)

(defun %gc-guarded-limit (start size)
  "The allocation limit for a space [START, START+SIZE): its end less the
   alloc-overshoot guard band, min(16 MB, SIZE/16) -- the same rule as the
   native trampoline's R14 (translate-x64 X64-GC-LIMIT-MARGIN).  Spaces are
   adjacent, so a limit at the true end lets an allocation overshoot into the
   next space, where a collection overwrites it."
  (- (+ start size) (min #x1000000 (ash size -4))))

(defun %gc-region-init (rcb from to size stack-base k)
  "Write a complete region control block at raw byte address RCB: semispaces
   [FROM,FROM+SIZE) and [TO,TO+SIZE), roots on the stack below STACK-BASE, no
   collections yet, and a parked allocation pointer/limit spanning from-space.
   RCB is 64 bytes of memory the CALLER owns — BSS, a carved guard band, or (in
   stage 2/3) an actor's own struct.  Returns RCB.

   IT CHECKS THE BITMAP ALIGNMENT INVARIANT and records a violation rather than
   refusing one; see the block comment above %gc-region-align-check for what
   1024 buys and what losing it costs."
  (let ((v (%gc-region-align-check from to size)))
    (if (= v 0)
        0
        (progn
          (%gc-write64 (%conv-addr #x10000ED0) (+ (%gc-read64 (%conv-addr #x10000ED0)) 1))
          (%gc-write64 (%conv-addr #x10000ED8) v))))
  (%gc-meta-write rcb from k)
  (%gc-meta-write (+ rcb #x08) to k)
  (%gc-meta-write (+ rcb #x10) size k)
  (%gc-meta-write (+ rcb #x18) stack-base k)
  (%gc-meta-write (+ rcb #x20) 0 k)
  (%gc-meta-write (+ rcb #x28) 0 k)
  (%gc-meta-write (+ rcb #x30) from k)
  (%gc-meta-write (+ rcb #x38) (%gc-guarded-limit from size) k)
  rcb)

(defun %gc-region-enter (rcb)
  "Make RCB the active region.  Parks the mutator's allocation pointer and limit
   in the region being left and loads RCB's, which is exactly what
   net/actors.lisp's context switch already does with x24/x25 per actor — the
   difference is that the region those registers point into now carries its own
   collector state.  Returns the region left, so (%gc-region-enter that) undoes
   it."
  ;; A LIMIT OF 0 IS A STOP-THE-WORLD CLAMP, NOT A LIMIT (translate-aarch64 /
  ;; translate-x64, STOP-THE-WORLD FOR REGION 0): a back-edge poll set it so
  ;; the next allocation parks, after keeping the real limit in the region's
  ;; +0x38.  Parking the 0 there instead lost the real one, and the next
  ;; thread into that region — a lock slice, typically — started with no room
  ;; and COLLECTED the slice, whose objects region-0 tables point at and no
  ;; slice collection updates (measured on x86-64: an interpreter reading its
  ;; bytecode as unknown opcodes).  So leave the real limit where it is, and
  ;; carry the clamp into the region entered.
  (let ((prev (%gc-region))
        (k (%gc-meta-scale))
        (clamped (zerop (get-alloc-limit))))
    (%gc-meta-write (+ prev #x30) (get-alloc-ptr) k)
    (unless clamped (%gc-meta-write (+ prev #x38) (get-alloc-limit) k))
    (%gc-set-region rcb)
    (set-alloc-ptr (%gc-meta-read (+ rcb #x30) k))
    (set-alloc-limit (if clamped 0 (%gc-meta-read (+ rcb #x38) k)))
    prev))

;;; ------------------------------------------------------------
;;; STAGE 2: PARKING A REGION'S ROOTS
;;; ------------------------------------------------------------
;;; A region is RUNNING (root_sp = 0; its roots are on the live machine stack,
;;; which the collector entry point can see) or PARKED (root_sp = the SP its
;;; context switch recorded on its OWN stack).  These three functions are the
;;; whole of that state machine.
;;;
;;; WHY THE SP IS AN ARGUMENT RATHER THAN SOMETHING THIS FILE READS.  gc.lisp is
;;; compiled by Modus's own compiler from text, and there is no MVM primitive
;;; that yields the stack pointer as a VALUE.  :save-ctx comes closest — it
;;; DEPOSITS the SP in a save area rather than returning it — and it is
;;; implemented on every target that has actors, x64 INCLUDED (translate-x64.lisp
;;; +op-save-ctx+ / +op-restore-ctx+: a real setjmp/longjmp over RSP/RBX/RBP plus
;;; a continuation RIP).  An earlier revision of this comment claimed x64 did not
;;; implement it at all; that was never true of the code and is now measured
;;; false — test/hosted-ctx-switch.lisp drives 200 coroutine round trips through
;;; those two opcodes on hosted x86-64.
;;;
;;; The value is not missing, then: it exists at the one place that needs it.
;;; net/actors.lisp's YIELD calls (save-context (+ cur-addr #x08)), which writes
;;; the outgoing actor's SP into its struct at +0x08, so a region-owning context
;;; switch has the number in hand and passes it here.  Stage 3, where an actor's
;;; region block lives in that same struct beside obj-alloc/obj-limit at
;;; +0x70/+0x78, is where that call site got written.

(defun %gc-region-park (rcb sp)
  "Record SP as RCB's parked root-window low end: RCB's actor is NOT running,
   and its live frames — registers included, the switch spilled them there —
   occupy [SP, RCB's stack_base).  Collecting RCB now scans exactly that.
   SP must be non-zero; zero is the RUNNING encoding, and %gc-region-unpark is
   how you say that on purpose.  Returns SP."
  (%gc-meta-write (+ rcb #x28) sp (%gc-meta-scale))
  sp)

(defun %gc-region-unpark (rcb)
  "Declare that RCB's actor is now RUNNING on the live machine stack, so its
   roots are the live SP..stack_base window the collector entry point sees.
   This is the state %gc-region-init leaves a fresh region in, and the state
   every single-region image has always been in."
  (%gc-meta-write (+ rcb #x28) 0 (%gc-meta-scale))
  0)

(defun %gc-region-parked-p (rcb)
  "T if RCB's roots are parked (its actor is not the one running)."
  (if (= (%gc-meta-read (+ rcb #x28) (%gc-meta-scale)) 0) nil t))

(defun %gc-region-switch (rcb sp)
  "THE CONTEXT SWITCH, as the collector needs to see it.  The region being left
   is parked at SP — its allocation pointer and limit by %gc-region-enter, its
   root window by %gc-region-park — and RCB becomes the running region on this
   stack.  Returns the region left.

   This is one call because the three writes are one fact: an actor's heap and
   an actor's roots go off-CPU together.  Doing only the first (stage 1) leaves
   a region whose data is unreachable the moment anything collects it."
  (let ((prev (%gc-region)))
    (%gc-region-park prev sp)
    (%gc-region-enter rcb)
    (%gc-region-unpark rcb)
    prev))

;;; ------------------------------------------------------------
;;; STAGE 3: AN ACTOR NAMES ITS REGION
;;; ------------------------------------------------------------
;;; net/actors.lisp's actor struct is a fully-allocated 128-byte stride whose
;;; +0x28 and +0x68 were marked "(reserved)".  +0x68 now holds the RAW BYTE
;;; ADDRESS of that actor's 64-byte region control block, in the same
;;; convention as the SP at +0x08 and the alloc pointer/limit at +0x10/+0x18:
;;; the STORED MACHINE WORD is the address (net/actors.lisp writes it through
;;; (untag …), reads it back doubled).
;;;
;;; ZERO MEANS REGION 0.  An actor whose slot was never written owns no region
;;; and allocates in region 0 — which is every actor in every image today, with
;;; nothing to initialise anywhere.  +0x68 rather than +0x28 because +0x28 sits
;;; inside the save area :SAVE-CTX writes through (it stores SP/alloc/limit/V4
;;; at pa+0x00…0x18, the continuation at pa+0x28 = struct +0x30 and, on
;;; aarch64, obj-alloc/obj-limit at pa+0x68/0x70 = struct +0x70/+0x78), while
;;; +0x68 = pa+0x60 is written by nothing — and it sits beside obj-alloc and
;;; obj-limit, which is where an actor's heap already lives.

(defun %gc-actor-region (actor-addr)
  "The control block of the region owned by the actor whose 128-byte struct
   begins at raw byte address ACTOR-ADDR.  Reads the RAW machine word at
   +0x68; ZERO MEANS REGION 0, so an actor that owns no region resolves to the
   region every actor has always allocated in."
  (let ((r (%gc-read64 (+ actor-addr #x68))))
    (if (= r 0) (%gc-region-0) r)))

(defun %gc-actor-sp (actor-addr)
  "The SP net/actors.lisp's SAVE-CONTEXT recorded for that actor, raw, from
   +0x08.  This is the number %gc-region-park wants and the reason the SP is an
   argument: it already exists at the one place that needs it."
  (%gc-read64 (+ actor-addr #x08)))

(defun %gc-actor-park-window (rcb lo hi k)
  "Declare that RCB's actor is off-CPU with its live frames in [LO,HI) — its
   root window low end AND its stack_base, because the two are one description
   of one stack.  A real actor never moves its stack_base (it is its own stack's
   top, written once at spawn); the acceptance harness below has only ONE
   machine stack for all its actors, so it moves both together instead."
  (%gc-meta-write (+ rcb #x18) hi k)
  (%gc-region-park rcb lo))

(defun %gc-actor-hop (next-rcb next-stack-base cur-rcb cur-lo cur-hi k)
  "ONE SCHEDULER HOP, in the shape net/actors.lisp's YIELD now has it: the
   region being left is parked — its allocation pointer/limit AND its root
   window — and NEXT-RCB becomes the running region.  Returns NEXT-RCB."
  (%gc-meta-write (+ cur-rcb #x18) cur-hi k)
  (%gc-region-switch next-rcb cur-lo)
  (%gc-meta-write (+ next-rcb #x18) next-stack-base k)
  next-rcb)

;;; ------------------------------------------------------------
;;; THE ASSUMPTION STAGE 2 RESTS ON, AND HOW TO AUDIT IT
;;; ------------------------------------------------------------
;;; Collecting region N while looking at N's roots ALONE is correct only if no
;;; other region holds a pointer into N.  net/actors.lisp is why that holds:
;;; every message is TERM-SERIALISED into the receiver's staging buffer —
;;; copied, never shared — and each actor allocates from its own pointer/limit
;;; pair.  Two actors therefore have no way to name each other's objects.
;;;
;;; NOTHING ENFORCES IT AT COLLECTION TIME, and stage 2 is the stage whose
;;; correctness rests on it, so say it rather than imply it: a pointer stored
;;; from region A into region B is UNDETECTED, and it dangles the moment B is
;;; collected.  The collector will not notice, and there is no write barrier.
;;;
;;; %gc-count-foreign-refs is the debug-mode check.  It is not called by the
;;; collector — it is an O(heap) sweep — but it is exact, it works in both
;;; directions, and test/region-gc-roots.lisp runs it both ways across a real
;;; collection.  Wire it in behind a flag if you are bringing up a new
;;; cross-region path; run it in a test if you are not.

(defun %gc-count-foreign-refs (start end other-start other-size)
  "Number of machine words in [START,END) that carry a CONS or OBJECT pointer
   into [OTHER-START, OTHER-START+OTHER-SIZE) — i.e. cross-region references
   out of one span and into another region's space.  Zero is the invariant the
   actor model is supposed to guarantee and that per-region collection needs.

   Conservative in the same direction the collector is: it counts any word that
   LOOKS like such a pointer, so a false positive is possible and a false
   negative is not.  Non-allocating (exact 32-bit halves, %gc-cand-addr's
   combine), so it is safe to call from anywhere, including with a collection's
   worth of half-live memory around."
  (let ((a start) (n 0))
    (loop
      (when (>= a end) (return n))
      (let* ((lo (%gc-word-lo a))
             (hi (%gc-word-hi a)))
        (when (%gc-cand-addr lo hi other-start other-size)
          (setq n (+ n 1))))
      (setq a (+ a 8)))))

(defun %gc-budget-limit (n)
  "Before the first collection: allocate at most N bytes until it (the collector sets the same
   budget after each, translate-x64 *X64-GC-BUDGET*).  Main, region 0, no other thread yet."
  (let ((l (+ (get-alloc-ptr) n)))
    (if (< l (get-alloc-limit)) (set-alloc-limit l) 0)))

(defun %gc-region-shrink (rcb new-size k)
  "Set RCB's semispace size to NEW-SIZE.  If RCB is the ACTIVE region the
   mutator's allocation limit moves with it in the same breath: a limit outside
   the region it is supposed to bound is a :gc-check that fires in the wrong
   place, or not at all.  The limit is the GUARDED one: an allocation whose size
   no check knows (a float) runs past the limit, and past the new end lies
   whatever the caller shrank the region for.  With the limit at the end itself
   the first object of the lock arena lost its header to one
   (test/hosted-arena-room.lisp).  Returns NEW-SIZE."
  (when (and (= rcb (%gc-region-0)) (%gc-old-space-p))
    ;; The young pair, the old area and a major's phase-2 destination are all
    ;; laid out inside [base, base+size) of region 0's semispaces at GC-TENURE
    ;; time; shrinking afterwards leaves a carved gap INSIDE that layout, and a
    ;; major copies straight over it.  Carve first (the lock arena), then tenure.
    (error "%GC-REGION-SHRINK: region 0 has an old space; carve before GC-TENURE"))
  (%gc-meta-write (+ rcb #x10) new-size k)
  (let ((limit (%gc-guarded-limit (%gc-meta-read rcb k) new-size)))
    (if (> (%gc-meta-read (+ rcb #x38) k) limit)      ; the parked one
        (%gc-meta-write (+ rcb #x38) limit k)
        0)
    ;; down only: the limit may stand below the end already (%GC-BUDGET-LIMIT); 0 is a clamp
    (if (and (= rcb (%gc-region))
             (or (> (get-alloc-limit) limit) (zerop (get-alloc-limit))))
        (set-alloc-limit limit)
        0))
  new-size)

(defun %gc-collect-here ()
  "Force ONE collection OF THE ACTIVE REGION, through the target's ordinary
   collector rather than a side door: pull the allocation limit down to the
   allocation pointer, then allocate.  The :gc-check that allocation carries
   trips, and the collector reads the active region's control block — so it
   evacuates this region's from-space, flips this region's semispaces, and
   bumps this region's count, touching no other region's memory.  Returns this
   region's collection count afterwards."
  (let ((junk nil))
    (set-alloc-limit (get-alloc-ptr))
    (setq junk (cons 0 0))
    (setq junk (cdr junk))
    (%gc-count)))

;;; ============================================================
;;; Generational GC, stage 1: an OLD SPACE (docs/generational-gc.md)
;;; ============================================================
;;; What survived one collection of the board's boot heap survives all of them
;;; (~40 of 50 MB, copied on every collection).  GC-TENURE makes the current
;;; survivors an OLD SPACE that every later region-0 collection walks as roots
;;; and never copies; region 0 continues on a young pair carved out of the
;;; semispace that collection reclaimed.  No barrier (everything old is looked
;;; at), no promotion and no major collection yet: old garbage stays.  The
;;; collector does the switch (translate-aarch64's EMIT-AARCH64-TENURE), so the
;;; AArch64 NATIVE collector is the only one that tenures; anywhere else the
;;; request is never taken and GC-TENURE says so.  The words are the
;;; translator's +GC-OLD-LO-ADDR+ / +GC-OLD-HI-ADDR+ / +GC-TENURE-REQ-ADDR+,
;;; stored <<1 on every target.

(defun %gc-old-lo () (ash (%gc-read64 (%conv-addr #x10000CC0)) -1))
(defun %gc-old-hi () (ash (%gc-read64 (%conv-addr #x10000CC8)) -1))
(defun %gc-old-space-p () (/= 0 (%gc-old-hi)))

(defun %gc-old-space-forget ()
  "NEGATIVE CONTROL ONLY: stop walking the old space (the collector skips the
   walk when old_hi is 0) while its objects stay where they are.  An old
   object's young referents are then neither kept alive nor updated, and the
   next collection must break something; a test that survives this is not
   testing the walk."
  (%gc-write64 (%conv-addr #x10000CC8) 0))

(defun %gc-old-leaf-p (st)
  "The subtags the AArch64 collector's object walk does not scan (raw payload).
   Compares, not (MEMBER ST '(...)): that conses its list on every call here,
   ~48 bytes an object, enough for every audit walk on the board to trigger a
   collection of a 25 MB young space halfway through."
  (or (and (>= st #x10) (<= st #x18)) (= st #x31) (= st #x60)
      (and (>= st #x64) (<= st #x66))))

(defun %gc-audit-stable (fn what)
  "Run FN, an audit walk, until no collection happened inside it; its result.  A
   walk that allocates can trigger a collection halfway, and it then judges the
   rest of the heap against semispace bounds it read before the flip (measured
   on the board: 36-139 'dangling' slots per audit, every one an artifact,
   0 once bracketed).  Signals when 20 tries all overlapped one."
  (dotimes (i 20 (error "~A: a collection overlapped every one of 20 walks" what))
    (let* ((e (%gc-epoch)) (r (funcall fn)))
      (when (= e (%gc-epoch)) (return r)))))

(defun %gc-old-audit ()
  "%GC-OLD-AUDIT-1, retried until no collection overlaps the walk."
  (%gc-audit-stable #'%gc-old-audit-1 "%GC-OLD-AUDIT"))

(defun %gc-old-audit-1 ()
  "Walk the old space object by object, as the collector does, and count the
   POINTER SLOTS (cons car/cdr, non-leaf object slots) that point into region
   0's TO-space -- the semispace the last collection vacated, where nothing is
   live.  Zero after every collection is the invariant; a missed old->young
   pointer is exactly such a slot.  Returns (OBJECTS DANGLING BAD): BAD is the
   address where a header ran past old_hi (0 if the whole space parsed), which
   is also the walk's own precondition."
  (let* ((r (%gc-region-0)) (k (%gc-meta-scale))
         (ts (%gc-meta-read (+ r #x08) k)) (sz (%gc-meta-read (+ r #x10) k))
         (cbm (%census-cons-bitmap)) (page (%gc-meta-read (%conv-addr #x10000E00) k))
         (a (%gc-old-lo)) (end (%gc-old-hi)) (objs 0) (dang 0) (bad 0))
    (flet ((slot (w) (when (%gc-cand-addr (%gc-word-lo w) (%gc-word-hi w) ts sz)
                       (setq dang (+ dang 1)))))
      (loop
        (when (>= a end) (return nil))
        (setq objs (+ objs 1))
        (if (%census-cons-p a page cbm)
            (progn (slot a) (slot (+ a 8)) (setq a (+ a 16)))
            (multiple-value-bind (st n) (%census-header a)
             (let ((size (%census-size st n)))
              (when (or (> (+ a size) end) (< size 16)) (setq bad a) (return nil))
              (unless (%gc-old-leaf-p st)
                (dotimes (i n) (slot (+ a 16 (* 8 i)))))
              (setq a (+ a size)))))))
    (list objs dang bad)))

(defun %gc-old-dangling () (second (%gc-old-audit)))

(defvar *gc-card-vector* nil
  "The card table + crossing table, one (unsigned-byte 8) vector made just
   before the tenure collection so that it is tenured with everything else and
   never moves.  Kept here so it stays live.")

(defun %gc-card-words () (%conv-addr #x10000CE0))
(defun %gc-card-root () (%conv-addr #x10000D88))

;;; The card vector's first 128 bytes are the generational META (raw words;
;;; see translate-aarch64's STAGE 3 note): capacity, area size, survivor mark,
;;; major state, promotion failures, majors done, bytes promoted, promotion
;;; on, reserve, ceiling, promotion bound, and (x86-64) the gap between the young
;;; halves.
(defun %gc-gen-meta ()
  "Raw address of the meta words, or NIL without a card vector.  Found through
   the root word every time: a major collection moves the vector."
  (let ((v (%gc-read64 (%gc-card-root))))
    (if (= 0 v) nil (+ v 7))))

(defun %gc-gen-meta-ref (i)
  (let ((m (%gc-gen-meta))) (if m (%gc-read64 (+ m (* 8 i))) 0)))
(defun %gc-cards-on-p () (/= 0 (%gc-read64 (%gc-card-words))))

(defun %gc-old-object-size (a page cbm)
  "Size in bytes of the old-space object at A (16 for a cons)."
  (if (%census-cons-p a page cbm)
      16
      (multiple-value-bind (st n) (%census-header a)
        (%census-size st n))))

(defun %gc-gen-ceiling (lo hi)
  "The lowest staging page (*CSTR-SCRATCH*, *IO-BUF-ADDR*) inside [LO, HI), or 0.
   The board keeps both at the top of region 0's UPPER semispace, where the
   mutator's 8 MB limit guard has always kept allocation away from them; the old
   space is filled by promotion up to a bound instead, so that bound must stop
   here (measured: card #9's old space ran 430 KB into *CSTR-SCRATCH*'s page)."
  (let ((c 0))
    (dolist (v '(*cstr-scratch* *io-buf-addr*))
      (when (boundp v)
        (let ((a (symbol-value v)))
          (when (and (integerp a) (>= a lo) (< a hi) (or (= c 0) (< a c)))
            (setq c a)))))
    c))

(defun %gc-cards-build (vec area ncards area-size promote &optional (ceiling 0) (gap 0))
  "Point the card words at VEC (now in the old space): cards at its data,
   all DIRTY (the vector is zeroed), crossing after them, filled by one walk
   of [old_lo, old_hi).  The card base switches on the collector's card scan
   and the card COUNT the barrier, so the count is written after the base;
   every card being dirty makes the first card-scanning collection as complete
   as a full walk."
  (let* ((w (%gc-card-words))
         (meta (let ((scratch (%conv-addr #x10000C88)))   ; not w: a card base
                 (prog1 (+ (%gc-word-of vec scratch) 7)  ; of a tagged word would
                   (%gc-write64 scratch 0))))             ; switch the scan on
         (data (+ meta 128))
         (cross (+ data ncards))
         (k (%gc-meta-scale))
         (cbm (%census-cons-bitmap)) (page (%gc-meta-read (%conv-addr #x10000E00) k))
         (a (%gc-old-lo)) (end (%gc-old-hi)))
    (%gc-write64 w 0)
    (%gc-write64 (+ w 16) 0)
    (%gc-write64 meta ncards)
    (%gc-write64 (+ meta 8) area-size)
    (%gc-write64 (+ meta 16) 0)
    (%gc-write64 (+ meta 56) (if promote 1 0))
    (%gc-write64 (+ meta 72) ceiling)
    (%gc-write64 (+ meta 88) gap)
    (setf (mem-ref (%gc-card-root) :u64) vec)
    (gc-gen-reserve 0)
    (loop
      (when (>= a end) (return nil))
      (let* ((size (%gc-old-object-size a page cbm))
             (c (ash (+ (- a area) 511) -9))
             (last (ash (- (+ a size -1) area) -9))
             (g (ash (- a area) -4)))
        (loop
          (when (> c last) (return nil))
          (setf (mem-ref (+ cross (* 4 c)) :u32) g)
          (setq c (+ c 1)))
        (setq a (+ a size))))
    (%gc-write64 (+ w 8) area)
    (%gc-write64 (+ w 24) cross)
    (%gc-write64 w data)
    ;; NCARDS LAST: x64's inline barrier tests only the card count (0 = off)
    ;; and then stores through the card base, so the count must never be
    ;; non-zero while the base is 0.  Stores before this mark nothing, which is
    ;; safe: every card starts dirty.
    (%gc-write64 (+ w 16) ncards)
    ncards))

(defun %gc-card-audit ()
  "%GC-CARD-AUDIT-1, retried until no collection overlaps the walk."
  (%gc-audit-stable #'%gc-card-audit-1 "%GC-CARD-AUDIT"))

(defun %gc-card-audit-1 ()
  "Every POINTER SLOT of the old space that points into region 0's young
   semispaces must sit on a DIRTY card -- the invariant the barrier and the
   card scan keep, at any moment, not only after a collection.  Returns
   (YOUNG-SLOTS VIOLATIONS): a violation is such a slot on a clean card,
   i.e. a store the barrier never saw.  NIL when there is no card table."
  (when (%gc-cards-on-p)
    (let* ((w (%gc-card-words)) (cards (%gc-read64 w)) (area (%gc-read64 (+ w 8)))
           (r (%gc-region-0)) (k (%gc-meta-scale))
           (f (%gc-meta-read r k)) (tt (%gc-meta-read (+ r 8) k))
           (sz (%gc-meta-read (+ r 16) k))
           (cbm (%census-cons-bitmap)) (page (%gc-meta-read (%conv-addr #x10000E00) k))
           (a (%gc-old-lo)) (end (%gc-old-hi)) (young 0) (bad 0))
      (flet ((slot (x)
               (when (or (%gc-cand-addr (%gc-word-lo x) (%gc-word-hi x) f sz)
                         (%gc-cand-addr (%gc-word-lo x) (%gc-word-hi x) tt sz))
                 (setq young (+ young 1))
                 (unless (= 0 (mem-ref (+ cards (ash (- x area) -9)) :u8))
                   (setq bad (+ bad 1))))))
        (loop
          (when (>= a end) (return nil))
          (if (%census-cons-p a page cbm)
              (progn (slot a) (slot (+ a 8)) (setq a (+ a 16)))
              (multiple-value-bind (st n) (%census-header a)
                (unless (%gc-old-leaf-p st)
                  (dotimes (i n) (slot (+ a 16 (* 8 i)))))
                (setq a (+ a (%census-size st n)))))))
      (list young bad))))

(defun %gc-card-barrier-off ()
  "NEGATIVE CONTROL ONLY: the barrier marks nothing (ncards 0) while the
   collector keeps scanning only dirty cards."
  (%gc-write64 (+ (%gc-card-words) 16) 0))

(defvar *gc-cards-pending* nil
  "After (GC-TENURE :CARDS NIL): the arguments %GC-CARDS-BUILD would have had,
   so GC-UNTENURE can switch the cards on first -- the un-tenure is a major,
   and a major runs on the card meta.  The vector itself was allocated BEFORE
   the tenure collection, so it is old and never moves under the raw card
   words; one made at un-tenure time would be young and would.")

;;; TENURING WITH THREADS.  An evacuating collection copies the live objects of
;;; the lock arena into a young half after region 0's own, and x86-64's collector
;;; compares with the end only when all is copied.  Above each of region 0's
;;; semispaces as many bytes as the arena holds are free for that
;;; (net/hosted-sync.lisp, %RT-ARENA-SLACK), but the young pair is cut from ONE
;;; semispace, and the first half had the second one right above it: copying down
;;; into it, a collection ran over objects it had not copied yet
;;; (test/gc-tenure-arena.lisp).  So the halves are cut with a GAP between them,
;;; the arena's size, which the collector keeps through every major
;;; (EMIT-X64-MAJOR-STEP).  Survivors that fill a small half are promoted at once.
;;;
;;; AArch64 compares on every copy, so it cannot run over anything, and gets the
;;; plain pair: what does not fit half of a young half goes to the old space at
;;; once (EMIT-AARCH64-YOUNG-FULL).  It is told apart by its metadata words, stored
;;; SHL'd (K = 2 here; x86-64 has 1).

(defun %gc-lock-arena ()
  "(BASE FRONTIER END) of the lock arena, raw, or NIL when there is none.  Read
   where the collector reads it."
  (let ((w (%gc-read64 (%conv-addr #x10000D98))))
    (if (= 0 w)
        nil
        (list (%gc-read64 w) (%gc-read64 (+ w 8)) (%gc-read64 (+ w 16))))))

(defun %gc-tenure-layout (young k)
  "(HALF GAP USABLE): a young half's bytes, the free bytes between the halves,
   and how much of a semispace region 0 may use once tenured -- all of it, less
   the arena's size where the arena itself lies right above a semispace."
  (let* ((r (%gc-region-0)) (size (%gc-meta-read (+ r #x10) k))
         (arena (if (= k 1) (%gc-lock-arena) nil))
         (gap (if arena (- (third arena) (first arena)) 0))
         (usable size))
    (when arena
      (dolist (at (list (%gc-meta-read r k) (%gc-meta-read (+ r 8) k)))
        (let ((top (+ at size)))
          (unless (or (>= (first arena) (+ top gap)) (<= (third arena) top))
            (setq usable (- size gap))))))
    (let ((half (* 4096 (floor (- usable gap) 8192))))
      (when (and arena (< half #x100000))
        (error "GC-TENURE: a heap of 2 x ~D MB is too small to tenure once threads were used"
               (ash size -20)))
      (when young
        (setq half (max 1048576 (min half (* 4096 (floor young 4096))))))
      (list half gap usable))))

(defun %gc-tenure-room (usable vector-bytes k)
  "Collect until region 0's data and the lock arena's, with VECTOR-BYTES more,
   fit in USABLE bytes: they become the old space, and the card tables cover no
   more.  An error if they do not.  AArch64's collector stops by itself where the
   semispace ends."
  (let ((r (%gc-region-0)) (tries 0))
    (loop
      (let* ((arena (if (= k 1) (%gc-lock-arena) nil))
             (used (+ (- (get-alloc-ptr) (%gc-meta-read r k)) vector-bytes
                      (if arena (- (second arena) (first arena)) 0))))
        (when (or (null arena) (<= used usable)) (return used))
        (when (>= tries 3)
          (error "GC-TENURE: ~D MB in use, and the old space can take ~D MB"
                 (ash used -20) (ash usable -20)))
        (%gc-collect-here)
        (setq tries (+ tries 1))))))

(defun gc-tenure (&key (cards t) (promote t) young)
  "Make everything live in region 0 now an OLD SPACE that collections scan and
   never copy, and continue on two young semispaces of half the old size, cut
   from the semispace this collection reclaims.  Call it once, after boot.
   With CARDS (the default) old objects are tracked by a card table and a
   write barrier, so a collection scans only the old cards stored into since;
   without, every collection walks the whole old space.  With PROMOTE (needs
   CARDS) an object surviving two collections joins the old space, and a MAJOR
   collection reclaims old garbage when the old area runs short of room;
   without, only what fills more than half a young semispace is promoted.
   YOUNG caps each young semispace at that many bytes (a stress knob: small
   young halves collect, promote and run majors often).
   With threads, start the first one BEFORE this: it carves region 0.
   Returns (OLD-LO OLD-HI YOUNG-SIZE NCARDS).  Region 0 must be the active region."
  (when (%gc-old-space-p)
    (error "GC-TENURE: region 0 already has an old space [~X, ~X)"
           (%gc-old-lo) (%gc-old-hi)))
  (unless (= (%gc-region) (%gc-region-0))
    (error "GC-TENURE: region 0 is not the active region"))
  (let ((req (%conv-addr #x10000C88)) (tries 0) (vec nil) (area 0) (ncards 0))
    (loop
      (let* ((k (%gc-meta-scale)) (r (%gc-region-0))
             (size (%gc-meta-read (+ r #x10) k))
             (layout (%gc-tenure-layout young k))
             (half (first layout)) (gap (second layout)) (usable (third layout))
             (from 0) (before 0))
        (setq ncards (* 16 (ceiling size 8192)))
        (%gc-tenure-room usable (* 6 ncards) k)
        (setq from (%gc-meta-read r k))
        ;; the survivors land in the CURRENT to-space: that is the old area.
        ;; The vector is made with or without CARDS (see *GC-CARDS-PENDING*).
        (progn
          (setq area (%gc-meta-read (+ r 8) k)
                vec (make-array (+ 128 (* 5 ncards)) :element-type '(unsigned-byte 8)))
          (setq *gc-card-vector* vec))
        (setq before (%gc-epoch))
        (%gc-write64 (+ req 8) (* 2 (+ from half gap)))
        (%gc-write64 (+ req 16) (* 2 half))
        (%gc-write64 req (* 2 from))
        (loop
          (set-alloc-limit (get-alloc-ptr))
          (let ((probe (cons 1 2)))
            (when (/= (%gc-epoch) before) (return (car probe)))))
        (when (%gc-old-space-p)
          (unless (= (%gc-old-lo) area)
            (error "GC-TENURE: the old space is not where the card table was sized for"))
          (let ((ceiling (let ((to (%gc-meta-read (+ r 8) k)))
                           (%gc-gen-ceiling (min from to) (+ (max from to) size)))))
            ;; Other threads filled the arena after %GC-TENURE-ROOM.  Nothing is
            ;; overwritten (the arena's size is free above the area), but there are
            ;; no cards for all of it: the old space stays, walked whole.
            (when (> (- (%gc-old-hi) area) usable)
              (error "GC-TENURE: the threads' data outgrew the old space meanwhile; it is kept without cards"))
            (if cards
                (%gc-cards-build vec area ncards usable promote ceiling gap)
                (setq *gc-cards-pending* (list vec area ncards usable ceiling gap))))
          (return (list (%gc-old-lo) (%gc-old-hi) half ncards)))
        (%gc-write64 req 0)
        (setq tries (+ tries 1))
        (when (>= tries 3)
          (error "GC-TENURE: the collector did not take the request (only the AArch64 and hosted x86-64 native collectors tenure)"))))))

(defun %gc-gen-request (state what)
  "Post major STATE (1 major, 4 un-tenure), force collections until the
   collector has finished it (state back to 0), and return the meta."
  (unless (%gc-gen-meta)
    (error "~A: region 0 has no card table (GC-TENURE first)" what))
  (unless (= (%gc-region) (%gc-region-0))
    (error "~A: region 0 is not the active region" what))
  (%gc-write64 (+ (%gc-gen-meta) 24) state)
  (let ((tries 0))
    (loop
      (let ((before (%gc-epoch)))
        (loop
          (set-alloc-limit (get-alloc-ptr))
          (let ((probe (cons 1 2)))
            (when (/= (%gc-epoch) before) (return (car probe))))))
      (when (or (null (%gc-gen-meta)) (= 0 (%gc-gen-meta-ref 3)))
        (return t))      ; done -- or refused for room; the caller checks which
      (setq tries (+ tries 1))
      (when (>= tries 8)
        (error "~A: the collector did not finish it (state ~D)" what (%gc-gen-meta-ref 3))))))

(defun gc-major ()
  "Collect the OLD space too: promote everything young, then copy the whole
   old area into the young semispace and tenure it there.  Returns the old
   space's size after.  Needs one semispace of room, like any full collection."
  (%gc-gen-request 1 "GC-MAJOR")
  (- (%gc-old-hi) (%gc-old-lo)))

(defun gc-untenure ()
  "Back to one ordinary semispace pair (what SAVE-IMAGE needs): a major that
   ends with no old space and no card table."
  (when (and (%gc-old-space-p) (null (%gc-gen-meta)) *gc-cards-pending*)
    ;; tenured :CARDS NIL: cards on now (every card starts dirty, so the first
    ;; card scan is a full walk and nothing stored since is missed)
    (destructuring-bind (vec area ncards size ceiling gap) *gc-cards-pending*
      (%gc-cards-build vec area ncards size nil ceiling gap))
    (setq *gc-cards-pending* nil))
  (when (%gc-old-space-p)
    (%gc-gen-request 4 "GC-UNTENURE"))
  (when (%gc-old-space-p)
    (error "GC-UNTENURE: the old space does not fit in the young semispace"))
  (setq *gc-card-vector* nil)         ; or a saved core carries the dead table
  t)

(defun %gc-arena-reserve ()
  "How much of the lock arena one collection can move into the old area: on x86-64
   all of it; on AArch64 what the half of a young half that is kept for this
   (EMIT-AARCH64-YOUNG-FULL) does not take."
  (let ((arena (%gc-lock-arena)) (k (%gc-meta-scale)))
    (cond ((null arena) 0)
          ((= k 1) (%gc-gen-meta-ref 11))
          (t (max 0 (- (- (third arena) (first arena))
                       (floor (%gc-meta-read (+ (%gc-region-0) #x10) k) 2)))))))

(defun gc-gen-reserve (bytes)
  "A major is due when the old area's free room falls below max(BYTES, twice a
   collection's young survivors).  0 restores the default: 4 MB, and what a
   collection can move from the lock arena into the old area."
  (%gc-write64 (+ (%gc-gen-meta) 64)
               (if (= bytes 0) (+ #x400000 (%gc-arena-reserve)) bytes))
  bytes)

(defun %gc-old-room ()
  "Bytes the old area can still take by promotion (up to the ceiling, if any)."
  (let ((end (+ (%gc-read64 (+ (%gc-card-words) 8)) (%gc-gen-meta-ref 1)))
        (ceiling (%gc-gen-meta-ref 9)))
    (- (if (and (> ceiling (%gc-old-lo)) (< ceiling end)) ceiling end) (%gc-old-hi))))

(defun gc (&key full)
  "Collect now, as SBCL's SB-EXT:GC: one collection of this thread's active
   region; with :FULL, where an old space exists (generational heaps), a major
   collection of it too.  NIL, as SBCL returns."
  (%gc-collect-here)
  (when (and full (%gc-old-space-p) (%gc-gen-meta))
    (gc-major))
  nil)

(defun gc-gen-report ()
  "(:old MB :promoted MB :majors N :failures N :state S), or NIL."
  (when (%gc-gen-meta)
    (list :old (/ (- (%gc-old-hi) (%gc-old-lo)) 1048576.0)
          :promoted (/ (%gc-gen-meta-ref 6) 1048576.0)
          :majors (%gc-gen-meta-ref 5) :failures (%gc-gen-meta-ref 4)
          :state (%gc-gen-meta-ref 3))))

;;; ============================================================
;;; Per-region acceptance harness
;;; ============================================================

(defun %gc-sum-range (start end)
  "Position-sensitive checksum of the machine words in [START,END).  Reads
   EXACT 32-bit halves and folds them into a 24-bit accumulator, so it never
   allocates and never needs a bignum.  64-BIT TARGETS ONLY: a raw :u32 half
   reaches 2^32-1, which is a bignum in a 30-bit fixnum."
  (let ((a start) (s 0))
    (loop
      (when (>= a end) (return s))
      (setq s (logand (+ (* s 3) (mem-ref a :u32)) #xFFFFFF))
      (setq s (logand (+ (* s 3) (mem-ref (+ a 4) :u32)) #xFFFFFF))
      (setq a (+ a 8)))))

(defun %gc-chain-build (n)
  "A chain of N conses, car = index, newest first, allocated in the ACTIVE
   region — plus one DEAD cons per link, so the region also holds garbage for a
   collection to reclaim.  Returns the head."
  (let ((head nil) (junk nil) (i 0))
    (loop
      (when (>= i n) (return head))
      (setq junk (cons i i))
      (setq head (cons i head))
      (setq i (+ i 1)))))

(defun %gc-chain-check (head n)
  "0 if HEAD is not exactly N links carrying N-1, N-2, … 0; else 1 + their sum."
  (let ((c head) (i (- n 1)) (sum 0))
    (loop
      (when (not (consp c)) (return (if (= i -1) (+ sum 1) 0)))
      (when (not (= (car c) i)) (return 0))
      (setq sum (+ sum i))
      (setq i (- i 1))
      (setq c (cdr c)))))

(defun %gc-forced-stress (nkeep ngc)
  "NGC FORCED collections of the ACTIVE region with NKEEP live structures —
   cons + list + string, so pointer-bearing objects and a leaf both have to
   survive — held across every one.  Returns (gc-before gc-after retained
   checksum bad).

   IT LIVES HERE, COMPILED, FOR A MEASURED REASON.  The obvious form of this
   test is a --script that calls %gc-collect-here at toplevel, and that shape
   does not work: after a forced collection the interpreted toplevel's next
   (format t ...) re-runs its control string and then signals.  Reproduced on
   an unmodified HEAD build as well as this one, so it is a pre-existing
   property of the mvm-eval toplevel and not something per-region GC did — but
   it means a scripted stress silently measures the failure instead of the
   collector.  From native code the same 20 collections are clean.

   And note stage 1's finding, which is why the count is RETURNED rather than
   assumed: the ordinary 200,000-allocation stress collects ZERO times on an
   896 MB semispace (re-measured here, with and without MODUS_GC_R14).  A test
   that does not force a collection is not testing one."
  (let ((keep nil) (n 0) (i 0) (j 0)
        (g0 0) (g1 0) (sum 0) (bad 0) (c nil))
    (loop
      (when (>= i nkeep) (return nil))
      (setq keep (cons (cons i (list i (+ i 1) "live")) keep))
      (setq n (+ n 1))
      (setq i (+ i 1)))
    ;; READ THE COUNT EXACTLY, NOT THROUGH %gc-count.  On a target that stores
    ;; metadata RAW — x64, where the native trampoline does `inc qword
    ;; [rsi+0x20]` — (mem-ref addr :u64) returns the word HALVED, which is the
    ;; defect the word-access block comment at the top of this file documents.
    ;; %gc-count is still right where it is USED (aarch64/i386 store the fields
    ;; SHL'd so the halving cancels), but a test that believes it on x64
    ;; measures 10 collections out of 20 and calls it a bug in the collector.
    ;; That is exactly what happened here before this comment existed.
    (setq g0 (%gc-meta-read (+ (%gc-region) #x20) (%gc-meta-scale)))
    (loop
      (when (>= j ngc) (return nil))
      (%gc-collect-here)
      (setq j (+ j 1)))
    (setq g1 (%gc-meta-read (+ (%gc-region) #x20) (%gc-meta-scale)))
    (setq c keep)
    (loop
      (when (not (consp c)) (return nil))
      (let ((e (car c)))
        (setq sum (+ sum (car e)))
        (if (= (car (cdr e)) (car e))
            (if (= (car (cdr (cdr e))) (+ (car e) 1))
                (if (string= (car (cdr (cdr (cdr e)))) "live")
                    nil
                    (setq bad (+ bad 1)))
                (setq bad (+ bad 1)))
            (setq bad (+ bad 1))))
      (setq c (cdr c)))
    (list g0 g1 n sum bad j)))

(defun %gc-region-selftest (nlinks)
  "STAGE-1 ACCEPTANCE: two extra regions, a collection of exactly ONE of them.

   Carves two 16 MB regions off the TOP of the active region's two semispaces —
   symmetrically, so they stay outside it across any number of its own flips —
   with a 16 MB guard below each, because :gc-check tests the limit BEFORE an
   allocation whose size it does not know and the allocation that follows a
   passing check overshoots (the same reason +LINUX-X64-GC-GUARD+ exists).
   Carving from inside the existing heap also keeps the new regions inside the
   conservative-root bitmap's coverage, so their allocation sites record object
   starts exactly as region 0's do.

   Fills region 2, fills region 1 with a live chain plus garbage, snapshots
   region 0's and region 2's bytes and collection counts, collects REGION 1
   ONLY, and snapshots everything again.  Writes 34 machine words of evidence
   into the carved guard band — where no region's collector can reach them —
   and returns that block's raw byte address, or 0 if the active region is too
   small to carve from.  The CALLER does the judging: every number here is read
   back out of memory, not reported by this function's own bookkeeping."
  (let ((k (%gc-meta-scale))
        (r0 (%gc-region)))
    (let ((from0 (%gc-meta-read r0 k))
          (to0   (%gc-meta-read (+ r0 #x08) k))
          (size0 (%gc-meta-read (+ r0 #x10) k))
          (sb    (%gc-meta-read (+ r0 #x18) k)))
      ;; THE CARVE SIZE IS ADAPTIVE, and that is what lets this run on more than
      ;; one target.  16 MB regions with a 16 MB guard below each need a 64 MB
      ;; semispace to leave region 0 anything at all; the hosted x64 CLI has
      ;; 896 MB and gets exactly the sizes stages 1 and 2 measured, but the
      ;; bare-metal RPi image — the ONLY target whose native collector can
      ;; actually be booted — has a 112 MB heap, i.e. 56 MB semispaces, and used
      ;; to skip.  Below 128 MB the region and its guard drop to 2 MB, which is
      ;; still 16x the 128 KB a 4000-link chain needs.
      (if (< size0 #x1000000)
          0
          (let* ((s (if (< size0 #x8000000) #x200000 #x1000000))
                 (g s)
                 (new0 (- size0 (* 2 (+ s g))))
                 (off2 (+ new0 g))
                 (off1 (+ new0 (+ g (+ s g))))
                 (scratch (- (+ from0 off2) 8192))
                 (rcb1 scratch)
                 (rcb2 (+ scratch #x40))
                 (res (+ scratch 4096))
                 (alloc0 0)
                 (fill2 0)
                 (home 0)
                 (c1 nil)
                 (c2 nil))
            ;; ---- carve ----
            (%gc-region-shrink r0 new0 k)
            (%gc-region-init rcb2 (+ from0 off2) (+ to0 off2) s sb k)
            (%gc-region-init rcb1 (+ from0 off1) (+ to0 off1) s sb k)
            (%gc-write64 res rcb1)
            (%gc-write64 (+ res 8) rcb2)
            (%gc-write64 (+ res 16) r0)
            (%gc-write64 (+ res 24) k)
            (%gc-write64 (+ res 32) from0)
            (%gc-write64 (+ res 40) new0)
            ;; ---- fill region 2, then leave it alone ----
            (setq alloc0 (get-alloc-ptr))
            (%gc-write64 (+ res 48) alloc0)
            (setq home (%gc-region-enter rcb2))
            (setq c2 (%gc-chain-build nlinks))
            (setq fill2 (get-alloc-ptr))
            (%gc-write64 (+ res 56) fill2)
            (%gc-write64 (+ res 64) (%gc-chain-check c2 nlinks))
            ;; ---- fill region 1 ----
            (%gc-region-enter rcb1)
            (setq c1 (%gc-chain-build nlinks))
            (%gc-write64 (+ res 72) (%gc-word-of c1 (+ res 264)))
            (%gc-write64 (+ res 80) (%gc-chain-check c1 nlinks))
            (%gc-write64 (+ res 88) (get-alloc-ptr))
            ;; ---- snapshot the regions that must NOT move ----
            (%gc-write64 (+ res 96)  (%gc-sum-range from0 alloc0))
            (%gc-write64 (+ res 104) (%gc-sum-range (+ from0 off2) fill2))
            (%gc-write64 (+ res 112) (%gc-meta-read (+ r0 #x20) k))
            (%gc-write64 (+ res 120) (%gc-meta-read (+ rcb2 #x20) k))
            (%gc-write64 (+ res 128) (%gc-sum-range r0 (+ r0 #x40)))
            (%gc-write64 (+ res 136) (%gc-sum-range rcb2 (+ rcb2 #x40)))
            (%gc-write64 (+ res 144) (%gc-meta-read rcb1 k))
            (%gc-write64 (+ res 152) (%gc-meta-read (+ rcb1 #x08) k))
            (%gc-write64 (+ res 160) (%gc-meta-read (+ rcb1 #x20) k))
            ;; ---- COLLECT REGION 1, AND ONLY REGION 1 ----
            (%gc-collect-here)
            ;; ---- and again, afterwards ----
            (%gc-write64 (+ res 168) (%gc-word-of c1 (+ res 272)))
            (%gc-write64 (+ res 176) (%gc-chain-check c1 nlinks))
            (%gc-write64 (+ res 184) (get-alloc-ptr))
            (%gc-write64 (+ res 192) (%gc-sum-range from0 alloc0))
            (%gc-write64 (+ res 200) (%gc-sum-range (+ from0 off2) fill2))
            (%gc-write64 (+ res 208) (%gc-meta-read (+ r0 #x20) k))
            (%gc-write64 (+ res 216) (%gc-meta-read (+ rcb2 #x20) k))
            (%gc-write64 (+ res 224) (%gc-sum-range r0 (+ r0 #x40)))
            (%gc-write64 (+ res 232) (%gc-sum-range rcb2 (+ rcb2 #x40)))
            (%gc-write64 (+ res 240) (%gc-meta-read rcb1 k))
            (%gc-write64 (+ res 248) (%gc-meta-read (+ rcb1 #x08) k))
            (%gc-write64 (+ res 256) (%gc-meta-read (+ rcb1 #x20) k))
            ;; ---- home ----
            (%gc-region-enter home)
            (%gc-write64 (+ res 280) nlinks)
            (%gc-write64 (+ res 288) (%gc-chain-check c2 nlinks))
            (%gc-write64 (+ res 296) (+ from0 off2))
            (%gc-write64 (+ res 304) (+ from0 off1))
            res)))))

;;; ============================================================
;;; STAGE-2 ACCEPTANCE: A REGION'S ROOTS, AND ONLY ITS ROOTS
;;; ============================================================

(defun %gc-region-roots-selftest (nlinks)
  "STAGE-2 ACCEPTANCE.  Collect a region whose ACTOR IS NOT RUNNING and show
   that the root set used was the region's parked window and nothing else.

   The carve is stage 1's, unchanged (two 16 MB regions off the TOP of region
   0's two semispaces, each with a 16 MB guard below it, so they stay outside
   region 0 across any number of its flips and stay inside the conservative-root
   bitmap's coverage).  Region 2 is a bystander here, filled and never touched
   again.

   THE EXPERIMENT.  Region 1 gets TWO identical chains of NLINKS conses, each
   built with a dead cons per link so there is garbage to reclaim:
     chain A is written into a SYNTHETIC PARKED STACK — 1024 bytes in the carved
             guard band, zeroed, with A's pointer in one slot in the middle so
             the window is genuinely scanned as a RANGE.  Region 1's stack_base
             is then moved to the top of that buffer and its root_sp parked at
             the bottom: region 1's actor is now, as far as the collector is
             concerned, switched out with its roots on its own stack.
     chain B is held ONLY by this function's own local — i.e. on the LIVE
             machine stack, which belongs to REGION 0's actor, the one actually
             executing.
   Then region 1, and only region 1, is collected.  A must survive, B must not:
   that is the whole claim of stage 2 in one pair of numbers.  It is collected a
   SECOND time, still parked, so the mechanism is shown not to be a one-shot.

   THE ORACLES ARE ALL READ BACK OUT OF MEMORY.
     - the parked slot itself: after the collection it must hold a DIFFERENT
       pointer, walking to the same chain, and %gc-count-foreign-refs over the
       parked buffer must find ONE pointer into region 1's new from-space and
       ZERO into its old one — the root was updated in place, nothing stale.
     - the two chains' old heads: A's must carry a FORWARDING tag (it was
       evacuated), B's must not (it was never reached).
     - bytes: region 1 held 64*NLINKS bytes before; after, its live to-space is
       16*NLINKS + 16 (chain A, plus the one junk cons %gc-collect-here
       allocates to trip :gc-check).  Had the live stack been scanned as well,
       B would have survived too and the number would be 32*NLINKS + 16.
     - regions 0 and 2 bit-for-bit unchanged, as stage 1.
     - the cross-region audit, BOTH directions, over the real heaps.
   Writes 46 machine words of evidence into the guard band and returns its
   address, or 0 if the active region is too small to carve from.  The CALLER
   judges."
  (let ((k (%gc-meta-scale))
        (r0 (%gc-region)))
    (let ((from0 (%gc-meta-read r0 k))
          (to0   (%gc-meta-read (+ r0 #x08) k))
          (size0 (%gc-meta-read (+ r0 #x10) k))
          (sb    (%gc-meta-read (+ r0 #x18) k)))
      ;; THE CARVE SIZE IS ADAPTIVE, and that is what lets this run on more than
      ;; one target.  16 MB regions with a 16 MB guard below each need a 64 MB
      ;; semispace to leave region 0 anything at all; the hosted x64 CLI has
      ;; 896 MB and gets exactly the sizes stages 1 and 2 measured, but the
      ;; bare-metal RPi image — the ONLY target whose native collector can
      ;; actually be booted — has a 112 MB heap, i.e. 56 MB semispaces, and used
      ;; to skip.  Below 128 MB the region and its guard drop to 2 MB, which is
      ;; still 16x the 128 KB a 4000-link chain needs.
      (if (< size0 #x1000000)
          0
          (let* ((s (if (< size0 #x8000000) #x200000 #x1000000))
                 (g s)
                 (new0 (- size0 (* 2 (+ s g))))
                 (off2 (+ new0 g))
                 (off1 (+ new0 (+ g (+ s g))))
                 (scratch (- (+ from0 off2) 8192))
                 (rcb1 scratch)
                 (rcb2 (+ scratch #x40))
                 (pslo (+ scratch #x800))
                 (pshi (+ scratch #xC00))
                 (pslot (+ scratch #xA00))
                 (res (+ scratch 4096))
                 (f1 (+ from0 off1))
                 (t1 (+ to0 off1))
                 (alloc0 0)
                 (fill2 0)
                 (home 0)
                 (i 0)
                 (cA nil)
                 (cB nil)
                 (cC nil)
                 (c2 nil))
            ;; ---- carve, exactly as stage 1 ----
            (%gc-region-shrink r0 new0 k)
            (%gc-region-init rcb2 (+ from0 off2) (+ to0 off2) s sb k)
            (%gc-region-init rcb1 f1 t1 s sb k)
            ;; ---- the synthetic parked stack: 128 zeroed words ----
            (setq i pslo)
            (loop
              (when (>= i pshi) (return nil))
              (%gc-write64 i 0)
              (setq i (+ i 8)))
            (%gc-write64 res rcb1)
            (%gc-write64 (+ res 8) rcb2)
            (%gc-write64 (+ res 16) r0)
            (%gc-write64 (+ res 24) k)
            (%gc-write64 (+ res 32) from0)
            (%gc-write64 (+ res 40) new0)
            (%gc-write64 (+ res 48) f1)
            (%gc-write64 (+ res 56) t1)
            (%gc-write64 (+ res 64) pslo)
            (%gc-write64 (+ res 72) pshi)
            (%gc-write64 (+ res 80) pslot)
            ;; ---- fill region 2 (bystander), then leave it alone ----
            (setq alloc0 (get-alloc-ptr))
            (%gc-write64 (+ res 88) alloc0)
            (setq home (%gc-region-enter rcb2))
            (setq c2 (%gc-chain-build nlinks))
            (setq fill2 (get-alloc-ptr))
            (%gc-write64 (+ res 96) fill2)
            (%gc-write64 (+ res 104) (%gc-chain-check c2 nlinks))
            ;; ---- fill region 1 with TWO chains ----
            ;; Region 1 is RUNNING here (root_sp = 0, stack_base = region 0's
            ;; real stack base), so an unplanned :gc-check during the fill would
            ;; still find these locals on the live stack.  The move to the
            ;; parked window happens below, deliberately, with no allocation in
            ;; between.
            (%gc-region-enter rcb1)
            (setq cA (%gc-chain-build nlinks))
            (setq cB (%gc-chain-build nlinks))
            (%gc-write64 (+ res 112) (%gc-word-of cA (+ res 352)))
            (%gc-write64 (+ res 120) (%gc-word-of cB (+ res 360)))
            (%gc-write64 (+ res 128) (%gc-chain-check cA nlinks))
            (%gc-write64 (+ res 136) (%gc-chain-check cB nlinks))
            (%gc-write64 (+ res 144) (get-alloc-ptr))
            ;; ---- PARK REGION 1: its roots move to the buffer ----
            ;; A's pointer goes into the middle slot as a raw machine word — a
            ;; :u64 store deposits the register verbatim, which is exactly what
            ;; a stack slot holding a live value looks like.
            (setf (mem-ref pslot :u64) cA)
            (%gc-meta-write (+ rcb1 #x18) pshi k)
            (%gc-region-park rcb1 pslo)
            (%gc-write64 (+ res 152) (if (%gc-region-parked-p rcb1) 1 0))
            ;; positive control for the detector: the parked buffer holds
            ;; exactly ONE pointer into region 1's from-space right now.
            (%gc-write64 (+ res 160) (%gc-count-foreign-refs pslo pshi f1 s))
            ;; ---- snapshot the regions that must NOT move ----
            (%gc-write64 (+ res 168) (%gc-sum-range from0 alloc0))
            (%gc-write64 (+ res 176) (%gc-sum-range (+ from0 off2) fill2))
            (%gc-write64 (+ res 184) (%gc-meta-read (+ r0 #x20) k))
            (%gc-write64 (+ res 192) (%gc-meta-read (+ rcb2 #x20) k))
            (%gc-write64 (+ res 200) (%gc-sum-range r0 (+ r0 #x40)))
            (%gc-write64 (+ res 208) (%gc-sum-range rcb2 (+ rcb2 #x40)))
            (%gc-write64 (+ res 216) (%gc-meta-read (+ rcb1 #x20) k))
            ;; ---- COLLECT REGION 1, WHOSE ACTOR IS PARKED ----
            (%gc-collect-here)
            (%gc-write64 (+ res 224) (%gc-meta-read (+ rcb1 #x20) k))
            (%gc-write64 (+ res 232) (%gc-meta-read rcb1 k))
            (%gc-write64 (+ res 240) (%gc-meta-read (+ rcb1 #x08) k))
            (%gc-write64 (+ res 248) (get-alloc-ptr))
            ;; the parked slot, read straight back out of the buffer
            (%gc-write64 (+ res 256) (%gc-read64 pslot))
            (%gc-write64 (+ res 264) (%gc-chain-check (mem-ref pslot :u64) nlinks))
            (%gc-write64 (+ res 272) (%gc-count-foreign-refs pslo pshi t1 s))
            (%gc-write64 (+ res 280) (%gc-count-foreign-refs pslo pshi f1 s))
            ;; forwarding tags at the two chains' OLD heads
            (%gc-write64 (+ res 288)
                         (if (%gc-is-forward-lo
                              (%gc-word-lo (logand (%gc-read64 (+ res 112))
                                                   (lognot 15))))
                             1 0))
            (%gc-write64 (+ res 296)
                         (if (%gc-is-forward-lo
                              (%gc-word-lo (logand (%gc-read64 (+ res 120))
                                                   (lognot 15))))
                             1 0))
            ;; ---- the bystanders ----
            (%gc-write64 (+ res 304) (%gc-sum-range from0 alloc0))
            (%gc-write64 (+ res 312) (%gc-sum-range (+ from0 off2) fill2))
            (%gc-write64 (+ res 320) (%gc-meta-read (+ r0 #x20) k))
            (%gc-write64 (+ res 328) (%gc-meta-read (+ rcb2 #x20) k))
            (%gc-write64 (+ res 336) (%gc-sum-range r0 (+ r0 #x40)))
            (%gc-write64 (+ res 344) (%gc-sum-range rcb2 (+ rcb2 #x40)))
            ;; ---- COLLECT IT AGAIN, STILL PARKED ----
            (%gc-collect-here)
            (%gc-write64 (+ res 368) (%gc-meta-read (+ rcb1 #x20) k))
            (%gc-write64 (+ res 376) (get-alloc-ptr))
            (%gc-write64 (+ res 384) (%gc-chain-check (mem-ref pslot :u64) nlinks))
            (%gc-write64 (+ res 392) (%gc-count-foreign-refs pslo pshi f1 s))
            ;; ---- THE NEGATIVE CONTROL, IN THIS SAME BINARY ----
            ;; Everything above shows the PARKED window being used.  An oracle
            ;; that cannot also show the window NOT being used proves only that
            ;; something got copied.  So flip region 1 back to RUNNING and
            ;; collect a third time.  stack_base moves back with root_sp,
            ;; because the two are one description of one stack: a running
            ;; region's window is [live SP, the LIVE stack's base), and leaving
            ;; stack_base pointing at the parked buffer would make the window
            ;; empty rather than live.
            ;;
            ;; PREDICTION, exactly inverted from the parked case: chain C, held
            ;; only by a local on the live machine stack, SURVIVES; the parked
            ;; buffer is not scanned at all, so its slot is not updated and
            ;; still points into the semispace being evacuated — and chain A,
            ;; whose only root that slot is, dies.
            (%gc-meta-write (+ rcb1 #x18) sb k)
            (%gc-region-unpark rcb1)
            (setq cC (%gc-chain-build nlinks))
            (%gc-write64 (+ res 496) (%gc-word-of cC (+ res 352)))
            (%gc-write64 (+ res 512) (%gc-read64 pslot))
            (%gc-collect-here)
            (%gc-write64 (+ res 448) (%gc-meta-read (+ rcb1 #x20) k))
            (%gc-write64 (+ res 456) (get-alloc-ptr))
            (%gc-write64 (+ res 464) (%gc-meta-read rcb1 k))
            (%gc-write64 (+ res 472) (%gc-count-foreign-refs pslo pshi t1 s))
            (%gc-write64 (+ res 480) (%gc-count-foreign-refs pslo pshi f1 s))
            (%gc-write64 (+ res 488) (%gc-chain-check cC nlinks))
            (%gc-write64 (+ res 520) (%gc-read64 pslot))
            ;; ---- CROSS-REGION AUDIT, BOTH DIRECTIONS, ON THE REAL HEAPS ----
            ;; region 1's live data -> region 0's from-space
            (%gc-write64 (+ res 400)
                         (%gc-count-foreign-refs (%gc-meta-read rcb1 k)
                                                 (get-alloc-ptr)
                                                 (%gc-meta-read r0 k) new0))
            ;; ---- home ----
            (%gc-region-enter home)
            ;; region 0's live data -> either of region 1's semispaces
            (%gc-write64 (+ res 408)
                         (+ (%gc-count-foreign-refs from0 alloc0 f1 s)
                            (%gc-count-foreign-refs from0 alloc0 t1 s)))
            (%gc-write64 (+ res 416) nlinks)
            (%gc-write64 (+ res 424) (%gc-chain-check c2 nlinks))
            (%gc-write64 (+ res 432) (+ from0 off2))
            (%gc-write64 (+ res 440) s)
            res)))))

;;; ============================================================
;;; STAGE-3 ACCEPTANCE: A REGION IS A PROPERTY OF AN ACTOR
;;; ============================================================

(defun %gc-region-actors-selftest (nlinks)
  "STAGE-3 ACCEPTANCE.  Two regions owned by two ACTORS, round-robin switched
   through %gc-region-switch with parked root windows, each forced to collect.

   THE ACTOR SHAPE, not just two regions.  Three 128-byte actor structs are
   laid out in the carved guard band exactly as net/actors.lisp lays them out,
   and every hop reads what a scheduler reads: the OUTGOING actor's SP from its
   struct at +0x08 (where SAVE-CONTEXT writes it) and the INCOMING actor's
   region from its struct at +0x68, where ZERO MEANS REGION 0.  Actor 0's slot
   is left zero on purpose — it is the actor of today, owning no region — and
   the harness records that it resolves to region 0's block.

   THE ROUND ROBIN.  Actor 1 fills region 1 with a chain, actor 2 fills region
   2 with a chain, each publishing its chain head into ONE slot in the middle
   of its own 512-byte parked window so the window is scanned as a RANGE.  Then
   1, 2, 1, 2: at each stop the region is entered by a real hop, re-parked on
   its own window (the harness has one machine stack for all three actors, so
   'this actor's roots are on its own stack' has to be said explicitly rather
   than being where the CPU happens to be), and FORCED to collect.

   WHAT IS ASSERTED — every number read back out of memory, the caller judges:
     (a) each region's OWN collection count rose, at every stop.  Collections
         are FORCED (%gc-collect-here), never assumed: stage 1 measured that an
         ordinary 200,000-allocation stress collects ZERO times here.
     (b) each region's live data survived its own collection — the chain still
         walks, read back through the parked slot, and the live byte count is
         16*NLINKS + 16 (the chain plus the one junk cons that trips the check).
     (c) collecting region A does not touch region B: B's live bytes, its
         control block and its count are checksummed either side and must be
         identical, in both directions, and region 0 likewise.
     (d) %gc-count-foreign-refs is zero in BOTH directions across real
         collections — plus a POSITIVE CONTROL on each parked window, a span
         known to hold exactly ONE pointer into its region, because an oracle
         that can only answer zero is worth nothing.

   Writes its evidence into the carved guard band, where no region's collector
   can reach it, and returns that block's address — or 0 if the active region
   is too small to carve from."
  (let ((k (%gc-meta-scale))
        (r0 (%gc-region)))
    (let ((from0 (%gc-meta-read r0 k))
          (to0   (%gc-meta-read (+ r0 #x08) k))
          (size0 (%gc-meta-read (+ r0 #x10) k))
          (sb    (%gc-meta-read (+ r0 #x18) k)))
      ;; THE CARVE SIZE IS ADAPTIVE, and that is what lets this run on more than
      ;; one target.  16 MB regions with a 16 MB guard below each need a 64 MB
      ;; semispace to leave region 0 anything at all; the hosted x64 CLI has
      ;; 896 MB and gets exactly the sizes stages 1 and 2 measured, but the
      ;; bare-metal RPi image — the ONLY target whose native collector can
      ;; actually be booted — has a 112 MB heap, i.e. 56 MB semispaces, and used
      ;; to skip.  Below 128 MB the region and its guard drop to 2 MB, which is
      ;; still 16x the 128 KB a 4000-link chain needs.
      (if (< size0 #x1000000)
          0
          (let* ((s (if (< size0 #x8000000) #x200000 #x1000000))
                 (g s)
                 (new0 (- size0 (* 2 (+ s g))))
                 (off2 (+ new0 g))
                 (off1 (+ new0 (+ g (+ s g))))
                 (scratch (- (+ from0 off2) 8192))
                 (rcb1 scratch)
                 (rcb2 (+ scratch #x40))
                 (at   (+ scratch #x100))
                 (a0   (+ scratch #x100))
                 (a1   (+ scratch #x180))
                 (a2   (+ scratch #x200))
                 (w1lo (+ scratch #x400)) (w1hi (+ scratch #x600))
                 (slot1 (+ scratch #x500))
                 (w2lo (+ scratch #x600)) (w2hi (+ scratch #x800))
                 (slot2 (+ scratch #x700))
                 (w0lo (+ scratch #x800)) (w0hi (+ scratch #xA00))
                 (res  (+ scratch #x1000))
                 (f1 (+ from0 off1)) (t1 (+ to0 off1))
                 (f2 (+ from0 off2)) (t2 (+ to0 off2))
                 (alloc0 0) (fill1 0) (fill2 0)
                 (live1 0) (live2 0)
                 (i 0) (cA nil) (cB nil))
            ;; ---- carve, exactly as stages 1 and 2 ----
            (%gc-region-shrink r0 new0 k)
            (%gc-region-init rcb2 f2 t2 s sb k)
            (%gc-region-init rcb1 f1 t1 s sb k)
            ;; ---- zero the three synthetic stacks ----
            (setq i w1lo)
            (loop
              (when (>= i w0hi) (return nil))
              (%gc-write64 i 0)
              (setq i (+ i 8)))
            ;; ---- THE ACTOR TABLE, in net/actors.lisp's own layout ----
            ;; +0x08 = SP (what SAVE-CONTEXT writes), +0x68 = region.
            ;; Actor 0's region slot stays ZERO: it owns none, which is every
            ;; actor in every image today, and it must resolve to region 0.
            (%gc-write64 (+ a0 #x08) w0lo)  (%gc-write64 (+ a0 #x68) 0)
            (%gc-write64 (+ a1 #x08) w1lo)  (%gc-write64 (+ a1 #x68) rcb1)
            (%gc-write64 (+ a2 #x08) w2lo)  (%gc-write64 (+ a2 #x68) rcb2)
            (%gc-write64 res rcb1)
            (%gc-write64 (+ res 8) rcb2)
            (%gc-write64 (+ res 16) r0)
            (%gc-write64 (+ res 24) k)
            (%gc-write64 (+ res 32) at)
            (%gc-write64 (+ res 40) f1)
            (%gc-write64 (+ res 48) t1)
            (%gc-write64 (+ res 56) f2)
            (%gc-write64 (+ res 64) t2)
            (%gc-write64 (+ res 72) w1lo)
            (%gc-write64 (+ res 80) w1hi)
            (%gc-write64 (+ res 88) w2lo)
            (%gc-write64 (+ res 96) w2hi)
            (%gc-write64 (+ res 104) from0)
            (%gc-write64 (+ res 112) new0)
            ;; the encoding itself, resolved the way a scheduler resolves it
            (%gc-write64 (+ res 128) (%gc-actor-region a0))
            (%gc-write64 (+ res 136) (%gc-actor-region a1))
            (%gc-write64 (+ res 144) (%gc-actor-region a2))
            (%gc-write64 (+ res 152) (%gc-actor-sp a0))
            (%gc-write64 (+ res 160) (%gc-actor-sp a1))
            (%gc-write64 (+ res 168) (%gc-actor-sp a2))
            (setq alloc0 (get-alloc-ptr))
            (%gc-write64 (+ res 120) alloc0)
            ;; ---- HOP 0 -> 1, and fill region 1 ----
            (%gc-actor-hop (%gc-actor-region a1) sb r0 (%gc-actor-sp a0) w0hi k)
            (setq cA (%gc-chain-build nlinks))
            (setf (mem-ref slot1 :u64) cA)
            (setq fill1 (get-alloc-ptr))
            (%gc-write64 (+ res 176) fill1)
            (%gc-write64 (+ res 192) (%gc-chain-check cA nlinks))
            (%gc-write64 (+ res 648) (%gc-word-of cA (+ res 632)))
            ;; ---- HOP 1 -> 2, and fill region 2 ----
            (%gc-actor-hop (%gc-actor-region a2) sb rcb1 (%gc-actor-sp a1) w1hi k)
            (%gc-write64 (+ res 208) (if (%gc-region-parked-p rcb1) 1 0))
            (%gc-write64 (+ res 216) (%gc-meta-read (+ rcb1 #x28) k))
            (setq cB (%gc-chain-build nlinks))
            (setf (mem-ref slot2 :u64) cB)
            (setq fill2 (get-alloc-ptr))
            (%gc-write64 (+ res 184) fill2)
            (%gc-write64 (+ res 200) (%gc-chain-check cB nlinks))
            (%gc-write64 (+ res 656) (%gc-word-of cB (+ res 640)))
            ;; ---- ROUND 1: HOP 2 -> 1, park on its own window, COLLECT ----
            (%gc-actor-hop (%gc-actor-region a1) sb rcb2 (%gc-actor-sp a2) w2hi k)
            (%gc-write64 (+ res 224) (if (%gc-region-parked-p rcb2) 1 0))
            (%gc-write64 (+ res 232) (%gc-meta-read (+ rcb2 #x28) k))
            (%gc-actor-park-window rcb1 w1lo w1hi k)
            ;; the two positive controls: each window holds exactly ONE pointer
            (%gc-write64 (+ res 240) (%gc-count-foreign-refs w1lo w1hi f1 s))
            (%gc-write64 (+ res 248) (%gc-count-foreign-refs w2lo w2hi f2 s))
            (%gc-write64 (+ res 256) (%gc-meta-read (+ rcb1 #x20) k))
            (%gc-write64 (+ res 264) (%gc-sum-range f2 fill2))
            (%gc-write64 (+ res 272) (%gc-sum-range rcb2 (+ rcb2 #x40)))
            (%gc-write64 (+ res 280) (%gc-meta-read (+ rcb2 #x20) k))
            (%gc-write64 (+ res 288) (%gc-sum-range from0 alloc0))
            (%gc-write64 (+ res 296) (%gc-sum-range r0 (+ r0 #x40)))
            (%gc-write64 (+ res 304) (%gc-meta-read (+ r0 #x20) k))
            (%gc-collect-here)
            (%gc-write64 (+ res 312) (%gc-meta-read (+ rcb1 #x20) k))
            (%gc-write64 (+ res 320) (%gc-meta-read rcb1 k))
            (%gc-write64 (+ res 328) (%gc-meta-read (+ rcb1 #x08) k))
            (setq live1 (get-alloc-ptr))
            (%gc-write64 (+ res 336) live1)
            (%gc-write64 (+ res 344) (%gc-chain-check (mem-ref slot1 :u64) nlinks))
            (%gc-write64 (+ res 352) (%gc-count-foreign-refs w1lo w1hi t1 s))
            (%gc-write64 (+ res 360) (%gc-count-foreign-refs w1lo w1hi f1 s))
            (%gc-write64 (+ res 368) (%gc-sum-range f2 fill2))
            (%gc-write64 (+ res 376) (%gc-sum-range rcb2 (+ rcb2 #x40)))
            (%gc-write64 (+ res 384) (%gc-meta-read (+ rcb2 #x20) k))
            (%gc-write64 (+ res 392) (%gc-sum-range from0 alloc0))
            (%gc-write64 (+ res 400) (%gc-sum-range r0 (+ r0 #x40)))
            (%gc-write64 (+ res 408) (%gc-meta-read (+ r0 #x20) k))
            ;; ---- ROUND 2: HOP 1 -> 2, park, COLLECT ----
            (%gc-actor-hop (%gc-actor-region a2) sb rcb1 (%gc-actor-sp a1) w1hi k)
            (%gc-actor-park-window rcb2 w2lo w2hi k)
            (%gc-write64 (+ res 416) (%gc-meta-read (+ rcb2 #x20) k))
            (%gc-write64 (+ res 424) (%gc-sum-range t1 live1))
            (%gc-write64 (+ res 432) (%gc-meta-read (+ rcb1 #x20) k))
            (%gc-collect-here)
            (%gc-write64 (+ res 440) (%gc-meta-read (+ rcb2 #x20) k))
            (%gc-write64 (+ res 448) (%gc-meta-read rcb2 k))
            (setq live2 (get-alloc-ptr))
            (%gc-write64 (+ res 456) live2)
            (%gc-write64 (+ res 464) (%gc-chain-check (mem-ref slot2 :u64) nlinks))
            (%gc-write64 (+ res 472) (%gc-count-foreign-refs w2lo w2hi t2 s))
            (%gc-write64 (+ res 480) (%gc-sum-range t1 live1))
            (%gc-write64 (+ res 488) (%gc-meta-read (+ rcb1 #x20) k))
            ;; ---- ROUND 3: HOP 2 -> 1 again, park, COLLECT ----
            (%gc-actor-hop (%gc-actor-region a1) sb rcb2 (%gc-actor-sp a2) w2hi k)
            (%gc-actor-park-window rcb1 w1lo w1hi k)
            (%gc-collect-here)
            (%gc-write64 (+ res 496) (%gc-meta-read (+ rcb1 #x20) k))
            (%gc-write64 (+ res 504) (%gc-chain-check (mem-ref slot1 :u64) nlinks))
            (%gc-write64 (+ res 512) (get-alloc-ptr))
            ;; region 1's live data, now back in its ORIGINAL from-space, vs
            ;; region 2's two semispaces and region 0's from-space
            (%gc-write64 (+ res 544)
                         (+ (%gc-count-foreign-refs (%gc-meta-read rcb1 k)
                                                    (get-alloc-ptr) f2 s)
                            (%gc-count-foreign-refs (%gc-meta-read rcb1 k)
                                                    (get-alloc-ptr) t2 s)))
            (%gc-write64 (+ res 560)
                         (%gc-count-foreign-refs (%gc-meta-read rcb1 k)
                                                 (get-alloc-ptr)
                                                 (%gc-meta-read r0 k) new0))
            (%gc-write64 (+ res 576)
                         (%gc-count-foreign-refs w1lo w1hi
                                                 (%gc-meta-read rcb1 k) s))
            ;; ---- ROUND 4: HOP 1 -> 2 again, park, COLLECT ----
            (%gc-actor-hop (%gc-actor-region a2) sb rcb1 (%gc-actor-sp a1) w1hi k)
            (%gc-actor-park-window rcb2 w2lo w2hi k)
            (%gc-collect-here)
            (%gc-write64 (+ res 520) (%gc-meta-read (+ rcb2 #x20) k))
            (%gc-write64 (+ res 528) (%gc-chain-check (mem-ref slot2 :u64) nlinks))
            (%gc-write64 (+ res 536) (get-alloc-ptr))
            (%gc-write64 (+ res 552)
                         (+ (%gc-count-foreign-refs (%gc-meta-read rcb2 k)
                                                    (get-alloc-ptr) f1 s)
                            (%gc-count-foreign-refs (%gc-meta-read rcb2 k)
                                                    (get-alloc-ptr) t1 s)))
            (%gc-write64 (+ res 584)
                         (%gc-count-foreign-refs w2lo w2hi
                                                 (%gc-meta-read rcb2 k) s))
            ;; ---- HOP 2 -> 0: back to the actor that owns no region ----
            (%gc-actor-hop (%gc-actor-region a0) sb rcb2 (%gc-actor-sp a2) w2hi k)
            (%gc-write64 (+ res 568)
                         (+ (+ (%gc-count-foreign-refs from0 alloc0 f1 s)
                               (%gc-count-foreign-refs from0 alloc0 t1 s))
                            (+ (%gc-count-foreign-refs from0 alloc0 f2 s)
                               (%gc-count-foreign-refs from0 alloc0 t2 s))))
            (%gc-write64 (+ res 592) nlinks)
            (%gc-write64 (+ res 600) s)
            (%gc-write64 (+ res 608) (%gc-region))
            (%gc-write64 (+ res 616) (%gc-meta-read (+ r0 #x20) k))
            (%gc-write64 (+ res 624) (if (%gc-region-parked-p r0) 1 0))
            (%gc-write64 (+ res 664) w0lo)
            (%gc-write64 (+ res 672) w0hi)
            res)))))

;;; ============================================================
;;; STACK-DEPTH REGRESSION: THE COLLECTOR ENTRY POINT MUST LEAVE NO TRACE
;;; ============================================================
;;;
;;; A collector entry point that WRITES +0x28 (aarch64's shim is the only one
;;; in the tree — translate-x64 and translate-i386 read the field and never
;;; write it) has to put back exactly what it found, and this is what checks
;;; that it does.
;;;
;;; WHY IT NEEDS TWO DIFFERENT STACK DEPTHS.  Every existing forced-collection
;;; test drives %gc-collect-here from ONE call site, so every collection sees
;;; the same SP and a stale saved_sp is indistinguishable from a fresh one.
;;; Real collections trigger from arbitrary allocation sites at arbitrary
;;; depths.  If an entry point writes the live SP once and never clears it, the
;;; SECOND collection scans [SP-of-the-FIRST, stack_base) — and when the second
;;; is DEEPER (the normal case; stacks grow down) that window starts ABOVE the
;;; live frames and misses them, including the entry point's own register-save
;;; area.  Those roots are never forwarded, from-space is reclaimed under them,
;;; and the heap is silently corrupted from the second collection onward.
;;;
;;; THE ORACLES, in order of sharpness:
;;;   - saved_sp AFTER a collection must be exactly what it was BEFORE.  Exact,
;;;     deterministic, and true on every target: 0 for a running region.
;;;   - the chain built in the DEEP frame, rooted ONLY by that frame's local,
;;;     must survive the collection made from that frame.  If the window was
;;;     stale the chain is unreachable and the region's live bytes collapse to
;;;     the single junk cons %gc-collect-here allocates.  Bounded rather than
;;;     equated, because a RUNNING region's window is the whole live stack and
;;;     a conservative scan may retain a few dead conses off stale slots.

(defun %gc-depth-descend (d nlinks res k)
  "Descend D REAL machine frames — the recursive call is NOT in tail position,
   so each level keeps a frame and the SP genuinely falls — then at the bottom
   build an NLINKS chain rooted ONLY by this frame's own local and force ONE
   collection from there.  Records saved_sp as seen at that depth BEFORE the
   collection, and the count / from-start / alloc pointer / chain checksum
   after it.  Returns D so no caller can tail-call this away."
  (if (= d 0)
      (let ((c (%gc-chain-build nlinks)))
        (%gc-write64 (+ res 96) (%gc-meta-read (+ (%gc-region) #x28) k))
        (%gc-collect-here)
        (%gc-write64 (+ res 104) (%gc-meta-read (+ (%gc-region) #x20) k))
        (%gc-write64 (+ res 112) (%gc-meta-read (%gc-region) k))
        (%gc-write64 (+ res 120) (get-alloc-ptr))
        (%gc-write64 (+ res 128) (%gc-chain-check c nlinks))
        0)
      (+ 1 (%gc-depth-descend (- d 1) nlinks res k))))

(defun %gc-region-depth-selftest (nlinks depth)
  "TWO forced collections of ONE carved region at DIFFERENT stack depths, the
   second DEPTH frames DEEPER than the first.  See the block comment above for
   what this catches and why one-call-site stress tests cannot catch it.
   Returns the evidence block's address, or 0 if the active region is too small
   to carve from.  The CALLER judges."
  (let ((k (%gc-meta-scale))
        (r0 (%gc-region)))
    (let ((from0 (%gc-meta-read r0 k))
          (to0   (%gc-meta-read (+ r0 #x08) k))
          (size0 (%gc-meta-read (+ r0 #x10) k))
          (sb    (%gc-meta-read (+ r0 #x18) k)))
      (if (< size0 #x1000000)
          0
          (let* ((s (if (< size0 #x8000000) #x200000 #x1000000))
                 (g s)
                 (new0 (- size0 (+ s g)))
                 (off1 (+ new0 g))
                 (scratch (- (+ from0 off1) 8192))
                 (rcb scratch)
                 (res (+ scratch #x1000))
                 (f1 (+ from0 off1))
                 (t1 (+ to0 off1))
                 (home 0))
            (%gc-region-shrink r0 new0 k)
            (%gc-region-init rcb f1 t1 s sb k)
            (%gc-write64 res rcb)
            (%gc-write64 (+ res 8) r0)
            (%gc-write64 (+ res 16) k)
            (%gc-write64 (+ res 24) f1)
            (%gc-write64 (+ res 32) t1)
            (%gc-write64 (+ res 40) new0)
            (setq home (%gc-region-enter rcb))
            ;; ---- COLLECTION #1, at THIS (shallow) depth ----
            (%gc-write64 (+ res 64) (%gc-meta-read (+ rcb #x28) k))
            (%gc-collect-here)
            (%gc-write64 (+ res 72) (%gc-meta-read (+ rcb #x20) k))
            (%gc-write64 (+ res 80) (%gc-meta-read (+ rcb #x28) k))
            (%gc-write64 (+ res 88) (get-alloc-ptr))
            ;; ---- COLLECTION #2, DEPTH frames DEEPER ----
            (%gc-depth-descend depth nlinks res k)
            (%gc-region-enter home)
            (%gc-write64 (+ res 136) nlinks)
            (%gc-write64 (+ res 144) depth)
            (%gc-write64 (+ res 152) s)
            res)))))

;;; ============================================================
;;; HEAP CENSUS -- what is live in a region, by subtag (ROOM's engine)
;;; ============================================================
;;;
;;; Walks a region's from-space object by object, [from, frontier), exactly as
;;; the aarch64 collector walks to-space: the CONS-KIND bitmap says cons (16
;;; bytes), otherwise the header gives subtag and count and the size is
;;; u8-vector / narrow string 16+count, f32-vector / 32-bit string 16+4*count,
;;; everything else 16+8*count, each rounded up to 16.  The walk ALLOCATES
;;; NOTHING (headers are read as :u32, counters are fixnums in vectors made
;;; before the frontier is read), so the frontier it read stays the end of
;;; what it walks and no collection can move the heap under it.  What it
;;; counts is everything between from and the frontier -- live data PLUS the
;;; garbage made since the last collection; run (%gc-collect-here) first for
;;; live data alone.  Needs the bitmaps, or the in-place collectors'
;;; kind bytes (%CENSUS-KINDS); with neither it answers NIL.
;;; Index 256 of the result vectors is CONSES.

(defun %census-riscv64-p () (and (> most-positive-fixnum #x3FFFFFFF) (member :riscv *features*)))

(defun %census-size (subtag count)
  "Bytes the object with this header occupies, as the target's collector
   sizes it.  A 32-bit target (i386) has a 4-byte header and 4-byte slots:
   u8 vectors and narrow strings 4+count, everything else 4*(count+1)
   (translate-i386.lisp's copy_object).  The 64-bit layout above it in the
   file comment does not fit there: walking i386 with it lands mid-object.
   riscv64 has an 8-byte header, and lanes at 16 in the u32 and f64 vectors."
  (let ((n (if (> most-positive-fixnum #x3FFFFFFF)
               (cond ((%census-riscv64-p)
                      (cond ((or (= subtag #x11) (= subtag #x13)) (+ 8 count))
                            ((= subtag #x12) (+ 8 (* 4 count)))
                            ((= subtag #x17) (+ 16 (* 4 count)))
                            (t (+ (if (= subtag #x18) 16 8) (* 8 count)))))
                     ((or (= subtag #x11) (= subtag #x13)) (+ 16 count))
                     ((or (= subtag #x12) (= subtag #x15) (= subtag #x17)) (+ 16 (* 4 count)))
                     (t (+ 16 (* 8 count))))
               (if (or (= subtag #x11) (= subtag #x13))
                   (+ 4 count)
                   (* 4 (+ count 1))))))
    (* 16 (ash (+ n 15) -4))))

(defun %census-header (a)
  "(VALUES subtag count) of the object header at raw address A, allocating
   nothing.  A 32-bit target reads it as two :U16 halves: a :U32 read of a
   word >= 2^29 builds a BIGNUM there (compile-mem-ref), and any object of
   more than ~2^21 elements has such a header -- the image holds multi-MB u8
   vectors.  That allocation could collect in the middle of a walk, which
   then read on through the evacuated semispace with its bits cleared
   (measured: ROOM's census stopped in the other semispace, or faulted).
   The word-size test compares with #x3FFFFFFF, a fixnum everywhere:
   #xFFFFFFFF is a bignum constant on i386, consed at every call."
  (if (> most-positive-fixnum #x3FFFFFFF)
      (let ((h (mem-ref a :u32))) (values (logand h 255) (ash h -8)))
      (let* ((be (%target-big-endian-p))
             (lo (mem-ref (if be (+ a 2) a) :u16))
             (hi (mem-ref (if be a (+ a 2)) :u16)))
        (values (logand lo 255) (+ (ash lo -8) (ash hi 8))))))

(defun %census-cons-bitmap ()
  "Base of the cons-kind bitmap, or 0.  aarch64 and the Lisp collector publish it
   at 0x10000E40; Linux x64 keeps it at the object-start bitmap plus a layout
   constant the CLI bakes as %CORE-KINDBITMAP-DELTA.  Read through
   %GC-META-READ: x64 stores these words raw, and a :u64 read halves them."
  (let* ((k (%gc-meta-scale)) (c (%gc-meta-read (%conv-addr #x10000E40) k))
         (r (if (and (= c 0) (fboundp '%core-kindbitmap-delta))
                (let ((b (%gc-meta-read (%conv-addr #x10000E18) k)))
                  (if (= b 0) 0 (+ b (%core-kindbitmap-delta))))
                c)))
    ;; MEM-REF untags its address with a shift, so an address outside fixnum
    ;; range (i386 when the kernel put the bitmap above 2^30) reads some other
    ;; word: every bit then reads clear and a walk takes conses for headers.
    ;; Answer "no bitmap" rather than walk garbage.
    (if (typep r 'fixnum) r 0)))

(defun %census-cons-p (a page cbm)
  "Whether the granule at raw address A is a cons start."
  (let ((gran (ash (- a page) -4)))
    (/= 0 (logand (mem-ref (+ cbm (ash gran -3)) :u8) (%gc-bit-mask (logand gran 7))))))

(defun %census-span (rcb)
  "(from . frontier) of region RCB, raw byte addresses.  The live allocation
   pointer when RCB is this thread's region and the pointer reads as one
   (runtime-compiled code reads GET-ALLOC-PTR as 0); for another thread's
   region, the frontier it parked.  NIL when this is our region and the pointer
   does not read: the parked frontier may predate the last flip, and walking it
   reads the old semispace (measured: subtag-#x89 'objects' of 25 MB)."
  (let* ((k (%gc-meta-scale)) (from (%gc-meta-read rcb k))
         (size (%gc-meta-read (+ rcb #x10) k)))
    (if (= rcb (%gc-region))
        (let ((live (get-alloc-ptr)))
          (when (and (> live from) (<= live (+ from size))) (cons from live)))
        (cons from (%gc-meta-read (+ rcb #x30) k)))))

(defun %census-gc-count (rcb) (%gc-meta-read (+ rcb #x20) (%gc-meta-scale)))

(defun %census-meta (offset)
  "Region 0's field at OFFSET, on a 32-bit target: an in-place heap has no other region."
  (mem-ref (+ (%gc-region-0) offset) :u32))

(defun %census-kinds ()
  "The hosted 32-bit targets that collect IN PLACE (translate-ppc.lisp's header) have no bitmaps
   but one byte per 16: 0, or 1 an object, 2 a cons, with #x80 when the last marking reached it.
   The address of the byte for the heap's START, or NIL: the bytes end where the mark stack
   begins.  Checked on a new cons, for an image whose map is elsewhere (bare ppc32)."
  (when (and (<= most-positive-fixnum #x3FFFFFFF)
             (/= 0 (%census-meta 0))
             (= (%census-meta 0) (%census-meta 8)))
    (let* ((from (%census-meta 0))
           (k (- (mem-ref #x10000E68 :u32) (ash (%census-meta #x10) -4)))
           (a (- (%val->word (cons 0 0)) 1 from)))
      (when (and (< 0 k #x3F000000) (<= 0 a (%census-meta #x10))
                 (= 2 (logand 3 (mem-ref (+ k (ash a -4)) :u8))))
        k))))

(defun %census-kinds-walk (kinds f)
  "F on the raw address and kind (1 object, 2 cons) of everything a sweep would keep, upwards:
   below the sweep's cursor what has a kind, above it what is marked too, and the big object that
   was last taken from there.  Allocates nothing if F does not."
  (let* ((from (%census-meta 0)) (end (+ from (%census-meta #x10)))
         (cursor (mem-ref #x10000E54 :u32)) (big (mem-ref #x10000E64 :u32))
         (gap (get-alloc-ptr)) (gap-end (mem-ref #x10000E50 :u32)) (a from) (i kinds))
    (loop
      (when (>= a end) (return nil))
      (if (and (= a gap) (< gap gap-end))
          (setq i (+ i (ash (- gap-end gap) -4)) a gap-end)
          (let ((k (mem-ref i :u8)))
            (cond ((and (= k 0) (= 0 (logand i 3)) (= 0 (mem-ref i :u16)) (= 0 (mem-ref (+ i 2) :u16)))
                   (setq i (+ i 4) a (+ a 64)))
                  ((and (/= k 0) (or (< a cursor) (>= k #x80) (= a big)))
                   (funcall f a (logand k 3))
                   (let ((n (if (= 2 (logand k 3))
                                16
                                (multiple-value-bind (st n) (%census-header a) (%census-size st n)))))
                     (setq a (+ a n) i (+ i (ash n -4)))))
                  (t (setq i (+ i 1) a (+ a 16)))))))))

(defun %census-starts-p ()
  "Hosted riscv64: its collector copies conses down from the top of the space and everything else
   up from its start, and its threads allocate in slices, which leaves holes: a walk of
   [from, frontier) misses the conses and stops at the first hole.  Its START and CONS bitmaps
   (one bit in one of them for each) have them all."
  (and (%census-riscv64-p)
       (/= 0 (%gc-meta-read (%conv-addr #x10000E18) (%gc-meta-scale)))
       (/= 0 (%census-cons-bitmap))))

(defun %census-starts-walk (f)
  "%CENSUS-KINDS-WALK, for region 0, by the START and CONS bitmaps.  Allocates nothing if F does not."
  (let* ((s (%gc-meta-scale)) (rcb (%gc-region-0)) (from (%gc-meta-read rcb s))
         (end (+ from (%gc-meta-read (+ rcb #x10) s)))
         (page (%gc-meta-read (%conv-addr #x10000E00) s))
         (starts (%gc-meta-read (%conv-addr #x10000E18) s)) (cbm (%census-cons-bitmap)) (a from))
    (loop
      (when (>= a end) (return nil))
      (let* ((gran (ash (- a page) -4)) (i (ash gran -3)))
        (cond ((and (= 0 (logand gran 31)) (= 0 (mem-ref (+ starts i) :u32)) (= 0 (mem-ref (+ cbm i) :u32)))
               (setq a (+ a 512)))
              ((%census-cons-p a page cbm) (funcall f a 2) (setq a (+ a 16)))
              ((%census-cons-p a page starts)
               (funcall f a 1)
               (setq a (+ a (multiple-value-bind (st n) (%census-header a) (%census-size st n)))))
              (t (setq a (+ a 16))))))))

(defun %census-source ()
  "What the census walks instead of [from, frontier): the kind bytes, :STARTS, or NIL."
  (or (%census-kinds) (and (%census-starts-p) :starts)))

(defun %census-source-walk (source f)
  (if (eq source :starts) (%census-starts-walk f) (%census-kinds-walk source f)))

(defun %heap-census-source (source)
  "%HEAP-CENSUS-1 from a %CENSUS-SOURCE."
  (let ((counts (make-array 257 :initial-element 0)) (bytes (make-array 257 :initial-element 0)) (total 0))
    (%census-source-walk
     source
     (lambda (a kind)
       (let ((st 256) (sz 16))
         (when (= kind 1)
           (multiple-value-bind (s n) (%census-header a) (setq st s sz (%census-size s n))))
         (setf (svref counts st) (+ (svref counts st) 1)
               (svref bytes st) (+ (svref bytes st) sz))
         (setq total (+ total sz)))))
    (list counts bytes total 0)))

(defun %heap-census (&optional (rcb (%gc-region-0)))
  "Walk region RCB (default region 0).  Returns (counts bytes walked bad):
   two 257-slot vectors indexed by subtag (256 = conses), the bytes walked,
   and the address where a header made no sense (0 if none).
   A WALK THAT A COLLECTION INTERRUPTED IS THROWN AWAY AND REDONE.  The walk
   allocates nothing, but a target that collects at SAFEPOINTS (i386: a
   function prologue, once allocation has passed the limit) can collect at
   its first call: the caller left the pointer past the limit.  The walk then
   read on through the evacuated semispace, its bits cleared (measured:
   ROOM stopped at an address in the other semispace, or faulted).  After
   that collection there is headroom, so one retry is normally enough."
  (let ((r nil))
    (loop repeat 4
          do (let ((n0 (%census-gc-count rcb)))
               (setq r (%heap-census-1 rcb))
               (when (= n0 (%census-gc-count rcb)) (return nil))))
    r))

(defun %heap-census-1 (rcb)
  (let ((source (%census-source)))
    (when source (return-from %heap-census-1 (%heap-census-source source))))
  (when (and (/= (%census-cons-bitmap) 0) (%census-span rcb))
    (let* ((counts (make-array 257 :initial-element 0))
           (bytes (make-array 257 :initial-element 0))
           (cbm (%census-cons-bitmap)) (page (%gc-meta-read (%conv-addr #x10000E00) (%gc-meta-scale)))
           (span (%census-span rcb))
           (end (cdr span)) (a (car span)) (bad 0))
      (loop
        (when (>= a end) (return nil))
        (if (%census-cons-p a page cbm)
            (progn (setf (svref counts 256) (+ (svref counts 256) 1)
                         (svref bytes 256) (+ (svref bytes 256) 16))
                   (setq a (+ a 16)))
            (multiple-value-bind (st n) (%census-header a)
             (let ((sz (%census-size st n)))
              (when (> (+ a sz) end) (setq bad a) (return nil))
              (setf (svref counts st) (+ (svref counts st) 1)
                    (svref bytes st) (+ (svref bytes st) sz))
              (setq a (+ a sz))))))
      (list counts bytes (- a (car span)) bad))))

(defun %heap-sample (subtag n &optional (rcb (%gc-region-0)) (min-bytes 0))
  "Up to N objects of SUBTAG (256 = conses) in region RCB at least MIN-BYTES
   long, as Lisp values, the largest first-found -- for looking at what a
   census says is growing.  Allocates only after the walk; a walk a
   collection interrupted is redone (see %HEAP-CENSUS)."
  (let ((r nil))
    (loop repeat 4
          do (let ((n0 (%census-gc-count rcb)))
               (setq r (%heap-sample-1 subtag n rcb min-bytes))
               (when (= n0 (%census-gc-count rcb)) (return nil))))
    r))

(defun %census-values (found k)
  "The first K raw tagged words in the vector FOUND as Lisp values, a list."
  ;; objects in the vector first: from here a collection updates them
  (dotimes (i k) (setf (svref found i) (%word->val (svref found i))))
  (let ((r nil))
    (dotimes (i k) (push (svref found i) r))
    (nreverse r)))

(defun %heap-sample-1 (subtag n rcb min-bytes)
  (let ((source (%census-source)))
    (when source
      (let ((found (make-array n :initial-element 0)) (k 0))
        (%census-source-walk
         source
         (lambda (a kind)
           (when (< k n)
             (if (= kind 2)
                 (when (and (= subtag 256) (>= 16 min-bytes))
                   (setf (svref found k) (+ a 1)) (setq k (+ k 1)))
                 (multiple-value-bind (st cnt) (%census-header a)
                   (when (and (= st subtag) (>= (%census-size st cnt) min-bytes))
                     (setf (svref found k) (+ a 9)) (setq k (+ k 1))))))))
        (return-from %heap-sample-1 (%census-values found k)))))
  (when (and (/= (%census-cons-bitmap) 0) (%census-span rcb))
    (let* ((found (make-array n :initial-element 0)) (k 0)
           (cbm (%census-cons-bitmap)) (page (%gc-meta-read (%conv-addr #x10000E00) (%gc-meta-scale)))
           (span (%census-span rcb)) (end (cdr span)) (a (car span)))
      (loop
        (when (or (>= a end) (>= k n)) (return nil))
        (if (%census-cons-p a page cbm)
            (progn (when (and (= subtag 256) (>= 16 min-bytes))
                     (setf (svref found k) (+ a 1)) (setq k (+ k 1)))
                   (setq a (+ a 16)))
            (multiple-value-bind (st cnt) (%census-header a)
             (let ((sz (%census-size st cnt)))
              (when (> (+ a sz) end) (return nil))
              (when (and (= st subtag) (>= sz min-bytes))
                (setf (svref found k) (+ a 9)) (setq k (+ k 1)))
              (setq a (+ a sz))))))
      (%census-values found k))))

(defun %subtag-name (st)
  (case st
    (256 "cons") (#x01 "simple-vector") (#x10 "string") (#x11 "u8-vector")
    (#x12 "f32-vector") (#x13 "string-8") (#x14 "u64-vector") (#x15 "string-32")
    (#x16 "sap") (#x17 "u32-vector") (#x18 "f64-vector") (#x30 "bignum") (#x31 "string-wide") (#x32 "array/struct/instance")
    (#x33 "ratio") (#x40 "struct") (#x41 "hash-table") (#x50 "symbol")
    (#x51 "function") (#x52 "closure") (#x53 "keyword") (#x60 "double-float")
    (#x61 "mvm-module") (#x64 "single-float") (t nil)))

(defun %room-report (verbosity)
  "ROOM: region 0's census, largest first, on *standard-output*.  With
   VERBOSITY :COLLECT (or T), collect first, so the numbers are live data."
  (when (or (eq verbosity t) (eq verbosity :collect)) (%gc-collect-here))
  (let ((c (%heap-census)))
    (if (null c)
        (format t "; ROOM: no census (no heap bitmaps, or this code cannot read its allocation pointer)~%")
        (let* ((counts (first c)) (bytes (second c)) (rows nil)
               (rcb (%gc-region-0)) (k (%gc-meta-scale))
               (size (%gc-meta-read (+ rcb #x10) k)))
          (dotimes (i 257)
            (when (> (svref counts i) 0)
              (push (list (svref bytes i) (svref counts i) i) rows)))
          (setq rows (sort rows #'> :key #'first))
          (format t "; region 0: ~,1F MB in use of a ~,1F MB ~a, ~D collections~a~%"
                  (/ (third c) 1048576.0) (/ size 1048576.0)
                  (if (%census-kinds) "heap" "semispace")
                  (%gc-meta-read (+ rcb #x20) k)
                  (if (> (fourth c) 0) (format nil " (walk stopped at #x~X)" (fourth c)) ""))
          (dolist (r rows)
            (format t ";  ~10D bytes ~9D objects  #x~2,'0X ~a~%"
                    (first r) (second r) (third r) (or (%subtag-name (third r)) "")))
          nil))))
