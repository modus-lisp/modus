;;;; translate-x64.lisp - MVM Bytecode to x86-64 Native Code Translator
;;;;
;;;; Translates MVM (Modus Virtual Machine) bytecode into x86-64 machine
;;;; code using the x64-asm.lisp instruction encoder.  Each MVM virtual
;;;; instruction maps to 1-5 native x86-64 instructions.
;;;;
;;;; Virtual registers are resolved to physical x86-64 registers according
;;;; to the mapping in target.lisp.  Registers V9-V15 that have no physical
;;;; home are spilled to the stack frame at [RBP - offset].
;;;;
;;;; Branch targets in MVM bytecode are 16-bit signed offsets from the end
;;;; of the branch instruction.  During translation we build a map from MVM
;;;; bytecode positions to native code positions and use label-based fixups
;;;; provided by the assembler for forward references.

(in-package :cl-user)

(defpackage :modus.mvm.x64
  (:use :cl :modus.mvm :modus.asm)
  (:export
   #:translate-mvm-to-x64
   #:translate-function
   #:install-x64-translator))

(in-package :modus.mvm.x64)

;;; The generic-arith out-of-line label specials are defvar'd further down
;;; (near the code that sets them), but TRANSLATE-INSTRUCTION references them
;;; earlier.  Declare them special up front to avoid forward-reference warnings.
(declaim (special *x64-genadd-label* *x64-genmul-label* *x64-gensub-label*))

(defvar *x64-stubs-offset* nil
  "Set by the translator: where in the native code the runtime's stubs begin,
   after the last function (the GC trampoline, the allocation and collector-
   bitmap subroutines, the fatal messages).  WRAP-IN-ELF64-LE names that
   region %RUNTIME-STUBS, so a profile does not charge it to the last
   function.")

(defvar *x64-gc-poison* nil
  "Debugging builds (MODUS_X64_GC_POISON=1): the collector fills each semispace it has just
   evacuated with a faulting pattern (EMIT-GC-TRAMPOLINE).")

(defvar *x64-gc-budget* #x20000000
  "Hosted: how much may be allocated between collections, on top of twice what survived the
   last one; 0 = until the semispace is full.  A 16 GB heap used to be collected every 8 GB: each
   page of it was touched for the first time (a page fault), and a list grown slowly lay with its
   cells megabytes apart, 38 ns a cell to walk where a collection packs them, 2.  An object that
   does not fit below this limit moves it (EMIT-X64-RAISE-LIMIT): it never exhausts the heap.
   A build sets it from MODUS_X64_GC_BUDGET, in megabytes.")

(defun %x64-bare-exhausted-target (function-table)
  "Bare metal: where the sized allocation checks' exhausted routine calls -- (:OFFSET . bytecode
   offset) of %HEAP-EXHAUSTED in this unit's FUNCTION-TABLE (the image), (:ENTRY . address) of the
   image's for a runtime-JIT page, or NIL when there is none (the image does not define it)."
  (let ((e (find "%HEAP-EXHAUSTED" function-table :key #'first :test #'string-equal)))
    (cond (e (cons :offset (second e)))
          (*x64-jit-mode*
           (let ((a (%x64-jit-genarith-entry "%HEAP-EXHAUSTED"))) (and a (cons :entry a))))
          (t nil))))

(defun %x64-jit-genarith-entry (name)
  "JIT-mode fallback target for a checked-arith overflow slow path.  Resolve a
   main-image runtime helper (GENERIC-ADD / GENERIC-SUBTRACT / GENERIC-MULTIPLY)
   to its UNTAGGED native entry, or NIL if unavailable.

   A single-form runtime-JIT module does NOT contain these helpers, so their
   in-module label (*x64-genadd-label* etc.) is nil and the overflow slow path
   was skipped — the fast add/imul then silently WRAPPED at int64 instead of
   promoting to a bignum, e.g. (+ most-positive-fixnum 1) => -2^62 under the JIT
   (the interpreter, which has the helper, was correct).  The helper lives at a
   FIXED main-image code address (never GC-moved), so baking it as an absolute
   `movabs rax, entry ; call rax` target in the exec page is safe — no
   relocation needed.  Only reached under *x64-jit-mode*; the whole-image build
   finds the in-module label and never calls this."
  (let ((fn (ignore-errors (%mvm-resolve-runtime-fn name))))
    (and fn (let ((w (%val->word fn)))
              (and (integerp w) (> w 3) (- w 3))))))

;; WINDOWS SYSCALLS (boot/boot-win64.lisp).  Windows has no stable syscall
;; interface, so a Windows hosted image routes every syscall through a shim in
;; its boot stub instead of executing SYSCALL.  Set to the shim's virtual address
;; by the Windows build; NIL (the default) leaves every site emitting SYSCALL.
(defvar *x64-win-shim-va* nil
  "Virtual address of the Windows syscall shim, or NIL for SYSCALL.")

(defun emit-x64-syscall (buf)
  "Emit one system call.  SYSCALL on Linux and the bare-metal hosts; on Windows,
   `mov r11, shim; call r11'.  The shim takes the same registers and, like
   SYSCALL, destroys RCX and R11 and preserves everything else."
  (if *x64-win-shim-va*
      (progn
        ;; SYSCALL writes nothing below RSP, so code may keep data in the SysV
        ;; 128-byte red zone across it.  Step over the red zone first: the
        ;; call's return address and the shim's pushes land below it.  LEA
        ;; leaves the flags alone.
        (emit-bytes buf #x48 #x8D #x64 #x24 #x80)   ; lea rsp, [rsp-0x80]
        (emit-bytes buf #x49 #xBB)                  ; mov r11, imm64
        (emit-u64 buf *x64-win-shim-va*)
        (emit-bytes buf #x41 #xFF #xD3)             ; call r11
        (emit-bytes buf #x48 #x8D #xA4 #x24 #x80 #x00 #x00 #x00)) ; lea rsp, [rsp+0x80]
      (emit-bytes buf #x0F #x05)))                  ; syscall

(defvar *x64-linux-mode* nil
  "When non-nil, TRAP codes emit Linux syscalls instead of bare-metal I/O.
   Set by Linux x64 builds to use SYS_write/SYS_read/SYS_exit instead of
   port I/O, PIC/PIT setup, etc.")

(defvar *x64-tls-window* nil
  "THE PER-THREAD WINDOW (see mvm/compiler.lisp for what is in it and what is
   deliberately left out).  When non-nil, every access to the multiple-value
   buffer, the dynamic-nargs slot and the handler-frame machinery is emitted
   with an FS segment override — the ADDRESS IS UNCHANGED, only the segment it
   is measured from.

   WHY FS AND NOT GS.  GS is already this back-end's per-CPU segment
   (PERCPU-REF/-SET emit `GS:[disp32]'), and the two must not fight: a thread
   points GS at its per-CPU block, whose slots live at small offsets, while the
   window lives at 0x10000090..0x10000C37.  FS is untouched by Modus and by
   this freestanding runtime — nothing here uses glibc's TLS ABI.

   WHY THIS COSTS THE MAIN THREAD NOTHING.  A fresh Linux process starts with
   FS base = 0, so `FS:[0x10000180]' IS `[0x10000180]' — the same word, on the
   same instruction, one prefix byte longer.  No boot-time initialisation, no
   mode word to write before the first MULTIPLE-VALUE-BIND, and nothing to get
   wrong on an image that never starts a thread.  A worker thread issues one
   arch_prctl(ARCH_SET_FS, block - 0x10000000) as its first act and every one
   of these accesses lands in its own block.

   OFF is the default and emits byte-identical code to every earlier stage:
   the thread-local width bit is masked off and the raw asm sites skip the
   prefix.")

(defun emit-tls-prefix (buf)
  "Emit the FS segment override (0x64) for the NEXT memory access, when the
   per-thread window is on.  Legacy prefixes precede REX, so this must be the
   last thing emitted before the instruction itself.  With the window off it
   emits nothing at all, which is what keeps every other image byte-identical."
  (when *x64-tls-window* (emit-fs-prefix buf)))

(defvar *x64-win-tls* nil
  "WINDOWS: the FS (window) and GS (per-CPU) bases are TEB TLS slots, not
   segment bases.  Every place this file would emit the 0x64 or 0x65 prefix
   instead starts a capture (MODUS.ASM:%SEG-BEGIN); the instruction that follows
   is emitted exactly as on Linux and rewritten, once complete, into
   `mov gs:[save],scr; mov scr,gs:[base]; <access based on scr>; mov scr,gs:[save]'.
   On Windows GS is the TEB, and a user FS base is lost at the first context
   switch (test/win64/probe/fsbase.asm), so neither segment is the runtime's.
   Instruction LENGTHS change, so a hand-counted distance across one of these
   accesses must be measured (X64-TLS-INSN-LENGTH).  NIL: not a byte changes.")

(defun emit-fs-prefix (buf)
  "The prefix of a per-thread-window access (FS on Linux)."
  (if *x64-win-tls*
      (%seg-begin buf +win-tls-window+)
      (emit-byte buf #x64)))

(defun emit-gs-prefix (buf)
  "The prefix of a per-CPU access (GS on Linux)."
  (if *x64-win-tls*
      (%seg-begin buf +win-tls-percpu+)
      (emit-byte buf #x65)))

(defun x64-tls-insn-length (bytes)
  "Bytes the window access BYTES (the instruction without its prefix) takes once
   emitted: one more than BYTES with the window on, BYTES as they are with it
   off, and the TLS-slot sequence on Windows."
  (let ((b (make-code-buffer :bytes (make-array 128 :element-type '(unsigned-byte 8)))))
    (emit-tls-prefix b)
    (dolist (x bytes) (emit-byte b x))
    (code-buffer-position b)))

(defun emit-tls-base (buf reg)
  "REG = this thread's FS base, or 0 when the per-thread window is off.

   THE SELF SLOT HOLDS THE BASE, NOT THE BLOCK, and that is the whole reason
   nothing has to be initialised: on the main thread the slot is BSS zero and
   the base IS zero, so `base + 0x10000098' is the historic address, reached
   without a single boot-time store.  A worker stores its own FS base there
   (block - 0x10000000) as part of installing it.

   This exists for exactly one caller shape: code that must hand a WINDOW
   address to a callee.  The collector's MV-extras loop passes each slot's
   address to scan_word, and only an ACCESS can carry a segment override — an
   address that crosses a function boundary has to be absolute."
  (if *x64-tls-window*
      (progn (emit-tls-prefix buf)
             (emit-mov-reg-abs buf reg #x10000C30))
      (emit-mov-reg-imm buf reg 0)))

;;; ============================================================
;;; STOP THE WORLD FOR REGION 0 (hosted threaded image)
;;; ============================================================
;;;
;;; Region 0 is the heap every thread READS: symbols, the globals table, the
;;; closures and lock objects main made and handed to workers.  Its Cheney
;;; collector moved those objects while workers were running with pointers to
;;; them in their registers and on their stacks, which nothing scanned -- the
;;; precondition net/hosted-sync.lisp stated and left open ("REGION 0 MUST NOT
;;; COLLECT WHILE THIS IS IN USE").  Measured: three readers walking a shared
;;; list while main forced region-0 collections SIGSEGV'd 4 runs of 4.
;;;
;;; THE PROTOCOL.  One global STOP word.  A region-0 collector XCHGs it to 1
;;; (or, finding it already 1, parks and retries: another collector owns the
;;; world), then waits until every other live thread is either PARKED or in a
;;; SYSCALL, scans each one's published stack window [its RSP, its stack top),
;;; its dynamic bindings and the saved RBX of its handler frames as extra roots,
;;; collects, and clears STOP with a futex wake.  Each thread's STATE and RSP
;;; are per-thread words in the FS window (0 running, 1 in a syscall, 2 parked):
;;; a worker's live in its 32 KB window block (+0x5000/+0x5008), main's at the
;;; same literal addresses in BSS.  Threads stop only at SAFE POINTS:
;;;   - YIELD, at every loop back-edge: `cmp [STOP],0 / call park'.
;;;   - the generic syscall traps: registers pushed and RSP published before
;;;     the kernel is entered, so a thread blocked in a futex, a sleep or a read
;;;     is already stopped; on the way out it checks STOP before popping.
;;; Both XCHG their STATE (a full fence) and the collector XCHGs STOP, so the
;;; store-then-load on each side is ordered (Dekker).
;;; Handler-frame stack geometry (hosted Linux): see THE HANDLER-FRAME STACK
;;; HAS NO SILENT CEILING at EMIT-HANDLER-HELPERS.
(defconstant +hstack-win-frames+ 512
  "Hosted Linux: handler frames kept in the per-thread window (+0x1000..+0x5000).")
(defconstant +hstack-ext-addr+ #x10005600
  "Hosted Linux, FS-relative per-thread word: ABSOLUTE address of this window's
   handler-frame extension (frames 512 and up), 0 until the first push past 512
   reserves it.  Window +0x5600 is past everything else the 32 KB block holds
   (STW words +0x5000.., guard words +0x5040.., actor stack bounds +0x50C0..,
   fault backtrace +0x51F8..+0x5400) and, as an absolute address, is unused
   BSS on the main thread.  %AR-PREPARE-WINDOW preserves it across its zeroing
   so a reused actor window keeps its reservation instead of leaking it.")
(defconstant +hstack-ext-limit-addr+ #x10005608
  "Hosted Linux, FS-relative per-thread word: 0, or a LOWER limit on this
   window's extension frames (raw count).  Only tests set it -- it is how the
   loud overflow is reached at all, since no native stack gets to the real
   capacity; %TLS-PREPARE-BLOCK clears it.")
(defconstant +hstack-ext-frames+ #x100000
  "Frames in one extension (1M x 32 bytes = 32 MB of reserved address space).")
(defconstant +hstack-overflow-code+ #x0F0F
  "Recorded in the pending-fault word by an overflowing push;
   %TAKE-PENDING-FAULT turns it into HANDLER-STACK-EXHAUSTED (a
   STORAGE-CONDITION).")

;;; THE FAULT RECORD IS PER THREAD (hosted threaded images).  What a fault
;;; was -- the signal, #x0B0B for the stack's end, #x0F0F for the handler-
;;; frame stack's -- is written by the signal stub (trap #x0520) or an
;;; overflowing push and read back by %TAKE-PENDING-FAULT in the dispatch of
;;; the frame the stub longjmped to.  That word was 0x10000CB0, ONE for the
;;; whole process, so two threads faulting at once read each other's code or
;;; one consumed the other's (test/fault-race.lisp: a worker's handler-frame
;;; overflow came out as MEMORY-FAULT-ERROR, an unmapped read as
;;; STACK-EXHAUSTED).  In an image whose threads run Lisp the record lives in
;;; each thread's window instead, FS-relative, next to the handler-frame
;;; extension words:
;;;   +0x5610  the code (a u32 in a zeroed word)
;;;   +0x5618  the fault address (si_addr)
;;;   +0x5620  the interrupted PC
;;; Window +0x5610..+0x5627 is past every other word a 32 KB block holds (see
;;; +HSTACK-EXT-ADDR+) and, absolutely, unused BSS: main's record is the
;;; absolute words, as main's window always is.  %TLS-PREPARE-BLOCK clears a
;;; reused block's record; an actor window (%AR-PREPARE-WINDOW) is zeroed
;;; whole.  mvm/cl-conditions reads it under (%LAYOUT-IF :STW ...), which is
;;; set exactly where X64-FAULT-REC-P holds (build-generic-cli and the CLI
;;; JIT's co-init set :STW, *X64-TLS-WINDOW* and *X64-STW* together).  Every
;;; other image keeps the absolute 0x10000CB0.
(defconstant +fault-rec-code-addr+ #x10005610)
(defconstant +fault-rec-addr-addr+ #x10005618)
(defconstant +fault-rec-pc-addr+ #x10005620)


(defconstant +stw-state-addr+ #x10005000
  "FS-relative per-thread word: 0 running, 1 in a syscall, 2 parked.")
(defconstant +stw-rsp-addr+ #x10005008
  "FS-relative per-thread word: the RSP a parked / in-syscall thread published.")
(defconstant +stw-r0-count-addr+ #x10005010
  "FS-relative per-thread word: region 0's collection count (its block's
   +GC-OFF-COUNT+) when this thread last STOPPED -- parked, went safe, or
   entered a blocking syscall.  On the way out a different count means another
   thread collected region 0 meanwhile, and a thread allocating in region 0
   must take the new frontier (EMIT-X64-STW-REFRESH).  A count and not an
   address test: after an EVEN number of flips a stale R12 is back inside the
   from-space and looks current.")

(defun emit-fs-store-reg (buf addr reg)
  "mov fs:[ADDR], REG"
  (emit-fs-prefix buf)
  (emit-byte buf (logior #x48 (if (reg-extended-p reg) #x04 0)))
  (emit-byte buf #x89)
  (emit-byte buf (logior #x04 (ash (logand (reg-code reg) 7) 3)))
  (emit-byte buf #x25)
  (emit-abs32 buf addr))

(defun emit-fs-cmp-reg (buf reg addr)
  "cmp REG, fs:[ADDR]"
  (emit-fs-prefix buf)
  (emit-byte buf (logior #x48 (if (reg-extended-p reg) #x04 0)))
  (emit-byte buf #x3B)
  (emit-byte buf (logior #x04 (ash (logand (reg-code reg) 7) 3)))
  (emit-byte buf #x25)
  (emit-abs32 buf addr))

(defconstant +stw-r0-count-bare-addr+ #x10000300
  "BARE METAL (MODUS_X64_THREADS): the same per-thread word, inside the window's
   first page.  +STW-R0-COUNT-ADDR+ is past it, and the main thread's window IS
   that page (FS base 0): on bare x64 #x10005010 is a word of the heap.")

(defun x64-r0-count-addr ()
  (if *x64-linux-mode* +stw-r0-count-addr+ +stw-r0-count-bare-addr+))

(defun emit-x64-r0-count-snapshot (buf scratch)
  "fs:[r0 count] := region 0's collection count.  Taken while this thread is
   still RUNNING, before it publishes that it has stopped: a region-0
   collection cannot begin before then, so none can be missed."
  (emit-mov-reg-abs buf scratch (+ modus.mvm::+gc-region-0-base+ modus.mvm::+gc-off-count+))
  (emit-fs-store-reg buf (x64-r0-count-addr) scratch))

(defconstant +stw-clone-tls-addr+ #x10005020
  "ABSOLUTE global word: the FS base the next cloned thread is born with (the
   spawner writes it under the spawn lock), 0 = none.")
(defconstant +stw-stop-addr+ #x10005018
  "ABSOLUTE global word: 1 while a region-0 collection has the world stopped.")

(defun x64-ssg-p ()
  "True in the image whose threads can run Lisp: hosted Linux with the
   per-thread window.  Gates the SHARED-STORE GUARD (emit-shared-store-guard)."
  (and *x64-linux-mode* *x64-tls-window*))

(defun x64-stw-p ()
  "operandi-on-modus's stop-the-world protocol (park stub, +stw-* words, the
   gc-safe syscall).  DORMANT: the merge of 2026-09-30 kept macos-hosting's
   protocol (*X64-STW*, emit-x64-stw-*), which also covers aarch64 and the lock
   arena -- the more constrained target's design is the one that generalizes.
   The emitters below stay in the tree for reference; nothing calls them while
   this answers NIL.  Remove them together with this function."
  nil)

(defun emit-abs32 (buf addr) (emit-u32 buf addr))

;;; BARE-METAL JIT region (#x0531's bare arm): code pages bump UP from LO, the JIT's
;;; data pages (linkage cells) come DOWN from HI.  Above the bare heap (#x04000000..),
;;; the collector's metadata (#x1E000000..) and the core-save area (#x20000000..);
;;; inside 1 GB.  DEFUNS, as aarch64's %JIT-EXEC-*: this file is baked into the image
;;; and a defvar's initform does not run there.
(defun %x64-bare-jit-lo () #x30000000)
(defun %x64-bare-jit-hi () #x38000000)

(defun emit-cmp-abs64-zero (buf addr)
  "cmp qword [ADDR], 0   (absolute, no segment)"
  (emit-bytes buf #x48 #x83 #x3C #x25) (emit-abs32 buf addr) (emit-bytes buf #x00))

(defun emit-fs-xchg-abs-r11 (buf addr)
  "xchg fs:[ADDR], r11"
  (emit-fs-prefix buf) (emit-bytes buf #x4C #x87 #x1C #x25) (emit-abs32 buf addr))

(defun emit-fs-xchg-abs-rcx (buf addr)
  "xchg fs:[ADDR], rcx"
  (emit-fs-prefix buf) (emit-bytes buf #x48 #x87 #x0C #x25) (emit-abs32 buf addr))

(defun emit-fs-store-rsp (buf addr)
  "mov fs:[ADDR], rsp"
  (emit-fs-prefix buf) (emit-bytes buf #x48 #x89 #x24 #x25) (emit-abs32 buf addr))

(defconstant +stw-owner-addr+ #x10005028
  "ABSOLUTE: the self base + 1 of the thread holding STOP (0 = none).  Lets a
   fault or a watchdog say WHO holds the world, and lets the fault stub refuse
   to carry on when the faulting thread is the collector.")

(defun emit-fatal-message (buf text &optional (code 134))
  "write(2, TEXT) then exit_group(CODE).  For states where continuing would be
   a hang or a corrupt heap: a loud stop is the correct outcome."
  (let ((after (make-label)) (bytes (map 'list #'char-code text)))
    (emit-call buf after)                          ; pushes the string's address
    (dolist (b bytes) (emit-byte buf b))
    (emit-label buf after)
    (emit-bytes buf #x5E)                          ; pop rsi
    (emit-bytes buf #xBA) (emit-u32 buf (length bytes)) ; mov edx, len
    (emit-bytes buf #xBF #x02 #x00 #x00 #x00)      ; mov edi, 2
    (emit-bytes buf #xB8 #x01 #x00 #x00 #x00)      ; mov eax, 1 (write)
    (emit-x64-syscall buf)
    (emit-bytes buf #xBF) (emit-u32 buf code)      ; mov edi, code
    (emit-bytes buf #xB8 #xE7 #x00 #x00 #x00)      ; mov eax, 231 (exit_group)
    (emit-x64-syscall buf)))

(defun emit-futex-stop-timed (buf op val)
  "futex(&STOP, OP, VAL, {1 s}) -- clobbers rax rcx rdx rsi rdi r10 r11."
  (emit-bytes buf #x6A #x00)                               ; push 0  (tv_nsec)
  (emit-bytes buf #x6A #x01)                               ; push 1  (tv_sec)
  (emit-bytes buf #xBF) (emit-abs32 buf +stw-stop-addr+)   ; mov edi, STOP
  (emit-bytes buf #xBE) (emit-u32 buf op)                  ; mov esi, op
  (emit-bytes buf #xBA) (emit-u32 buf val)                 ; mov edx, val
  (emit-bytes buf #x49 #x89 #xE2)                          ; mov r10, rsp
  (emit-bytes buf #xB8 #xCA #x00 #x00 #x00)                ; mov eax, 202
  (emit-x64-syscall buf)                               ; syscall
  (emit-bytes buf #x48 #x83 #xC4 #x10))                    ; add rsp, 16

(defun emit-futex-stop (buf op val)
  "futex(&STOP, OP, VAL, NULL) -- clobbers rax rcx rdx rsi rdi r10 r11."
  (emit-bytes buf #xBF) (emit-abs32 buf +stw-stop-addr+)   ; mov edi, STOP
  (emit-bytes buf #xBE) (emit-u32 buf op)                  ; mov esi, op
  (emit-bytes buf #xBA) (emit-u32 buf val)                 ; mov edx, val
  (emit-bytes buf #x45 #x31 #xD2)                          ; xor r10d, r10d
  (emit-bytes buf #xB8 #xCA #x00 #x00 #x00)                ; mov eax, 202
  (emit-x64-syscall buf))                              ; syscall

(defparameter *stw-park-regs*
  '(rax rcx rdx rbx rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15))

(defun emit-park-stub (buf label)
  "The PARK stub: push every register (so all of them sit inside the window
   the collector scans, and come back FORWARDED), publish RSP, mark this
   thread parked, futex-wait on STOP until it clears, mark running, and
   re-check STOP before popping (a collector may have started between the
   check and the mark)."
  (let ((again (make-label)) (wait (make-label)) (leave (make-label)))
    (emit-label buf label)
    (dolist (r *stw-park-regs*) (emit-push buf r))
    (emit-fs-store-rsp buf +stw-rsp-addr+)
    (emit-label buf again)
    (emit-bytes buf #xB9 #x02 #x00 #x00 #x00)       ; mov ecx, 2
    (emit-fs-xchg-abs-rcx buf +stw-state-addr+)
    (emit-bytes buf #x45 #x31 #xC0)                 ; xor r8d, r8d  (seconds waited)
    (emit-label buf wait)
    (emit-cmp-abs64-zero buf +stw-stop-addr+)
    (emit-jcc buf :e leave)
    ;; WATCHDOG: a collection that has not finished in a minute will not.
    ;; Its collector died or is stuck; waiting forever is a deadlock, so say so
    ;; and stop the process.  One-second timed waits count the minute.
    (emit-bytes buf #x49 #xFF #xC0)                 ; inc r8
    (let ((ok (make-label)))
      (emit-bytes buf #x49 #x83 #xF8 60)            ; cmp r8, 60
      (emit-jcc buf :l ok)
      (emit-fatal-message buf (format nil "~%modus: a thread waited 60 s for a garbage collection that never finished (the collecting thread is stuck or died); stopping instead of deadlocking.~%"))
      (emit-label buf ok))
    (emit-futex-stop-timed buf 128 1)               ; FUTEX_WAIT_PRIVATE, 1, 1 s
    (emit-jmp buf wait)
    (emit-label buf leave)
    (emit-bytes buf #x31 #xC9)                       ; xor ecx, ecx
    (emit-fs-xchg-abs-rcx buf +stw-state-addr+)
    (emit-cmp-abs64-zero buf +stw-stop-addr+)
    (emit-jcc buf :ne again)
    (dolist (r (reverse *stw-park-regs*)) (emit-pop buf r))
    (emit-bytes buf #xC3)))

;;; ------------------------------------------------------------
;;; SHARED-STORE GUARD (hosted threaded image only)
;;; ------------------------------------------------------------
;;; Modus threads share NO state: they pass messages.  A worker's heap is its
;;; own region, which no other collector scans, so a pointer from anywhere
;;; else into it goes stale at that worker's next collection or exit -- silent
;;; corruption, found later somewhere unrelated.  This turns that into a
;;; LOUD, IMMEDIATE error at the store that would create such a pointer:
;;; storing a heap pointer into the worker's own region pair into an object
;;; OUTSIDE that pair traps before the store happens.
;;;
;;; The per-thread words (window offsets, seeded by %TLS-PREPARE-BLOCK):
;;;   FS:[0x10005040] semispace A   FS:[0x10005048] semispace B
;;;   FS:[0x10005050] semispace size (0 = no region: nothing to guard)
;;;   FS:[0x10005058] set to 1 just before the trap, read by %HC-FAULT-FIXUP
;;;   FS:[0x10005060] the store site (return address) of the last trap
;;; The main thread (self slot 0) and every non-pointer are waved through; a
;;; single-threaded process pays one compare per store (the threads gate).

(defconstant +ssg-a-addr+ #x10005040)
(defconstant +ssg-b-addr+ #x10005048)
(defconstant +ssg-size-addr+ #x10005050)
(defconstant +ssg-marker-addr+ #x10005058)
(defconstant +ssg-site-addr+ #x10005060)

(defun %ssg-fs-rcx-op (buf opcode addr)
  ;; OPCODE rcx, fs:[addr]   (64 48 op 0C 25 disp32)
  (emit-fs-prefix buf) (emit-bytes buf #x48 opcode #x0C #x25) (emit-u32 buf addr))

(defun %ssg-emit-in-region (buf inside)
  "Jump to INSIDE when RAX (an untagged address) lies in this thread's region
   pair.  Clobbers RCX."
  (dolist (base (list +ssg-a-addr+ +ssg-b-addr+))
    (emit-bytes buf #x48 #x89 #xC1)                  ; mov rcx, rax
    (%ssg-fs-rcx-op buf #x2B base)                   ; sub rcx, fs:[base]
    (%ssg-fs-rcx-op buf #x3B +ssg-size-addr+)        ; cmp rcx, fs:[size]
    (emit-jcc buf :b inside)))

(defun emit-shared-store-guard-sub (buf label)
  "The guard subroutine.  Stack on entry: [rsp]=ret, [rsp+8]=value,
   [rsp+16]=target.  Preserves every register."
  (let ((ok (make-label)) (vmine (make-label)))
    (emit-label buf label)
    (emit-push buf 'rax)
    (emit-push buf 'rcx)
    (emit-bytes buf #x48 #x8B #x44 #x24 #x18)        ; mov rax, [rsp+24]  value
    (emit-bytes buf #x89 #xC1)                       ; mov ecx, eax
    (emit-bytes buf #x83 #xE1 #x05)                  ; and ecx, 5
    (emit-bytes buf #x83 #xF9 #x01)                  ; cmp ecx, 1  (cons/function/object)
    (emit-jcc buf :ne ok)
    (%ssg-fs-rcx-op buf #x8B #x10000C30)             ; mov rcx, fs:[self]
    (emit-bytes buf #x48 #x85 #xC9)                  ; test rcx, rcx
    (emit-jcc buf :e ok)                             ; main thread
    (emit-bytes buf #x48 #x83 #xE0 #xF0)             ; and rax, -16
    (%ssg-emit-in-region buf vmine)
    (emit-jmp buf ok)
    (emit-label buf vmine)
    (emit-bytes buf #x48 #x8B #x44 #x24 #x20)        ; mov rax, [rsp+32]  target
    (emit-bytes buf #x48 #x83 #xE0 #xF0)             ; and rax, -16
    (%ssg-emit-in-region buf ok)                     ; target is ours too: fine
    ;; A thread-local object is about to be stored into shared memory.
    (emit-bytes buf #x48 #x8B #x4C #x24 #x10)        ; mov rcx, [rsp+16]  store site
    (emit-fs-prefix buf) (emit-bytes buf #x48 #x89 #x0C #x25) (emit-u32 buf +ssg-site-addr+)
    (emit-fs-prefix buf) (emit-bytes buf #x48 #xC7 #x04 #x25) (emit-u32 buf +ssg-marker-addr+) (emit-u32 buf 1)
    (emit-bytes buf #x0F #x0B)                       ; ud2 -- before the store
    (emit-label buf ok)
    (emit-pop buf 'rcx)
    (emit-pop buf 'rax)
    (emit-bytes buf #xC3)))

(defun %ssg-load-rax (buf vreg saved-rax-disp)
  "RAX := VREG, where the caller's RAX was saved at [rsp+SAVED-RAX-DISP]."
  (if (eq (vreg-phys vreg) 'rax)
      (emit-bytes buf #x48 #x8B #x44 #x24 saved-rax-disp) ; mov rax, [rsp+disp]
      (emit-load-vreg buf vreg 'rax)))

(defun emit-shared-store-guard (buf state vtarget vvalue)
  "At a pointer store of VVALUE into the object VTARGET: call this unit's
   guard subroutine when threads are live."
  (let ((g (translate-state-ssg-label state)))
    (when g
      (let ((skip (make-label)))
        (emit-bytes buf #x83 #x3C #x25) (emit-u32 buf #x10000DB8) (emit-bytes buf #x00)
        (emit-jcc buf :e skip)                       ; threads not live
        (emit-push buf 'rax)
        (%ssg-load-rax buf vtarget 0)
        (emit-push buf 'rax)
        (%ssg-load-rax buf vvalue 8)
        (emit-push buf 'rax)
        (emit-call buf g)
        (emit-bytes buf #x48 #x83 #xC4 #x10)         ; add rsp, 16
        (emit-pop buf 'rax)
        (emit-label buf skip)))))

;;; ============================================================
;;; GENERATIONAL GC: THE CARD BARRIER (docs/generational-gc.md, x64 port)
;;; ============================================================
;;; The words are the AArch64 port's, shared with mvm/gc.lisp: #x10000CE0
;;; card bytes (0 = cards off), +8 the old AREA, +16 ncards, +24 crossing.
;;; A card covers 512 bytes of the area; byte 0 = DIRTY.  Every pointer store
;;; into a heap object (SETCAR, SETCDR, OBJ-SET, ASET, word BULK-MOVE/FILL)
;;; marks the card of the slot it writes, BEFORE the store: nothing between
;;; the mark and the store allocates, so no collection can see one without
;;; the other.  The mark is INLINE (EMIT-X64-CARD-MARK-INLINE): push rax, the
;;; slot address, sub/shr/cmp/jae against the area and the card COUNT, and the
;;; byte store only when the slot is in the area.  Off (no card table) the
;;; count is 0 and the jae skips.  Word bulk-move/fill call a range subroutine.

(defvar *x64-gen-gc* nil
  "Generational GC on x64: the card barrier at every heap store and the
   tenure / old-space / promotion / major arms of the collector.  Set by the
   hosted CLI build (and its runtime JIT co-init, which must agree: a JIT page
   without the barrier would hide its stores from the card scan).  Default
   NIL, so every other build emits exactly what it did.")

;;; X64-GEN-GC-P is defined after *X64-GC-ENABLED* (Full Bytecode Translation):
;;; read before its DEFVAR, the image compiler takes that global as implicit.

(defconstant +x64-gen-cards-addr+    #x10000CE0)
(defconstant +x64-gen-area-addr+     #x10000CE8)
(defconstant +x64-gen-ncards-addr+   #x10000CF0)
(defconstant +x64-gen-crossing-addr+ #x10000CF8)
(defconstant +x64-gen-old-lo-addr+   #x10000CC0)   ; stored <<1
(defconstant +x64-gen-old-hi-addr+   #x10000CC8)   ; stored <<1
(defconstant +x64-gen-tenure-req+    #x10000C88)   ; young from/to/size, <<1
(defconstant +x64-gen-card-root+     #x10000D88)   ; the card vector, TAGGED

;;; BYTES CONSED (SB-EXT:GET-BYTES-CONSED, net/sb-sys-shim.lisp).  One process-
;;; global word, stored <<1 so a plain (mem-ref addr :u64) reads it as a fixnum:
;;; the bytes consed before the last collection, NET of what that collection
;;; left at the bottom of from-space.  Every collection ADDs, at entry, what its
;;; region had allocated (R12 - from_start), and SUBtracts, at exit, the base
;;; the next cycle starts from (new R12 - new from_start: the survivors copied
;;; there, which were counted once already).  So consed-since-boot is this word
;;; plus the active region's (R12 - from_start) now.  Hosted Linux only (a bare
;;; image emits neither site), LOCKed because two regions can collect at once.
;;; #x10000D38 sat unclaimed between the deadline flag (D30) and the web quote
;;; vector (D40); outside the per-thread window (compiler %TLS-WINDOW-OFFSET-P).
(defconstant +x64-bytes-consed-addr+ #x10000D38)

(defun %gen-abs-op (buf opcode reg addr)
  "OPCODE REG, qword [ADDR] (absolute disp32): 8B mov, 2B sub, 3B cmp, 03 add."
  (emit-byte buf (logior #x48 (if (reg-extended-p reg) #x04 0)))
  (emit-byte buf opcode)
  (emit-byte buf (logior #x04 (ash (logand (reg-code reg) 7) 3)))
  (emit-byte buf #x25)
  (emit-u32 buf addr))

(defun x64-barrier-exempt-fn-p (name)
  "The generated BOOT-TABLE fillers (build-cli-common's %INIT-SYM-NAME-AUTO-N and
   %INIT-SFT-AUTO-N): thousands of inlined table stores each, run once at boot,
   before anything can tenure -- and a tenure starts with every card dirty.  A
   barrier there marks nothing and cost +9 MB of native code inline."
  (and (stringp name)
       (or (and (>= (length name) 19) (string-equal name "%INIT-SYM-NAME-AUTO" :end1 19))
           (and (>= (length name) 14) (string-equal name "%INIT-SFT-AUTO" :end1 14)))))

(defun emit-x64-card-mark-inline (buf)
  "MARK, INLINE at the store site: RAX = the raw address of the slot about to
   be stored (the site has pushed RAX and pops it after).  The card COUNT is
   the switch -- 0 with no card table, and with %GC-CARD-BARRIER-OFF -- so one
   unsigned compare skips both an address outside the area and a barrier that
   is off; the collector and GC.LISP keep the count 0 whenever the card base is
   0.  Clobbers RAX and the flags.  31 bytes."
  (%gen-abs-op buf #x2B 'rax +x64-gen-area-addr+)    ; sub rax, [area]
  (emit-shr-reg-imm buf 'rax 9)                      ; card index
  (%gen-abs-op buf #x3B 'rax +x64-gen-ncards-addr+)  ; cmp rax, [ncards]
  (emit-bytes buf #x73 #x0B)                         ; jae +11 (past the mark)
  (%gen-abs-op buf #x03 'rax +x64-gen-cards-addr+)   ; add rax, [cards]
  (emit-bytes buf #xC6 #x00 #x00))                   ; mov byte [rax], 0

(defun emit-x64-card-range-sub (buf label)
  "MARK RANGE: RAX = first byte, RDX = length in bytes.  Every card the range
   overlaps inside the area.  Preserves every register (flags excepted)."
  (let ((out (make-label)) (ret0 (make-label)) (s1 (make-label))
        (s2 (make-label)) (lp (make-label)))
    (emit-label buf label)
    (emit-test-reg-reg buf 'rdx 'rdx)
    (emit-jcc buf :e ret0)
    (dolist (r '(rcx rax rdx rdi)) (emit-push buf r))
    (%gen-abs-op buf #x8B 'rcx +x64-gen-cards-addr+)
    (emit-test-reg-reg buf 'rcx 'rcx)
    (emit-jcc buf :e out)
    (emit-mov-reg-reg buf 'rdi 'rax)
    (emit-add-reg-reg buf 'rdi 'rdx)                 ; rdi = end
    (%gen-abs-op buf #x8B 'rdx +x64-gen-area-addr+)  ; rdx = area
    (emit-cmp-reg-reg buf 'rdi 'rdx)
    (emit-jcc buf :be out)                           ; ends at or below the area
    (emit-cmp-reg-reg buf 'rax 'rdx)
    (emit-jcc buf :ae s1)
    (emit-mov-reg-reg buf 'rax 'rdx)                 ; clip the start
    (emit-label buf s1)
    (emit-sub-reg-imm buf 'rdi 1)
    (emit-sub-reg-reg buf 'rdi 'rdx)
    (emit-shr-reg-imm buf 'rdi 9)                    ; last card
    (emit-sub-reg-reg buf 'rax 'rdx)
    (emit-shr-reg-imm buf 'rax 9)                    ; first card
    (%gen-abs-op buf #x8B 'rdx +x64-gen-ncards-addr+)
    (emit-test-reg-reg buf 'rdx 'rdx)
    (emit-jcc buf :e out)
    (emit-sub-reg-imm buf 'rdx 1)
    (emit-cmp-reg-reg buf 'rdi 'rdx)
    (emit-jcc buf :be s2)
    (emit-mov-reg-reg buf 'rdi 'rdx)                 ; clip the end
    (emit-label buf s2)
    (emit-label buf lp)
    (emit-cmp-reg-reg buf 'rax 'rdi)
    (emit-jcc buf :a out)
    (emit-bytes buf #xC6 #x04 #x01 #x00)             ; mov byte [rcx+rax], 0
    (emit-add-reg-imm buf 'rax 1)
    (emit-jmp buf lp)
    (emit-label buf out)
    (dolist (r '(rdi rdx rax rcx)) (emit-pop buf r))
    (emit-label buf ret0)
    (emit-ret buf)))

(defun %gen-load (buf vreg target saved)
  "TARGET := VREG, where SAVED is an alist (phys-reg . rsp-displacement) of
   registers whose caller values were pushed (they may hold scratch now)."
  (let* ((ph (vreg-phys vreg)) (hit (and ph (assoc ph saved))))
    (if hit
        (emit-mov-reg-mem buf target 'rsp (cdr hit))
        (emit-load-vreg buf vreg target))))

(defun emit-x64-card-barrier (buf state vobj disp &optional vidx)
  "Mark the card of the slot at VOBJ + DISP (+ VIDX*4 when VIDX: a tagged
   fixnum index of word elements) -- before the store it guards."
  (let ((g (translate-state-card-label state)))
    (when g
      (if vidx
          (progn
            (emit-push buf 'rax)
            (emit-push buf 'rcx)
            (%gen-load buf vidx 'rcx '((rax . 8) (rcx . 0)))
            (%gen-load buf vobj 'rax '((rax . 8) (rcx . 0)))
            (emit-shl-reg-imm buf 'rcx 2)
            (emit-add-reg-reg buf 'rax 'rcx)
            (emit-add-reg-imm buf 'rax disp)
            (emit-pop buf 'rcx)
            (emit-x64-card-mark-inline buf)
            (emit-pop buf 'rax))
          (progn
            (emit-push buf 'rax)
            (%gen-load buf vobj 'rax '((rax . 0)))
            (emit-add-reg-imm buf 'rax disp)
            (emit-x64-card-mark-inline buf)
            (emit-pop buf 'rax))))))

(defun emit-syscall-gc-safe (buf park-label)
  "A `syscall' that a stop-the-world collection can see past.  Without
   PARK-LABEL (every image but the hosted threaded one) it is the bare
   instruction.  With it: push the registers the trap did not already save,
   publish RSP, STATE := in-syscall, syscall, STATE := running, and if a
   collection is in progress park (keeping the result and the argument
   registers) before popping -- the collector may be rewriting the pushed words.
   RCX and R11 are free: SYSCALL itself destroys them."
  (if (null park-label)
      (emit-x64-syscall buf)
      (let ((done (make-label)))
        (dolist (r '(rbx rbp r12 r13 r14 r15)) (emit-push buf r))
        (emit-x64-r0-count-snapshot buf 'rcx)             ; RCX: SYSCALL destroys it
        (emit-fs-store-rsp buf +stw-rsp-addr+)
        (emit-bytes buf #x41 #xBB #x01 #x00 #x00 #x00)  ; mov r11d, 1
        (emit-fs-xchg-abs-r11 buf +stw-state-addr+)
        (emit-x64-syscall buf)                        ; syscall
        (emit-bytes buf #x45 #x31 #xDB)                   ; xor r11d, r11d
        (emit-fs-xchg-abs-r11 buf +stw-state-addr+)
        (emit-cmp-abs64-zero buf +stw-stop-addr+)
        (emit-jcc buf :e done)
        (dolist (r '(rax rdi rsi rdx r8 r9 r10)) (emit-push buf r))
        (emit-call buf park-label)
        (dolist (r (reverse '(rax rdi rsi rdx r8 r9 r10))) (emit-pop buf r))
        (emit-label buf done)
        (dolist (r (reverse '(rbx rbp r12 r13 r14 r15))) (emit-pop buf r))
        ;; The R12/R14 just popped are from BEFORE the syscall; another thread
        ;; may have collected region 0 during it (see EMIT-X64-GC-SAFE-TRAP).
        ;; RAX is the result; RCX is dead (SYSCALL destroyed it); RDX is saved.
        (let ((back (make-label)))
          (emit-push buf 'rax)
          (emit-push buf 'rdx)
          (emit-x64-stw-refresh buf back)
          (emit-label buf back)
          (emit-pop buf 'rdx)
          (emit-pop buf 'rax)))))

;;; The thread table (net/hosted-sync.lisp): its page's RAW address in BSS
;;; 0x10000DA8, the table at +0x13000, records of 0x80 from +0x100:
;;;   +0x00 state (1 live)  +0x08 tid (u32, 0 = gone)  +0x10 stack base
;;;   +0x18 stack size      +0x38 FS segment base (0 until the window is set)
;;; HOW MANY RECORDS: the table's word +0xF8, or 16 while it is 0.  A layer that
;;; adds records as threads start (bare x64, kernel/net/bare-threads-x64.lisp)
;;; raises it; one with a fixed table leaves it 0.
(defconstant +stw-thr-page-slot+ #x10000DA8)
(defconstant +stw-max-slots+ 16)
(defconstant +stw-nrecs-off+ #xF8)

(defun emit-stw-load-nrecs (buf reg table-reg)
  "REG := the thread table's record count (its +0xF8 word, 16 when that is 0)."
  (let ((have (make-label)))
    (emit-mov-reg-mem buf reg table-reg +stw-nrecs-off+)
    (emit-cmp-reg-imm buf reg 0)
    (emit-jcc buf :ne have)
    (emit-mov-reg-imm buf reg +stw-max-slots+)
    (emit-label buf have)))

(defun emit-stw-load-table (buf reg skip-label)
  "REG := the thread table's address, or jump to SKIP-LABEL if there is none."
  (emit-mov-reg-imm buf reg +stw-thr-page-slot+)
  (emit-mov-reg-mem buf reg reg 0)
  (emit-cmp-reg-imm buf reg 0)
  (emit-jcc buf :e skip-label)
  (emit-add-reg-imm buf reg #x13000))

(defun emit-stw-stop-subroutine (buf label park-label)
  "Take the world for a region-0 collection.  Called on the collector's entry
   with only RBP (the scan start) and R15 live; clobbers RAX RSI R8 R11 R12 R14
   (R12/R14 are rebuilt from the metadata at the end of every collection).
   A no-op unless threads are live and region 0 is the active region."
  (let ((ret (make-label)) (try (make-label)) (acquired (make-label))
        (skip-main (make-label)) (wm (make-label)) (lp (make-label))
        (next (make-label)) (haveseg (make-label)) (done (make-label))
        (spin-dead (make-label)))
    (emit-label buf label)
    (emit-push buf 'rcx)                             ; the spin budget below
    ;; threads live?
    (emit-bytes buf #x83 #x3C #x25) (emit-abs32 buf #x10000DB8) (emit-bytes buf #x00)
    (emit-jcc buf :e ret)
    ;; region 0 collecting?
    (emit-load-gc-region buf 'rax)
    (emit-cmp-reg-imm buf 'rax modus.mvm::+gc-region-0-base+)
    (emit-jcc buf :ne ret)
    (emit-label buf try)
    (emit-bytes buf #xB8 #x01 #x00 #x00 #x00)        ; mov eax, 1
    (emit-bytes buf #x48 #x87 #x04 #x25) (emit-abs32 buf +stw-stop-addr+) ; xchg [STOP], rax
    (emit-bytes buf #x48 #x85 #xC0)                  ; test rax, rax
    (emit-jcc buf :e acquired)
    (emit-call buf park-label)                       ; another collector owns it
    (emit-jmp buf try)
    (emit-label buf acquired)
    ;; OWNER := my self base + 1, so a fault or a watchdog knows who holds it.
    (emit-fs-prefix buf) (emit-bytes buf #x48 #x8B #x04 #x25) (emit-abs32 buf #x10000C30) ; mov rax, fs:[self]
    (emit-bytes buf #x48 #xFF #xC0)                  ; inc rax
    (emit-bytes buf #x48 #x89 #x04 #x25) (emit-abs32 buf +stw-owner-addr+)
    ;; SPIN BUDGET: waiting for the other threads to reach a safe point.  A
    ;; thread that never does (a loop with no poll, a blocking call outside
    ;; the gc-safe syscall sites) would otherwise hold every thread forever.
    (emit-bytes buf #xB9 #xFF #xFF #xFF #x7F)        ; mov ecx, 0x7FFFFFFF
    (emit-stw-load-table buf 'r11 done)
    ;; r14 = my segment base (0 on main)
    (emit-fs-prefix buf) (emit-bytes buf #x4C #x8B #x34 #x25) (emit-abs32 buf #x10000C30)
    (emit-cmp-reg-imm buf 'r14 0)
    (emit-jcc buf :e skip-main)
    (emit-label buf wm)                              ; a worker collecting: stop main
    (emit-cmp-abs64-zero buf +stw-state-addr+)
    (emit-jcc buf :ne skip-main)
    (emit-bytes buf #xF3 #x90)                       ; pause
    (emit-bytes buf #x48 #xFF #xC9)                 ; dec rcx
    (emit-jcc buf :e spin-dead)
    (emit-jmp buf wm)
    (emit-label buf skip-main)
    (emit-mov-reg-reg buf 'r12 'r11)
    (emit-add-reg-imm buf 'r12 #x180)                ; record 1
    (emit-stw-load-nrecs buf 'r8 'r11)               ; records 1 .. count-1
    (emit-sub-reg-imm buf 'r8 1)
    (emit-label buf lp)
    (emit-mov-reg-mem buf 'rax 'r12 0)
    (emit-cmp-reg-imm buf 'rax 1)
    (emit-jcc buf :ne next)                          ; not live
    (emit-bytes buf #x41 #x8B #x44 #x24 #x08)        ; mov eax, [r12+8]  (tid)
    (emit-bytes buf #x85 #xC0)                       ; test eax, eax
    (emit-jcc buf :e next)                           ; exited
    (emit-mov-reg-mem buf 'rsi 'r12 #x38)
    (emit-cmp-reg-reg buf 'rsi 'r14)
    (emit-jcc buf :e next)                           ; that is me
    (emit-cmp-reg-imm buf 'rsi 0)
    (emit-jcc buf :ne haveseg)
    (emit-bytes buf #xF3 #x90)                       ; not started yet: re-check
    (emit-bytes buf #x48 #xFF #xC9)                 ; dec rcx
    (emit-jcc buf :e spin-dead)
    (emit-jmp buf lp)
    (emit-label buf haveseg)
    (emit-mov-reg-mem buf 'rax 'rsi +stw-state-addr+)
    (emit-cmp-reg-imm buf 'rax 0)
    (emit-jcc buf :ne next)                          ; parked / in a syscall
    (emit-bytes buf #xF3 #x90)
    (emit-bytes buf #x48 #xFF #xC9)                 ; dec rcx
    (emit-jcc buf :e spin-dead)
    (emit-jmp buf lp)
    (emit-label buf next)
    (emit-add-reg-imm buf 'r12 #x80)
    (emit-sub-reg-imm buf 'r8 1)
    (emit-cmp-reg-imm buf 'r8 0)
    (emit-jcc buf :g lp)
    (emit-label buf done)
    (emit-label buf ret)
    (emit-pop buf 'rcx)
    (emit-bytes buf #xC3)
    (emit-label buf spin-dead)
    (emit-fatal-message buf (format nil "~%modus: a garbage collection waited too long for another thread to reach a safe point; stopping instead of deadlocking.~%"))))

(defun emit-stw-scan-range (buf scan-word-label)
  "Scan [RDI, R10) word by word.  RDI/R10 survive scan_word."
  (let ((l (make-label)) (d (make-label)))
    (emit-label buf l)
    (emit-cmp-reg-reg buf 'rdi 'r10)
    (emit-jcc buf :ae d)
    (emit-mov-reg-reg buf 'rax 'rdi)
    (emit-call buf scan-word-label)
    (emit-add-reg-imm buf 'rdi 8)
    (emit-jmp buf l)
    (emit-label buf d)))

(defun emit-stw-scan-handler-rbx (buf seg-reg scan-word-label)
  "Scan the saved RBX of every handler frame of the thread whose segment base
   is SEG-REG (a longjmp restores it), plus the armed frame's.  Frames 0..511
   are at seg+0x10001000 + i*32, frames 512.. at [seg+HSTACK-EXT-ADDR] +
   (i-512)*32 (EMIT-HANDLER-HELPERS-LINUX), RBX at +24, depth (raw) at
   seg+0x10000400."
  ;; SEG-REG may be one scan_word clobbers (RSI): read everything derived from
  ;; it BEFORE the first call, and keep the base on the stack for the
  ;; extension and the armed frame's slot, scanned last.
  (let ((l (make-label)) (d (make-label)) (wok (make-label))
        (xl (make-label)) (xd (make-label)))
    (emit-push buf seg-reg)
    (emit-mov-reg-mem buf 'r10 seg-reg #x10000400)   ; depth
    (emit-mov-reg-reg buf 'rdi seg-reg)
    (emit-add-reg-imm buf 'rdi (+ #x10001000 24))
    (emit-cmp-reg-imm buf 'r10 +hstack-win-frames+)  ; the window holds 512
    (emit-jcc buf :le wok)
    (emit-mov-reg-imm buf 'r10 +hstack-win-frames+)
    (emit-label buf wok)
    (emit-label buf l)
    (emit-cmp-reg-imm buf 'r10 0)
    (emit-jcc buf :le d)
    (emit-mov-reg-reg buf 'rax 'rdi)
    (emit-call buf scan-word-label)
    (emit-add-reg-imm buf 'rdi 32)
    (emit-sub-reg-imm buf 'r10 1)
    (emit-jmp buf l)
    (emit-label buf d)
    ;; the extension's frames, if the depth reaches past the window
    (emit-mov-reg-mem buf 'rax 'rsp 0)
    (emit-mov-reg-mem buf 'r10 'rax #x10000400)
    (emit-sub-reg-imm buf 'r10 +hstack-win-frames+)
    (emit-cmp-reg-imm buf 'r10 0)
    (emit-jcc buf :le xd)
    (emit-mov-reg-mem buf 'rdi 'rax +hstack-ext-addr+)
    (emit-cmp-reg-imm buf 'rdi 0)
    (emit-jcc buf :e xd)
    (emit-add-reg-imm buf 'rdi 24)
    (emit-label buf xl)
    (emit-mov-reg-reg buf 'rax 'rdi)
    (emit-call buf scan-word-label)
    (emit-add-reg-imm buf 'rdi 32)
    (emit-sub-reg-imm buf 'r10 1)
    (emit-cmp-reg-imm buf 'r10 0)
    (emit-jcc buf :g xl)
    (emit-label buf xd)
    (emit-pop buf 'rax)
    (emit-add-reg-imm buf 'rax #x10000198)
    (emit-call buf scan-word-label)))

(defun emit-stw-dynb-entries (buf seg-reg scan-word-label)
  "Scan the dynamic-binding entries of the block whose segment delta is in
   SEG-REG (non-zero): the loop the per-thread scan below inlines.  Clobbers
   RAX RDI R10 and SEG-REG."
  (let ((dbl (make-label)) (dbd (make-label)) (dbin (make-label)) (dbgo (make-label)))
    (emit-mov-reg-mem buf 'r10 seg-reg #x10000C58)   ; tagged depth
    (emit-shr-reg-imm buf 'r10 1)
    (emit-cmp-reg-imm buf 'r10 0)
    (emit-jcc buf :le dbd)
    (emit-mov-reg-mem buf 'rax seg-reg #x10000C60)   ; tagged stack base
    (emit-shr-reg-imm buf 'rax 1)
    (emit-cmp-reg-imm buf 'rax 0)
    (emit-jcc buf :e dbin)
    (emit-mov-reg-reg buf 'rdi 'rax)
    (emit-add-reg-imm buf 'rdi 8)
    (emit-jmp buf dbgo)
    (emit-label buf dbin)
    (emit-mov-reg-reg buf 'rdi seg-reg)
    (emit-add-reg-imm buf 'rdi #x10000C78)
    (emit-label buf dbgo)
    (emit-label buf dbl)
    (emit-mov-reg-reg buf 'rax 'rdi)
    (emit-call buf scan-word-label)
    (emit-add-reg-imm buf 'rdi 16)
    (emit-sub-reg-imm buf 'r10 1)
    (emit-cmp-reg-imm buf 'r10 0)
    (emit-jcc buf :g dbl)
    (emit-label buf dbd)))

(defun emit-stw-scan-subroutine (buf label scan-word-label)
  "Scan every STOPPED thread's roots.  Called after the collector's own roots
   and before the Cheney loop, with RBX/RCX/R13/RBP live; clobbers RAX RSI R8
   R9 RDI R10 R11 R12 R14.  A no-op unless this collection took the world."
  (let ((ret (make-label)) (skip-main (make-label)) (lp (make-label))
        (next (make-label)) (dbl (make-label)) (dbd (make-label))
        (dbin (make-label)) (dbgo (make-label)))
    (emit-label buf label)
    (emit-cmp-abs64-zero buf +stw-stop-addr+)
    (emit-jcc buf :e ret)
    (emit-stw-load-table buf 'r11 ret)
    (emit-fs-prefix buf) (emit-bytes buf #x4C #x8B #x34 #x25) (emit-abs32 buf #x10000C30) ; r14 = my seg
    (emit-cmp-reg-imm buf 'r14 0)
    (emit-jcc buf :e skip-main)
    ;; MAIN, stopped by a worker: its stack up to region 0's stack_base.
    (emit-mov-reg-imm buf 'rdi +stw-rsp-addr+)
    (emit-mov-reg-mem buf 'rdi 'rdi 0)
    (emit-mov-reg-imm buf 'r10 modus.mvm::+gc-region-0-base+)
    (emit-mov-reg-mem buf 'r10 'r10 modus.mvm::+gc-off-stack-base+)
    (emit-stw-scan-range buf scan-word-label)
    (emit-bytes buf #x45 #x31 #xE4)                  ; xor r12d, r12d (seg 0)
    (emit-stw-scan-handler-rbx buf 'r12 scan-word-label)
    ;; ... and its dynamic bindings (prelude, THE MAIN THREAD'S BINDING STACK)
    (when *x64-tls-window*
      (emit-main-dynb-seg buf 'rsi)
      (emit-cmp-reg-imm buf 'rsi 0)
      (emit-jcc buf :e skip-main)
      (emit-stw-dynb-entries buf 'rsi scan-word-label))
    (emit-label buf skip-main)
    (emit-mov-reg-reg buf 'r12 'r11)
    (emit-add-reg-imm buf 'r12 #x180)                ; record 1
    (emit-label buf lp)
    ;; stop after the last record: r12 - r11 > 0x100 + (count-1)*0x80
    ;; = 0x80 + count*0x80 (RSI is free here; it is loaded below)
    (emit-mov-reg-reg buf 'rax 'r12)
    (emit-sub-reg-reg buf 'rax 'r11)
    (emit-stw-load-nrecs buf 'rsi 'r11)
    (emit-bytes buf #x48 #xC1 #xE6 #x07)             ; shl rsi, 7
    (emit-add-reg-imm buf 'rsi #x80)
    (emit-cmp-reg-reg buf 'rax 'rsi)
    (emit-jcc buf :g ret)
    (emit-mov-reg-mem buf 'rax 'r12 0)
    (emit-cmp-reg-imm buf 'rax 1)
    (emit-jcc buf :ne next)
    (emit-bytes buf #x41 #x8B #x44 #x24 #x08)        ; mov eax, [r12+8]
    (emit-bytes buf #x85 #xC0)
    (emit-jcc buf :e next)
    (emit-mov-reg-mem buf 'rsi 'r12 #x38)
    (emit-cmp-reg-imm buf 'rsi 0)
    (emit-jcc buf :e next)
    (emit-cmp-reg-reg buf 'rsi 'r14)
    (emit-jcc buf :e next)
    ;; its stack: [published RSP, top).  TOP is the thread's own stack top
    ;; unless the RSP lies inside the CONTEXT stack its current window names
    ;; ([+0x50C8, +0x50C0): an actor's stack, net/hosted-actor-runtime) --
    ;; decided by where the RSP IS, so a thread stopped mid-switch (window
    ;; already the actor's, still on its own stack, or the reverse) is scanned
    ;; over the stack it is actually standing on.
    (let ((tgo (make-label)))
      (emit-mov-reg-mem buf 'rdi 'rsi +stw-rsp-addr+)
      (emit-mov-reg-mem buf 'r10 'r12 #x10)
      (emit-mov-reg-mem buf 'rax 'r12 #x18)
      (emit-add-reg-reg buf 'r10 'rax)
      (emit-mov-reg-mem buf 'rax 'rsi #x100050C0)      ; context top
      (emit-cmp-reg-imm buf 'rax 0)
      (emit-jcc buf :e tgo)
      (emit-cmp-reg-reg buf 'rdi 'rax)
      (emit-jcc buf :ae tgo)
      (emit-mov-reg-mem buf 'r8 'rsi #x100050C8)       ; context bottom
      (emit-cmp-reg-reg buf 'rdi 'r8)
      (emit-jcc buf :b tgo)
      (emit-mov-reg-reg buf 'r10 'rax)
      (emit-label buf tgo))
    (emit-stw-scan-range buf scan-word-label)
    ;; its HEAP: the live part of its own region.  A worker's objects point
    ;; into region 0 all the time (a list of symbols, a closure over a lock),
    ;; and nothing else would update them.  Live = [from_start, alloc_ptr);
    ;; the alloc pointer is the R12 the park stub / syscall wrapper pushed, at
    ;; [published RSP + 24] in both.  If that is not inside the region (the
    ;; thread was in a locked section, allocating in its arena slice) the
    ;; region's own PARKED pointer (+0x30) is current instead; failing both,
    ;; the whole semispace.
    (let ((have (make-label)) (try30 (make-label)) (whole (make-label))
          (lgo (make-label)) (none (make-label)))
      (emit-mov-reg-mem buf 'rsi 'r12 #x40)            ; rsi = its RCB
      (emit-cmp-reg-imm buf 'rsi 0)
      (emit-jcc buf :e none)
      (emit-mov-reg-mem buf 'rdi 'rsi modus.mvm::+gc-off-from-start+)
      (emit-mov-reg-mem buf 'r9 'rsi modus.mvm::+gc-off-space-size+)
      (emit-add-reg-reg buf 'r9 'rdi)                  ; r9 = from_end
      (emit-mov-reg-mem buf 'rax 'r12 #x38)            ; its segment base
      (emit-mov-reg-mem buf 'rax 'rax +stw-rsp-addr+)  ; its published RSP
      (emit-mov-reg-mem buf 'r10 'rax 24)              ; its pushed R12
      (emit-cmp-reg-reg buf 'r10 'rdi)
      (emit-jcc buf :b try30)
      (emit-cmp-reg-reg buf 'r10 'r9)
      (emit-jcc buf :be lgo)
      (emit-label buf try30)
      (emit-mov-reg-mem buf 'r10 'rsi #x30)            ; parked alloc ptr
      (emit-cmp-reg-reg buf 'r10 'rdi)
      (emit-jcc buf :b whole)
      (emit-cmp-reg-reg buf 'r10 'r9)
      (emit-jcc buf :be lgo)
      (emit-label buf whole)
      (emit-mov-reg-reg buf 'r10 'r9)
      (emit-label buf lgo)
      (emit-stw-scan-range buf scan-word-label)
      (emit-label buf none))
    ;; AND ITS ACTIVE REGION, when that is not its own: a thread running an
    ;; actor allocates in the ACTOR's region.  The authoritative answer is the
    ;; thread's per-CPU active-region cell (+GC-REGION-ADDR+ + 8*cpu, the cpu
    ;; id being the record's +0x20).  Live = [from, pushed R12 if inside,
    ;; else the parked +0x30, else the whole semispace] as above.
    (let ((have (make-label)) (try30 (make-label)) (whole (make-label))
          (lgo (make-label)) (none (make-label)))
      (emit-mov-reg-mem buf 'rsi 'r12 #x20)
      (emit-shl-reg-imm buf 'rsi 3)
      (emit-add-reg-imm buf 'rsi modus.mvm::+gc-region-addr+)
      (emit-mov-reg-mem buf 'rsi 'rsi 0)               ; its active RCB
      (emit-cmp-reg-imm buf 'rsi 0)
      (emit-jcc buf :e none)
      (emit-mov-reg-mem buf 'rax 'r12 #x40)
      (emit-cmp-reg-reg buf 'rsi 'rax)
      (emit-jcc buf :e none)                           ; its own: done above
      (emit-mov-reg-mem buf 'rdi 'rsi modus.mvm::+gc-off-from-start+)
      (emit-mov-reg-mem buf 'r9 'rsi modus.mvm::+gc-off-space-size+)
      (emit-add-reg-reg buf 'r9 'rdi)
      (emit-mov-reg-mem buf 'rax 'r12 #x38)
      (emit-mov-reg-mem buf 'rax 'rax +stw-rsp-addr+)
      (emit-mov-reg-mem buf 'r10 'rax 24)
      (emit-cmp-reg-reg buf 'r10 'rdi)
      (emit-jcc buf :b try30)
      (emit-cmp-reg-reg buf 'r10 'r9)
      (emit-jcc buf :be lgo)
      (emit-label buf try30)
      (emit-mov-reg-mem buf 'r10 'rsi #x30)
      (emit-cmp-reg-reg buf 'r10 'rdi)
      (emit-jcc buf :b whole)
      (emit-cmp-reg-reg buf 'r10 'r9)
      (emit-jcc buf :be lgo)
      (emit-label buf whole)
      (emit-mov-reg-reg buf 'r10 'r9)
      (emit-label buf lgo)
      (emit-stw-scan-range buf scan-word-label)
      (emit-label buf none))
    ;; its handler frames' saved RBX
    (emit-mov-reg-mem buf 'rsi 'r12 #x38)
    (emit-stw-scan-handler-rbx buf 'rsi scan-word-label)
    ;; its dynamic bindings (layout: emit-dynbind-root-scan)
    (emit-mov-reg-mem buf 'rsi 'r12 #x38)
    (emit-mov-reg-mem buf 'r10 'rsi #x10000C58)       ; tagged depth
    (emit-shr-reg-imm buf 'r10 1)
    (emit-cmp-reg-imm buf 'r10 0)
    (emit-jcc buf :le dbd)
    (emit-mov-reg-mem buf 'rax 'rsi #x10000C60)       ; tagged stack base
    (emit-shr-reg-imm buf 'rax 1)
    (emit-cmp-reg-imm buf 'rax 0)
    (emit-jcc buf :e dbin)
    (emit-mov-reg-reg buf 'rdi 'rax)
    (emit-add-reg-imm buf 'rdi 8)
    (emit-jmp buf dbgo)
    (emit-label buf dbin)
    (emit-mov-reg-reg buf 'rdi 'rsi)
    (emit-add-reg-imm buf 'rdi #x10000C78)
    (emit-label buf dbgo)
    (emit-label buf dbl)
    (emit-mov-reg-reg buf 'rax 'rdi)
    (emit-call buf scan-word-label)
    (emit-add-reg-imm buf 'rdi 16)
    (emit-sub-reg-imm buf 'r10 1)
    (emit-cmp-reg-imm buf 'r10 0)
    (emit-jcc buf :g dbl)
    (emit-label buf dbd)
    (emit-label buf next)
    (emit-add-reg-imm buf 'r12 #x80)
    (emit-jmp buf lp)
    (emit-label buf ret)
    (emit-stw-scan-parked-actors buf scan-word-label)
    (emit-bytes buf #xC3)))

(defconstant +stw-actor-table-addr+ #x100050D0
  "ABSOLUTE: net/hosted-actor-runtime's parked-actor scan table, or 0.  64
   entries of 48 bytes: +0 flag (1 = off-CPU: scan it here), +8 saved SP,
   +16 stack top, +24 window segment base, +32 region control block.")

(defun emit-stw-scan-parked-actors (buf scan-word-label)
  "Scan every PARKED actor: an actor that is ready or blocked is on no
   thread, so no thread's scan reaches its stack, its window's handler frames
   and bindings, or its region -- and each can hold region-0 objects.  Runs at
   the end of the STW scan (so only when this collection took the world).

   The table cursor and its end live on the MACHINE STACK ([rsp], [rsp+8]),
   not in registers: R12/R14 are not free here in a generational build --
   copy_object reads them as the promotion bump and survivor mark.  Holding the
   cursor in R12 and the end in R14 sent every from-space object below the
   actor table's end down the promotion path, which read its bound through the
   card root -- 0 with nothing tenured -- and faulted at address 87
   (test/hosted-actor-runtime.lisp, every run, from f23954e)."
  (let ((lp (make-label)) (next (make-label)) (done (make-label)) (none (make-label))
        (noreg (make-label)) (rok (make-label)) (dbl (make-label))
        (dbd (make-label)) (dbin (make-label)) (dbgo (make-label)))
    ;; No +STW-STOP-ADDR+ gate: the caller (emit-x64-stw-extra-roots, the
    ;; live protocol) has already established that this collection took the
    ;; world; operandi's STOP word is never set in this tree.
    (emit-mov-reg-imm buf 'rax +stw-actor-table-addr+)
    (emit-mov-reg-mem buf 'rax 'rax 0)
    (emit-cmp-reg-imm buf 'rax 0)
    (emit-jcc buf :e none)
    (emit-mov-reg-reg buf 'rsi 'rax)
    (emit-add-reg-imm buf 'rsi (* 64 48))
    (emit-push buf 'rsi)                              ; [rsp+8] = end
    (emit-push buf 'rax)                              ; [rsp]   = cursor
    (emit-label buf lp)
    (emit-mov-reg-mem buf 'rax 'rsp 0)
    (emit-mov-reg-mem buf 'rsi 'rsp 8)
    (emit-cmp-reg-reg buf 'rax 'rsi)
    (emit-jcc buf :ae done)
    (emit-mov-reg-mem buf 'rsi 'rax 0)
    (emit-cmp-reg-imm buf 'rsi 0)
    (emit-jcc buf :e next)
    ;; its stack [saved SP, stack top)
    (emit-mov-reg-mem buf 'rdi 'rax 8)
    (emit-mov-reg-mem buf 'r10 'rax 16)
    (emit-stw-scan-range buf scan-word-label)
    ;; its region's live part [from, parked alloc), clamped to the semispace
    (emit-mov-reg-mem buf 'rax 'rsp 0)
    (emit-mov-reg-mem buf 'rsi 'rax 32)
    (emit-cmp-reg-imm buf 'rsi 0)
    (emit-jcc buf :e noreg)
    (emit-mov-reg-mem buf 'rdi 'rsi modus.mvm::+gc-off-from-start+)
    (emit-mov-reg-mem buf 'r9 'rsi modus.mvm::+gc-off-space-size+)
    (emit-add-reg-reg buf 'r9 'rdi)
    (emit-mov-reg-mem buf 'r10 'rsi #x30)
    (emit-cmp-reg-reg buf 'r10 'rdi)
    (emit-jcc buf :b rok)
    (emit-cmp-reg-reg buf 'r10 'r9)
    (let ((inr (make-label)))
      (emit-jcc buf :be inr)
      (emit-label buf rok)
      (emit-mov-reg-reg buf 'r10 'r9)
      (emit-label buf inr))
    (emit-stw-scan-range buf scan-word-label)
    (emit-label buf noreg)
    ;; its window's handler frames' saved RBX, and its dynamic bindings
    (emit-mov-reg-mem buf 'rax 'rsp 0)
    (emit-mov-reg-mem buf 'rsi 'rax 24)
    (emit-stw-scan-handler-rbx buf 'rsi scan-word-label)
    (emit-mov-reg-mem buf 'rax 'rsp 0)
    (emit-mov-reg-mem buf 'rsi 'rax 24)
    ;; segment 0 is the MAIN computation (a parked coroutine 0): its bindings
    ;; are in main's binding stack, not at the low block's C58.
    (when *x64-tls-window*
      (let ((seg-ok (make-label)))
        (emit-cmp-reg-imm buf 'rsi 0)
        (emit-jcc buf :ne seg-ok)
        (emit-main-dynb-seg buf 'rsi)
        (emit-cmp-reg-imm buf 'rsi 0)
        (emit-jcc buf :e dbd)
        (emit-label buf seg-ok)))
    (emit-mov-reg-mem buf 'r10 'rsi #x10000C58)
    (emit-shr-reg-imm buf 'r10 1)
    (emit-cmp-reg-imm buf 'r10 0)
    (emit-jcc buf :le dbd)
    (emit-mov-reg-mem buf 'rax 'rsi #x10000C60)
    (emit-shr-reg-imm buf 'rax 1)
    (emit-cmp-reg-imm buf 'rax 0)
    (emit-jcc buf :e dbin)
    (emit-mov-reg-reg buf 'rdi 'rax)
    (emit-add-reg-imm buf 'rdi 8)
    (emit-jmp buf dbgo)
    (emit-label buf dbin)
    (emit-mov-reg-reg buf 'rdi 'rsi)
    (emit-add-reg-imm buf 'rdi #x10000C78)
    (emit-label buf dbgo)
    (emit-label buf dbl)
    (emit-mov-reg-reg buf 'rax 'rdi)
    (emit-call buf scan-word-label)
    (emit-add-reg-imm buf 'rdi 16)
    (emit-sub-reg-imm buf 'r10 1)
    (emit-cmp-reg-imm buf 'r10 0)
    (emit-jcc buf :g dbl)
    (emit-label buf dbd)
    (emit-label buf next)
    (emit-mov-reg-mem buf 'rax 'rsp 0)
    (emit-add-reg-imm buf 'rax 48)
    (emit-mov-mem-reg buf 'rsp 'rax 0)
    (emit-jmp buf lp)
    (emit-label buf done)
    (emit-add-reg-imm buf 'rsp 16)
    (emit-label buf none)))

(defun emit-stw-resume-subroutine (buf label)
  "Give the world back: STOP := 0 and wake every parked thread.  Preserves
   every register (the collector's epilogue follows)."
  (let ((ret (make-label)))
    (emit-label buf label)
    (emit-cmp-abs64-zero buf +stw-stop-addr+)
    (emit-jcc buf :e ret)
    (dolist (r '(rax rcx rdx rsi rdi r10 r11)) (emit-push buf r))
    (emit-bytes buf #x31 #xC0)                       ; xor eax, eax
    (emit-bytes buf #x48 #x89 #x04 #x25) (emit-abs32 buf +stw-owner-addr+) ; owner := 0
    (emit-bytes buf #x48 #x87 #x04 #x25) (emit-abs32 buf +stw-stop-addr+) ; xchg [STOP], rax
    (emit-futex-stop buf 129 #x7FFFFFFF)             ; FUTEX_WAKE_PRIVATE, all
    (dolist (r (reverse '(rax rcx rdx rsi rdi r10 r11))) (emit-pop buf r))
    (emit-label buf ret)
    (emit-bytes buf #xC3)))

(defconstant +x64-lock-arena-words-slot+ #x10000D98
  "BSS word holding the RAW address of the lock arena's bound words (base at
   +0, frontier at +8 -- net/hosted-sync.lisp %RT-ARENA-WORDS), or 0 before
   %RT-ARENA-CARVE has run.  Nothing else in the tree uses this word.")

(defun emit-lock-arena-root-scan (buf scan-word-label)
  "Scan the LOCK ARENA as a root range when the collection is region 0's.

   The arena (net/hosted-sync.lisp, B-LITE) is region-0 address space carved
   off the top of the semispace, never collected and never moved: everything a
   thread allocates under %RT-ENTER lands there -- symbols a worker interned,
   globals-table entries created while threads are live, package indexes.
   Those objects point INTO region 0, and region 0's collector did not know the
   arena existed, so a region-0 flip left every such pointer at the OLD
   from-space (measured: 74 of 74 arena words stale after one flip; two flips
   and the loader's own READ died).  Here each word of [base, frontier) goes
   through scan_word, which forwards exactly the words that point into THIS
   collection's from-space and passes over everything else -- conservative in
   the same way the stack scan is.  Gated on region 0 (RBX, the from-space
   being evacuated, equals region 0's from_start): a worker region's arena
   references are forbidden anyway and its collections should not pay for the
   walk.  RDI/R10 are the loop registers because scan_word/copy_object
   preserve them.  Emitted only in the hosted threaded image; everything else
   stays byte-identical."
  (when (and *x64-linux-mode* *x64-tls-window*)
    (let ((ar-loop (make-label))
          (ar-done (make-label)))
      (emit-mov-reg-imm buf 'rax +x64-lock-arena-words-slot+)
      (emit-mov-reg-mem buf 'rax 'rax 0)             ; rax = arena words addr
      (emit-cmp-reg-imm buf 'rax 0)
      (emit-jcc buf :e ar-done)                      ; no arena yet
      (emit-mov-reg-imm buf 'rsi modus.mvm::+gc-region-0-base+)
      (emit-mov-reg-mem buf 'rsi 'rsi modus.mvm::+gc-off-from-start+)
      (emit-cmp-reg-reg buf 'rsi 'rbx)
      (emit-jcc buf :ne ar-done)                     ; not region 0
      (emit-mov-reg-mem buf 'rdi 'rax 0)             ; rdi = arena base
      (emit-mov-reg-mem buf 'r10 'rax 8)             ; r10 = arena frontier
      (emit-label buf ar-loop)
      (emit-cmp-reg-reg buf 'rdi 'r10)
      (emit-jcc buf :ae ar-done)
      (emit-mov-reg-reg buf 'rax 'rdi)
      (emit-call buf scan-word-label)
      (emit-add-reg-imm buf 'rdi 8)
      (emit-jmp buf ar-loop)
      (emit-label buf ar-done))))

(defun emit-main-dynb-seg (buf reg)
  "REG = the main thread's binding-stack segment delta: [#x10000D60] with its
   flag byte cleared, 0 when main has none (mvm/prelude.lisp, THE MAIN
   THREAD'S BINDING STACK)."
  (emit-mov-reg-abs buf reg #x10000D60)
  (emit-shr-reg-imm buf reg 8)
  (emit-shl-reg-imm buf reg 8))

(defun emit-dynbind-root-scan (buf scan-word-label)
  "Scan THIS THREAD's dynamic-binding stack as a precise root set.

   A special bound on a worker no longer goes into the region-0 globals table
   — it goes into that thread's own per-thread window block (mvm/prelude.lisp,
   PER-THREAD DYNAMIC BINDINGS).  A RAW PER-THREAD WORD IS NOT A GC ROOT: the
   precise root set is exactly the fixed list this trampoline walks, so
   without this loop the bound object would be moved or reclaimed by the very
   collector its binder is running on, and the binding would hand back a
   forwarding pointer.  That is the failure the whole change exists to end,
   and leaving this out would merely move it.

   THE COLLECTOR RUNS ON THE THREAD THAT HIT ITS OWN LIMIT, so EMIT-TLS-BASE
   resolves to that thread's block and the stack walked is that thread's —
   the same argument the MV-extras loop above rests on.  The main thread's
   base is 0; its bindings are in its own binding stack (prelude, THE MAIN
   THREAD'S BINDING STACK), reached through #x10000D60, and in log mode those
   entries hold the values main's shallow bindings replaced -- live objects
   too.  With the window off nothing is emitted at all and every other image
   stays byte-identical.

   Layout, from mvm/prelude.lisp: blk+0xC58 = depth as a TAGGED fixnum (one
   SHR, exactly like the MV count), blk+0xC60 = the thread's extension stack
   base, TAGGED the same way (0 = none, entries in-window from blk+0xC70),
   16 bytes per entry, [key][value].  Only the VALUE word is scanned; a key is a name hash, i.e.
   a fixnum, which scan_word would reject anyway.

   RDI and R10 are the loop registers because scan_word/copy_object preserve
   them — the MV-extras loop above depends on the same property."
  (when *x64-tls-window*
    (let ((db-loop (make-label))
          (db-done (make-label))
          (db-have (make-label))
          (db-inwin (make-label)))
      (emit-tls-base buf 'rdi)                       ; rdi = this thread's base
      (emit-cmp-reg-imm buf 'rdi 0)
      (emit-jcc buf :ne db-have)
      ;; base 0 = the main thread: ITS binding stack, if it has one (prelude,
      ;; THE MAIN THREAD'S BINDING STACK) -- same layout, segment delta in
      ;; #x10000D60 with a flag byte.  In log mode the values are the saved
      ;; outer values; live objects either way.
      (emit-main-dynb-seg buf 'rdi)
      (emit-cmp-reg-imm buf 'rdi 0)
      (emit-jcc buf :e db-done)
      (emit-label buf db-have)
      (emit-mov-reg-mem buf 'r10 'rdi #x10000C58)    ; r10 = tagged depth
      (emit-shr-reg-imm buf 'r10 1)                  ; untag
      (emit-cmp-reg-imm buf 'r10 0)
      (emit-jcc buf :le db-done)
      (emit-mov-reg-mem buf 'rax 'rdi #x10000C60)    ; rax = tagged stack base
      (emit-shr-reg-imm buf 'rax 1)                  ; untag
      (emit-cmp-reg-imm buf 'rax 0)
      (emit-jcc buf :e db-inwin)                     ; 0 = in-window entries
      (emit-mov-reg-reg buf 'rdi 'rax)
      (emit-add-reg-imm buf 'rdi 8)                  ; rdi = &entry0.value
      (emit-jmp buf db-loop)
      (emit-label buf db-inwin)
      (emit-add-reg-imm buf 'rdi #x10000C78)         ; rdi = &entry0.value
      (emit-label buf db-loop)
      (emit-mov-reg-reg buf 'rax 'rdi)               ; rax = slot addr
      (emit-call buf scan-word-label)
      (emit-add-reg-imm buf 'rdi 16)                 ; next entry
      (emit-sub-reg-imm buf 'r10 1)
      (emit-cmp-reg-imm buf 'r10 0)
      (emit-jcc buf :g db-loop)
      (emit-label buf db-done))))

(defvar *x64-fault-dump*
  ;; MODUS_FAULT_DUMP: read by lib/load-mvm.lisp on every host -- a knob read here, at
  ;; LOAD time, was read only by a host that loads this file (never a modus host), and
  ;; its #+SBCL form compiled into the image as a call to SB-EXT:POSIX-GETENV.
  nil
  "TEMPORARY DIAGNOSTIC, off unless MODUS_FAULT_DUMP is set in the build
   environment.  When on, the SIGSEGV/SIGBUS/SIGFPE/SIGILL stub's
   no-handler-active path writes its six captured diagnostic words (RIP, RSP,
   call site, RAX, si_addr, ucontext pointer) raw to fd 2 before exit_group.
   ptrace is blocked on the development box (Yama ptrace_scope=2), so neither
   gdb nor strace can observe a fault; this is the substitute.  A shipping
   image must NOT set it — the output is 48 raw bytes on stderr.")

(defvar *x64-sched-lock-addr* nil
  "Scheduler-lock address for RESTORE-CTX's unlock.  NIL (the default, and what
   every image built before native threads got) = emit nothing, so +OP-RESTORE-CTX+
   is byte-for-byte the sequence it has always been.

   THIS IS THE x64 TWIN OF *AARCH64-SCHED-LOCK-ADDR* AND IT EXISTS FOR THE SAME
   REASON.  net/actors.lisp takes the scheduler lock, performs the switch, and
   hands the RELEASE to RESTORE-CONTEXT — YIELD's resume arm is commented `lock
   already released by restore-context'.  aarch64 has always honoured that
   contract; x64 never did, which is why net/hosted-actors-post.lisp used to
   override SPIN-LOCK/SPIN-UNLOCK to no-ops (a real lock would be held across
   every switch and the next acquire would spin forever).

   WHY THE SWITCH RELEASES, RATHER THAN THE DEPARTING ACTOR RELEASING FIRST.
   By the time YIELD reaches RESTORE-CONTEXT it has already put the OUTGOING
   actor back on the run queue, so the outgoing actor is visible to every other
   CPU while this CPU is still executing on its stack.  Releasing before the
   switch therefore lets a second thread dequeue that actor and RESTORE-CONTEXT
   onto a stack we have not left — two CPUs, one stack.  The earliest instant at
   which release is safe is the one AFTER `mov rsp,[base]': from there this CPU
   touches only the ARRIVING actor's stack (the following `jmp rax' pushes
   nothing), and the arriving actor was dequeued and marked running under the
   same lock, so nobody else can claim it either.  That is exactly where aarch64
   puts its release, and exactly where the emitter below puts this one.

   NO FENCE IS NEEDED and its absence is not an oversight: x86-64 is TSO, so the
   releasing store cannot be reordered before any earlier load or store.
   aarch64 needs its DMB because it is not.

   The address must be a fixed absolute one because it is baked into the
   instruction stream at TRANSLATE time — see +HOSTED-SCHED-LOCK-ADDR+ in
   mvm/compiler.lisp, which is the BSS word net/hosted-actors.lisp's
   SCHED-LOCK-ADDR hands out.")

(defvar *x64-li-const-patches* nil
  "List of (native-byte-offset . pool-index) pairs collected during
   translation.  Each entry says: at NATIVE-BYTE-OFFSET in the native
   code buffer, an 8-byte placeholder immediate needs to be patched
   with the tagged address of constant-pool[POOL-INDEX].
   Bound freshly to nil at the start of TRANSLATE-MVM-TO-X64; read
   by ASSEMBLE-KERNEL-IMAGE after translation completes.")

;;; ============================================================
;;; WS5 #223 — the GC-updated JIT CONSTANT VECTOR
;;; ============================================================
;;;
;;; Baking a const-pool object's CURRENT tagged heap address into a `movabs`
;;; immediate (the *x64-li-const-patches* scheme above) is only sound while
;;; something re-bakes the site after every collection.  The JIT seam does that
;;; for a page re-entered THROUGH the seam (%jit-entry-for, keyed on %gc-count),
;;; but NOT for a function that has been persistently installed as native code
;;; (WS5 #222) and is thereafter entered directly by other native code.  That is
;;; why #222 refused to install any function whose native byte range contained a
;;; const patch site — quoted literals, strings, &key and special reads all kept
;;; interpreter trampolines.
;;;
;;; The fix is one level of indirection.  Under the JIT we do NOT bake an
;;; address; we emit a load from slot IDX of an ordinary heap ARRAY:
;;;
;;;     movabs d, +x64-jit-constvec-root+     ; a FIXED BSS word, never moves
;;;     mov    d, [d]                         ; the tagged const vector (tag 9)
;;;     mov    d, [d + IDX*8 + 7]             ; the const (obj-ref offset formula)
;;;
;;; The BSS word is added to the collector's root list (emit-gc-trampoline /
;;; emit-page-gc-trampoline below), so the GC forwards the vector itself AND —
;;; via the ordinary Cheney scan of the copied vector — every const inside it.
;;; Emitted code therefore always reads a CURRENT address with no re-baking at
;;; all, and *x64-li-const-patches* stays empty in JIT mode, so #222's
;;; per-function const-cleanliness test passes for every function.
;;;
;;; This is the ONE thing the exec page cannot do for itself: the page is mmap'd
;;; memory outside the GC heap and is never scanned, so a reference held only
;;; from the page would not keep the vector alive.  Hence the fixed BSS root,
;;; which the collector already knows how to scan (same two instructions as the
;;; symbol / keyword / package-by-hash table roots).
;;;
;;; Cost: two extra dependent loads per const reference (both L1-resident in any
;;; loop) in exchange for native installation of every const-bearing function.
(defvar *x64-jit-constvec-root* #x10000F00
  "Fixed BSS word holding the tagged JIT constant vector (0 = not yet
   allocated).  mvm/mvm-eval.lisp's %jit-constvec / %jit-sync-constvec own the
   Lisp side and MUST use the same address (it is repeated there as a literal
   because the two files are in different packages and defconstants do not fold
   in-image).

   ADDRESS CHOICE — this was 0x10000E40 and that was a COLLISION.
   boot/boot-linux-x64.lisp documents 0x10000E00.. as a free BSS gap and lists
   the MCGC config words it initialises there (0x10000E00..0x10000E38), but
   THIS FILE defines eleven more of them below (0x10000E40..0x10000EA8, see
   +mcgc-cfg-run-start-addr+ onward) — and 0x10000E40 is exactly
   +mcgc-cfg-run-start-addr+.  Reading only the boot file's list is how the
   collision got made; the check that finds it is a repo-wide grep for
   `#x10000[EF]..`.  0x10000F00 is clear of the whole MCGC block by 88 bytes and
   still inside the mapped BSS (below 0x10000FF0).  boot/boot-linux-x64.lisp
   carries a host-side assert that keeps it that way.")

(defvar *x64-li-constvec-max* -1
  "Highest :li-const POOL INDEX emitted through the constant-vector path during
   the current TRANSLATE-MVM-TO-X64 (-1 = none).  Reset per translation next to
   *x64-li-const-patches*; read by mvm/mvm-eval.lisp's %jit-sync-constvec, which
   must size the vector to cover it.

   THIS IS NOT REDUNDANT WITH *e2-const-count*, and assuming it was is what made
   the constant vector read OUT OF BOUNDS.  `:li-const IDX` has TWO independent
   index producers in mvm/compiler.lisp:
     * compile-quote's mvm-eval path — IDX from %e2-const-register, i.e. an
       *e2-const-pool* index bounded by *e2-const-count*;
     * compile-quote's *constant-table* path — IDX = (length *constant-table*),
       a serialized-string-pool index with NO relation to the quote pool, used
       for string literals >= 256 chars (compiler.lisp ~6169), for *static-build-p*
       builds, and by the generic `t` fallback (~6236).
   The baked-immediate path tolerated the second kind by accident:
   %jit-patch-consts' (%e2-const-ref idx) missed, and it baked
   (%val->word nil) — a WRONG VALUE (NIL) but a well-formed, non-faulting word.
   A vector load of the same index runs off the end of the array and yields an
   arbitrary heap word, which is a crash, not a wrong value.  So the vector is
   sized by max(*e2-const-count*, *x64-li-constvec-max* + 1) and its
   non-pool slots hold NIL — reproducing the old behaviour exactly.")

(defvar *x64-cur-fn-name* nil
  "Name (string) of the function currently being translated by
   TRANSLATE-MVM-TO-X64's per-function loop.  Set (not bound) at the top of
   each iteration.  Read by +op-li-const+ to scope the #223 constant-vector
   indirection to the SEAM-GUARDED THUNK only (#278): the thunk is the one
   function entered exactly once, through %jit-entry-for, right after
   %jit-sync-constvec has run — so its vector loads can never observe a
   missing/short vector.  Non-thunk functions keep the baked-movabs form,
   which the R-CONST-BAKED page gate then rejects exactly as before; the
   accepted-page set is unchanged, but a mid-flight GC can no longer stale a
   running top-level form's own literals (the ql:quickload killer).")

(defvar *x64-jit-constvec-full-p* nil
  "FULL-SCOPE constant-vector indirection (#226): when T (and
   *x64-jit-constvec-p* is on), EVERY JIT-mode li-const emits the vector
   load — not just the thunk's.  This lifts the R-CONST-BAKED restriction
   entirely: cpatches stay empty, so const-bearing runtime DEFUNs install
   as native code (#222) instead of interpreter trampolines.  The payoff
   is the interpreted-deflate class: a quoted-literal-bearing runtime
   defun in a hot loop went 12.78s -> 1.22s on the jit-constvec branch.
   NIL = thunk-only scope (the conservative #278 correctness fix).
   Rollback: leave this NIL — one flag, no other change.")

(defvar *x64-jit-constvec-p* nil
  "Enable the constant-vector indirection.  Two effects, deliberately gated on
   ONE flag so they cannot get out of step:
     1. emit-gc-trampoline / emit-page-gc-trampoline scan
        *x64-jit-constvec-root* as a root (needed in the IMAGE's collector, so
        this is set host-side by every JIT-capable build);
     2. together with *x64-jit-mode*, +op-li-const+ emits the indirect load
        instead of the baked movabs (JIT pages only — the image's own li-const
        sites are patched with static string-pool addresses by
        assemble-kernel-image and must keep the baked form).
   NIL host-side for a JIT-off build, so those images are byte-identical.")

(defvar *x64-no-call-pad* nil
  "NIL (the default -- NIL so a self-hosted compiler, whose non-NIL defvar
   inits may not run, agrees with the host): emit a 16-byte call pad before every image function (see the pad in
   TRANSLATE-MVM-TO-X64): direct calls enter there, function objects 16
   bytes on, and a run-time redefinition patches the pad.")

(defvar *x64-jit-mode* nil
  "WS4 STAGE 3.  When non-nil (set ONLY by the in-image runtime JIT driver
   around a translate-mvm-to-x64 call), op-call emits an absolute indirect
   `movabs rax,imm64; call rax` for synthetic out-of-module targets and
   records the site in *x64-call-relocs* for JIT-time patching.  Nil at
   image-build time, so the image codegen is byte-identical to pre-Stage-3.")

(defvar *x64-jit-shared-gc-tramp* nil
  "Runtime JIT: the absolute address of a complete GC trampoline already
   emitted into a JIT page (pages are never unmapped on x64), or NIL.  When
   set, a JIT page's gc-trampoline label is a 14-byte `jmp [rip]' to it
   instead of a fresh copy of the collector: emitting that copy was 12% of
   a compiled-fasl LOAD.  Set by %JIT-TRANSLATE-PAGE-1 from the first page.")
(defvar *x64-last-gc-tramp-label* nil
  "The label of the FULL GC trampoline the last translation emitted, or NIL.")

(defvar *jit-xlate-err-info* nil
  "DIAGNOSTIC: on a translate-time error, the translate loop stashes
   (:fn I :name NAME :mvm-pos POS :opcode OP :operands OPS) here before
   re-signaling, so the mvm-eval seam can report exactly which instruction
   shape hit a translator gap.")

(defvar *x64-call-reloc-nargs* nil
  "#306 BRIDGE: alist (imm-off . nargs) parallel to *x64-call-relocs* — the
   :set-nargs immediate that preceded each out-of-module CALL site, so the JIT
   can build a per-site bridge thunk of the right arity when the callee turns
   out to be a heap closure / generic function (see %jit-reloc-calls).")
(defvar *x64-last-set-nargs* nil
  "The most recent :set-nargs immediate seen by the translator (JIT mode).")
(defvar *x64-call-relocs* nil
  "WS4 STAGE 3 (runtime JIT out-of-module call relocation).  List of
   (native-imm64-byte-offset . synthetic-mvm-offset) pairs collected
   during translation.  When op-call's target is a SYNTHETIC runtime
   offset (>= #x40000000 — a call to a function NOT compiled in this
   module, resolved by NAME via the rt-table), the translator can NOT
   emit a rel32 direct CALL (the callee's real native address is only
   known at JIT time, and on Linux the mmap'd exec page is > 2GB from
   the image code, so rel32 is out of range anyway).  Instead it emits
   `movabs rax, 0 ; call rax` and records (imm64-offset . synth-offset)
   here.  At JIT time the driver resolves synth-offset -> name (via the
   module's rt-table) -> raw native code address (via %mvm-resolve-
   runtime-fn + untag) and patches the 8-byte imm64 in place.
   Bound freshly to nil at the start of TRANSLATE-MVM-TO-X64.  Empty for
   any module with an empty rt-table (Stage-2 hazard-free forms), so
   flag-off / hazard-free translation is byte-identical.")

(defvar *x64-fn-addr-relocs* nil
  "WS4 (Class 2 — fn-object identity).  Like *x64-call-relocs*, but for
   op-FN-ADDR (`#'NAME`) of an OUT-OF-MODULE function (synthetic runtime
   offset >= #x40000000).  The interpreter resolves such a target via the
   rt-table to the SAME fn OBJECT `symbol-function`/%mvm-resolve-runtime-fn
   returns and stores that object's tagged word; the JIT must do likewise so
   `(eq #'eq (symbol-function 'eq))` and `%ht-canonicalize-test`'s
   `(eql v (function %eq-fn))` identity checks hold.  Without this the
   translator found no local label for the synthetic offset and emitted the
   #xDEAD0001 NIL sentinel — so `#'eq` under JIT was NIL, never eq to the
   canonical object.  Each entry is (native-imm64-byte-offset . synth-offset);
   at JIT time the driver resolves synth-offset -> name -> fn and writes the
   fn's TAGGED word (NOT untagged like a call target — a value load, not a
   call site).  Bound freshly to nil in TRANSLATE-MVM-TO-X64; empty for any
   hazard-free module, so flag-off translation is byte-identical.")

;;; ============================================================
;;; Physical Register Mapping
;;; ============================================================
;;;
;;; Maps each MVM virtual register number to an x86-64 physical register
;;; symbol recognised by x64-asm.lisp, or NIL for spilled registers.
;;;
;;;   V0  → RSI   V1  → RDI   V2  → R8    V3  → R9     (args)
;;;   V4  → RBX   V5  → RCX   V6  → RDX   V7  → R10    (general)
;;;   V8  → R11   V9..V15 → spill
;;;   VR  → RAX   VA  → R12   VL  → R14   VN  → R15
;;;   VSP → RSP   VFP → RBP

;;; The SYSCALL instruction overwrites RCX (return RIP) and R11 (RFLAGS).
;;; Both are ordinary allocatable V-registers here (V5 = RCX, V8 = R11), and
;;; the compiler DOES keep values live in them across a syscall trap: in
;;; MVM-INTERPRET, (setf (svref regs 0) (syscall3 ...)) had the store's index
;;; in RCX, so the result was written to regs + <return RIP>*4 -- a wild store,
;;; and the syscall "returned" its own number.  Every trap that performs a
;;; syscall and RETURNS to the caller emits it through here.  (Not exit, which
;;; never returns, and not the clone in spawn-thread, whose child resumes on a
;;; different stack.)
(defun emit-syscall-saving-rcx-r11 (buf)
  (emit-bytes buf #x51)              ; push rcx
  (emit-bytes buf #x41 #x53)         ; push r11
  (emit-x64-syscall buf)         ; syscall
  (emit-bytes buf #x41 #x5B)         ; pop r11
  (emit-bytes buf #x59))             ; pop rcx

(defparameter *vreg-to-x64*
  (vector 'rsi  ; V0   0
          'rdi  ; V1   1
          'r8   ; V2   2
          'r9   ; V3   3
          'rbx  ; V4   4
          'rcx  ; V5   5
          'rdx  ; V6   6
          'r10  ; V7   7
          'r11  ; V8   8
          nil   ; V9   9   spill
          nil   ; V10  10  spill
          nil   ; V11  11  spill
          nil   ; V12  12  spill
          nil   ; V13  13  spill
          nil   ; V14  14  spill
          nil   ; V15  15  spill
          'rax  ; VR   16
          'r12  ; VA   17
          'r14  ; VL   18
          'r15  ; VN   19
          'rsp  ; VSP  20
          'rbp  ; VFP  21
          nil)) ; VPC  22  (not mapped)

(defconstant +max-inline-vreg+ 8
  "Virtual registers above this index spill to the stack frame.")

(defconstant +spill-slot-size+ 8
  "Each spill slot is 8 bytes (one 64-bit word).")

(defun vreg-phys (vreg)
  "Return the physical register symbol for VREG, or NIL if spilled."
  (when (< vreg (length *vreg-to-x64*))
    (aref *vreg-to-x64* vreg)))

(defun vreg-spills-p (vreg)
  "Does VREG spill to the stack on x86-64?"
  (and (>= vreg 9) (<= vreg 15)))

;;; Callee-saved register save area (top of frame, just below RBP):
;;;   RBP-8:  saved RBX
;;;   RBP-16: saved R12
;;;   RBP-24: saved R14
;;;   RBP-32: saved R15
(defconstant +callee-save-size+ 32
  "Bytes reserved for callee-saved registers (RBX, R12, R14, R15).")

(defun spill-offset (vreg)
  "Return the frame offset (negative from RBP) for a spilled register.
   V9 → [RBP-40], V10 → [RBP-48], ..., V15 → [RBP-88].
   Shifted down by 32 bytes to make room for callee-saved register saves."
  (- (+ (* (- vreg +max-inline-vreg+) +spill-slot-size+)
        +callee-save-size+)))

(defconstant +n-spill-slots+ 7
  "Number of spill slots needed (V9..V15).")

(defconstant +spill-frame-size+ (* +n-spill-slots+ +spill-slot-size+)
  "Total bytes reserved in the stack frame for spill slots.")

(defconstant +frame-slot-base+ -96
  "RBP-relative offset for frame slot 0 (local variables via obj-ref VFP).
   Frame slots grow downward: slot N is at RBP + frame-slot-base - N*8.
   Above this: callee-saved saves (32 bytes) + spill slots (56 bytes) = 88.")

;;; ============================================================
;;; Scratch Register for Spill Mediation
;;; ============================================================
;;;
;;; When a source or destination operand is a spilled register we load
;;; from / store to the spill slot via RAX as a scratch register.
;;; Care must be taken when RAX is also the VR mapping; in translate-
;;; instruction the ordering ensures correctness.

(defconstant +scratch-reg+ 'rax
  "Temporary register used when mediating spilled virtual registers.")

;;; ============================================================
;;; Register Materialisation Helpers
;;; ============================================================

(defun emit-load-vreg (buf vreg phys-dest)
  "Load virtual register VREG into physical register PHYS-DEST.
   If VREG maps to a physical register, emit MOV if different.
   If VREG is spilled, load from the frame."
  (let ((phys (vreg-phys vreg)))
    (cond
      (phys
       (unless (eq phys phys-dest)
         (emit-mov-reg-reg buf phys-dest phys)))
      ((vreg-spills-p vreg)
       (emit-mov-reg-mem buf phys-dest 'rbp (spill-offset vreg)))
      (t
       (error "MVM x64: cannot load vreg ~D" vreg)))))

(defun emit-store-vreg (buf vreg phys-src)
  "Store physical register PHYS-SRC into virtual register VREG.
   If VREG maps to a physical register, emit MOV if different.
   If VREG is spilled, store to the frame."
  (let ((phys (vreg-phys vreg)))
    (cond
      (phys
       (unless (eq phys phys-src)
         (emit-mov-reg-reg buf phys phys-src)))
      ((vreg-spills-p vreg)
       (emit-mov-mem-reg buf 'rbp phys-src (spill-offset vreg)))
      (t
       (error "MVM x64: cannot store vreg ~D" vreg)))))

(defun emit-vreg-to-vreg (buf dst src)
  "Move value from virtual register SRC to virtual register DST.
   Handles all combinations of physical and spilled registers."
  (let ((phys-dst (vreg-phys dst))
        (phys-src (vreg-phys src)))
    (cond
      ;; Both physical
      ((and phys-dst phys-src)
       (unless (eq phys-dst phys-src)
         (emit-mov-reg-reg buf phys-dst phys-src)))
      ;; Src physical, dst spilled
      ((and (null phys-dst) phys-src)
       (emit-store-vreg buf dst phys-src))
      ;; Src spilled, dst physical
      ((and phys-dst (null phys-src))
       (emit-load-vreg buf src phys-dst))
      ;; Both spilled — route through scratch
      (t
       (emit-load-vreg buf src +scratch-reg+)
       (emit-store-vreg buf dst +scratch-reg+)))))

;;; ============================================================
;;; Destination Register Resolution
;;; ============================================================
;;;
;;; Many MVM instructions write a result.  If the destination virtual
;;; register has a physical mapping we compute directly into it.
;;; Otherwise we compute into +scratch-reg+ and store afterwards.

(defun dest-phys-or-scratch (vreg)
  "Return the physical register to compute the result into for VREG.
   If VREG has a physical register, return it; else return +scratch-reg+."
  (or (vreg-phys vreg) +scratch-reg+))

(defun maybe-store-scratch (buf vreg)
  "If VREG is spilled, store +scratch-reg+ into its spill slot."
  (when (vreg-spills-p vreg)
    (emit-store-vreg buf vreg +scratch-reg+)))

(defun emit-zero-word-range (buf ptr-reg end-reg zero-reg)
  "Emit a runtime loop that stores ZERO-REG into every 8-byte word in
   [PTR-REG, END-REG).  PTR-REG is advanced by 8 each iteration and is
   left == END-REG on exit; ZERO-REG and END-REG are read-only.

   This zero-initialises the payload of dynamically-sized allocations
   (+op-alloc-array+ / +op-alloc-string+) so the Cheney GC's FLAT
   word-by-word to-space scan (emit-gc-trampoline) never sees an
   uninitialised payload word as a spurious root.  See the long comment
   in the +op-alloc-obj+ handler for the full mechanism — the same
   uninit-payload-scanned-as-pointer corruption applies to arrays and
   strings whose elements are written by the caller AFTER allocation
   (a window during which another alloc can trigger GC).

   Unlike alloc-obj's unrolled MOVs, this is a single fixed-size loop
   regardless of element count, so zeroing the full aligned region
   (including any 16-byte alignment tail) does NOT change code layout —
   the alloc-obj alignment-tail layout hazard does not apply here."
  (let ((loop-label (make-label))
        (done-label (make-label)))
    (emit-label buf loop-label)
    (emit-cmp-reg-reg buf ptr-reg end-reg)
    (emit-jcc buf :ae done-label)             ; ptr >= end (unsigned) → stop
    (emit-mov-mem-reg buf ptr-reg zero-reg 0) ; [ptr] = 0
    (emit-add-reg-imm buf ptr-reg 8)          ; ptr += 8
    (emit-jmp buf loop-label)
    (emit-label buf done-label)))

;;; ============================================================
;;; Mostly-Copying GC — object-start bitmap maintenance
;;; ============================================================
;;; Config-word BSS slots (must match boot-linux-x64.lisp +mcgc-cfg-*+):
;;;   0x10000E00 page_base   0x10000E18 bitmap_base
(defconstant +mcgc-cfg-page-base-addr+ #x10000E00)
(defconstant +mcgc-cfg-bitmap-addr+    #x10000E18)

(defvar *mcgc-kindbitmap-delta*   #xFE4000
  "Byte offset from the object-start bitmap base to the CONS-KIND bitmap
   base.  Both bitmaps are +mcgc-bitmap-size+ bytes (1 bit / 16-byte
   granule); the kind bitmap lives in the metadata region just past the
   run-free-list.  Its base = [+mcgc-cfg-bitmap-addr+] + this delta, so no
   extra boot config word (and hence no boot-preamble growth / no
   *x64-native-code-offset* bump) is needed.  A DEFVAR, not a constant:
   boot-linux-x64.lisp SETS it from the real metadata layout (kind-bitmap
   offset minus start-bitmap offset), which is #xFE4000 for the default
   896 MB semispaces and scales with MODUS_X64_MIDPOINT.  Bare x64 keeps the
   default (boot-x64.lisp lays its metadata out differently; see the
   *ws5-force-no-kindcheck* note in build-cl-repl-common).

   KIND BIT semantics: SET = the start at this granule is a CONS; CLEAR =
   it is an OBJECT (or not a start — gated by the object-start bitmap).
   Only cons allocations / cons survivor-copies set it; object starts leave
   it 0.  scan_word cross-checks a candidate's TAG against this bit so a
   conservative scratch word that aliases a live object's BASE with the
   WRONG tag (e.g. symbol_base|1) can no longer be copied as the wrong type
   — the bug that truncated a 40-byte symbol into a 16-byte cons.")


(defconstant +mcgc-kind-delta-addr+ #x10000F98
  "The cons-kind bitmap's offset from the object-start bitmap's base, as the boot
   code laid them out: hosted x64 computes it from the heap it maps at startup
   (--dynamic-space-size), bare x64 stores *MCGC-KINDBITMAP-DELTA*.")

(defun emit-x64-add-kind-delta (buf reg)
  "add REG, [+MCGC-KIND-DELTA-ADDR+] -- REG one of RCX RSI RDI R8."
  (multiple-value-bind (rex modrm)
      (ecase reg (rcx (values #x48 #x0C)) (rsi (values #x48 #x34))
                 (rdi (values #x48 #x3C)) (r8 (values #x4C #x04)))
    (emit-bytes buf rex #x03 modrm #x25)
    (emit-u32 buf +mcgc-kind-delta-addr+)))
(defun emit-mcgc-set-start-bit (buf addr-reg)
  "Set the MCGC object-start bitmap bit for the object whose RAW start
   address is in ADDR-REG (a tagged-pointer's untagged base — i.e. the
   value of R12 at the moment the header was written).  No-op unless
   *mcgc-bitmap-enabled*.

   Bitmap = 1 bit / 16-byte granule.  granule = (addr - page_base) >> 4.
   Set bit GRANULE counting from bitmap_base using BTS [base], idx — the
   x86 BTS with a register bit-index and memory base addresses bits
   beyond the first qword, so no manual byte/bit split is needed.

   Preserves ALL registers (saves/restores RAX, RCX, RDX); ADDR-REG is
   read-only and must NOT be one of RAX/RCX/RDX (callers pass R12 or a
   callee-saved reg, or copy first)."
  (when (mcgc-bitmap-on-p)
    (when (member addr-reg '(rax rcx rdx))
      (error "emit-mcgc-set-start-bit: ADDR-REG must not be RAX/RCX/RDX"))
    (emit-push buf 'rax)
    (emit-push buf 'rcx)
    (emit-push buf 'rdx)
    ;; RAX = addr - page_base
    (emit-mov-reg-reg buf 'rax addr-reg)
    (emit-bytes buf #x48 #x2B #x04 #x25)          ; sub rax, [abs32] (page_base)
    (emit-u32 buf +mcgc-cfg-page-base-addr+)
    (emit-shr-reg-imm buf 'rax 4)                 ; rax = granule index
    ;; RCX = bitmap_base
    (emit-bytes buf #x48 #x8B #x0C #x25)          ; mov rcx, [abs32] (bitmap_base)
    (emit-u32 buf +mcgc-cfg-bitmap-addr+)
    ;; BTS [rcx], rax  — set bit number RAX counting from [rcx]
    (emit-x64-bts-qword buf 'rcx 'rax 'rdx)       ; bts [rcx], rax
    (emit-pop buf 'rdx)
    (emit-pop buf 'rcx)
    (emit-pop buf 'rax)))

;;; ============================================================
;;; Translation State
;;; ============================================================

(defstruct translate-state
  ;; What a type test just proved of one virtual register, and the test being followed: see
  ;; %X64-NOTE-FACT.  TEST-REG holds the tag / subtag of TEST-OF; ARMED, the compare is done.
  (fact-reg nil)
  (fact nil)
  (test-reg nil)
  (test-of nil)
  (test-kind nil)
  (test-armed nil)
  ;; the position after a POP whose PUSH was not emitted: see %X64-IDLE-PUSH-END
  (idle-pop nil)
  (buf nil)                    ; code-buffer from x64-asm
  (mvm-bytes nil)              ; raw MVM bytecode vector
  (mvm-length 0)               ; length of bytecode region
  (mvm-offset 0)               ; start offset into mvm-bytes
  ;; Maps from MVM bytecode position → native code label.
  ;; Populated on the first pass (scan) or lazily on demand.
  (position-labels (make-hash-table :test 'eql))
  ;; A byte for each position of the region, 1 where POSITION-LABELS has a label
  ;; (SCAN-BRANCH-TARGETS); NIL: ask the table.  See %LABEL-AT.
  (label-flags nil)
  ;; Function table: function-index → native code label
  (function-table nil)
  ;; Bytecode offset → the label of the function OBJECT, when it differs from
  ;; the call label (the call pad, see TRANSLATE-MVM-TO-X64); nil = the same.
  (entry-table nil)
  ;; GC helper label (one per translated unit)
  (gc-label nil)
  ;; HEAP EXHAUSTED for a SIZED gc-check (:gc-check-n / :gc-check-r): one fatal
  ;; routine per unit, called when the allocation still does not fit after the
  ;; collection.  NIL (no re-test) where there is no hosted syscall to say so.
  (exhausted-label nil)
  ;; Handler-stack helper labels (one per translated unit). The push helper
  ;; saves the current [#x10000180/+8/+16] state to a memory stack so nested
  ;; handler-cases don't clobber their parent's setjmp frame; the pop helper
  ;; restores. Without these, every per-test handler-case in ANSI fork
  ;; wrappers would reset [180]=0 on completion, killing signal recovery
  ;; for subsequent tests in the same fork.
  (handler-push-label nil)
  (handler-pop-label nil)
  ;; BARE-METAL safepoint-deadline stub (nil on Linux): YIELD sites call it
  ;; when the PIT ISR has set the deadline-pending flag [0x10000D30].  The
  ;; stub clears the flag and performs the standard longjmp through the
  ;; innermost armed handler-case — at a SAFE POINT (loop back-edge), never
  ;; mid-intern/mid-alloc/mid-GC the way the old ISR-side longjmp did.
  (yield-longjmp-label nil)
  ;; HOSTED THREADED IMAGE: this unit's copy of the stop-the-world PARK stub
  ;; (emit-park-stub).  YIELD polls and blocking syscalls call it while a
  ;; region-0 collection has the world stopped.  NIL everywhere else.
  (park-label nil)
  ;; HOSTED THREADED IMAGE: this unit's :SAFEPOINT slow path
  ;; (EMIT-X64-STW-SAFEPOINT-SUB).  NIL everywhere else.
  (safepoint-label nil)
  ;; HOSTED THREADED IMAGE: this unit's SHARED-STORE GUARD subroutine.
  (ssg-label nil)
  ;; GENERATIONAL GC: this unit's card-barrier subroutines (mark one slot,
  ;; mark a range).  NIL unless (x64-gen-gc-p).
  (card-label nil)
  (card-range-label nil))

(defun ensure-label-at (state mvm-pos)
  "Ensure a label exists for MVM bytecode position MVM-POS.
   Returns the label."
  (let ((ht (translate-state-position-labels state)))
    (or (gethash mvm-pos ht)
        (let ((flags (translate-state-label-flags state))
              (i (- mvm-pos (translate-state-mvm-offset state))))
          (when (and flags (>= i 0) (< i (length flags))) (setf (aref flags i) 1))
          (setf (gethash mvm-pos ht) (make-label))))))

(defun %label-at (state pos)
  "The label of bytecode position POS, or NIL.  Asked at every instruction, and few have one:
   the flags answer without a hash probe."
  (let ((flags (translate-state-label-flags state)))
    (if flags
        (let ((i (- pos (translate-state-mvm-offset state))))
          (declare (type fixnum i) (type (simple-array (unsigned-byte 8) (*)) flags))
          (if (and (>= i 0) (< i (length flags)) (eql (aref flags i) 0))
              nil
              (gethash pos (translate-state-position-labels state))))
        (gethash pos (translate-state-position-labels state)))))

;;; ============================================================
;;; Two-Operand ALU Pattern
;;; ============================================================
;;;
;;; Many MVM instructions are three-address: (op Vd, Va, Vb).
;;; On x86-64 most ALU ops are two-address: dst = dst OP src.
;;; The pattern is:
;;;   1. Load Va into dest register (or compute into scratch)
;;;   2. Apply ALU op with Vb as source
;;;   3. Store result if dest was scratch

(defun emit-divmod-operands (buf va vb)
  "Va untagged into RAX, Vb untagged into RCX, through the stack (both may be in RAX, RCX
   or RDX).  Vb = VR is pushed first: loading Va into RAX would destroy it."
  (cond
    ((and (eq (vreg-phys vb) 'rax) (not (eq (vreg-phys va) 'rax)))
     (emit-push buf 'rax)
     (emit-load-vreg buf va 'rax)
     (emit-pop buf 'rcx))
    (t
     (emit-load-vreg buf va 'rax)
     (emit-push buf 'rax)
     (emit-load-vreg buf vb 'rax)
     (emit-push buf 'rax)
     (emit-pop buf 'rcx)
     (emit-pop buf 'rax)))
  (emit-sar-reg-imm buf 'rcx 1)
  (emit-sar-reg-imm buf 'rax 1))

(defun emit-alu-rrr (buf emitter vd va vb)
  "Emit a two-operand ALU pattern for (op Vd, Va, Vb).
   EMITTER is (lambda (buf dst-phys src-phys)) that emits the ALU op."
  (let* ((d (dest-phys-or-scratch vd))
         (pa (vreg-phys va))
         (pb (vreg-phys vb)))
    ;; Vb lives in d and Va does not (Vd = Vb, or Vd spilled and Vb = VR): getting Va
    ;; into d would destroy Vb, so Vb goes to R13 first.  (mvmproof: (bor V5 VR V5) was
    ;; mov rcx,rax; or rcx,rcx, in SSH-ENCRYPT-PACKET among others.)
    (when (and pb (eq pb d) (not (eq pa d)))
      (emit-push buf 'r13)
      (emit-mov-reg-reg buf 'r13 d)
      (if pa (emit-mov-reg-reg buf d pa) (emit-load-vreg buf va d))
      (funcall emitter buf d 'r13)
      (emit-pop buf 'r13)
      (maybe-store-scratch buf vd)
      (return-from emit-alu-rrr nil))
    ;; Step 1: get Va into d
    (cond
      (pa (unless (eq pa d) (emit-mov-reg-reg buf d pa)))
      (t  (emit-load-vreg buf va d)))
    ;; Step 2: apply op.  Need Vb in a physical register.
    (cond
      (pb (funcall emitter buf d pb))
      (t
       ;; Vb is spilled.  Load into a temp.  We need a temp that is not
       ;; the same as d.  Use R13 (currently unused by MVM mapping) as
       ;; a second scratch when d is RAX, otherwise use RAX.
       (let ((tmp (if (eq d 'rax) 'r13 'rax)))
         (emit-push buf tmp)               ; save tmp
         (emit-load-vreg buf vb tmp)
         (funcall emitter buf d tmp)
         (emit-pop buf tmp))))             ; restore tmp
    ;; Step 3: store if spilled
    (maybe-store-scratch buf vd)))

;;; ============================================================
;;; Boxed IEEE float payload (#201 width-neutral layout)
;;; ============================================================
;;;
;;; A float object is subtag #x60 (or #x64..#x66) with FOUR slots, each holding
;;; one 16-bit chunk of the IEEE-754 double stored TAGGED (chunk << 1):
;;;
;;;   slot 0 = bits 63..48   slot 1 = bits 47..32
;;;   slot 2 = bits 31..16   slot 3 = bits 15..0
;;;
;;; Every chunk is 0..65535, so the stored machine word is 0..131070: always
;;; positive, always low-bit-0 — the conservative collector reads the slot as a
;;; fixnum and never follows the float's raw bit pattern as a pointer — and it
;;; fits a 32-BIT word, which `hi32 << 1' did not.  That is the whole point:
;;; one layout for x64, aarch64 and i386.  See docs/i386-float-blocker.md.
;;;
;;; Layout in memory (raw base R, tagged pointer P = R + 9):
;;;   [R+0] header = #x460 = (count 4) << 8 | #x60
;;;   [R+8] padding      [R+16..R+40] slots 0..3
;;; Object size = align16((4 + 2) * 8) = 48, which is what the GC's
;;; copy_object computes from the header — allocator and collector agree.
;;; From the TAGGED pointer, slot i is at offset i*8 + 7.

(defun emit-float-load-bits (buf ptr acc tmp)
  "Reassemble the four tagged 16-bit chunks of the float object whose TAGGED
   pointer is in PTR into the 64-bit IEEE bit pattern in ACC.  TMP is clobbered.
   Each `shl 48 / shr N' pair both masks the chunk to 16 bits and positions it,
   so a slot carrying junk in its upper bits cannot corrupt a neighbour."
  ;; slot 0 -> bits 63..48
  (emit-mov-reg-mem buf acc ptr 7)
  (emit-sar-reg-imm buf acc 1)
  (emit-shl-reg-imm buf acc 48)
  ;; slot 1 -> bits 47..32
  (emit-mov-reg-mem buf tmp ptr 15)
  (emit-sar-reg-imm buf tmp 1)
  (emit-shl-reg-imm buf tmp 48)
  (emit-shr-reg-imm buf tmp 16)
  (emit-or-reg-reg buf acc tmp)
  ;; slot 2 -> bits 31..16
  (emit-mov-reg-mem buf tmp ptr 23)
  (emit-sar-reg-imm buf tmp 1)
  (emit-shl-reg-imm buf tmp 48)
  (emit-shr-reg-imm buf tmp 32)
  (emit-or-reg-reg buf acc tmp)
  ;; slot 3 -> bits 15..0
  (emit-mov-reg-mem buf tmp ptr 31)
  (emit-sar-reg-imm buf tmp 1)
  (emit-shl-reg-imm buf tmp 48)
  (emit-shr-reg-imm buf tmp 48)
  (emit-or-reg-reg buf acc tmp))

(defun emit-x64-generic-arith-args (buf va vb)
  "RSI := Va, RDI := Vb, the two arguments of a GENERIC-ADD / -SUBTRACT /
   -MULTIPLY call from a checked arm's overflow path.  The plain order (RSI
   first) overwrote a Vb in V0 (RSI) with Va, so that case loads RDI first,
   and Va in V1 (RDI) with Vb in V0 is an exchange."
  (let ((pa (vreg-phys va)) (pb (vreg-phys vb)))
    (cond ((and (eq pb 'rsi) (eq pa 'rdi))
           (emit-bytes buf #x48 #x87 #xF7))            ; xchg rdi, rsi
          ((and (eq pb 'rsi) (not (eq pa 'rsi)))
           (emit-load-vreg buf vb 'rdi)
           (emit-load-vreg buf va 'rsi))
          (t
           (emit-load-vreg buf va 'rsi)
           (emit-load-vreg buf vb 'rdi)))))

(defun x64-vr-after-rax-load-p (vregs)
  "Does a VR operand in VREGS follow one that is not VR?  Loading each through
   RAX in order then reads VR after RAX was replaced."
  (loop for v in vregs
        for i from 0
        thereis (and (eq (vreg-phys v) 'rax)
                     (loop for u in vregs repeat i
                           thereis (not (eq (vreg-phys u) 'rax))))))

(defun emit-x64-stage-vregs (buf vregs)
  "Push VREGS in order, each through RAX.  The plain form loads each into RAX
   and pushes it, which read a VR operand (RAX) after an earlier operand had
   replaced it.  In that case every slot is pushed from RAX first, so the VR
   slots hold VR, and the other operands are loaded and written into theirs:
   the stack ends up the same.  RAX is clobbered either way."
  (if (x64-vr-after-rax-load-p vregs)
      (let ((n (length vregs)))
        (dotimes (i n) (emit-push buf 'rax))
        (loop for v in vregs
              for i from 0
              unless (eq (vreg-phys v) 'rax)
                do (emit-load-vreg buf v 'rax)
                   (emit-mov-mem-reg buf 'rsp 'rax (* 8 (- n 1 i)))))
      (dolist (v vregs)
        (emit-load-vreg buf v 'rax)
        (emit-push buf 'rax))))

(defun emit-x64-index-vr-array (buf vidx untag shift)
  "RAX := RAX + ((Vidx >> UNTAG) << SHIFT), for an array operand that is VR.
   The element arms build the address in RAX from the INDEX first, so an array
   in VR (RAX) was gone before it was added: the address came out as twice
   the scaled index.  Here R13 (saved) carries the index; Vidx may be VR too."
  (emit-push buf 'r13)
  (emit-load-vreg buf vidx 'r13)
  (when (plusp untag) (emit-sar-reg-imm buf 'r13 untag))
  (when (plusp shift) (emit-shl-reg-imm buf 'r13 shift))
  (emit-add-reg-reg buf +scratch-reg+ 'r13)
  (emit-pop buf 'r13))

(defun emit-f32-lane-addr (buf varr vidx)
  "RAX ← Varr + 4*idx (the tagged pointer; the lane is at [rax+7]).  Only RAX
   and R13 (saved) are touched, so no live vreg is disturbed."
  (when (eq (vreg-phys varr) +scratch-reg+)
    (emit-x64-index-vr-array buf vidx 1 2)
    (return-from emit-f32-lane-addr nil))
  (emit-load-vreg buf vidx +scratch-reg+)
  (emit-sar-reg-imm buf +scratch-reg+ 1)
  (emit-shl-reg-imm buf +scratch-reg+ 2)
  (let ((pobj (vreg-phys varr)))
    (if pobj
        (emit-add-reg-reg buf +scratch-reg+ pobj)
        (progn
          (emit-push buf 'r13)
          (emit-load-vreg buf varr 'r13)
          (emit-add-reg-reg buf +scratch-reg+ 'r13)
          (emit-pop buf 'r13)))))

;;; ---- INTEGER LANE class (SIMD 2b) on x86-64: SSE2 only ---------------------------------
;;; The F vregs are xmm2..13 (X64-FPP); xmm0, xmm1, xmm14 and xmm15 are this class's
;;; scratch (nothing else holds a value in them across an instruction).  Every arm is
;;; the interpreter's reference arm (interp.lisp %VLANE-*) in SSE2, the x86-64 baseline,
;;; so it runs on every x64 machine: no SSSE3/SSE4.1 (PSHUFB, PMULLD, PMOVSX, PABSW).
;;; An 8-byte (.8B/.4H/.2S) result zeroes the upper 8 bytes, as NEON's D-register writes
;;; and the reference do.  RAX is scratch (as for the FP lane loads); R13 is saved.

(defun %xv (buf op d s) (x64-sse-rr buf #x66 nil op d s))          ; 66 0F OP /r
(defun %xmov (buf d s) (unless (= d s) (%xv buf #x6F d s)))         ; movdqa d, s
(defun %xzero (buf x) (%xv buf #xEF x x))                            ; pxor x, x
(defun %xlow64 (buf d s) (x64-sse-rr buf #xF3 nil #x7E d s))         ; movq d, s (upper zeroed)
(defun %xsh (buf op ext x imm)
  "66 [REX.B] 0F OP /EXT ib: the immediate shifts (71 w, 72 d, 73 q/dq)."
  (emit-bytes buf #x66)
  (when (>= x 8) (emit-bytes buf #x41))
  (emit-bytes buf #x0F op (logior #xC0 (ash ext 3) (logand x 7)) imm))
(defun %xshuf (buf prefix op d s imm)
  "PSHUFD (66 70) / PSHUFLW (F2 70) / PSHUFHW (F3 70) / SHUFPS (NP C6) / PEXTRW (66 C5)."
  (x64-sse-rr buf prefix nil op d s)
  (emit-bytes buf imm))
(defun %xconst (buf x u32)
  "Every dword lane of xmm X := U32 (R13 saved around it)."
  (emit-push buf 'r13)
  (emit-bytes buf #x41 #xBD (ldb (byte 8 0) u32) (ldb (byte 8 8) u32)
              (ldb (byte 8 16) u32) (ldb (byte 8 24) u32))            ; mov r13d, imm32
  (x64-sse-rr buf #x66 nil #x6E x 13)                                  ; movd x, r13d
  (emit-pop buf 'r13)
  (%xshuf buf #x66 #x70 x x 0))                                        ; pshufd x, x, 0
(defun %xwords-one (buf x) (%xv buf #x75 x x) (%xsh buf #x71 2 x 15))  ; pcmpeqw; psrlw 15: 1 per word
(defun %xdwords-one (buf x) (%xv buf #x76 x x) (%xsh buf #x72 2 x 31)) ; 1 per dword

(defun emit-u8-lane-addr (buf varr vidx)
  "RAX := Varr + (Vidx >> 1): byte index Vidx of a u8 array is at [rax+7]."
  (if (eq (vreg-phys varr) +scratch-reg+)
      (emit-x64-index-vr-array buf vidx 1 0)
      (progn
        (emit-load-vreg buf vidx +scratch-reg+)
        (emit-sar-reg-imm buf +scratch-reg+ 1)
        (let ((pobj (vreg-phys varr)))
          (if pobj
              (emit-add-reg-reg buf +scratch-reg+ pobj)
              (progn (emit-push buf 'r13)
                     (emit-load-vreg buf varr 'r13)
                     (emit-add-reg-reg buf +scratch-reg+ 'r13)
                     (emit-pop buf 'r13)))))))

(defun %x-mulh32 (buf lo hi a b)
  "xmm LO := the low four s32 products a*b of s16 lanes A, B; HI := the high four."
  (%xmov buf lo a) (%xv buf #xD5 lo b)                  ; pmullw lo, b
  (%xmov buf hi a) (%xv buf #xE5 hi b)                  ; pmulhw hi, b
  (%xmov buf 1 lo)
  (%xv buf #x61 lo hi)                                  ; punpcklwd lo, hi -> products 0..3
  (%xv buf #x69 1 hi)                                   ; punpckhwd xmm1, hi -> products 4..7
  (%xmov buf hi 1))

(defun %x-s16-op (buf sub d a b)
  "The s16x8 multiply family into xmm0: 0 add 1 sub 2 mul 3 mla 4 mls 5 sqdmulh 6 sqrdmulh,
   D the destination (its old value the accumulator)."
  (case sub
    (0 (%xmov buf 0 a) (%xv buf #xFD 0 b))
    (1 (%xmov buf 0 a) (%xv buf #xF9 0 b))
    (2 (%xmov buf 0 a) (%xv buf #xD5 0 b))
    ((3 4) (%xmov buf 0 a) (%xv buf #xD5 0 b)
     (%xmov buf 1 0) (%xmov buf 0 d) (%xv buf (if (= sub 3) #xFD #xF9) 0 1))
    (t ;; (2ab [+2^15]) >> 16 saturated = ((ab [+2^14]) >> 15), packssdw saturates
     (%x-mulh32 buf 0 14 a b)
     (when (= sub 6) (%xconst buf 15 #x4000) (%xv buf #xFE 0 15) (%xv buf #xFE 14 15))
     (%xsh buf #x72 4 0 15) (%xsh buf #x72 4 14 15)    ; psrad 15
     (%xv buf #x6B 0 14))))                             ; packssdw xmm0, xmm14

(defun emit-x64-vi (buf opcode ops)
  "One integer-lane instruction (see interp.lisp's arms for each one's meaning)."
  (macrolet ((f (n) `(x64-fpp (nth ,n ops))))
    (cond
      ((= opcode +op-vi-ld+)                                    ; (vi-ld Fd Varr Vidx w)
       (emit-u8-lane-addr buf (nth 1 ops) (nth 2 ops))
       (let ((d (f 0)) (w (nth 3 ops)))
         (cond ((= w 4) (x64-sse-rax7 buf #x66 #x6E d))         ; movd
               ((= w 8) (x64-sse-rax7 buf #xF3 #x7E d))         ; movq
               (t (x64-sse-rax7 buf #xF3 #x6F d)))))            ; movdqu
      ((= opcode +op-vi-st+)                                    ; (vi-st Varr Vidx Fs w)
       (emit-u8-lane-addr buf (nth 0 ops) (nth 1 ops))
       (let ((s (f 2)) (w (nth 3 ops)))
         (cond ((= w 4) (x64-sse-rax7 buf #x66 #x7E s))
               ((= w 8) (x64-sse-rax7 buf #x66 #xD6 s))
               (t (x64-sse-rax7 buf #xF3 #x7F s)))))
      ((= opcode +op-vi-dup+)                                   ; (vi-dup Fd Vsrc kind)
       (let ((d (f 0)) (kind (nth 2 ops)))
         (emit-push buf 'r13)
         (emit-load-vreg buf (nth 1 ops) 'r13)
         (emit-sar-reg-imm buf 'r13 1)
         (case kind
           (1 (emit-bytes buf #x45 #x0F #xB6 #xED                ; movzx r13d, r13b
                          #x45 #x69 #xED #x01 #x01 #x01 #x01))   ; imul r13d, r13d, 0x01010101
           (2 (emit-bytes buf #x45 #x0F #xB7 #xED                ; movzx r13d, r13w
                          #x45 #x69 #xED #x01 #x00 #x01 #x00)))  ; imul r13d, r13d, 0x00010001
         (x64-sse-rr buf #x66 nil #x6E d 13)                     ; movd d, r13d
         (emit-pop buf 'r13)
         (%xshuf buf #x66 #x70 d d 0)))                          ; pshufd d, d, 0
      ((= opcode +op-vi-movi+)                                  ; (vi-movi Fd kind val)
       (let* ((kind (nth 1 ops)) (val (nth 2 ops))
              (u (case kind
                   (1 (* val #x01010101))
                   (2 (* val #x00010001))
                   (3 (* (logand (lognot val) #xFFFF) #x00010001))
                   (t val))))
         (%xconst buf (f 0) (logand u #xFFFFFFFF))))
      ((= opcode +op-vi-un+)                                    ; (vi-un Fd Fs sub)
       (let ((d (f 0)) (s (f 1)) (sub (nth 2 ops)))
         (case sub
           (0 (%xzero buf 1) (%xmov buf 0 s) (%xv buf #x60 0 1) (%xmov buf d 0))       ; uxtl: punpcklbw 0
           (1 (%xzero buf 1) (%xmov buf 0 s) (%xv buf #x67 0 1) (%xmov buf d 0))       ; sqxtun: packuswb
           (2 (%xmov buf 0 s) (%xv buf #x61 0 0) (%xsh buf #x72 4 0 16) (%xmov buf d 0)) ; sxtl: punpcklwd; psrad 16
           ((3 7)                                                                      ; xtn / xtn2
            (%xmov buf 0 s) (%xsh buf #x72 6 0 16) (%xsh buf #x72 4 0 16)              ; pslld 16; psrad 16
            (%xzero buf 1) (%xv buf #x6B 0 1)                                         ; packssdw (exact now)
            (if (= sub 3) (%xmov buf d 0) (%xv buf #x6C d 0)))                         ; xtn2: punpcklqdq d, xmm0
           ((8 9) (%xzero buf 1) (%xmov buf 0 s) (%xv buf #x6B 0 1)                    ; sqxtn(2): packssdw
            (if (= sub 8) (%xmov buf d 0) (%xv buf #x6C d 0)))
           (5 (%xmov buf 0 s) (%xv buf #x69 0 0) (%xsh buf #x72 4 0 16) (%xmov buf d 0)) ; sxtl2: punpckhwd; psrad
           (6 (%xzero buf 1) (%xmov buf 0 s) (%xv buf #x68 0 1) (%xmov buf d 0))       ; uxtl2: punpckhbw 0
           (10 (%xmov buf 0 s) (%xv buf #x60 0 0) (%xsh buf #x71 4 0 8) (%xmov buf d 0))  ; sxtl8: low 8 bytes -> 8 words
           (11 (%xmov buf 0 s) (%xmov buf 1 0) (%xsh buf #x71 4 1 15)                  ; abs: (x^m)-m
            (%xv buf #xEF 0 1) (%xv buf #xF9 0 1) (%xmov buf d 0))
           (12 (x64-sse-rr buf nil nil #x5B d s))                                     ; cvtdq2ps
           (t (%xmov buf d s)))))
      ((= opcode +op-vi-shift+)                                 ; (vi-shift Fd Fs sub n)
       (let ((d (f 0)) (s (f 1)) (sub (nth 2 ops)) (n (nth 3 ops)))
         (case sub
           ((0 5)                       ; rounding narrow: (x>>n) + ((x>>(n-1))&1), exact, then saturate
            (let ((sh (if (= sub 0) #x71 #x72)))
              (%xmov buf 0 s) (%xmov buf 1 s)
              (%xsh buf sh 4 0 n)
              (%xsh buf sh 4 1 (- n 1))
              (if (= sub 0) (%xwords-one buf 15) (%xdwords-one buf 15))
              (%xv buf #xDB 1 15)                                   ; pand
              (%xv buf (if (= sub 0) #xFD #xFE) 0 1)                ; paddw / paddd
              (%xzero buf 1)
              (%xv buf (if (= sub 0) #x67 #x6B) 0 1)                ; packuswb / packssdw with 0
              (%xmov buf d 0)))
           (1 (%xmov buf 0 s) (%xsh buf #x71 4 0 (min n 15)) (%xmov buf d 0))         ; psraw
           (2 (%xmov buf 0 s) (%xsh buf #x71 6 0 n) (%xmov buf d 0))                  ; psllw
           (4 (%xmov buf 0 s) (%xsh buf #x72 4 0 (min n 31)) (%xmov buf d 0))         ; psrad
           (3 (%xmov buf 0 s) (%xmov buf 1 s)                                         ; sshr .16b: via words
            (%xv buf #x60 0 0) (%xv buf #x68 1 1)                                    ; punpckl/hbw x, x
            (%xsh buf #x71 4 0 (min 15 (+ 8 n))) (%xsh buf #x71 4 1 (min 15 (+ 8 n)))
            (%xv buf #x63 0 1) (%xmov buf d 0)))))                                   ; packsswb
      ((= opcode +op-vi-bin+)                                   ; (vi-bin Fd Fa Fb sub)
       (let ((d (f 0)) (a (f 1)) (b (f 2)) (sub (nth 3 ops)))
         (flet ((simple (op) (%xmov buf 0 a) (%xv buf op 0 b)))
           (cond
             ((<= sub 6) (%x-s16-op buf sub d a b))
             ((= sub 7) (%xmov buf 0 a) (%xv buf #xD8 0 b)                          ; uabd: (a-b)+ | (b-a)+
              (%xmov buf 1 b) (%xv buf #xD8 1 a) (%xv buf #xEB 0 1))
             ((= sub 8) (%xmov buf 0 a) (%xv buf #xDE 0 b) (%xv buf #x74 0 a))      ; cmhs: max(a,b)==a
             ((= sub 9) (simple #xDB)) ((= sub 10) (simple #xEB)) ((= sub 11) (simple #xEF))
             ((= sub 12) (%xmov buf 0 d) (%xv buf #xDB 0 a)                         ; bsl
              (%xmov buf 1 d) (%xv buf #xDF 1 b) (%xv buf #xEB 0 1))
             ((= sub 13) (simple #xEC)) ((= sub 14) (simple #xE8))
             ((= sub 15) (simple #xFC)) ((= sub 16) (simple #xF8))
             ((= sub 17) (simple #xFE)) ((= sub 18) (simple #xFA))
             ((= sub 19)                                                           ; mul .4s: two pmuludq
              (%xmov buf 0 a) (%xv buf #xF4 0 b)
              (%xmov buf 1 a) (%xsh buf #x73 2 1 32) (%xmov buf 15 b) (%xsh buf #x73 2 15 32)
              (%xv buf #xF4 1 15)
              (%xshuf buf #x66 #x70 0 0 #b00001000) (%xshuf buf #x66 #x70 1 1 #b00001000)
              (%xv buf #x62 0 1))
             ((= sub 24) (simple #xEA)) ((= sub 25) (simple #xEE))
             ((= sub 26) (simple #xDA)) ((= sub 27) (simple #xDE))
             ((= sub 20) (%xshuf buf #xF2 #x70 0 a #b00001000) (%xshuf buf #xF2 #x70 1 b #b00001000) ; trn1 .4h
              (%xv buf #x61 0 1) (%xlow64 buf 0 0))
             ((= sub 21) (%xshuf buf #xF2 #x70 0 a #b00001101) (%xshuf buf #xF2 #x70 1 b #b00001101) ; trn2 .4h
              (%xv buf #x61 0 1) (%xlow64 buf 0 0))
             ((= sub 22) (simple #x61) (%xlow64 buf 0 0))                            ; zip1 .4h
             ((= sub 23) (simple #x61) (%xsh buf #x73 3 0 8))                       ; zip2 .4h
             ((= sub 28) (%xv buf #x75 15 15) (%xsh buf #x71 2 15 8)                ; trn1 .8b
              (%xmov buf 0 a) (%xv buf #xDB 0 15)
              (%xmov buf 1 b) (%xsh buf #x71 6 1 8) (%xv buf #xEB 0 1) (%xlow64 buf 0 0))
             ((= sub 29) (%xv buf #x75 15 15) (%xsh buf #x71 6 15 8)                ; trn2 .8b
              (%xmov buf 0 a) (%xsh buf #x71 2 0 8)
              (%xmov buf 1 b) (%xv buf #xDB 1 15) (%xv buf #xEB 0 1) (%xlow64 buf 0 0))
             ((= sub 30) (simple #x62) (%xlow64 buf 0 0))                            ; trn1 .2s
             ((= sub 31) (simple #x62) (%xsh buf #x73 3 0 8))                       ; trn2 .2s
             ((= sub 32)                                                           ; sdot .4s
              (%xmov buf 0 a) (%xv buf #x60 0 0) (%xsh buf #x71 4 0 8)              ; a lo -> s16
              (%xmov buf 1 b) (%xv buf #x60 1 1) (%xsh buf #x71 4 1 8)
              (%xv buf #xF5 0 1)                                                   ; pmaddwd: pairs 0..3
              (%xmov buf 14 a) (%xv buf #x68 14 14) (%xsh buf #x71 4 14 8)          ; a hi
              (%xmov buf 1 b) (%xv buf #x68 1 1) (%xsh buf #x71 4 1 8)
              (%xv buf #xF5 14 1)                                                  ; pairs 4..7
              (%xmov buf 1 0)
              (%xshuf buf nil #xC6 0 14 #b10001000) (%xshuf buf nil #xC6 1 14 #b11011101)
              (%xv buf #xFE 0 1) (%xv buf #xFE 0 d))                               ; + accumulator
             ((= sub 33) (%xmov buf 0 a) (%xmov buf 1 a)                            ; addp .4s
              (%xshuf buf nil #xC6 0 b #b10001000) (%xshuf buf nil #xC6 1 b #b11011101)
              (%xv buf #xFE 0 1))
             (t (error "MVM x64: vi-bin sub ~D" sub)))
           (%xmov buf d 0))))
      ((= opcode +op-vi-umov+)                                  ; (vi-umov Vd Fs kind lane)
       (let ((s (f 1)) (kind (nth 2 ops)) (lane (nth 3 ops)))
         (emit-push buf 'r13)
         (case kind
           (1 (%xmov buf 0 s) (when (plusp lane) (%xsh buf #x73 3 0 lane))
            (x64-sse-rr buf #x66 nil #x7E 0 13)                     ; movd r13d, xmm0
            (emit-bytes buf #x45 #x0F #xB6 #xED))                   ; movzx r13d, r13b
           (2 (%xshuf buf #x66 #xC5 13 s lane))                     ; pextrw r13d, s, lane
           (t (%xshuf buf #x66 #x70 0 s lane)
              (x64-sse-rr buf #x66 nil #x7E 0 13)))
         (emit-shl-reg-imm buf 'r13 1)
         (emit-store-vreg buf (nth 0 ops) 'r13)
         (emit-pop buf 'r13)))
      ((= opcode +op-vi-lane+)                                  ; (vi-lane Fd Fa Fb sub lane)
       (let ((d (f 0)) (a (f 1)) (b (f 2)) (sub (nth 3 ops)) (lane (nth 4 ops)))
         (if (< lane 4)
             (progn (%xshuf buf #xF2 #x70 15 b (* lane #x55)) (%xv buf #x6C 15 15))
             (progn (%xshuf buf #xF3 #x70 15 b (* (- lane 4) #x55)) (%xv buf #x6D 15 15)))
         (%x-s16-op buf (case sub (0 3) (1 4) (2 2) (3 5) (t 6)) d a 15)
         (%xmov buf d 0)))
      (t (error "MVM x64: integer-lane opcode #x~X" opcode)))))

(defun emit-float-store-bits (buf base src tmp)
  "Split the 64-bit IEEE bit pattern in SRC into four tagged 16-bit chunks and
   store them into slots 0..3 of the object whose RAW base is BASE (offsets
   16/24/32/40).  TMP is clobbered; SRC is preserved."
  ;; slot 0 = bits 63..48  (SHR is logical, so no mask needed)
  (emit-mov-reg-reg buf tmp src)
  (emit-shr-reg-imm buf tmp 48)
  (emit-shl-reg-imm buf tmp 1)
  (emit-mov-mem-reg buf base tmp 16)
  ;; slot 1 = bits 47..32
  (emit-mov-reg-reg buf tmp src)
  (emit-shl-reg-imm buf tmp 16)
  (emit-shr-reg-imm buf tmp 48)
  (emit-shl-reg-imm buf tmp 1)
  (emit-mov-mem-reg buf base tmp 24)
  ;; slot 2 = bits 31..16
  (emit-mov-reg-reg buf tmp src)
  (emit-shl-reg-imm buf tmp 32)
  (emit-shr-reg-imm buf tmp 48)
  (emit-shl-reg-imm buf tmp 1)
  (emit-mov-mem-reg buf base tmp 32)
  ;; slot 3 = bits 15..0
  (emit-mov-reg-reg buf tmp src)
  (emit-shl-reg-imm buf tmp 48)
  (emit-shr-reg-imm buf tmp 48)
  (emit-shl-reg-imm buf tmp 1)
  (emit-mov-mem-reg buf base tmp 40))

;;; ============================================================
;;; Instruction Translation
;;; ============================================================

(defun x64-fpp (n)
  "FP vreg N -> xmm: 0-5 -> xmm2..7, 6-11 -> xmm8..13 (caller-saved)."
  (if (< n 6) (+ n 2) (+ 8 (- n 6))))

(defun x64-sse-rr (buf prefix w op reg rm)
  "Emit [PREFIX] [REX] 0F OP with a register-register ModRM: REG and RM are
   xmm (or GPR) numbers 0..15; REX carries W and the high bits of REG/RM."
  (when prefix (emit-bytes buf prefix))
  (let ((rex (logior (if w 8 0) (if (>= reg 8) 4 0) (if (>= rm 8) 1 0))))
    (when (/= rex 0) (emit-bytes buf (logior #x40 rex))))
  (emit-bytes buf #x0F op (logior #xC0 (ash (logand reg 7) 3) (logand rm 7))))

;;; FP-SPILL / FP-RELOAD run around every call made while float locals are live: between SET-NARGS and
;;; the CALL, where RAX is the argument count and RCX.. hold arguments, and right after it, where RAX is
;;; the value.  So they use no general register and no flag -- the halves are cut and joined by shifts in
;;; xmm0 / xmm1, which hold no FP vreg (X64-FPP).

(defun x64-sse-shift (buf left xmm n)
  "PSLLQ (LEFT) or PSRLQ XMM, N: both 64-bit lanes."
  (x64-sse-rr buf #x66 nil #x73 (if left 6 2) xmm)
  (emit-byte buf n))

(defun x64-sse-slot (buf store xmm slot)
  "MOVQ between the low 64 bits of XMM and frame slot SLOT (a load clears the high 64)."
  (emit-byte buf (if store #x66 #xF3))
  (when (>= xmm 8) (emit-byte buf #x44))
  (emit-bytes buf #x0F (if store #xD6 #x7E) (logior #x85 (ash (logand xmm 7) 3)))   ; [rbp + disp32]
  (emit-u32 buf (logand (+ +frame-slot-base+ (* slot -8)) #xFFFFFFFF)))

(defun x64-fp-spill (buf fs slot kind)
  "xmm FS's bits into frame slots as fixnums of 32-bit halves: KIND 0 a single (one slot), 1 a double (high
   half, low half), 2 four lanes."
  (flet ((low-half (n)                    ; xmm0's low 32 bits, shifted left one, into slot N
           (x64-sse-shift buf t 0 32)
           (x64-sse-shift buf nil 0 31)
           (x64-sse-slot buf t 0 n)))
    (case kind
      (0 (x64-sse-rr buf nil nil #x28 0 fs) (low-half slot))
      (1 (x64-sse-rr buf nil nil #x28 0 fs)
         (x64-sse-shift buf nil 0 32)
         (x64-sse-shift buf t 0 1)
         (x64-sse-slot buf t 0 slot)
         (x64-sse-rr buf nil nil #x28 0 fs)
         (low-half (+ slot 1)))
      (t (dotimes (i 4)
           (x64-sse-rr buf #x66 nil #x70 0 fs) (emit-byte buf i)   ; pshufd xmm0, xmmS, i
           (low-half (+ slot i)))))))

(defun x64-fp-reload (buf fd slot kind)
  "xmm FD from what X64-FP-SPILL left."
  (flet ((lane (xmm n) (x64-sse-slot buf nil xmm n) (x64-sse-shift buf nil xmm 1)))
    (case kind
      (0 (lane fd slot))
      (1 (x64-sse-slot buf nil fd slot)
         (x64-sse-shift buf t fd 31)
         (lane 0 (+ slot 1))
         (x64-sse-rr buf #x66 nil #xEB fd 0))        ; por
      (t (lane fd slot) (lane 0 (+ slot 1))
         (x64-sse-rr buf #x66 nil #x62 fd 0)         ; punpckldq: lanes 0 1
         (lane 0 (+ slot 2)) (lane 1 (+ slot 3))
         (x64-sse-rr buf #x66 nil #x62 0 1)          ; lanes 2 3
         (x64-sse-rr buf #x66 nil #x6C fd 0)))))     ; punpcklqdq

(defun x64-sse-rax7 (buf prefix op reg)
  "Emit [PREFIX] [REX] 0F OP with ModRM [rax+7], disp8: the FP lane loads and
   stores.  REG is an xmm number 0..15; REX.R carries its high bit.  Hand-built
   ModRM bytes here and in the register forms dropped that bit, so an FP vreg
   past F5 (xmm8..13, x64-fpp) read or wrote xmm0..5 instead."
  (when prefix (emit-bytes buf prefix))
  (when (>= reg 8) (emit-bytes buf #x44))
  (emit-bytes buf #x0F op (logior #x40 (ash (logand reg 7) 3)) #x07))

;;; ============================================================
;;; x86-64 Encoding Helpers (ahead of TRANSLATE-INSTRUCTION, their first
;;; caller, so the build compiler finds THIS package's definitions there
;;; rather than borrowing x64-asm's same-named ones)
;;; ============================================================

(defun rex-prefix (w r x b)
  "Build a REX prefix byte.  W=64-bit operand, R=ModRM reg ext,
   X=SIB index ext, B=ModRM r/m or SIB base ext.
   Each argument is a generalized boolean."
  (logior #x40
          (if w 8 0)
          (if r 4 0)
          (if x 2 0)
          (if b 1 0)))

(defun modrm (mod reg rm)
  "Build a ModR/M byte.  MOD=2-bit, REG=3-bit, RM=3-bit.
   REG and RM should already be masked to low 3 bits."
  (logior (ash (logand mod #b11) 6)
          (ash (logand reg #b111) 3)
          (logand rm #b111)))

;;; KERNEL kinds 3-6 are whole routines in AES-NI / PCLMULQDQ / CPUID, assembled from
;;; mvm/x64-kernels/*.s by scripts/x64-kernels.sh and copied in as bytes: every branch is
;;; inside its routine, so the bytes are position-independent.  Each starts with the
;;; KERNEL arm's registers (rsi src, rax i, rdx val, rcx n, all tagged) and leaves its
;;; untagged result in rax.
(defun emit-byte-vector (buf v)
  "Every byte of the vector V, in order."
  (dotimes (i (length v)) (emit-byte buf (aref v i))))

(defparameter *x64-kernel-limbs-mul*
  ;; 102 bytes, from mvm/x64-kernels/limbs-mul.s (scripts/x64-kernels.sh)
  #(#x48 #xD1 #xF8 #x41 #x89 #xC0 #x41 #x81 #xE0 #xFF #xFF #x0F #x00 #x4A #x8D #x74
    #xC6 #x07 #x49 #x89 #xC0 #x49 #xC1 #xE8 #x14 #x41 #x81 #xE0 #xFF #xFF #x0F #x00
    #x4A #x8D #x7C #xC1 #x07 #x48 #xC1 #xE8 #x28 #x48 #x89 #xC1 #x49 #x89 #xD1 #x45
    #x31 #xD2 #x48 #x85 #xC9 #x74 #x28 #x48 #x8B #x06 #x49 #xF7 #xE1 #x4C #x01 #xD0
    #x48 #x83 #xD2 #x00 #x48 #xD1 #xE8 #x48 #x89 #x07 #x48 #x83 #xC6 #x08 #x48 #x83
    #xC7 #x08 #x4C #x8D #x14 #x95 #x00 #x00 #x00 #x00 #x48 #xFF #xC9 #x75 #xD8 #x4C
    #x89 #xD0 #x48 #xC1 #xE8 #x02))
(defparameter *x64-kernel-limbs-addmul*
  ;; 115 bytes, from mvm/x64-kernels/limbs-addmul.s (scripts/x64-kernels.sh)
  #(#x48 #xD1 #xF8 #x41 #x89 #xC0 #x41 #x81 #xE0 #xFF #xFF #x0F #x00 #x4A #x8D #x74
    #xC6 #x07 #x49 #x89 #xC0 #x49 #xC1 #xE8 #x14 #x41 #x81 #xE0 #xFF #xFF #x0F #x00
    #x4A #x8D #x7C #xC1 #x07 #x48 #xC1 #xE8 #x28 #x48 #x89 #xC1 #x49 #x89 #xD1 #x45
    #x31 #xD2 #x48 #x85 #xC9 #x74 #x35 #x48 #x8B #x06 #x49 #xF7 #xE1 #x4C #x01 #xD0
    #x48 #x83 #xD2 #x00 #x4C #x8B #x07 #x4D #x01 #xC0 #x4C #x01 #xC0 #x48 #x83 #xD2
    #x00 #x48 #xD1 #xE8 #x48 #x89 #x07 #x48 #x83 #xC6 #x08 #x48 #x83 #xC7 #x08 #x4C
    #x8D #x14 #x95 #x00 #x00 #x00 #x00 #x48 #xFF #xC9 #x75 #xCB #x4C #x89 #xD0 #x48
    #xC1 #xE8 #x02))
(defparameter *x64-kernel-limbs-submul*
  ;; 115 bytes, from mvm/x64-kernels/limbs-submul.s (scripts/x64-kernels.sh)
  #(#x48 #xD1 #xF8 #x41 #x89 #xC0 #x41 #x81 #xE0 #xFF #xFF #x0F #x00 #x4A #x8D #x74
    #xC6 #x07 #x49 #x89 #xC0 #x49 #xC1 #xE8 #x14 #x41 #x81 #xE0 #xFF #xFF #x0F #x00
    #x4A #x8D #x7C #xC1 #x07 #x48 #xC1 #xE8 #x28 #x48 #x89 #xC1 #x49 #x89 #xD1 #x45
    #x31 #xD2 #x48 #x85 #xC9 #x74 #x35 #x48 #x8B #x06 #x49 #xF7 #xE1 #x4C #x01 #xD0
    #x48 #x83 #xD2 #x00 #x4C #x8B #x07 #x4D #x01 #xC0 #x49 #x29 #xC0 #x48 #x83 #xD2
    #x00 #x49 #xD1 #xE8 #x4C #x89 #x07 #x48 #x83 #xC6 #x08 #x48 #x83 #xC7 #x08 #x4C
    #x8D #x14 #x95 #x00 #x00 #x00 #x00 #x48 #xFF #xC9 #x75 #xCB #x4C #x89 #xD0 #x48
    #xC1 #xE8 #x02))
(defparameter *x64-kernel-limbs-div*
  ;; 116 bytes, from mvm/x64-kernels/limbs-div.s (scripts/x64-kernels.sh)
  #(#x48 #xD1 #xF8 #x41 #x89 #xC0 #x41 #x81 #xE0 #xFF #xFF #x0F #x00 #x4A #x8D #x74
    #xC6 #x07 #x49 #x89 #xC0 #x49 #xC1 #xE8 #x14 #x41 #x81 #xE0 #xFF #xFF #x0F #x00
    #x4A #x8D #x7C #xC1 #x07 #x48 #xC1 #xE8 #x28 #x48 #x89 #xC1 #x49 #x89 #xD1 #x45
    #x31 #xD2 #x48 #x85 #xC9 #x74 #x3A #x48 #x8D #x74 #xCE #xF8 #x48 #x8D #x7C #xCF
    #xF8 #x49 #xD1 #xE9 #x48 #x8B #x06 #x48 #xD1 #xE8 #x4C #x89 #xD2 #x48 #xC1 #xEA
    #x02 #x49 #xC1 #xE2 #x3E #x4C #x09 #xD0 #x49 #xF7 #xF1 #x48 #x01 #xC0 #x48 #x89
    #x07 #x49 #x89 #xD2 #x48 #x83 #xEE #x08 #x48 #x83 #xEF #x08 #x48 #xFF #xC9 #x75
    #xD3 #x4C #x89 #xD0))
(defparameter *x64-kernel-aes-ctr*
  ;; 223 bytes, from mvm/x64-kernels/aes-ctr.s (scripts/x64-kernels.sh)
  #(#x48 #x83 #xEC #x40 #xF3 #x0F #x7F #x04 #x24 #xF3 #x0F #x7F #x4C #x24 #x10 #xF3
    #x0F #x7F #x54 #x24 #x20 #x48 #xD1 #xF9 #x49 #x89 #xC8 #x49 #x83 #xE0 #x0F #x48
    #xC1 #xE9 #x04 #x48 #x83 #xC6 #x07 #x48 #x83 #xC0 #x07 #x48 #x83 #xC2 #x07 #xF3
    #x0F #x6F #x06 #x44 #x8B #x4E #x0C #x41 #x0F #xC9 #x48 #x85 #xC9 #x0F #x84 #x85
    #x00 #x00 #x00 #x41 #xFF #xC1 #x45 #x89 #xCA #x41 #x0F #xCA #x66 #x0F #x6F #xC8
    #x66 #x41 #x0F #x3A #x22 #xCA #x03 #xF3 #x0F #x6F #x56 #x10 #x66 #x0F #xEF #xCA
    #x4C #x8D #x5E #x20 #x4D #x89 #xC2 #x49 #xFF #xCA #xF3 #x41 #x0F #x6F #x13 #x66
    #x0F #x38 #xDC #xCA #x49 #x83 #xC3 #x10 #x49 #xFF #xCA #x75 #xED #xF3 #x41 #x0F
    #x6F #x13 #x66 #x0F #x38 #xDD #xCA #x48 #x83 #xF9 #x10 #x72 #x1C #xF3 #x0F #x6F
    #x10 #x66 #x0F #xEF #xCA #xF3 #x0F #x7F #x0A #x48 #x83 #xC0 #x10 #x48 #x83 #xC2
    #x10 #x48 #x83 #xE9 #x10 #x75 #x9C #xEB #x1F #xF3 #x0F #x7F #x4C #x24 #x30 #x4D
    #x31 #xDB #x46 #x0F #xB6 #x14 #x18 #x46 #x32 #x54 #x1C #x30 #x46 #x88 #x14 #x1A
    #x49 #xFF #xC3 #x49 #x39 #xCB #x72 #xEA #xF3 #x0F #x6F #x04 #x24 #xF3 #x0F #x6F
    #x4C #x24 #x10 #xF3 #x0F #x6F #x54 #x24 #x20 #x48 #x83 #xC4 #x40 #x31 #xC0))
(defparameter *x64-kernel-ghash*
  ;; 501 bytes, from mvm/x64-kernels/ghash.s (scripts/x64-kernels.sh)
  #(#x48 #x81 #xEC #xB0 #x00 #x00 #x00 #xF3 #x0F #x7F #x04 #x24 #xF3 #x0F #x7F #x4C
    #x24 #x10 #xF3 #x0F #x7F #x54 #x24 #x20 #xF3 #x0F #x7F #x5C #x24 #x30 #xF3 #x0F
    #x7F #x64 #x24 #x40 #xF3 #x0F #x7F #x6C #x24 #x50 #xF3 #x0F #x7F #x74 #x24 #x60
    #xF3 #x0F #x7F #x7C #x24 #x70 #xF3 #x44 #x0F #x7F #x84 #x24 #x80 #x00 #x00 #x00
    #xF3 #x44 #x0F #x7F #x8C #x24 #x90 #x00 #x00 #x00 #xF3 #x44 #x0F #x7F #x94 #x24
    #xA0 #x00 #x00 #x00 #x48 #xD1 #xF9 #x48 #x83 #xC6 #x07 #x48 #x83 #xC0 #x07 #xF3
    #x44 #x0F #x6F #x56 #x20 #xF3 #x0F #x6F #x0E #x66 #x41 #x0F #x38 #x00 #xCA #xF3
    #x0F #x6F #x46 #x10 #x66 #x41 #x0F #x38 #x00 #xC2 #x48 #x85 #xC9 #x0F #x84 #x11
    #x01 #x00 #x00 #xF3 #x0F #x6F #x10 #x66 #x41 #x0F #x38 #x00 #xD2 #x66 #x0F #xEF
    #xC2 #x66 #x0F #x6F #xD8 #x66 #x0F #x3A #x44 #xD9 #x00 #x66 #x0F #x6F #xE0 #x66
    #x0F #x3A #x44 #xE1 #x10 #x66 #x0F #x6F #xE8 #x66 #x0F #x3A #x44 #xE9 #x01 #x66
    #x0F #x6F #xF0 #x66 #x0F #x3A #x44 #xF1 #x11 #x66 #x0F #xEF #xE5 #x66 #x0F #x6F
    #xEC #x66 #x0F #x73 #xDC #x08 #x66 #x0F #x73 #xFD #x08 #x66 #x0F #xEF #xDD #x66
    #x0F #xEF #xF4 #x66 #x0F #x6F #xFB #x66 #x44 #x0F #x6F #xC6 #x66 #x0F #x72 #xF3
    #x01 #x66 #x0F #x72 #xF6 #x01 #x66 #x0F #x72 #xD7 #x1F #x66 #x41 #x0F #x72 #xD0
    #x1F #x66 #x44 #x0F #x6F #xCF #x66 #x41 #x0F #x73 #xF8 #x04 #x66 #x0F #x73 #xFF
    #x04 #x66 #x41 #x0F #x73 #xD9 #x0C #x66 #x0F #xEB #xDF #x66 #x41 #x0F #xEB #xF0
    #x66 #x41 #x0F #xEB #xF1 #x66 #x0F #x6F #xFB #x66 #x44 #x0F #x6F #xC3 #x66 #x44
    #x0F #x6F #xCB #x66 #x0F #x72 #xF7 #x1F #x66 #x41 #x0F #x72 #xF0 #x1E #x66 #x41
    #x0F #x72 #xF1 #x19 #x66 #x41 #x0F #xEF #xF8 #x66 #x41 #x0F #xEF #xF9 #x66 #x44
    #x0F #x6F #xC7 #x66 #x0F #x73 #xFF #x0C #x66 #x41 #x0F #x73 #xD8 #x04 #x66 #x0F
    #xEF #xDF #x66 #x0F #x6F #xD3 #x66 #x0F #x6F #xE3 #x66 #x0F #x6F #xEB #x66 #x0F
    #x72 #xD2 #x01 #x66 #x0F #x72 #xD4 #x02 #x66 #x0F #x72 #xD5 #x07 #x66 #x0F #xEF
    #xD4 #x66 #x0F #xEF #xD5 #x66 #x41 #x0F #xEF #xD0 #x66 #x0F #xEF #xDA #x66 #x0F
    #xEF #xF3 #x66 #x0F #x6F #xC6 #x48 #x83 #xC0 #x10 #x48 #x83 #xE9 #x10 #x0F #x85
    #xEF #xFE #xFF #xFF #x66 #x41 #x0F #x38 #x00 #xC2 #xF3 #x0F #x7F #x46 #x10 #xF3
    #x0F #x6F #x04 #x24 #xF3 #x0F #x6F #x4C #x24 #x10 #xF3 #x0F #x6F #x54 #x24 #x20
    #xF3 #x0F #x6F #x5C #x24 #x30 #xF3 #x0F #x6F #x64 #x24 #x40 #xF3 #x0F #x6F #x6C
    #x24 #x50 #xF3 #x0F #x6F #x74 #x24 #x60 #xF3 #x0F #x6F #x7C #x24 #x70 #xF3 #x44
    #x0F #x6F #x84 #x24 #x80 #x00 #x00 #x00 #xF3 #x44 #x0F #x6F #x8C #x24 #x90 #x00
    #x00 #x00 #xF3 #x44 #x0F #x6F #x94 #x24 #xA0 #x00 #x00 #x00 #x48 #x81 #xC4 #xB0
    #x00 #x00 #x00 #x31 #xC0))
(defparameter *x64-kernel-cpuid*
  ;; 13 bytes, from mvm/x64-kernels/cpuid.s (scripts/x64-kernels.sh)
  #(#x53 #xB8 #x01 #x00 #x00 #x00 #x31 #xC9 #x0F #xA2 #x89 #xC8 #x5B))

(defparameter *x64-kernel-cpuid-reg*
  ;; 62 bytes, from mvm/x64-kernels/cpuid-reg.s (scripts/x64-kernels.sh)
  #(#x53 #x48 #xD1 #xF8 #x48 #xD1 #xFA #xA9 #x00 #x00 #x01 #x00 #x74 #x0A #x25 #xFF
    #xFF #x00 #x00 #x0D #x00 #x00 #x00 #x80 #x49 #x89 #xD0 #x31 #xC9 #x0F #xA2 #x41
    #x89 #xC1 #x49 #x83 #xF8 #x01 #x44 #x0F #x44 #xCB #x49 #x83 #xF8 #x02 #x44 #x0F
    #x44 #xC9 #x49 #x83 #xF8 #x03 #x44 #x0F #x44 #xCA #x44 #x89 #xC8 #x5B))

;;; The fault record's collection words and exit codes (EMIT-FAULT-REPORT, far
;;; below, says what they are), defined before TRANSLATE-INSTRUCTION uses them:
;;; a baked file must define a constant before its first use (build-checks
;;; CHECK K), or the image's own compiler reads it as an unbound global.
(defconstant +fault-rec-gc-addr+ #x10005628)
(defconstant +fault-rec-gc-test-addr+ #x10005630)
(defconstant +fault-in-gc-exit-code+ 71
  "exit_group code of a fault inside a collection.")
(defconstant +uncaught-fault-exit-code+ 70
  "exit_group code of a fault with no handler armed on the faulting thread
   (hosted threaded images: they say what and where first).  Not 139, which
   a shell cannot tell from the kernel's own SIGSEGV kill.")

;;; ============================================================
;;; Header reads, and what a test just proved
;;; ============================================================
;;;
;;; OBJ-SUBTAG and ARRAY-LEN read [Vs-9] and must answer 0 for what is not a heap object:
;;; a word whose low nibble is not 9, and T (#xDEAD1009), whose nibble is 9 with nothing
;;; mapped at T-9.  R15 is NIL (#xDEAD0001) and T is NIL + #x1008, so T needs no constant.
;;;
;;; A type test is OBJ-TAG, compare, branch, then OBJ-SUBTAG, compare, branch, and often an
;;; ARRAY-LEN: each asked again what the one before had settled.  So the translator keeps
;;; one FACT about one virtual register, learned from OBJ-TAG / OBJ-SUBTAG + CMP-IMM + BNE
;;; on the fall-through path:
;;;   :TAGGED  its low nibble is 9 (a heap object, or T)
;;;   :OBJECT  it is a heap object
;;; %X64-NOTE-FACT drops it at any instruction not listed there, at a write of the register,
;;; and the translation loops drop it at every branch target.  A fact is about the VALUE in
;;; the virtual register, so a collection moving the object does not disturb it.

(defun emit-movzx-byte-disp (buf dst base disp)
  "MOVZX dst, BYTE [base + disp8], zero-extended to 64 bits.  BASE is not RSP / R12."
  (emit-byte buf (rex-prefix t (reg-extended-p dst) nil (reg-extended-p base)))
  (emit-bytes buf #x0F #xB6)
  (emit-byte buf (modrm #b01 (reg-code dst) (reg-code base)))
  (emit-byte buf (logand disp #xFF)))

(defun emit-li-short (buf reg imm)
  "MOV reg, imm in the shortest form that leaves the flags alone: 5-6 bytes for a constant
   below 2^32 (a 32-bit MOV clears the upper half), 7 for a small negative one, else the
   10-byte MOVABS.  Not for a constant something patches later: that needs all 8 bytes
   (EMIT-MOV-REG-IMM)."
  (let ((v (logand imm #xFFFFFFFFFFFFFFFF)) (ext (reg-extended-p reg)))
    (cond
      ((< v #x100000000)
       (when ext (emit-byte buf #x41))
       (emit-byte buf (+ #xB8 (logand (reg-code reg) 7)))
       (emit-u32 buf v))
      ((>= v #xFFFFFFFF80000000)
       (emit-byte buf (rex-prefix t nil nil ext))
       (emit-byte buf #xC7)
       (emit-byte buf (modrm #b11 0 (reg-code reg)))
       (emit-u32 buf (logand v #xFFFFFFFF)))
      (t (emit-mov-reg-imm buf reg imm)))))

(defun %x64-header-part (buf d base disp part)
  "D := the PART (:SUBTAG or :LENGTH) of the header at [BASE + DISP], a tagged fixnum."
  (if (and (eq part :subtag) (<= -128 disp 127))
      (emit-movzx-byte-disp buf d base disp)
      (progn
        (emit-mov-reg-mem buf d base disp)
        (if (eq part :subtag)
            (emit-and-reg-imm buf d #xFF)
            (emit-shr-reg-imm buf d 8))))
  (emit-shl-reg-imm buf d 1))

(defun emit-x64-header-read (buf vs d part fact)
  "D := the PART of the header of the object in virtual register VS, or 0 when VS holds no
   object.  Uses no register but D.  FACT is what is known of VS (see above)."
  (let ((src (or (vreg-phys vs) d)))
    (unless (vreg-phys vs) (emit-load-vreg buf vs d))
    (cond
      ((eq fact :object)
       (%x64-header-part buf d src -9 part))
      ((and (eq fact :tagged) (not (eq src d)))
       ;; T leaves 0 in D by the subtraction itself
       (let ((done (make-label)))
         (emit-lea buf d src (- #x1008))
         (emit-sub-reg-reg buf d 'r15)
         (emit-jcc buf :e done)
         (%x64-header-part buf d src -9 part)
         (emit-label buf done)))
      (t
       (let ((fail (make-label)) (done (make-label)))
         (unless (eq fact :tagged)
           (emit-lea buf d src -9)
           (emit-test-reg-imm buf d #x0F)
           (emit-jcc buf :ne fail)
           (if (eq src d)
               (emit-sub-reg-imm buf d #xFFF)          ; VS - #x1008
               (emit-lea buf d src (- #x1008))))
         (when (eq fact :tagged)                       ; in place
           (emit-sub-reg-imm buf d #x1008))
         (emit-cmp-reg-reg buf d 'r15)
         (emit-jcc buf :e fail)
         (if (eq src d)
             (%x64-header-part buf d d #xFFF part)     ; VS - 9
             (%x64-header-part buf d src -9 part))
         (emit-jmp buf done)
         (emit-label buf fail)
         (emit-li-short buf d 0)
         (emit-label buf done))))))

(defun %x64-idle-push-end (state vreg pos)
  "A PUSH of VREG ends at POS.  When what follows is one to three loads into other
   registers and then the POP of VREG, the position after that POP, else NIL: neither the
   PUSH nor the POP is needed.  A load here is LI, LI-CONST, MOV or a frame-slot read into a
   register of its own, which the translator does without a scratch register.  No branch
   may land in between."
  (let ((bytes (translate-state-mvm-bytes state))
        (limit (+ (translate-state-mvm-offset state) (translate-state-mvm-length state))))
    (when (and bytes (vreg-phys vreg))
      (dotimes (k 4 nil)
        (when (or (>= pos limit) (%label-at state pos)) (return nil))
        (multiple-value-bind (op operands next) (decode-instruction-mv bytes pos)
          (let ((vd (first operands)))
            (cond
              ((= op +op-pop+)
               (return (and (> k 0) (eql vd vreg) next)))
              ((and (or (= op +op-li+) (= op +op-li-const+) (= op +op-mov+)
                        (and (= op +op-obj-ref+) (eql (second operands) +vreg-vfp+)))
                    (vreg-phys vd)
                    (not (eq (vreg-phys vd) (vreg-phys vreg))))
               (setq pos next))
              (t (return nil)))))))))

(defun %x64-fact-about (state vreg)
  "What is known of VREG here: :OBJECT, :TAGGED or NIL."
  (and (eql (translate-state-fact-reg state) vreg)
       (translate-state-fact state)))

(defun %x64-forget-facts (state)
  (setf (translate-state-fact-reg state) nil
        (translate-state-fact state) nil
        (translate-state-test-reg state) nil
        (translate-state-test-armed state) nil))

(defun %x64-note-fact (state opcode operands)
  "Keep STATE's fact up to date after the instruction OPCODE OPERANDS."
  (let ((a (first operands)) (b (second operands)) (armed (translate-state-test-armed state)))
    (setf (translate-state-test-armed state) nil)
    (cond
      ((or (= opcode +op-obj-tag+) (= opcode +op-obj-subtag+) (= opcode +op-array-len+)
           (= opcode +op-mov+) (= opcode +op-li+))
       ;; writes A and nothing else
       (when (eql a (translate-state-fact-reg state))
         (setf (translate-state-fact-reg state) nil (translate-state-fact state) nil))
       (when (or (eql a (translate-state-test-reg state)) (eql a (translate-state-test-of state)))
         (setf (translate-state-test-reg state) nil))
       (when (and (or (= opcode +op-obj-tag+) (= opcode +op-obj-subtag+)) (not (eql a b)))
         (setf (translate-state-test-reg state) a
               (translate-state-test-of state) b
               (translate-state-test-kind state) (if (= opcode +op-obj-tag+) :tagged :object))))
      ((= opcode +op-cmp-imm+)
       (when (and (translate-state-test-reg state) (eql a (translate-state-test-reg state))
                  (if (eq (translate-state-test-kind state) :tagged)
                      (= (%imm32-signed b) 18)          ; the object tag, 9, as a fixnum
                      (not (zerop (%imm32-signed b))))) ; a subtag: 0 is "no object"
         (setf (translate-state-test-armed state) t)))
      ((= opcode +op-bne+)
       (when armed
         (let ((of (translate-state-test-of state)))
           (unless (and (eql of (translate-state-fact-reg state))
                        (eq (translate-state-fact state) :object))
             (setf (translate-state-fact-reg state) of
                   (translate-state-fact state) (translate-state-test-kind state))))))
      ;; these write no virtual register
      ((or (= opcode +op-beq+) (= opcode +op-blt+) (= opcode +op-bge+)
           (= opcode +op-cmp+) (= opcode +op-test+) (= opcode +op-test-imm+)
           (= opcode +op-push+))
       nil)
      (t (%x64-forget-facts state)))))

(defun translate-instruction (state opcode operands mvm-next-pos)
  "Translate a single MVM instruction into x86-64 code.
   OPCODE is the numeric MVM opcode.
   OPERANDS is the list of decoded operands.
   MVM-NEXT-POS is the bytecode position after this instruction.
   Returns no useful value; side-effects the code-buffer in STATE."
  (let ((buf (translate-state-buf state)))
    (macrolet ((op= (sym) `(= opcode ,sym)))
      (cond
        ;; ============================================
        ;; NOP / BREAK / TRAP
        ;; ============================================
        ((op= +op-nop+)
         (emit-nop buf))

        ((op= +op-break+)
         (emit-int buf 3))            ; INT 3 — debug breakpoint

        ((op= +op-trap+)
         (let ((code (first operands)))
           (cond
             ((frame-enter-code-p code)
              ;; Frame-enter: the param count (and frame size, which the
              ;; prologue already reserved -- see FUNCTION-FRAME-SLOTS).
              ;; Prologue is emitted at function boundaries.
              ;; If > 4 params, copy overflow args from caller's stack
              ;; to local frame slots so stack-load can find them.
              ;;
              ;; JIT FLIP-SAFETY (Class 1): an UNSIZED frame-enter (code < #x100)
              ;; reserves a fixed 128 slots (X64-FRAME-BYTES),
              ;; whereas the interpreter's frame is sized (params+160) per call.
              ;; A function with a large param count (or params + deep locals)
              ;; overruns the fixed native frame: params/locals past slot ~128
              ;; alias caller-stack / red-zone data, so the JIT returns a WRONG
              ;; value (flet.20/labels.20: a 130+-param sum reads adjacent stack
              ;; → e.g. 258 instead of 130).  The compiler's own
              ;; *let-binding-limit* (120) already caps let-depth, but PARAMS
              ;; bypass that check.  Under the runtime JIT (*x64-jit-mode*),
              ;; SIGNAL when the param count leaves no safe body-slot headroom
              ;; so %jit-translate-page falls back to the (correctly-sized)
              ;; interpreter — matching the interpret baseline exactly, with no
              ;; wrong value and no overrun.  Image-build codegen (*x64-jit-mode*
              ;; nil) is unaffected → shipped image stays byte-identical.
              (when (and *x64-jit-mode* (< code #x100) (>= code 120))
                (error "jit-frame-param-overflow"))
              (when (> (frame-enter-nparams code) 4)
                (loop for i from 4 below (frame-enter-nparams code)
                      for src-offset = (+ 16 (* (- i 4) 8))  ; [RBP + 16 + k*8]
                      for dst-offset = (+ +frame-slot-base+ (* i -8))  ; frame slot i
                      do (emit-mov-reg-mem buf 'rax 'rbp src-offset)
                         (emit-mov-mem-reg buf 'rbp 'rax dst-offset))))
             ((< code #x0300)
              ;; Frame-alloc and frame-free: NOP
              ;; Frame slots are pre-allocated in the 352-byte frame.
              nil)
             ((= code #x0300)
              ;; Serial write: V0 (RSI) contains tagged fixnum char code
              (if *x64-linux-mode*
                  (progn
                    ;; Linux: SYS_write(1, &byte, 1)
                    ;; Save regs clobbered by syscall (RCX, R11, plus our args RDI, RSI, RDX)
                    (emit-bytes buf #x56)                  ; push rsi (save V0)
                    (emit-bytes buf #x57)                  ; push rdi
                    (emit-bytes buf #x52)                  ; push rdx
                    ;; Untag char and store on stack
                    (emit-bytes buf #x48 #x8B #x44 #x24 #x10) ; mov rax, [rsp+16] (saved RSI)
                    (emit-bytes buf #x48 #xD1 #xF8)       ; sar rax, 1 (untag)
                    (emit-bytes buf #x88 #x44 #x24 #x10)  ; mov [rsp+16], al (reuse saved RSI slot)
                    ;; SYS_write(fd=1, buf=&byte, len=1)
                    (emit-bytes buf #x48 #xC7 #xC7 #x01 #x00 #x00 #x00) ; mov rdi, 1 (stdout)
                    (emit-bytes buf #x48 #x8D #x74 #x24 #x10) ; lea rsi, [rsp+16]
                    (emit-bytes buf #x48 #xC7 #xC2 #x01 #x00 #x00 #x00) ; mov rdx, 1
                    (emit-bytes buf #x48 #xC7 #xC0 #x01 #x00 #x00 #x00) ; mov rax, 1 (SYS_write)
                    (emit-syscall-saving-rcx-r11 buf)     ; syscall (RCX/R11 preserved)
                    ;; Restore regs
                    (emit-bytes buf #x5A)                  ; pop rdx
                    (emit-bytes buf #x5F)                  ; pop rdi
                    (emit-bytes buf #x5E))                 ; pop rsi
                  (progn
                    ;; Bare metal: OUT to COM1
                    (emit-bytes buf #x89 #xF0)            ; mov eax, esi
                    (emit-bytes buf #xD1 #xF8)            ; sar eax, 1 (untag)
                    (emit-bytes buf #x66 #xBA #xF8 #x03)  ; mov dx, 0x3F8
                    (emit-bytes buf #xEE))))               ; out dx, al
             ((= code #x0301)
              (if *x64-linux-mode*
                  (progn
                    ;; Linux: SYS_read(0, &byte, 1)
                    (emit-bytes buf #x57)                  ; push rdi
                    (emit-bytes buf #x52)                  ; push rdx
                    (emit-bytes buf #x48 #xC7 #xC7 #x00 #x00 #x00 #x00) ; mov rdi, 0 (stdin)
                    (emit-bytes buf #x48 #x8D #x74 #x24 #x10) ; lea rsi, [rsp+16] (temp on stack)
                    (emit-bytes buf #x48 #xC7 #xC2 #x01 #x00 #x00 #x00) ; mov rdx, 1
                    (emit-bytes buf #x48 #xC7 #xC0 #x00 #x00 #x00 #x00) ; mov rax, 0 (SYS_read)
                    (emit-syscall-saving-rcx-r11 buf)     ; syscall (RCX/R11 preserved)
                    (emit-bytes buf #x5A)                  ; pop rdx
                    (emit-bytes buf #x5F)                  ; pop rdi
                    ;; Result byte at [rsp-16] (where we read into, adjusted for pops)
                    (emit-bytes buf #x0F #xB6 #x74 #x24 #xF0) ; movzx esi, byte [rsp-16]
                    (emit-bytes buf #xD1 #xE6))            ; shl esi, 1 (tag)
                  (progn
                    ;; Bare metal: poll COM1 LSR then IN from COM1
                    (emit-bytes buf #x66 #xBA #xFD #x03)  ; mov dx, 0x3FD
                    (emit-bytes buf #xEC)                   ; in al, dx
                    (emit-bytes buf #xA8 #x01)              ; test al, 1
                    (emit-bytes buf #x74 #xF7)              ; jz -9
                    (emit-bytes buf #x66 #xBA #xF8 #x03)  ; mov dx, 0x3F8
                    (emit-bytes buf #xEC)                   ; in al, dx
                    (emit-bytes buf #x0F #xB6 #xF0)       ; movzx esi, al
                    (emit-bytes buf #xD1 #xE6))))
             ((= code #x0302)
              ;; Memory barrier: mfence
              (emit-bytes buf #x0F #xAE #xF0))
             ((= code #x0303)
              ;; STI+HLT: sleep until interrupt
              (if *x64-linux-mode*
                  ;; Linux: NOP (can't HLT in userspace)
                  (emit-bytes buf #x90)
                  (progn
                    (emit-bytes buf #xFB)    ; sti
                    (emit-bytes buf #xF4)))) ; hlt
             ((= code #x0304)
              ;; WFI: PAUSE on x86 (hint to yield CPU in spin-wait loops)
              (emit-bytes buf #xF3 #x90))
             ((= code #x0500)
              ;; SYS_exit: V0 (RSI) = tagged exit code
              (emit-bytes buf #x48 #x89 #xF7)  ; mov rdi, rsi (exit code)
              (emit-bytes buf #x48 #xD1 #xFF)   ; sar rdi, 1 (untag)
              ;; exit_group (231), not exit (60), in the image whose threads run
              ;; Lisp: (SYS-EXIT n) means the PROCESS.  With 60, main ending
              ;; with a worker alive left the process up, a zombie leader and a
              ;; worker parked forever -- and if main was inside a locked
              ;; section, holding the runtime lock the worker then waited on.
              ;; Threads end through the clone stub's own SYS_exit, never here.
              ;; UNCONDITIONAL: it was gated on (X64-STW-P), which the 2026-09-30
              ;; merge made a constant NIL (that protocol went dormant), so every
              ;; image emitted 60 again and an actor program's (uiop:quit) left a
              ;; zombie leader beside its parked scheduler threads, forever.
              ;; exit_group is the right call with or without threads.
              (emit-bytes buf #x48 #xC7 #xC0 #xE7 #x00 #x00 #x00) ; mov rax, 231 (exit_group)
              (emit-x64-syscall buf))       ; syscall
             ((= code #x0502)
              ;; Generic 3-arg Linux syscall
              ;; V0(RSI)=syscall#, V1(RDI)=arg1, V2(R8)=arg2, V3(R9)=arg3
              ;; All tagged fixnums, untagged before syscall
              ;; Result in V0(RSI), tagged
              (emit-bytes buf #x56)              ; push rsi
              (emit-bytes buf #x57)              ; push rdi
              (emit-bytes buf #x52)              ; push rdx
              (emit-bytes buf #x41 #x50)         ; push r8
              (emit-bytes buf #x41 #x51)         ; push r9
              ;; rax = untag V0 (syscall number)
              (emit-bytes buf #x48 #x89 #xF0)   ; mov rax, rsi
              (emit-bytes buf #x48 #xD1 #xF8)   ; sar rax, 1
              ;; rdi = untag V1 (arg1)
              (emit-bytes buf #x48 #xD1 #xFF)   ; sar rdi, 1
              ;; rsi = untag V2 (arg2)
              (emit-bytes buf #x4C #x89 #xC6)   ; mov rsi, r8
              (emit-bytes buf #x48 #xD1 #xFE)   ; sar rsi, 1
              ;; rdx = untag V3 (arg3)
              (emit-bytes buf #x4C #x89 #xCA)   ; mov rdx, r9
              (emit-bytes buf #x48 #xD1 #xFA)   ; sar rdx, 1
              ;; ARGS 4-6 ARE ZERO, not whatever R10/R8/R9 held.  WAIT4 is
              ;; reached through here with three arguments and reads a fourth
              ;; -- RUSAGE -- from R10, which is a live vreg: the kernel wrote a
              ;; 144-byte struct rusage over whatever R10 pointed at.  In the
              ;; ANSI runner's FORK-FILE that was the cell of *WSTATUS-ADDR*
              ;; once the global-cell cache moved register allocation there
              ;; (key overwritten, value 0, SIGSEGV in the parent: 13371 lost).
              (emit-bytes buf #x41 #x52)         ; push r10
              (emit-bytes buf #x45 #x31 #xD2)   ; xor r10d, r10d
              (emit-bytes buf #x45 #x31 #xC0)   ; xor r8d, r8d
              (emit-bytes buf #x45 #x31 #xC9)   ; xor r9d, r9d
              ;; syscall
              (emit-syscall-saving-rcx-r11 buf)     ; syscall (RCX/R11 preserved)
              (emit-bytes buf #x41 #x5A)         ; pop r10
              ;; Tag result → V0 (RSI)
              (emit-bytes buf #x48 #x01 #xC0)   ; add rax, rax
              (emit-bytes buf #x48 #x89 #xC6)   ; mov rsi, rax
              ;; Restore other regs
              (emit-bytes buf #x41 #x59)         ; pop r9
              (emit-bytes buf #x41 #x58)         ; pop r8
              (emit-bytes buf #x5A)              ; pop rdx
              (emit-bytes buf #x5F)              ; pop rdi (restored)
              ;; Don't restore RSI — it has the result
              (emit-bytes buf #x48 #x83 #xC4 #x08)) ; add rsp, 8 (discard saved rsi)
             ((= code #x0503)
              ;; Raw syscall: V0(RSI)=syscall#(TAGGED), V1(RDI)=arg1, V2(R8)=arg2, V3(R9)=arg3
              ;; Syscall number is untagged (SHR 1). Args 1-3 passed as-is (raw).
              ;; Result in V0(RSI), raw (not tagged).
              (emit-bytes buf #x57)              ; push rdi
              (emit-bytes buf #x52)              ; push rdx
              (emit-bytes buf #x41 #x50)         ; push r8
              (emit-bytes buf #x41 #x51)         ; push r9
              ;; rax = untag V0 (syscall number)
              (emit-bytes buf #x48 #x89 #xF0)   ; mov rax, rsi
              (emit-bytes buf #x48 #xD1 #xF8)   ; sar rax, 1
              ;; rdi = V1 (arg1, raw)
              ;; rdi already has V1
              ;; rsi = V2 (arg2, raw)
              (emit-bytes buf #x4C #x89 #xC6)   ; mov rsi, r8
              ;; rdx = V3 (arg3, raw)
              (emit-bytes buf #x4C #x89 #xCA)   ; mov rdx, r9
              ;; Args 4-6 zero (see the #x0502 arm: WAIT4's RUSAGE in R10).
              (emit-bytes buf #x41 #x52)         ; push r10
              (emit-bytes buf #x45 #x31 #xD2)   ; xor r10d, r10d
              (emit-bytes buf #x45 #x31 #xC0)   ; xor r8d, r8d
              (emit-bytes buf #x45 #x31 #xC9)   ; xor r9d, r9d
              ;; syscall
              (emit-syscall-saving-rcx-r11 buf)     ; syscall (RCX/R11 preserved)
              (emit-bytes buf #x41 #x5A)         ; pop r10
              ;; Result → V0 (RSI), raw
              (emit-bytes buf #x48 #x89 #xC6)   ; mov rsi, rax
              ;; Restore
              (emit-bytes buf #x41 #x59)         ; pop r9
              (emit-bytes buf #x41 #x58)         ; pop r8
              (emit-bytes buf #x5A)              ; pop rdx
              (emit-bytes buf #x5F))             ; pop rdi
             ((or (= code #x0507) (= code #x050B))
              ;; Generic 6-arg Linux syscall (compile-syscall6).  Sources are
              ;; V0..V6 = num,a1,a2,a3,a4,a5,a6 (physical rsi,rdi,r8,r9,rbx,
              ;; rcx,rdx), all tagged fixnums.  Marshal into the x86-64 syscall
              ;; ABI (rax=num, rdi=a1, rsi=a2, rdx=a3, r10=a4, r8=a5, r9=a6),
              ;; untag each, syscall, tag result into V0(RSI).  Bytes were
              ;; assembler-verified (gas .intel_syntax).  The a3<->a6 register
              ;; overlap (both need a swap between rdx and r9) is the XCHG.
              ;; Save/restore the V-reg carriers this clobbers (rsi,rdi,r8,r9,
              ;; rdx,r10); rcx(V5)/r11(V8), which SYSCALL itself clobbers,
              ;; are saved by EMIT-SYSCALL-SAVING-RCX-R11; rbx(V4) is only read.
              (emit-bytes buf #x56)                 ; push rsi
              (emit-bytes buf #x57)                 ; push rdi
              (emit-bytes buf #x41 #x50)            ; push r8
              (emit-bytes buf #x41 #x51)            ; push r9
              (emit-bytes buf #x52)                 ; push rdx
              (emit-bytes buf #x41 #x52)            ; push r10
              (emit-bytes buf #x48 #x89 #xF0)       ; mov rax, rsi   (num)
              (emit-bytes buf #x4C #x89 #xC6)       ; mov rsi, r8    (a2)
              (emit-bytes buf #x49 #x89 #xDA)       ; mov r10, rbx   (a4)
              (emit-bytes buf #x49 #x89 #xC8)       ; mov r8, rcx    (a5)
              (emit-bytes buf #x4C #x87 #xCA)       ; xchg r9, rdx   (rdx=a3, r9=a6)
              (emit-bytes buf #x48 #xD1 #xF8)       ; sar rax, 1
              (emit-bytes buf #x48 #xD1 #xFF)       ; sar rdi, 1
              (emit-bytes buf #x48 #xD1 #xFE)       ; sar rsi, 1
              (emit-bytes buf #x48 #xD1 #xFA)       ; sar rdx, 1
              (emit-bytes buf #x49 #xD1 #xFA)       ; sar r10, 1
              (emit-bytes buf #x49 #xD1 #xF8)       ; sar r8, 1
              (emit-bytes buf #x49 #xD1 #xF9)       ; sar r9, 1
              (emit-syscall-saving-rcx-r11 buf)     ; syscall (RCX/R11 preserved)
              (emit-bytes buf #x48 #x01 #xC0)       ; add rax, rax   (tag result)
              (emit-bytes buf #x48 #x89 #xC6)       ; mov rsi, rax   (result → V0)
              (emit-bytes buf #x41 #x5A)            ; pop r10
              (emit-bytes buf #x5A)                 ; pop rdx
              (emit-bytes buf #x41 #x59)            ; pop r9
              (emit-bytes buf #x41 #x58)            ; pop r8
              (emit-bytes buf #x5F)                 ; pop rdi
              (emit-bytes buf #x48 #x83 #xC4 #x08)) ; add rsp, 8 (discard saved rsi; result kept)
             ((= code #x0504)
              ;; %MMAP-SHARED-PAGE: shared-memory anonymous mmap.
              ;; V0(RSI) = size (tagged fixnum, expected page-multiple).
              ;; Result = mmap address, stored in V0(RSI) tagged.
              ;;
              ;; Equivalent to:
              ;;   mmap(NULL, size, PROT_READ|PROT_WRITE,
              ;;        MAP_SHARED|MAP_ANONYMOUS, -1, 0)
              ;; → 6-arg syscall we'd otherwise need syscall6 support for.
              ;; Hard-coded here so parent-child shared memory works over
              ;; the existing syscall3 trap infrastructure.
              (emit-bytes buf #x57)              ; push rdi
              (emit-bytes buf #x52)              ; push rdx
              (emit-bytes buf #x41 #x50)         ; push r8
              (emit-bytes buf #x41 #x51)         ; push r9
              (emit-bytes buf #x41 #x52)         ; push r10
              (emit-bytes buf #x41 #x53)         ; push r11
              ;; rax = 9 (SYS_mmap)
              (emit-bytes buf #xB8 #x09 #x00 #x00 #x00)
              ;; rdi = 0 (addr = NULL)
              (emit-bytes buf #x48 #x31 #xFF)
              ;; rsi = untag(V0) (size)
              (emit-bytes buf #x48 #xD1 #xFE)   ; sar rsi, 1
              ;; rdx = 3 (prot = PROT_READ|PROT_WRITE)
              (emit-bytes buf #xBA #x03 #x00 #x00 #x00)
              ;; r10 = 33 (flags = MAP_SHARED|MAP_ANONYMOUS = 0x01|0x20)
              (emit-bytes buf #x41 #xBA #x21 #x00 #x00 #x00)
              ;; r8 = -1 (fd)
              (emit-bytes buf #x49 #xC7 #xC0 #xFF #xFF #xFF #xFF)
              ;; r9 = 0 (offset)
              (emit-bytes buf #x4D #x31 #xC9)
              ;; syscall
              (emit-syscall-saving-rcx-r11 buf)     ; syscall (RCX/R11 preserved)
              ;; Tag result → V0 (RSI)
              (emit-bytes buf #x48 #x01 #xC0)   ; add rax, rax
              (emit-bytes buf #x48 #x89 #xC6)   ; mov rsi, rax
              ;; Restore
              (emit-bytes buf #x41 #x5B)         ; pop r11
              (emit-bytes buf #x41 #x5A)         ; pop r10
              (emit-bytes buf #x41 #x59)         ; pop r9
              (emit-bytes buf #x41 #x58)         ; pop r8
              (emit-bytes buf #x5A)              ; pop rdx
              (emit-bytes buf #x5F))             ; pop rdi
             ((= code #x0531)
              ;; %MMAP-EXEC-PAGE (arch-neutral JIT trap; was #x0505 which
              ;; collides with the AArch64 fileio/alarm block).
              ;; anonymous PRIVATE mmap with PROT_RWX (=7).
              ;; V0(RSI) = size (tagged fixnum, page multiple).
              ;; Result = mmap address, stored in V0(RSI) tagged.
              ;; The ONE new primitive for the WS4 JIT: a page you can WRITE
              ;; native bytes into AND then EXECUTE.  Identical shape to
              ;; %MMAP-SHARED-PAGE (#x0504) except rdx=7 (RWX) and
              ;; r10=0x22 (MAP_PRIVATE|MAP_ANONYMOUS).
              (emit-bytes buf #x57)              ; push rdi
              (emit-bytes buf #x52)              ; push rdx
              (emit-bytes buf #x41 #x50)         ; push r8
              (emit-bytes buf #x41 #x51)         ; push r9
              (emit-bytes buf #x41 #x52)         ; push r10
              (emit-bytes buf #x41 #x53)         ; push r11
              ;; SAVE-AND-DIE (lib/save-image.lisp): when the boot stub mapped the
              ;; fixed RWX JIT arena, the bump word at 0x10000FB8 holds its base
              ;; (raw) and pages are bump-allocated from it, 16-aligned, so every
              ;; process puts its JIT pages at the same addresses and a snapshot
              ;; carries [arena, bump) verbatim -- the aarch64 arm's shape.  Bump
              ;; word 0 (no arena, or a bare image) is the mmap(NULL) path below.
              (if (not *x64-linux-mode*)
                ;; BARE METAL: no mmap.  Bump-allocate from the fixed RWX region
                ;; [%X64-BARE-JIT-LO, %X64-BARE-JIT-HI) (the UEFI and multiboot stubs
                ;; identity-map RAM with no NX), the bump word at 0x10000FB8 as on the
                ;; hosted arena.  RAM is not zeroed, so a bump word outside the region
                ;; restarts at its base -- aarch64's #x0531 shape.  A page that would
                ;; pass the top returns 0: the JIT then interprets the form.  One CPU:
                ;; a plain store.
                ;; THE TOP ITSELF IS IN RANGE: a page ending exactly at HI leaves the
                ;; bump word = HI, a FULL arena, not garbage.  Taking it for garbage
                ;; (JAE) restarted the bump at LO, and every later page was written
                ;; over live code -- a desk whose saved core filled the arena lost
                ;; its gateway's functions to the next few pages (ILLEGAL-INSTRUCTION
                ;; at their entries, a different failure each boot).
                (let ((have (make-label)) (reset (make-label)) (full (make-label)) (bdone (make-label)))
                  (emit-mov-reg-imm buf 'rdi #x10000FB8)         ; rdi = &bump
                  (emit-mov-reg-mem buf 'rax 'rdi 0)             ; rax = bump
                  (emit-cmp-reg-imm buf 'rax (%x64-bare-jit-lo)) (emit-jcc buf :b reset)
                  (emit-cmp-reg-imm buf 'rax (%x64-bare-jit-hi)) (emit-jcc buf :a reset)
                  (emit-jmp buf have)
                  (emit-label buf reset)
                  (emit-mov-reg-imm buf 'rax (%x64-bare-jit-lo))
                  (emit-label buf have)
                  (emit-mov-reg-reg buf 'rdx 'rsi)               ; rdx = tagged size
                  (emit-bytes buf #x48 #xD1 #xFA)                ; sar rdx, 1
                  (emit-bytes buf #x48 #x83 #xC2 #x0F)           ; add rdx, 15
                  (emit-bytes buf #x48 #x83 #xE2 #xF0)           ; and rdx, -16
                  (emit-add-reg-reg buf 'rdx 'rax)               ; rdx = new bump
                  (emit-cmp-reg-imm buf 'rdx (%x64-bare-jit-hi)) (emit-jcc buf :a full)
                  (emit-mov-mem-reg buf 'rdi 'rdx 0)             ; bump = new
                  (emit-bytes buf #x48 #x8D #x34 #x00)           ; lea rsi, [rax+rax]  (tagged page)
                  (emit-jmp buf bdone)
                  (emit-label buf full)
                  (emit-bytes buf #x31 #xF6)                     ; xor esi, esi: no page
                  (emit-label buf bdone))
              (let ((fallback (make-label)) (done (make-label)))
                (when (and *x64-linux-mode*
                           (not (equal (sb-ext:posix-getenv "MODUS_X64_ARENA_TRAP") "0")))  ; A/B knob
                  (emit-mov-reg-imm buf 'rax #x10000FB8)
                  (emit-mov-reg-mem buf 'rax 'rax 0)             ; rax = bump (raw)
                  (emit-cmp-reg-imm buf 'rax 0)
                  (emit-jcc buf :e fallback)
                  ;; LOCK XADD, not load+store: worker threads JIT too, and two
                  ;; of them bumping at once must not be handed the same page.
                  (emit-mov-reg-reg buf 'rdx 'rsi)               ; rdx = tagged size
                  (emit-bytes buf #x48 #xD1 #xFA)                ; sar rdx, 1
                  (emit-bytes buf #x48 #x83 #xC2 #x0F)           ; add rdx, 15
                  (emit-bytes buf #x48 #x83 #xE2 #xF0)           ; and rdx, -16
                  (emit-bytes buf #xF0 #x48 #x0F #xC1 #x14 #x25) ; lock xadd [abs32], rdx
                  (emit-u32 buf #x10000FB8)                      ;   rdx = old bump
                  (emit-bytes buf #x48 #x8D #x34 #x12)           ; lea rsi, [rdx+rdx]  (tagged page)
                  (emit-jmp buf done))
                (emit-label buf fallback)
                (emit-bytes buf #xB8 #x09 #x00 #x00 #x00) ; mov eax, 9 (SYS_mmap)
                (emit-bytes buf #x48 #x31 #xFF)    ; xor rdi, rdi (addr = NULL)
                (emit-bytes buf #x48 #xD1 #xFE)    ; sar rsi, 1 (untag size)
                (emit-bytes buf #xBA #x07 #x00 #x00 #x00) ; mov edx, 7 (PROT_RWX)
                (emit-bytes buf #x41 #xBA #x22 #x00 #x00 #x00) ; mov r10d, 0x22 (PRIV|ANON)
                (emit-bytes buf #x49 #xC7 #xC0 #xFF #xFF #xFF #xFF) ; mov r8, -1 (fd)
                (emit-bytes buf #x4D #x31 #xC9)    ; xor r9, r9 (offset)
                (emit-syscall-saving-rcx-r11 buf)     ; syscall (RCX/R11 preserved)
                (emit-bytes buf #x48 #x01 #xC0)    ; add rax, rax (tag result)
                (emit-bytes buf #x48 #x89 #xC6)    ; mov rsi, rax → V0
                (emit-label buf done)))
              (emit-bytes buf #x41 #x5B)         ; pop r11
              (emit-bytes buf #x41 #x5A)         ; pop r10
              (emit-bytes buf #x41 #x59)         ; pop r9
              (emit-bytes buf #x41 #x58)         ; pop r8
              (emit-bytes buf #x5A)              ; pop rdx
              (emit-bytes buf #x5F))             ; pop rdi
             ((= code #x0540)
              ;; %SPAWN-THREAD — clone(2) A NATIVE OS THREAD.
              ;;   V0(RSI) = entry address (tagged fixnum, raw byte address of a
              ;;             ZERO-ARGUMENT native function)
              ;;   V1(RDI) = stack TOP (tagged; the thread's stack grows down
              ;;             from here, and it must be 16-byte aligned)
              ;;   V2(R8)  = tid-word address (tagged; 4 bytes)
              ;; Result in V0(RSI): the child TID, tagged, in the PARENT.
              ;;
              ;; WHY THIS IS A STUB AND NOT `(syscall6 56 …)'.  clone returns
              ;; TWICE.  The child resumes at the instruction after SYSCALL with
              ;; RAX=0 and RSP pointing at the NEW stack — but with every other
              ;; register, RBP included, still holding the PARENT's values.  The
              ;; compiler addresses let-bound locals as RBP-relative frame slots
              ;; (+FRAME-SLOT-BASE+), so the moment the child executes one more
              ;; line of compiled Lisp it reads and WRITES the parent's live
              ;; frame from a second thread.  Returning through the caller's
              ;; frame is worse still: the RET would pop a return address off a
              ;; stack that has none.  So the fork in control flow has to happen
              ;; HERE, in the instruction stream, before any compiled code runs:
              ;; the child never returns from the trap at all — it zeroes RBP,
              ;; CALLs the entry function on its own stack, and when that
              ;; returns issues SYS_exit.
              ;;
              ;; SYS_exit (60) AND NOT SYS_exit_group (231): 60 terminates the
              ;; CALLING THREAD; 231 would take the whole process down with it.
              ;;
              ;; FLAGS = 0x350F00, plus CLONE_SETTLS when there is a base to set:
              ;;   CLONE_VM 0x100 | CLONE_FS 0x200 | CLONE_FILES 0x400 |
              ;;   CLONE_SIGHAND 0x800 | CLONE_THREAD 0x10000 |
              ;;   CLONE_SYSVSEM 0x40000 | CLONE_PARENT_SETTID 0x100000 |
              ;;   CLONE_CHILD_CLEARTID 0x200000
              ;; CLONE_THREAD is what makes this a THREAD (same thread group,
              ;; own TID) rather than a process; it requires CLONE_SIGHAND,
              ;; which requires CLONE_VM.  The two TID flags are the join
              ;; mechanism: the kernel writes the TID into the word on the way
              ;; in and ZEROES it on the way out, so a caller can observe
              ;; "thread has actually exited" without a futex.
              ;;
              ;; CLONE_SETTLS (0x80000) IS NOT IN THE CONSTANT.  On x86-64 the
              ;; tls argument sets the FS base, the per-thread window's.  The
              ;; flag is ORed in below when the spawner left the child a base
              ;; at +STW-CLONE-TLS-ADDR+; with that word 0 the child inherits
              ;; its parent's.  In the constant (0x3D0F00) it set FS to 0
              ;; instead: the main thread's window, whoever the parent was
              ;; (test/clone-tls.lisp).  The per-CPU storage is GS
              ;; (`GS:[disp32]' for PERCPU-REF/-SET), which no clone flag sets:
              ;; it is inherited until the new thread sets its own with
              ;; arch_prctl.
              ;;
              ;; RBX CARRIES THE ENTRY ACROSS THE SYSCALL because RCX and R11
              ;; are destroyed by SYSCALL itself (return RIP / RFLAGS), and the
              ;; child cannot pop anything — it is on a fresh stack.  RBX is
              ;; V4, so the parent path restores it; the child path never needs
              ;; to, because it never returns.
              (emit-bytes buf #x56)                 ; push rsi   (V0)
              (emit-bytes buf #x57)                 ; push rdi   (V1)
              (emit-bytes buf #x41 #x50)            ; push r8    (V2)
              (emit-bytes buf #x41 #x51)            ; push r9    (V3)
              (emit-bytes buf #x52)                 ; push rdx   (V6)
              (emit-bytes buf #x41 #x52)            ; push r10   (V7)
              (emit-bytes buf #x53)                 ; push rbx   (V4)
              (emit-bytes buf #x55)                 ; push rbp
              (emit-bytes buf #x48 #x89 #xF3)       ; mov rbx, rsi
              (emit-bytes buf #x48 #xD1 #xFB)       ; sar rbx, 1   (raw entry)
              (emit-bytes buf #x48 #x89 #xFE)       ; mov rsi, rdi
              (emit-bytes buf #x48 #xD1 #xFE)       ; sar rsi, 1   (child stack top)
              (emit-bytes buf #x4C #x89 #xC2)       ; mov rdx, r8
              (emit-bytes buf #x48 #xD1 #xFA)       ; sar rdx, 1   (parent_tidptr)
              (emit-bytes buf #x49 #x89 #xD2)       ; mov r10, rdx (child_tidptr)
              (emit-bytes buf #xBF)                 ; mov edi, imm32 (flags)
              (emit-u32 buf #x00350F00)
              ;; *X64-STW* (macos-hosting's protocol, the live one) as well as
              ;; the dormant X64-STW-P: under it too the spawner leaves the
              ;; child's base here, and a child cloned without CLONE_SETTLS ran
              ;; its trampoline's first calls on the SPAWNER's window -- their
              ;; argument counts landed in the spawner's nargs slot between its
              ;; store and its callee's read (the image-wide arity check, which
              ;; reads every count, found it).  The variable is defined further
              ;; down this file, hence SYMBOL-VALUE.
              (if (or (x64-stw-p) (and (boundp '*x64-stw*) (symbol-value '*x64-stw*)))
                  ;; HOSTED THREADED: the child is born with ITS OWN window.
                  ;; The spawner leaves the child's FS base in +STW-CLONE-TLS+
                  ;; (net/hosted-sync.lisp); non-zero => CLONE_SETTLS with it,
                  ;; so no instruction of the child ever runs on the spawner's
                  ;; multiple values, nargs, handler frames or safepoint words.
                  (progn
                    (emit-bytes buf #x4C #x8B #x04 #x25) (emit-abs32 buf +stw-clone-tls-addr+) ; mov r8, [tls]
                    (emit-bytes buf #x4D #x85 #xC0)       ; test r8, r8
                    (emit-bytes buf #x74 #x06)            ; jz +6
                    (emit-bytes buf #x81 #xCF #x00 #x00 #x08 #x00)) ; or edi, CLONE_SETTLS
                  (emit-bytes buf #x45 #x31 #xC0))      ; xor r8d, r8d  (tls: unused)
              (emit-bytes buf #xB8 #x38 #x00 #x00 #x00) ; mov eax, 56 (SYS_clone)
              (emit-x64-syscall buf)            ; syscall
              (emit-bytes buf #x48 #x85 #xC0)       ; test rax, rax
              (let ((child (make-label))
                    (done (make-label)))
                (emit-jcc buf :e child)
                ;; ---- PARENT: rax = child TID (or -errno) ----
                (emit-bytes buf #x48 #x01 #xC0)     ; add rax, rax  (tag)
                (emit-bytes buf #x48 #x89 #xC6)     ; mov rsi, rax  (→ V0)
                (emit-bytes buf #x5D)               ; pop rbp
                (emit-bytes buf #x5B)               ; pop rbx
                (emit-bytes buf #x41 #x5A)          ; pop r10
                (emit-bytes buf #x5A)               ; pop rdx
                (emit-bytes buf #x41 #x59)          ; pop r9
                (emit-bytes buf #x41 #x58)          ; pop r8
                (emit-bytes buf #x5F)               ; pop rdi
                (emit-bytes buf #x48 #x83 #xC4 #x08); add rsp, 8 (drop saved rsi)
                (emit-jmp buf done)
                ;; ---- CHILD: rsp = its own stack top, rbx = raw entry ----
                (emit-label buf child)
                (emit-bytes buf #x31 #xED)          ; xor ebp, ebp
                (emit-bytes buf #xFF #xD3)          ; call rbx
                (emit-bytes buf #x31 #xFF)          ; xor edi, edi  (status 0)
                (emit-bytes buf #xB8 #x3C #x00 #x00 #x00) ; mov eax, 60 (SYS_exit)
                (emit-x64-syscall buf)          ; syscall
                (emit-bytes buf #x0F #x0B)          ; ud2 — unreachable
                (emit-label buf done)))
             ((= code #x0544)
              ;; %GC-COLLECT-NOW — enter the collector with no allocation to
              ;; follow (the caller set the limit to the pointer), so the
              ;; trampoline collects the ACTIVE region.  NIL in V0.
              (let ((gc-lbl (translate-state-gc-label state)))
                (when gc-lbl (emit-call buf gc-lbl)))
              (emit-mov-reg-reg buf 'rsi 'r15))
             ((= code #x0542)
              ;; %GC-SAFE-ENTER — stop-the-world safe region (EMIT-X64-GC-SAFE-TRAP).
              (if *x64-stw*
                  (emit-x64-gc-safe-trap buf t)
                  (emit-mov-reg-reg buf 'rsi 'r15)))
             ((= code #x0543)
              ;; %GC-SAFE-LEAVE.
              (if *x64-stw*
                  (emit-x64-gc-safe-trap buf nil)
                  (emit-mov-reg-reg buf 'rsi 'r15)))
             ((= code #x0533)
              ;; %JIT-ICACHE-FLUSH: no-op on x86-64 (coherent I-cache — writes
              ;; to an exec page are visible to fetch without maintenance).
              ;; AArch64 does the DC CVAU / IC IVAU loop here instead.
              (emit-bytes buf #x90))            ; nop
             ((= code #x0534)
              ;; %JIT-FREE-PAGE: NO-OP on x86-64.  The transient-page reclaim is
              ;; runtime-gated to *jit-target-arch* :aarch64, so this trap is
              ;; emitted (mvm-eval is shared) but NEVER executed on x64 — keeping
              ;; x64 byte-identical / differential=2.  aarch64 munmaps the page.
              (emit-bytes buf #x90))            ; nop
             ((= code #x0532)
              ;; %JIT-CALL (arch-neutral; was #x0506).
              ;; call a JIT'd native function whose entry address is
              ;; in V0(RSI) as a TAGGED fixnum (the Lisp integer of the byte
              ;; address, so its native word = addr<<1).  Untag (SAR 1) to get
              ;; the raw address, then indirect-CALL it.  The callee sets up its
              ;; own rbp frame, saves/restores rbx via [rbp-8], and returns its
              ;; value in RAX (see +op-ret+).  RAX already IS the VR the caller
              ;; reads next.
              (emit-bytes buf #x48 #xD1 #xFE)    ; sar rsi, 1 (untag address)
              (emit-bytes buf #xFF #xD6))        ; call rsi
             ((= code #x0320)
              ;; SETUP-IRQ: PIC remap + PIT timer + IDT + ISR for HLT-based io-delay
              (if *x64-linux-mode*
                  ;; Linux: NOP (no PIC/PIT access in userspace)
                  (emit-bytes buf #x90)
                  (progn
              ;; Clobbers RAX, RCX, RDX, RDI — save/restore around
              (emit-bytes buf #x51)  ; push rcx
              (emit-bytes buf #x52)  ; push rdx
              (emit-bytes buf #x57)  ; push rdi
              ;; --- PIC remap: master IRQ0→0x20, slave IRQ8→0x28 ---
              ;; ICW1: init + ICW4 needed
              (emit-bytes buf #xB0 #x11 #x66 #xBA #x20 #x00 #xEE)  ; mov al,0x11; mov dx,0x20; out dx,al
              (emit-bytes buf #xB0 #x11 #x66 #xBA #xA0 #x00 #xEE)  ; slave ICW1
              ;; ICW2: vector offsets
              (emit-bytes buf #xB0 #x20 #x66 #xBA #x21 #x00 #xEE)  ; master→0x20
              (emit-bytes buf #xB0 #x28 #x66 #xBA #xA1 #x00 #xEE)  ; slave→0x28
              ;; ICW3: wiring
              (emit-bytes buf #xB0 #x04 #x66 #xBA #x21 #x00 #xEE)  ; master: slave on IRQ2
              (emit-bytes buf #xB0 #x02 #x66 #xBA #xA1 #x00 #xEE)  ; slave: cascade
              ;; ICW4: 8086 mode
              (emit-bytes buf #xB0 #x01 #x66 #xBA #x21 #x00 #xEE)
              (emit-bytes buf #xB0 #x01 #x66 #xBA #xA1 #x00 #xEE)
              ;; Mask: unmask only IRQ0 (PIT) on master, mask all on slave
              ;; IRQ2 (cascade) masked too — prevents spurious slave IRQ 0x2F triple fault
              (emit-bytes buf #xB0 #xFE #x66 #xBA #x21 #x00 #xEE)  ; master: 0xFE = ~IRQ0 only
              (emit-bytes buf #xB0 #xFF #x66 #xBA #xA1 #x00 #xEE)  ; slave: 0xFF = all masked
              ;; --- PIT channel 0: ~1000Hz (divisor 1193 = 0x04A9) ---
              (emit-bytes buf #xB0 #x34 #x66 #xBA #x43 #x00 #xEE)  ; mode 2, lobyte/hibyte
              (emit-bytes buf #xB0 #xA9 #x66 #xBA #x40 #x00 #xEE)  ; divisor low
              (emit-bytes buf #xB0 #x04 #x66 #xBA #x40 #x00 #xEE)  ; divisor high
              ;; --- Zero IDT area (768 bytes = 96 qwords at 0x4F0000) ---
              (emit-bytes buf #x48 #xBF) (emit-u32 buf #x4F0000) (emit-u32 buf 0)  ; mov rdi, 0x4F0000
              (emit-bytes buf #x48 #x31 #xC0)  ; xor rax, rax
              (emit-bytes buf #x48 #xB9) (emit-u32 buf 96) (emit-u32 buf 0)  ; mov rcx, 96
              (emit-bytes buf #xF3 #x48 #xAB)  ; rep stosq
              ;; --- Write IDT entry 0x20 at 0x4F0200 ---
              ;; ISR at 0x4F0800: offset_lo=0x0800, selector=0x10, type=0x8E
              (emit-bytes buf #x48 #xBF) (emit-u32 buf #x4F0200) (emit-u32 buf 0)  ; mov rdi, 0x4F0200
              (emit-bytes buf #xC7 #x07) (emit-u32 buf #x00100800)  ; [rdi] = selector<<16|offset_lo
              (emit-bytes buf #xC7 #x47 #x04) (emit-u32 buf #x004F8E00)  ; [rdi+4] = offset_mid<<16|type
              (emit-bytes buf #xC7 #x47 #x08) (emit-u32 buf 0)  ; [rdi+8] = offset_hi
              (emit-bytes buf #xC7 #x47 #x0C) (emit-u32 buf 0)  ; [rdi+12] = reserved
              ;; --- Write IDT entry 0x2B at 0x4F0000 + 0x2B*16 = 0x4F02B0 ---
              ;; E1000 IRQ 11 → vector 0x2B, ISR at 0x4F0810
              (emit-bytes buf #x48 #xBF) (emit-u32 buf #x4F02B0) (emit-u32 buf 0)  ; mov rdi, 0x4F02B0
              (emit-bytes buf #xC7 #x07) (emit-u32 buf #x00100810)  ; [rdi] = selector<<16|offset_lo
              (emit-bytes buf #xC7 #x47 #x04) (emit-u32 buf #x004F8E00)  ; [rdi+4] = offset_mid<<16|type
              (emit-bytes buf #xC7 #x47 #x08) (emit-u32 buf 0)  ; [rdi+8] = offset_hi
              (emit-bytes buf #xC7 #x47 #x0C) (emit-u32 buf 0)  ; [rdi+12] = reserved
              ;; --- Write PIT ISR at 0x4F0800 (8 bytes) ---
              ;; push rax; mov al,0x20; out 0x20,al; pop rax; iretq
              (emit-bytes buf #x48 #xBF) (emit-u32 buf #x4F0800) (emit-u32 buf 0)  ; mov rdi, 0x4F0800
              (emit-bytes buf #xC7 #x07) (emit-u32 buf #xE620B050)  ; ISR bytes 0-3
              (emit-bytes buf #xC7 #x47 #x04) (emit-u32 buf #xCF485820)  ; ISR bytes 4-7
              ;; --- Write E1000 ISR at 0x4F0810 (10 bytes) ---
              ;; Slave IRQ EOI: send 0x20 to slave PIC (0xA0) then master PIC (0x20)
              ;; Byte sequence: 50 B0 20 E6 A0 E6 20 58 48 CF
              ;; push rax; mov al,0x20; out 0xA0,al; out 0x20,al; pop rax; iretq
              (emit-bytes buf #x48 #xBF) (emit-u32 buf #x4F0810) (emit-u32 buf 0)  ; mov rdi, 0x4F0810
              ;; LE dwords: [50 B0 20 E6]=0xE620B050, [A0 E6 20 58]=0x5820E6A0, [48 CF xx xx]
              (emit-bytes buf #xC7 #x07) (emit-u32 buf #xE620B050)  ; bytes 0-3
              (emit-bytes buf #xC7 #x47 #x04) (emit-u32 buf #x5820E6A0)  ; bytes 4-7
              ;; bytes 8-9: 48 CF (REX prefix + iretq)
              (emit-bytes buf #x66 #xC7 #x47 #x08) (emit-u16 buf #xCF48)  ; mov word [rdi+8], 0xCF48
              ;; --- LIDT ---
              (emit-bytes buf #x48 #x83 #xEC #x10)  ; sub rsp, 16
              (emit-bytes buf #x66 #xC7 #x04 #x24 #xFF #x02)  ; mov word [rsp], 767
              (emit-bytes buf #xC7 #x44 #x24 #x02) (emit-u32 buf #x4F0000)  ; [rsp+2] = base low
              (emit-bytes buf #xC7 #x44 #x24 #x06) (emit-u32 buf 0)  ; [rsp+6] = base high
              (emit-bytes buf #x0F #x01 #x1C #x24)  ; lidt [rsp]
              (emit-bytes buf #x48 #x83 #xC4 #x10)  ; add rsp, 16
              (emit-bytes buf #x5F)  ; pop rdi
              (emit-bytes buf #x5A)  ; pop rdx
              (emit-bytes buf #x59)))) ; pop rcx — end of progn for bare-metal #x0320
             ((= code #x0321)
              ;; TIMER-REARM: NOP on x64 (only meaningful on AArch64 virt)
              nil)
             ((= code #x0310)
              ;; RDTSC: Read timestamp counter, return 64-bit result in RAX
              ;; Combine EDX:EAX into full 64-bit value
              ;;
              ;; RCX AND RDX ARE SAVED: RDTSCP writes ECX (TSC_AUX) and EDX, and
              ;; RCX/RDX are the homes of V5/V6.  The arm used to clobber both,
              ;; unnoticed while only straight-line timing code called it; once
              ;; the interpreter's own #x0310 became this native read, a
              ;; runtime (rdtsc) wrecked the interpreter's live registers.
              (emit-bytes buf #x51)            ; push rcx
              (emit-bytes buf #x52)            ; push rdx
              ;; Hosted: RDTSCP (waits for earlier instructions).  Bare metal:
              ;; plain RDTSC -- RDTSCP is not on every x86-64 (QEMU's default
              ;; qemu64 lacks it: #UD), and nothing on bare metal executed this
              ;; arm until the SSH server's waits became TSC-timed.
              (if *x64-linux-mode*
                  (emit-bytes buf #x0F #x01 #xF9)  ; RDTSCP
                  (emit-bytes buf #x0F #x31))      ; RDTSC
              ;; rax = edx:eax  (both 32-bit writes zero-extend)
              (emit-bytes buf #x48 #xC1 #xE2 #x20)   ; shl rdx, 32
              (emit-bytes buf #x48 #x09 #xD0)        ; or rax, rdx
              ;; shl rax, 1 — tag as a fixnum.  A value register holds a TAGGED
              ;; word; a raw counter with its low bit set carries the cons tag
              ;; (0x1), i.e. a wild pointer, on half of all reads.
              (emit-bytes buf #x48 #xD1 #xE0)
              (emit-bytes buf #x5A)            ; pop rdx
              (emit-bytes buf #x59))           ; pop rcx
             ((and (= code #x0311) *x64-linux-mode*)
              ;; CNTFRQ, hosted: x86 has no architectural "counter Hz" register
              ;; (CPUID leaf 0x15 is often 0, and always so under qemu), so the
              ;; TSC's rate is MEASURED, once, and cached TAGGED at #x10000CB8:
              ;; TSC read, clock_gettime(MONOTONIC), a 10 ms nanosleep, both
              ;; read again; Hz = ticks * 1e9 / elapsed-ns.  The elapsed time
              ;; is measured, so an interrupted sleep still calibrates (just
              ;; less precisely).  It used to answer 0 -- "unknown" -- so no x64
              ;; tick count (GC pause stats, trace timing) could become time.
              ;; Every register it touches but RAX (the result, VR) is saved.
              (let ((done (make-label)))
                (emit-bytes buf #x48 #x8B #x04 #x25) (emit-u32 buf #x10000CB8) ; mov rax,[CB8]
                (emit-bytes buf #x48 #x85 #xC0)                    ; test rax, rax
                (emit-jcc buf :ne done)
                (emit-bytes buf #x51 #x52 #x56 #x57)               ; push rcx rdx rsi rdi
                (emit-bytes buf #x41 #x50 #x41 #x51 #x41 #x52 #x41 #x53) ; push r8-r11
                (emit-bytes buf #x48 #x83 #xEC #x20)               ; sub rsp, 32
                ;; t0 -> r8
                (emit-bytes buf #x0F #x01 #xF9)                    ; rdtscp
                (emit-bytes buf #x48 #xC1 #xE2 #x20 #x48 #x09 #xD0) ; rax = edx:eax
                (emit-bytes buf #x49 #x89 #xC0)                    ; mov r8, rax
                ;; ts0 at [rsp]
                (emit-bytes buf #xB8 #xE4 #x00 #x00 #x00)          ; eax = clock_gettime
                (emit-bytes buf #xBF #x01 #x00 #x00 #x00)          ; edi = MONOTONIC
                (emit-bytes buf #x48 #x89 #xE6)                    ; rsi = rsp
                (emit-x64-syscall buf)                         ; syscall
                ;; nanosleep({0, 10 ms}) with the request at [rsp+16]
                (emit-bytes buf #x48 #xC7 #x44 #x24 #x10) (emit-u32 buf 0)
                (emit-bytes buf #x48 #xC7 #x44 #x24 #x18) (emit-u32 buf 10000000)
                (emit-bytes buf #xB8 #x23 #x00 #x00 #x00)          ; eax = nanosleep
                (emit-bytes buf #x48 #x8D #x7C #x24 #x10)          ; rdi = rsp+16
                (emit-bytes buf #x31 #xF6)                         ; rsi = NULL
                (emit-x64-syscall buf)
                ;; ts1 at [rsp+16]
                (emit-bytes buf #xB8 #xE4 #x00 #x00 #x00)
                (emit-bytes buf #xBF #x01 #x00 #x00 #x00)
                (emit-bytes buf #x48 #x8D #x74 #x24 #x10)          ; rsi = rsp+16
                (emit-x64-syscall buf)
                ;; ticks -> r9
                (emit-bytes buf #x0F #x01 #xF9)
                (emit-bytes buf #x48 #xC1 #xE2 #x20 #x48 #x09 #xD0)
                (emit-bytes buf #x4C #x29 #xC0)                    ; sub rax, r8
                (emit-bytes buf #x49 #x89 #xC1)                    ; mov r9, rax
                ;; ns -> r10 = (s1-s0)*1e9 + n1 - n0
                (emit-bytes buf #x48 #x8B #x44 #x24 #x10)          ; rax = s1
                (emit-bytes buf #x48 #x2B #x04 #x24)               ; - s0
                (emit-bytes buf #x48 #x69 #xC0) (emit-u32 buf 1000000000) ; * 1e9
                (emit-bytes buf #x48 #x03 #x44 #x24 #x18)          ; + n1
                (emit-bytes buf #x48 #x2B #x44 #x24 #x08)          ; - n0
                (emit-bytes buf #x49 #x89 #xC2)                    ; mov r10, rax
                ;; Hz = ticks * 1e9 / ns  (128-bit product, so no overflow)
                (emit-bytes buf #x4C #x89 #xC8)                    ; rax = r9
                (emit-bytes buf #xB9) (emit-u32 buf 1000000000)    ; ecx = 1e9
                (emit-bytes buf #x48 #xF7 #xE1)                    ; mul rcx
                (emit-bytes buf #x49 #xF7 #xF2)                    ; div r10
                (emit-bytes buf #x48 #xD1 #xE0)                    ; tag
                (emit-bytes buf #x48 #x89 #x04 #x25) (emit-u32 buf #x10000CB8) ; cache
                (emit-bytes buf #x48 #x83 #xC4 #x20)               ; add rsp, 32
                (emit-bytes buf #x41 #x5B #x41 #x5A #x41 #x59 #x41 #x58) ; pop r11-r8
                (emit-bytes buf #x5F #x5E #x5A #x59)               ; pop rdi rsi rdx rcx
                (emit-label buf done)))
             ((= code #x0311)
              ;; CNTFRQ, bare metal: no clock to calibrate against yet, so
              ;; frequency-unknown (tagged 0), which callers handle.
              ;; xor eax, eax
              (emit-bytes buf #x31 #xC0))
             ((= code #x0510)
              (let ((skiparm-label (make-label)))
              ;; SETJMP: Save RSP, RBP, and return address to fixed memory.
              ;; On first call, returns NIL (#xDEAD0001) in RAX.
              ;; On longjmp, execution resumes here with RAX = T (#xDEAD1009).
              ;;
              ;; Fixed addresses (in Linux heap reserved area):
              ;;   0x10000180: saved RSP
              ;;   0x10000188: saved RBP
              ;;   0x10000190: saved return address (IP after this sequence)
              ;;
              ;; CRITICAL: must NOT overlap +closure-env-addr+ (0x10000140) —
              ;; every closure call writes env there, so sharing the address
              ;; with saved-RSP silently nuked handler-case state whenever the
              ;; body made a closure call. The cascade of FAIL lines in
              ;; per-test fork output was the signal handler longjmping with
              ;; a stale env-pointer masquerading as a saved RSP.
              ;;
              ;; We use LEA + RIP-relative to get the return address.
              ;; Layout:
              ;;   call __handler_push ; push outer state to stack at 0x10000408
              ;;   lea rcx, [rip+N]    ; address of "return point" after the jmp
              ;;   mov [addr], rsp     ; save RSP
              ;;   mov [addr+8], rbp   ; save RBP
              ;;   mov [addr+16], rcx  ; save return IP
              ;;   mov rax, NIL        ; first-time return value
              ;;   jmp +5              ; skip longjmp-return block
              ;;   (longjmp return point — RAX already has T from longjmp)
              ;;
              ;; First, save the OUTER handler state to the per-fork stack.
              ;; CLEAR-HANDLER (and longjmp/sigsegv) pop it back, so nested
              ;; handler-cases don't tear down the parent's setjmp frame.
              ;;
              ;; BARE-METAL: bracket the whole transition (push + arm) with
              ;; the in-transition flag at [0x10000D28].  The PIT deadline
              ;; ISR DEFERS its longjmp while the flag is set — otherwise a
              ;; deadline expiring mid-arm longjmps through a HALF-WRITTEN
              ;; [0x10000180] frame (new RSP, stale IP).
              ;; RCX, R10 and R11 are V5, V7 and V8: live temporaries the
              ;; compiler keeps across a TRAP.  This block uses RCX and
              ;; __handler_push uses R10/R11, so save all three here and
              ;; restore them AFTER the resume point (below), where both the
              ;; first return and every longjmp return pass -- the frame's RSP
              ;; includes the three words, so the pops rebalance either way.
              ;; A (catch ...) whose value lived in R10 came back as the
              ;; handler-stack depth: (let ((it (catch 'zz nil))) it) => 1
              ;; inside a nested LOOP (upstream <.8-10, <=.8-9, >.8, >=.8).
              (emit-bytes buf #x51)                  ; push rcx
              (emit-bytes buf #x41 #x52)             ; push r10
              (emit-bytes buf #x41 #x53)             ; push r11
              (unless *x64-linux-mode*
                (emit-bytes buf #x48 #xC7 #x04 #x25) ; mov qword [imm32], 1
                (emit-u32 buf #x10000D28)
                (emit-u32 buf 1))
              (emit-call buf (translate-state-handler-push-label state))
              ;; __handler_push always stores the frame or does not return:
              ;; an overflowing push is LOUD (emit-hstack-overflow), never the
              ;; old BALANCED-CAP "transparent no-op" that returned r11=1 here
              ;; and silently dropped the frame -- and with it every cleanup
              ;; and CATCH nested past the cap.  So nothing is tested here.
              ;; Save RSP to 0x10000180
              ;; Use movabs with RCX as temp (address > 0x7FFFFFFF, can't use disp32)
              ;; mov rcx, 0x10000180  (immediate — the ACCESSES below carry
              ;; the per-thread override, the address literal does not)
              (emit-bytes buf #x48 #xB9)
              (emit-u32 buf #x10000180) (emit-u32 buf 0)
              ;; mov [rcx], rsp
              (emit-tls-prefix buf) (emit-bytes buf #x48 #x89 #x21)
              ;; mov [rcx+8], rbp
              (emit-tls-prefix buf) (emit-bytes buf #x48 #x89 #x69 #x08)
              ;; mov [rcx+24], rbx  — save callee-saved RBX (V4) at slot 0x198.
              ;; The compiler caches values (e.g. let-bound cons-list cursors)
              ;; in V4 across function calls, relying on callees to preserve
              ;; it.  But a longjmp INTERRUPTS a mid-flight callee whose
              ;; epilogue may not have completed the RBX restore — RBX then
              ;; holds the callee's local value, not the setjmp-time value
              ;; the compiler tracks.  Saving RBX here and restoring in all
              ;; three longjmp paths (TRAP #x0511, #PF handler at 0x4F0820,
              ;; deadline-IRQ ISR at 0x4F0900) keeps RBX consistent.
              (emit-tls-prefix buf) (emit-bytes buf #x48 #x89 #x59 #x18)
              ;; Save the address of the FIRST instruction after this trap block
              ;; into [rcx+16].  After lea (7 bytes), we still have:
              ;;   mov [rcx+16], rax     (4 bytes)
              ;;   movabs rax, NIL       (10 bytes)
              ;; plus the new mov [rcx+24], rbx (4 bytes; emitted ABOVE so
              ;; not in the post-lea distance).
              ;; = 14 bytes between end-of-LEA and end-of-trap-block (Linux).
              ;; BARE-METAL adds the 12-byte in-transition flag clear between
              ;; mov [rcx+16],rax and the movabs: distance = 4+12+10 = 26.
              ;; lea rax, [rip+N] lands rax at the byte AFTER the trap.
              ;; THE DISTANCE IS COUNTED, NOT ASSUMED: the FS override on the
              ;; `mov [rcx+16], rax' below is one more byte between the end of
              ;; this LEA and the end of the trap block, so the displacement
              ;; is 15 rather than 14 when the per-thread window is on.  Get
              ;; this wrong and SETJMP records a resume point one byte off.
              ;; Windows: the store is the TLS-slot sequence (X64-TLS-INSN-LENGTH).
              ;; BARE METAL COUNTS IT TOO: a MODUS_X64_THREADS image has the
              ;; window, and a fixed 26 there resumed every longjmp inside the
              ;; movabs's last byte -- `00 41 5B' decodes as a stray byte store
              ;; that swallows POP R11, so the stack came back one word off and
              ;; the arguments a call had pushed before the CATCH were garbage:
              ;; (list a (catch 'x (throw 'x 7))) => (#<FUNCTION> 7).
              (emit-bytes buf #x48 #x8D #x05
                          (+ (x64-tls-insn-length '(#x48 #x89 #x41 #x10))
                             (if *x64-linux-mode* 10 (+ 12 10)))
                          #x00 #x00 #x00)            ; lea rax, [rip+14/15/26/27]
              ;; mov [rcx+16], rax  — save return IP
              (emit-tls-prefix buf) (emit-bytes buf #x48 #x89 #x41 #x10)
              (if *x64-linux-mode*
                  ;; Linux: capped setjmp lands here (arm skipped) and falls
                  ;; into the NIL first-time return.  The label is zero bytes,
                  ;; so the lea rax,[rip+0x0E] resume distance is unchanged.
                  (emit-label buf skiparm-label)
                  (progn
                    ;; capped setjmp lands here (arm skipped); both paths
                    ;; clear the in-transition flag.
                    (emit-label buf skiparm-label)
                    (emit-bytes buf #x48 #xC7 #x04 #x25) ; mov qword [imm32], 0
                    (emit-u32 buf #x10000D28)
                    (emit-u32 buf 0)))
              ;; mov rax, NIL (#xDEAD0001) — first-time return.
              ;; On longjmp, execution jumps just past this and RAX holds T
              ;; (set by LONGJMP trap), so the value going into VR is T.
              (emit-bytes buf #x48 #xB8)
              (emit-u32 buf #xDEAD0001) (emit-u32 buf 0)
              ;; THE RESUME POINT: restore the temporaries saved above.
              (emit-bytes buf #x41 #x5B)             ; pop r11
              (emit-bytes buf #x41 #x5A)             ; pop r10
              (emit-bytes buf #x59)))                ; pop rcx
             ((= code #x0511)
              ;; LONGJMP: Restore RSP/RBP/IP from [#x10000180], then pop
              ;; the per-fork handler stack so the OUTER handler frame
              ;; becomes active. Sets RAX = T (#xDEAD1009) so setjmp
              ;; "returns" non-nil.  Body shared with the bare-metal
              ;; safepoint-deadline stub — see emit-longjmp-body.
              (emit-longjmp-body buf (translate-state-handler-pop-label state)))
             ((= code #x0512)
              ;; CLEAR-HANDLER: Pop outer handler state back into
              ;; [#x10000180/+8/+16]. If the per-fork handler stack is
              ;; empty, the helper writes 0 to [#x10000180] (legacy
              ;; "no handler" sentinel that the SIGSEGV stub checks).
              ;; __handler_pop preserves RAX (see emit-handler-helpers)
              ;; so (handler-case body) bodies that return in RAX aren't
              ;; clobbered by the pop.
              ;; BARE-METAL: bracket with the in-transition flag so the PIT
              ;; deadline ISR can't longjmp between the pop's depth--
              ;; and its [0x10000180] frame copy (a double-consume that
              ;; skips/leaks one frame).
              (unless *x64-linux-mode*
                (emit-bytes buf #x48 #xC7 #x04 #x25) ; mov qword [imm32], 1
                (emit-u32 buf #x10000D28)
                (emit-u32 buf 1))
              (emit-call buf (translate-state-handler-pop-label state))
              (unless *x64-linux-mode*
                (emit-bytes buf #x48 #xC7 #x04 #x25) ; mov qword [imm32], 0
                (emit-u32 buf #x10000D28)
                (emit-u32 buf 0)))
             ((= code #x0530)
              ;; COPY-OVERFLOW-ARGS: at runtime, read nargs from the
              ;; nargs slot and copy any args beyond V0..V3 from the
              ;; caller's stack (above RBP) into local frame slots 4..N
              ;; so the &rest prologue can build a list of any size.
              ;; Without this trap, emit-rest-prologue can only assemble
              ;; rest lists when nargs ≤ +max-reg-args+ (4) — beyond
              ;; that, callers (especially apply) silently truncate.
              ;; Cap raised to 32 args (was 24).  Frame has 128 slots
              ;; (1120 bytes) so 32 fits, and the per-defun &rest ladder
              ;; that mirrors this cap stays close to original code
              ;; size.  Going much higher blows the binary up (the
              ;; ladder is unrolled per defun) — raising to 50 cost
              ;; +30MB and regressed -7 ANSI via layout shift (measured
              ;; 2026-06-10), so it stays at 32.
              ;;
              ;; Layout:
              ;;   src ptr = rbp + 16 + (i-4)*8  for arg i ≥ 4
              ;;   dst ptr = rbp + frame-slot-base + i*-8
              ;;           = rbp - 96 - i*8
              ;;
              ;; Implementation:
              ;;   mov eax, [0x10000150]     ; nargs untagged
              ;;   cmp eax, 5
              ;;   jl  done
              ;;   cmp eax, 24
              ;;   jle nocap
              ;;   mov eax, 24
              ;; nocap:
              ;;   sub eax, 4                 ; count = min(nargs,16) - 4
              ;;   mov rdx, rbp
              ;;   add rdx, 16                ; src = rbp + 16
              ;;   mov r8,  rbp
              ;;   sub r8, 128                ; dst = rbp + slot[4] offset
              ;; loop:
              ;;   test eax, eax
              ;;   jz done
              ;;   mov rcx, [rdx]
              ;;   mov [r8], rcx
              ;;   add rdx, 8
              ;;   sub r8, 8
              ;;   dec eax
              ;;   jmp loop
              ;; done:
              ;;
              ;; mov eax, dword [0x10000150]   (per-thread: THIS call's nargs)
              (emit-tls-prefix buf)
              (emit-bytes buf #xA1 #x50 #x01 #x00 #x10 #x00 #x00 #x00 #x00)
              ;; cmp eax, 5
              (emit-bytes buf #x83 #xF8 #x05)
              ;; jl done (32-bit relative — patched below)
              (let ((done-label (make-label))
                    (loop-label (make-label))
                    (nocap-label (make-label)))
                (emit-jcc buf :l done-label)
                ;; cmp eax, 121: +APPLY-SPREAD-MAX+ positional arguments plus
                ;; the tail-list word of a +REST-TAIL-NARGS+ call (nargs 254)
                (emit-bytes buf #x83 #xF8 #x79)
                ;; jle nocap
                (emit-jcc buf :le nocap-label)
                ;; mov eax, 121
                (emit-bytes buf #xB8 #x79 #x00 #x00 #x00)
                (emit-label buf nocap-label)
                ;; sub eax, 4
                (emit-bytes buf #x83 #xE8 #x04)
                ;; mov rdx, rbp
                (emit-bytes buf #x48 #x89 #xEA)
                ;; add rdx, 16
                (emit-bytes buf #x48 #x83 #xC2 #x10)
                ;; mov r8, rbp
                (emit-bytes buf #x49 #x89 #xE8)
                ;; sub r8, 128 (imm32 — imm8=0x80 sign-extends to -128 = +128
                ;; which is the wrong direction).
                (emit-bytes buf #x49 #x81 #xE8 #x80 #x00 #x00 #x00)
                (emit-label buf loop-label)
                ;; test eax, eax
                (emit-bytes buf #x85 #xC0)
                ;; jz done
                (emit-jcc buf :e done-label)
                ;; mov rcx, [rdx]
                (emit-bytes buf #x48 #x8B #x0A)
                ;; mov [r8], rcx
                (emit-bytes buf #x49 #x89 #x08)
                ;; add rdx, 8
                (emit-bytes buf #x48 #x83 #xC2 #x08)
                ;; sub r8, 8
                (emit-bytes buf #x49 #x83 #xE8 #x08)
                ;; dec eax
                (emit-bytes buf #xFF #xC8)
                ;; jmp loop
                (emit-jmp buf loop-label)
                (emit-label buf done-label)))
             ((= code #x0520)
              ;; INSTALL-SIGNAL-HANDLERS:
              ;; Installs SIGSEGV (11), SIGBUS (7), SIGFPE (8), SIGILL (4) handlers.
              ;; The handler is an embedded assembly stub — NOT a Lisp function,
              ;; because a Lisp function entry would allocate stack and possibly
              ;; trigger GC (unsafe in signal context). The stub does the same
              ;; work as TRAP #x0511 (%hc-longjmp): if a handler-case is active
              ;; (saved RSP at 0x10000140 != 0), restore RSP/RBP/IP and jump back;
              ;; otherwise sys_exit(139).
              (let ((stub-label (make-label))
                    (exit-label (make-label))
                    (restorer-label (make-label))
                    (past-stub-label (make-label))
                    (pop-label (translate-state-handler-pop-label state)))
                ;; Skip stub on this execution path.
                (emit-jmp buf past-stub-label)

                ;; --- Embedded handler stub (kernel jumps here on signal) ---
                (emit-label buf stub-label)
                ;; THIS THREAD'S FAULT RECORD (THE FAULT RECORD IS PER THREAD):
                ;; the fault address and the interrupted PC, from this
                ;; thread's own siginfo / ucontext, into its window.  Not on a
                ;; re-entry from inside the backtrace walk below (its busy
                ;; word is set): that fault is the walk's, and the record
                ;; keeps the one being handled.
                (when (x64-fault-rec-p)
                  (let ((rec-busy (make-label)))
                    (emit-fs-prefix buf) (emit-bytes buf #x48 #x83 #x3C #x25) (emit-u32 buf #x100051F8) (emit-bytes buf #x00)
                    (emit-jcc buf :ne rec-busy)                     ; cmp qword fs:[busy], 0
                    (emit-bytes buf #x48 #x8B #x46 #x10)            ; mov rax, [rsi+16] (si_addr)
                    (emit-fs-prefix buf) (emit-bytes buf #x48 #x89 #x04 #x25) (emit-u32 buf +fault-rec-addr-addr+)
                    (emit-bytes buf #x48 #x8B #x82 #xA8 #x00 #x00 #x00) ; mov rax, [rdx+0xA8] (RIP)
                    (emit-fs-prefix buf) (emit-bytes buf #x48 #x89 #x04 #x25) (emit-u32 buf +fault-rec-pc-addr+)
                    (emit-label buf rec-busy)))
                ;; FRAGILITY DIAG: capture useful state from the kernel's
                ;; ucontext (RDX, requires SA_SIGINFO above).
                ;;
                ;; Offsets are ucontext-relative: ucontext starts with
                ;; uc_flags(8) + uc_link(8) + uc_stack(24) = 40 bytes header,
                ;; then uc_mcontext.gregs[NGREG=23 longs of 8 bytes each].
                ;; gregs index for each named register:
                ;;   R8=0 .. R15=7, RDI=8, RSI=9, RBP=10, RBX=11, RDX=12,
                ;;   RAX=13, RCX=14, RSP=15, RIP=16
                ;; ucontext-relative byte offsets = 40 + gregs[i] * 8:
                ;;   RAX = 40 + 13*8 = 144 = 0x90
                ;;   RSP = 40 + 15*8 = 160 = 0xA0
                ;;   RIP = 40 + 16*8 = 168 = 0xA8
                ;;
                ;; Why each is useful:
                ;;   RIP   = the faulting target (= 0xdead0001 for `call NIL')
                ;;   RSP   = top of caller's stack at the moment of fault
                ;;   [RSP] = byte AFTER the failing call instruction —
                ;;           the call site we actually want to disassemble
                ;;   RAX   = what got loaded as the call target (0xdead0001
                ;;           confirms "tagged NIL was used as a function")
                ;;
                ;; Slots 0x10000C30/C38/C40/C48 — overwritten on each fault,
                ;; so the FAIL-record path reads them after the longjmp settles.
                ;;
                ;; EXCEPT THE RIP SLOT ONCE THREADS ARE LIVE.  0x10000C30 is
                ;; ALSO the per-thread window's self slot (+TLS-SELF-ADDR+),
                ;; and this store is absolute -- no segment override -- so on
                ;; ANY thread it lands in the MAIN thread's self slot.  With
                ;; the threads gate (0x10000DB8) open, a non-zero self slot
                ;; means "armed worker": main would take the RIP for its window
                ;; base and bind specials into the image.  So the RIP store is
                ;; skipped while the gate is open; %RT-THREADS-ON clears what
                ;; an earlier fault left.  With the gate shut -- every gate
                ;; runner, every single-threaded image -- nothing changes.
                ;;
                ;; AND NOT AT ALL IN AN IMAGE THAT CAN RUN THREADS (X64-SSG-P).
                ;; With the gate still shut, a fault on main left its RIP in the
                ;; self slot until %RT-THREADS-ON cleared it, and meanwhile
                ;; every reader of the slot took the RIP for main's window base:
                ;; %TLS-SELF-BASE (so %HC-FAULT-FIXUP probed -- and could zero --
                ;; a word at RIP+0x5058), %EVAL-LOCK-ME, the backtrace scratch.
                ;; Those images record the RIP per thread instead, as frame 0 of
                ;; THE FAULT'S BACKTRACE below.
                (unless (x64-ssg-p)
                (let ((skip-rip (make-label)))
                  (emit-bytes buf #x83 #x3C #x25)                   ; cmp dword [0x10000DB8], 0
                  (emit-u32 buf #x10000DB8)
                  (emit-bytes buf #x00)
                  (emit-jcc buf :ne skip-rip)
                  (emit-bytes buf #x48 #x8B #x82 #xA8 #x00 #x00 #x00) ; mov rax, [rdx+0xA8] (saved RIP)
                  (emit-bytes buf #x48 #x89 #x04 #x25)
                  (emit-u32 buf #x10000C30)
                  (emit-label buf skip-rip)))
                (emit-bytes buf #x48 #x8B #x82 #xA0 #x00 #x00 #x00) ; mov rax, [rdx+0xA0] (saved RSP)
                (emit-diag-store buf #x10000C38)
                ;; THE CALL SITE AT [RSP] -- BUT NOT WHEN THE FAULT IS THE
                ;; STACK'S END.  A prologue's SUB RSP moves RSP below the
                ;; mapped stack before its first store faults, so [RSP] is the
                ;; very address that faulted: reading it here faulted again
                ;; (SA_NODEFER re-enters this stub), and the second entry
                ;; captured the ALTERNATE stack's RSP against the first fault's
                ;; address -- 64 KB apart is the overflow test below, so deep
                ;; recursion came out as MEMORY-FAULT-ERROR, not
                ;; STACK-EXHAUSTED.  When si_addr lies within 64 KB of RSP
                ;; (the same window as that test) the call site is left 0.
                (let ((skip-site (make-label)) (site-done (make-label)))
                  (emit-bytes buf #x48 #x8B #x46 #x10)              ; mov rax, [rsi+16] (si_addr)
                  (emit-bytes buf #x48 #x2B #x82 #xA0 #x00 #x00 #x00) ; sub rax, [rdx+0xA0] (RSP)
                  (emit-bytes buf #x48 #x05) (emit-u32 buf #x10000) ; add rax, 64 KB
                  (emit-bytes buf #x48 #x3D) (emit-u32 buf #x20000) ; cmp rax, 128 KB
                  (emit-jcc buf :b skip-site)                       ; a stack fault: [RSP] may be unmapped
                  (emit-bytes buf #x48 #x8B #x82 #xA0 #x00 #x00 #x00) ; mov rax, [rdx+0xA0] (saved RSP)
                  (emit-bytes buf #x48 #x8B #x00)                   ; mov rax, [rax]    (call site)
                  (emit-jmp buf site-done)
                  (emit-label buf skip-site)
                  ;; A STACK OVERFLOW: record #x0B0B in place of the signal
                  ;; (EDI is stored at 0x10000CB0 below) so %TAKE-PENDING-FAULT
                  ;; makes STACK-EXHAUSTED.  Decided HERE, from this thread's
                  ;; own siginfo and ucontext, and not later from the absolute
                  ;; diagnostic words 0x10000C38/C50, which every faulting
                  ;; thread writes: two threads overflowing at once could read
                  ;; each other's.
                  (emit-bytes buf #xBF) (emit-u32 buf #x0B0B)       ; mov edi, #x0B0B
                  (emit-bytes buf #x31 #xC0)                        ; xor eax, eax
                  (emit-label buf site-done))
                (emit-diag-store buf #x10000C40)
                (emit-bytes buf #x48 #x8B #x82 #x90 #x00 #x00 #x00) ; mov rax, [rdx+0x90] (saved RAX)
                (emit-diag-store buf #x10000C48)
                ;; Also capture si_addr (siginfo+16) and the kernel-passed
                ;; RDX itself, to verify our ucontext-relative reads.
                (emit-bytes buf #x48 #x8B #x46 #x10)                ; mov rax, [rsi+16] (si_addr)
                (emit-diag-store buf #x10000C50)
                (emit-bytes buf #x48 #x89 #xD0)                     ; mov rax, rdx (ucontext ptr)
                (emit-diag-store buf #x10000C58)
                ;; THE FAULT'S BACKTRACE.  The longjmp below discards the
                ;; faulting frames, so walk them NOW, while they exist: the
                ;; interrupted RIP, then the return address of every frame up
                ;; the RBP chain (gregs RBP = ucontext+0x78), into this
                ;; thread's window -- +0x5200 the count, +0x5208.. up to 63
                ;; addresses.  net/hosted-backtrace.lisp names them
                ;; (MODUS:FAULT-BACKTRACE).  The chain is trusted only while
                ;; it climbs: a link must be 8-aligned, above the last one,
                ;; within 256 MB of the faulting RSP, and carry a return
                ;; address above the zero page.  If it lies anyway and a read
                ;; faults, SA_NODEFER re-enters this stub; the busy word at
                ;; +0x51F8 makes that second entry skip the walk (and clear
                ;; the word), so the fault is still recovered, just without
                ;; frames.  Uses RAX/RCX (dead here) and saves RSI/RDI/R8.
                (when (x64-ssg-p)
                  (let ((walk-loop (make-label)) (walk-done (make-label))
                        (walk-busy (make-label)))
                    (emit-bytes buf #x56 #x57 #x41 #x50)            ; push rsi / rdi / r8
                    (emit-fs-prefix buf) (emit-bytes buf #x48 #x83 #x3C #x25) (emit-u32 buf #x100051F8) (emit-bytes buf #x00)
                    (emit-jcc buf :ne walk-busy)                    ; cmp qword fs:[busy], 0
                    (emit-fs-prefix buf) (emit-bytes buf #x48 #xC7 #x04 #x25) (emit-u32 buf #x100051F8) (emit-u32 buf 1)
                    (emit-fs-prefix buf) (emit-bytes buf #x48 #xC7 #x04 #x25) (emit-u32 buf #x10005200) (emit-u32 buf 0)
                    (emit-bytes buf #x48 #x8B #x72 #x78)            ; mov rsi, [rdx+0x78]  (RBP)
                    (emit-bytes buf #x4C #x8B #x82 #xA0 #x00 #x00 #x00) ; mov r8, [rdx+0xA0] (RSP)
                    (emit-bytes buf #x48 #x8B #x82 #xA8 #x00 #x00 #x00) ; mov rax, [rdx+0xA8] (RIP)
                    (emit-fs-prefix buf) (emit-bytes buf #x48 #x89 #x04 #x25) (emit-u32 buf #x10005208) ; frame 0
                    (emit-bytes buf #xB9 #x01 #x00 #x00 #x00)       ; mov ecx, 1
                    (emit-bytes buf #x4C #x89 #xC7)                 ; mov rdi, r8 (the faulting RSP)
                    (emit-label buf walk-loop)
                    (emit-bytes buf #x83 #xF9 #x3F)                 ; cmp ecx, 63
                    (emit-jcc buf :ae walk-done)
                    (emit-bytes buf #x40 #xF6 #xC6 #x07)            ; test sil, 7
                    (emit-jcc buf :ne walk-done)
                    (emit-bytes buf #x4C #x39 #xC6)                 ; cmp rsi, r8
                    (emit-jcc buf :b walk-done)
                    (emit-bytes buf #x48 #x89 #xF0)                 ; mov rax, rsi
                    (emit-bytes buf #x48 #x29 #xF8)                 ; sub rax, rdi
                    (emit-bytes buf #x48 #x3D) (emit-u32 buf #x10000000) ; cmp rax, 256 MB
                    (emit-jcc buf :a walk-done)
                    (emit-bytes buf #x48 #x8B #x46 #x08)            ; mov rax, [rsi+8] (return address)
                    (emit-bytes buf #x48 #x3D) (emit-u32 buf 4096)  ; cmp rax, 4096
                    (emit-jcc buf :b walk-done)
                    (emit-fs-prefix buf) (emit-bytes buf #x48 #x89 #x04 #xCD) (emit-u32 buf #x10005208) ; fs:[+0x5208+rcx*8]
                    (emit-bytes buf #xFF #xC1)                      ; inc ecx
                    (emit-bytes buf #x4C #x8D #x46 #x10)            ; lea r8, [rsi+16]
                    (emit-bytes buf #x48 #x8B #x36)                 ; mov rsi, [rsi]
                    (emit-jmp buf walk-loop)
                    (emit-label buf walk-done)
                    (emit-fs-prefix buf) (emit-bytes buf #x48 #x89 #x0C #x25) (emit-u32 buf #x10005200) ; count
                    (emit-label buf walk-busy)
                    (emit-fs-prefix buf) (emit-bytes buf #x48 #xC7 #x04 #x25) (emit-u32 buf #x100051F8) (emit-u32 buf 0)
                    (emit-bytes buf #x41 #x58 #x5F #x5E)))          ; pop r8 / rdi / rsi
                ;; lock inc qword [0x10000CA0] -- the recovered-fault COUNT.
                ;; The longjmp below publishes no condition; %HC-FAULT-FIXUP
                ;; (cl-conditions) compares this against the last count it
                ;; saw so a handler can tell a fresh fault from a stale
                ;; *CURRENT-CONDITION*.  A counter, not the RIP: the same
                ;; instruction can fault twice in a row.
                (emit-bytes buf #xF0 #x48 #xFF #x04 #x25)
                (emit-u32 buf #x10000CA0)
                ;; mov rcx, 0x10000180  (saved-handler-state address)
                ;; PER-THREAD WINDOW: the signal runs on the FAULTING thread
                ;; with that thread's FS base, so "is a handler-case active?"
                ;; is answered about the thread that actually faulted — and the
                ;; longjmp lands on ITS stack, not on some other thread's.
                ;; THIS THREAD'S RECORD gets its code now (EDI: the signal, or
                ;; #x0B0B from the call-site capture), before the paths split,
                ;; so a stop below can say what happened.  And A FAULT INSIDE
                ;; A COLLECTION STOPS THE PROCESS: this thread was running the
                ;; collector, the heap is half-copied, and no handler may
                ;; resume on it.
                (when (x64-fault-rec-p)
                  (let ((not-gc (make-label)))
                    (emit-fs-prefix buf) (emit-bytes buf #x89 #x3C #x25)  ; mov fs:[code], edi
                    (emit-u32 buf +fault-rec-code-addr+)
                    (emit-fs-prefix buf) (emit-bytes buf #xC7 #x04 #x25)  ; mov dword fs:[code+4], 0
                    (emit-u32 buf (+ +fault-rec-code-addr+ 4)) (emit-u32 buf 0)
                    (emit-fs-prefix buf) (emit-bytes buf #x48 #x83 #x3C #x25) (emit-u32 buf +fault-rec-gc-addr+) (emit-bytes buf #x00)
                    (emit-jcc buf :e not-gc)              ; cmp qword fs:[in-gc], 0
                    (emit-fault-report buf "inside a garbage collection"
                                       "the heap is half-copied and cannot be trusted; stopping."
                                       +fault-in-gc-exit-code+)
                    (emit-label buf not-gc)))
                (emit-bytes buf #x48 #xB9)
                (emit-u32 buf #x10000180) (emit-u32 buf 0)
                ;; rdx = [rcx]  (saved RSP — zero means no handler-case active)
                (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x11)
                ;; test rdx, rdx
                (emit-bytes buf #x48 #x85 #xD2)
                ;; jz exit_path
                (emit-jcc buf :e exit-label)
                ;; Record the signal (EDI = signum) for %TAKE-PENDING-FAULT,
                ;; which builds the condition in the handler-case dispatch --
                ;; this stub cannot allocate one.  In a threaded image, in
                ;; THIS thread's record (THE FAULT RECORD IS PER THREAD): the
                ;; process-global word let two threads faulting at once read
                ;; each other's code.  Elsewhere 0x10000CB0 (absolute, no TLS
                ;; prefix: a worker's window at that offset is its
                ;; dynamic-binding area), not 0x10000EB8: EB8 is the eval
                ;; lock's OWNER word (mvm-eval.lisp, macos-hosting) -- the
                ;; 2026-09-30 merge found the collision.
                ;; (Per thread, it was stored above.)
                (unless (x64-fault-rec-p)
                  (emit-bytes buf #x89 #x3C #x25)           ; mov [disp32], edi
                  (emit-u32 buf #x10000CB0))
                ;; A STACK OVERFLOW was recognised at the top of the stub (the
                ;; call-site capture), which left #x0B0B in EDI.  This stub can
                ;; only be running at all then because it is on the alternate
                ;; stack the install below gives it (SA_ONSTACK) -- for a
                ;; worker, the one %THR-TRAMPOLINE arms (net/hosted-sync).
                ;; --- Active handler-case: do the longjmp ---
                ;; Save OUR state to scratch (#x10000C10..) before the pop
                ;; helper overwrites [180].
                ;; rdx already = [rcx] = our RSP
                (emit-tls-prefix buf) (emit-bytes buf #x48 #x89 #x14 #x25) ; mov [imm32], rdx
                (emit-u32 buf #x10000C10)
                ;; rdx = [rcx+8] (our RBP)
                (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x51 #x08)
                (emit-tls-prefix buf) (emit-bytes buf #x48 #x89 #x14 #x25)
                (emit-u32 buf #x10000C18)
                ;; rdx = [rcx+16] (our IP)
                (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x51 #x10)
                (emit-tls-prefix buf) (emit-bytes buf #x48 #x89 #x14 #x25)
                (emit-u32 buf #x10000C20)
                ;; rdx = [rcx+24] (our saved RBX).  The stub previously did
                ;; NOT restore RBX — unlike TRAP #x0511 — so a fault-driven
                ;; longjmp resumed the handler-case with the interrupted
                ;; callee's RBX (V4) still live: the setjmp-time V4 value the
                ;; compiler tracks was silently replaced (silent-unwind).
                (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x51 #x18)
                (emit-tls-prefix buf) (emit-bytes buf #x48 #x89 #x14 #x25)
                (emit-u32 buf #x10000C28)
                ;; Pop handler stack into [180]/+8/+16/+24 so the outer
                ;; handler-case becomes active when we land in the body.
                (emit-call buf pop-label)
                ;; Restore from scratch and jump
                ;; mov rdx, [0x10000C20]   ; IP
                (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x14 #x25)
                (emit-u32 buf #x10000C20)
                ;; mov rbp, [0x10000C18]
                (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x2C #x25)
                (emit-u32 buf #x10000C18)
                ;; mov rbx, [0x10000C28]   ; restore caller's V4=RBX
                (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x1C #x25)
                (emit-u32 buf #x10000C28)
                ;; mov rsp, [0x10000C10]
                (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x24 #x25)
                (emit-u32 buf #x10000C10)
                ;; mov eax, 0xDEAD1009 (T sentinel — 32-bit imm zero-extends to rax)
                (emit-bytes buf #xB8 #x09 #x10 #xAD #xDE)
                ;; jmp rdx
                (emit-bytes buf #xFF #xE2)

                ;; --- No active handler: exit_group(139) ---
                ;;
                ;; exit_group (231), NOT exit (60).  This is the LAST thing a
                ;; faulting thread does, and it must end the PROCESS.  `exit'
                ;; ends only the calling thread: the group leader is left an
                ;; unreapable ZOMBIE because the thread group is not empty, any
                ;; sibling parked in futex_wait is never woken because the only
                ;; thread that could have woken it is the one that just died,
                ;; and a parent reading this process's output through a pipe
                ;; never sees EOF.  The observable result is not a crash report
                ;; but an INFINITE HANG — the one failure mode that says
                ;; nothing.  In a single-threaded image the two syscalls are
                ;; indistinguishable, which is why this survived so long.
                ;;
                ;; This is the general form of the bug, not a test fixture:
                ;; ANY threaded modus program that faults on ANY thread with no
                ;; handler-case active hung here.  test/hosted-thread-lisp.lisp
                ;; is merely the first program that had a second thread.
                (emit-label buf exit-label)
                ;; TEMPORARY FAULT DUMP (MODUS_FAULT_DUMP build only): write the
                ;; six diagnostic words captured above (RIP, RSP, call site, RAX,
                ;; si_addr, ucontext) raw to fd 2, then exit.  ptrace is blocked
                ;; on this box (Yama scope 2), so there is no gdb and no strace;
                ;; this is the only way to see WHERE a fault landed.
                (when *x64-fault-dump*
                  (emit-bytes buf #xBF #x02 #x00 #x00 #x00)   ; mov edi, 2
                  (emit-bytes buf #xBE #x30 #x0C #x00 #x10)   ; mov esi, 0x10000C30
                  (emit-bytes buf #xBA #x30 #x00 #x00 #x00)   ; mov edx, 48
                  (emit-bytes buf #xB8 #x01 #x00 #x00 #x00)   ; mov eax, 1 (write)
                  (emit-x64-syscall buf))                 ; syscall
                ;; SAY WHY.  A fault with no handler armed on the faulting
                ;; thread -- unbounded recursion outside every HANDLER-CASE,
                ;; a worker whose body arms none (bordeaux-threads' wrapper
                ;; uses HANDLER-BIND, which arms nothing), an unmapped read
                ;; anywhere such -- ended the process with a bare 139 and not
                ;; a word, on main and on workers alike: the old message here
                ;; sat inside (WHEN (X64-STW-P)), which is never emitted.  Now
                ;; one line from this thread's record (EMIT-FAULT-REPORT) and
                ;; exit +UNCAUGHT-FAULT-EXIT-CODE+: what, which thread, the
                ;; address and PC.  A refused shared store keeps its own text.
                (when (x64-fault-rec-p)
                  (let ((not-guard (make-label)))
                    (emit-fs-prefix buf) (emit-bytes buf #x48 #x83 #x3C #x25) (emit-u32 buf +ssg-marker-addr+) (emit-bytes buf #x01)
                    (emit-jcc buf :ne not-guard)
                    (emit-fatal-message buf (format nil "~%modus: a thread stored one of its own objects into shared memory, and nothing on that thread handles errors. Threads share no state -- pass the value as a message. The store was refused; stopping.~%") +uncaught-fault-exit-code+)
                    (emit-label buf not-guard)
                    (emit-fault-report buf "with no handler armed" "stopping."
                                       +uncaught-fault-exit-code+)))
                ;; mov edi, 139
                (emit-bytes buf #xBF #x8B #x00 #x00 #x00)
                ;; mov eax, 231 (sys_exit_group)
                (emit-bytes buf #xB8 #xE7 #x00 #x00 #x00)
                ;; syscall
                (emit-x64-syscall buf)

                ;; --- Restorer trampoline (sa_restorer) ---
                ;; Linux x86-64 requires SA_RESTORER + sa_restorer on raw
                ;; sigaction; without them, signal delivery to user handlers
                ;; silently fails.  Our handler longjmps and never returns,
                ;; so the restorer is reached only if the handler returns
                ;; normally — defensive: invoke rt_sigreturn.
                (emit-label buf restorer-label)
                ;; mov eax, 15 (SYS_rt_sigreturn)
                (emit-bytes buf #xB8 #x0F #x00 #x00 #x00)
                (emit-x64-syscall buf)              ; syscall

                ;; --- Past stub: install handlers via rt_sigaction ---
                (emit-label buf past-stub-label)

                ;; Save callee-saved/clobbered regs.
                (emit-bytes buf #x57)              ; push rdi
                (emit-bytes buf #x52)              ; push rdx
                (emit-bytes buf #x41 #x50)         ; push r8
                (emit-bytes buf #x41 #x52)         ; push r10
                (emit-bytes buf #x41 #x53)         ; push r11

                ;; Allocate 32 bytes on stack for sigaction struct.
                (emit-bytes buf #x48 #x83 #xEC #x20)  ; sub rsp, 32

                ;; [rsp+0]  = sa_handler = stub-label.
                ;; lea rax, [rip+disp] then mov [rsp], rax.
                (emit-lea-label buf 'rax stub-label)
                (emit-bytes buf #x48 #x89 #x04 #x24) ; mov [rsp], rax
                ;; [rsp+8]  = sa_flags = SA_NODEFER | SA_RESTORER | SA_SIGINFO.
                ;; SA_RESTORER is required on x86-64 (kernel silently drops
                ;; signals without it). SA_NODEFER lets us re-enter the
                ;; handler for a SIGSEGV that happens during longjmp setup,
                ;; otherwise the kernel queues and eventually kills via
                ;; the default handler anyway.  SA_SIGINFO (0x4) is required
                ;; for the kernel to populate RDX with the ucontext pointer
                ;; on handler entry — without it, RDX is unspecified and our
                ;; ucontext-relative reads (uc_mcontext.gregs[…]) read
                ;; garbage from wherever RDX happened to point.
                ;; | SA_ONSTACK (0x08000000): the handler runs on the alternate
                ;; stack installed below, so a fault that IS the stack running
                ;; out can still be handled (STACK-EXHAUSTED) instead of the
                ;; kernel killing the process for want of a frame to push.
                (emit-bytes buf #x48 #xC7 #x44 #x24 #x08 #x04 #x00 #x00 #x4C)
                ;; [rsp+16] = sa_restorer = restorer-label.
                (emit-lea-label buf 'rax restorer-label)
                (emit-bytes buf #x48 #x89 #x44 #x24 #x10)  ; mov [rsp+16], rax
                ;; [rsp+24] = sa_mask = 0
                (emit-bytes buf #x48 #xC7 #x44 #x24 #x18 #x00 #x00 #x00 #x00)

                ;; Install for each signum.
                (dolist (signum '(11 7 8 4))
                  (emit-bytes buf #x48 #xC7 #xC7) (emit-u32 buf signum) ; mov rdi, signum
                  (emit-bytes buf #x48 #x89 #xE6)        ; mov rsi, rsp
                  (emit-bytes buf #x48 #x31 #xD2)        ; xor rdx, rdx
                  (emit-bytes buf #x49 #xC7 #xC2 #x08 #x00 #x00 #x00) ; mov r10, 8
                  (emit-bytes buf #x48 #xC7 #xC0 #x0D #x00 #x00 #x00) ; mov rax, 13 (rt_sigaction)
                  (emit-syscall-saving-rcx-r11 buf))     ; syscall (RCX/R11 preserved)

                ;; THE ALTERNATE SIGNAL STACK, for SA_ONSTACK: 64 KB from mmap,
                ;; handed to sigaltstack(2) as a stack_t built in the struct
                ;; area (ss_sp, ss_flags, ss_size).  Per thread in Linux, and
                ;; cleared for a CLONE_VM thread -- so this covers the thread
                ;; that installs the handlers; a worker arms its own, below the
                ;; guard under its stack (net/hosted-sync, %THR-SIGALTSTACK).
                ;; An mmap failure skips it and changes nothing.
                (let ((no-alt (make-label)))
                  ;; r9 is kept in the struct's last word (sa_mask, done with):
                  ;; a PUSH would move RSP under the stack_t built at [rsp].
                  (emit-bytes buf #x4C #x89 #x4C #x24 #x18)         ; mov [rsp+24], r9
                  (emit-bytes buf #x31 #xFF)                        ; xor edi, edi
                  (emit-bytes buf #xBE) (emit-u32 buf #x10000)      ; mov esi, 64 KB
                  (emit-bytes buf #xBA #x03 #x00 #x00 #x00)         ; mov edx, PROT_READ|PROT_WRITE
                  (emit-bytes buf #x41 #xBA #x22 #x00 #x00 #x00)    ; mov r10d, MAP_PRIVATE|MAP_ANONYMOUS
                  (emit-bytes buf #x49 #xC7 #xC0 #xFF #xFF #xFF #xFF) ; mov r8, -1
                  (emit-bytes buf #x45 #x31 #xC9)                   ; xor r9d, r9d
                  (emit-bytes buf #xB8 #x09 #x00 #x00 #x00)         ; mov eax, 9 (mmap)
                  (emit-syscall-saving-rcx-r11 buf)
                  (emit-bytes buf #x48 #x3D #x00 #xF0 #xFF #xFF)    ; cmp rax, -4096
                  (emit-jcc buf :ae no-alt)                         ; an errno: no alternate stack
                  (emit-bytes buf #x48 #x89 #x04 #x24)              ; mov [rsp], rax      ss_sp
                  (emit-bytes buf #x48 #xC7 #x44 #x24 #x08 #x00 #x00 #x00 #x00) ; ss_flags = 0
                  (emit-bytes buf #x48 #xC7 #x44 #x24 #x10) (emit-u32 buf #x10000) ; ss_size
                  (emit-bytes buf #x48 #x89 #xE7)                   ; mov rdi, rsp
                  (emit-bytes buf #x31 #xF6)                        ; xor esi, esi
                  (emit-bytes buf #xB8 #x83 #x00 #x00 #x00)         ; mov eax, 131 (sigaltstack)
                  (emit-syscall-saving-rcx-r11 buf)
                  (emit-label buf no-alt)
                  (emit-bytes buf #x4C #x8B #x4C #x24 #x18))        ; mov r9, [rsp+24]

                ;; Free struct
                (emit-bytes buf #x48 #x83 #xC4 #x20)  ; add rsp, 32
                ;; Restore regs
                (emit-bytes buf #x41 #x5B)         ; pop r11
                (emit-bytes buf #x41 #x5A)         ; pop r10
                (emit-bytes buf #x41 #x58)         ; pop r8
                (emit-bytes buf #x5A)              ; pop rdx
                (emit-bytes buf #x5F)              ; pop rdi
                ;; Result in V0 = NIL.
                ;; Encoding for `mov rsi, r15`: REX.W|R = 0x4C, opcode 0x89,
                ;; ModRM 0xFE (mod=11, reg=R15 via REX.R, rm=RSI).  Previous
                ;; bytes 0x49 0x89 0xFE encoded `mov r14, rdi` (REX.W|B with
                ;; reg=RDI, rm=R14 via REX.B), silently clobbering the
                ;; alloc-limit r14 every time signal handlers were installed
                ;; — every subsequent GC check then took the wrong branch
                ;; and the allocator walked past the mmap region, SEGV'ing
                ;; mid-test (e.g. test 3091 on Linux x64 after %INTERN-SYMBOL).
                (emit-bytes buf #x4C #x89 #xFE)))  ; mov rsi, r15
             (t
              ;; Real CPU trap
              (emit-mov-reg-imm buf 'rax code)
              (emit-int buf #x30)))))

        ;; ============================================
        ;; Data Movement
        ;; ============================================
        ((op= +op-mov+)
         ;; (mov Vd Vs)
         (let ((vd (first operands))
               (vs (second operands)))
           (emit-vreg-to-vreg buf vd vs)))

        ((op= +op-li+)
         ;; (li Vd imm64)
         (let ((vd (first operands))
               (imm (second operands)))
           (let ((d (dest-phys-or-scratch vd)))
             (emit-li-short buf d imm)
             (maybe-store-scratch buf vd))))

        ((op= +op-li-const+)
         ;; (li-const Vd idx)
         ;; Emit a MOVABS reg, 0 placeholder.  The 8-byte immediate
         ;; will be patched with the tagged pool address at image-
         ;; assembly time.  emit-mov-reg-imm in 64-bit mode emits:
         ;;   REX.W (1B) | B8+r (1B) | imm64 (8B) = 10 bytes.
         ;; The immediate sits at start+2.
         (let* ((vd (first operands))
                (idx (second operands))
                (d (dest-phys-or-scratch vd)))
           (if (and *x64-jit-mode* *x64-jit-constvec-p*
                    ;; Scope: FULL (#226 — every li-const, lifting the
                    ;; const restriction so const-bearing defuns install
                    ;; native) when *x64-jit-constvec-full-p*; otherwise
                    ;; THUNK-ONLY (#278 hazard-3 fix — see
                    ;; *x64-cur-fn-name*).
                    (or *x64-jit-constvec-full-p*
                        (and (stringp *x64-cur-fn-name*)
                             (string-equal *x64-cur-fn-name*
                                           "%MVM-EVAL-THUNK"))))
               ;; WS5 #223 JIT path: indirect through the GC-updated constant
               ;; vector, so nothing has to be re-baked after a collection and
               ;; *x64-li-const-patches* stays EMPTY (which is what lets #222
               ;; install const-bearing functions natively).  D is used as its
               ;; own address scratch — no register beyond the destination is
               ;; touched, exactly as in the baked form.  emit-mov-reg-mem
               ;; handles the RSP/R12 SIB and RBP/R13 disp8 encodings, and no
               ;; byte offset is recorded because IDX is known right here.
               (progn
                 ;; Record the index on *x64-li-const-patches* with a NEGATIVE
                 ;; byte offset.  Deliberately this list and not a new global:
                 ;; %jit-translate-page-1 already reads *x64-li-const-patches*
                 ;; across the package boundary and that read is proven by the
                 ;; whole #222 mechanism, whereas a freshly added translator
                 ;; global is an unverified read on a path where a silent NIL
                 ;; would size the constant vector too short and turn the slot
                 ;; load into an out-of-bounds fault.  A -1 offset is inert
                 ;; everywhere it flows: %jit-fn-native-offsets' range test
                 ;; `(and (>= off start) (< off end))` can never match a
                 ;; negative offset against a start >= 0, so the const
                 ;; restriction stays lifted; %jit-patch-consts skips it
                 ;; explicitly.
                 (push (cons -1 idx) *x64-li-const-patches*)
                 (when (> idx (if (integerp *x64-li-constvec-max*)
                                  *x64-li-constvec-max* -1))
                   (setf *x64-li-constvec-max* idx))
                 ;; #226 ROOT CAUSE FIX: this branch runs IN-IMAGE (the runtime
                 ;; JIT), where DEFVAR init-forms are NOT run at boot (CLAUDE.md
                 ;; Active Limitation #7) — so a bare read of
                 ;; *x64-jit-constvec-root* yields NIL, and the emit path bakes
                 ;; NIL-as-fixnum = #xDEAD0001>>1 = #x6F568000 as the root
                 ;; address.  The emitted `movabs d,#x6F568000; mov d,[d];
                 ;; mov d,[d+idx*8+7]` then reads a zero word from an unrelated
                 ;; mapped page instead of the vector %jit-sync-constvec
                 ;; installed at #x10000F00 — every "constant" load returns
                 ;; garbage (arbitrary heap words / small fixnums where a
                 ;; function was expected) or faults at idx*8+7.  Under the
                 ;; thunk-only scope the mis-rooted loads were confined to the
                 ;; thunk; under the #226 FULL scope every JIT li-const took
                 ;; this path and the gate died (nunion 11088 et al).
                 ;; Fall back to the literal exactly as mvm/mvm-eval.lisp's
                 ;; %jit-constvec / %jit-constvec-install hard-code it (their
                 ;; comment: defconstants do not fold in-image).  Host-side the
                 ;; defvar IS initialised to #x10000F00, so image builds are
                 ;; byte-identical.
                 (emit-mov-reg-imm buf d (if (integerp *x64-jit-constvec-root*)
                                             *x64-jit-constvec-root*
                                             #x10000F00))
                 (emit-mov-reg-mem buf d d 0)
                 ;; Slot address = (vec - 9) + 16 + idx*8 = vec + idx*8 + 7,
                 ;; the same formula +op-obj-ref+ / +op-aref+ use.
                 (emit-mov-reg-mem buf d d (+ (* idx 8) 7)))
               ;; Image-build path (unchanged): a MOVABS reg, 0 placeholder whose
               ;; 8-byte immediate is patched with the tagged pool address at
               ;; image-assembly time.  emit-mov-reg-imm in 64-bit mode emits
               ;;   REX.W (1B) | B8+r (1B) | imm64 (8B) = 10 bytes,
               ;; so the immediate sits at start+2.
               (let ((start-pos (code-buffer-position buf)))
                 (emit-mov-reg-imm buf d 0)
                 ;; Sanity: 10-byte movabs.  If this changes (e.g. due to
                 ;; small-immediate optimisation in emit-mov-reg-imm), the
                 ;; patch offset below would be wrong.
                 (let ((emitted (- (code-buffer-position buf) start-pos)))
                   (unless (= emitted 10)
                     (error "li-const: expected 10-byte movabs, got ~D" emitted)))
                 (push (cons (+ start-pos 2) idx) *x64-li-const-patches*)))
           (maybe-store-scratch buf vd)))

        ((op= +op-push+)
         ;; (push Vs)
         (let* ((vs (first operands))
                (phys (vreg-phys vs))
                (idle (%x64-idle-push-end state vs mvm-next-pos)))
           (cond
             (idle (setf (translate-state-idle-pop state) idle))
             (phys (emit-push buf phys))
             (t (emit-load-vreg buf vs +scratch-reg+)
                (emit-push buf +scratch-reg+)))))

        ((op= +op-pop+)
         ;; (pop Vd)
         (let* ((vd (first operands))
                (phys (vreg-phys vd)))
           (cond
             ;; its PUSH was left out
             ((eql (translate-state-idle-pop state) mvm-next-pos)
              (setf (translate-state-idle-pop state) nil))
             (phys (emit-pop buf phys))
             (t (emit-pop buf +scratch-reg+)
                (emit-store-vreg buf vd +scratch-reg+)))))

        ;; ============================================
        ;; Arithmetic (tagged fixnum)
        ;; ============================================
        ((op= +op-add+)
         ;; (add Vd Va Vb) — tagged fixnums add directly
         (let ((vd (first operands))
               (va (second operands))
               (vb (third operands)))
           (emit-alu-rrr buf #'emit-add-reg-reg vd va vb)))

        ((op= +op-sub+)
         ;; (sub Vd Va Vb) — tagged fixnums subtract directly
         (let ((vd (first operands))
               (va (second operands))
               (vb (third operands)))
           (emit-alu-rrr buf #'emit-sub-reg-reg vd va vb)))

        ;; Overflow-detecting add/sub.  Same encoding as plain ADD/SUB
        ;; on x86 — they already set OF — so we reuse the regular emit
        ;; helper and rely on the very next MVM insn being :bvs.
        ;; MOV/STR for spill writeback do not touch OF.
        ((op= +op-adds+)
         (let ((vd (first operands))
               (va (second operands))
               (vb (third operands)))
           (emit-alu-rrr buf #'emit-add-reg-reg vd va vb)))

        ((op= +op-subs+)
         (let ((vd (first operands))
               (va (second operands))
               (vb (third operands)))
           (emit-alu-rrr buf #'emit-sub-reg-reg vd va vb)))

        ((op= +op-bvs+)
         (let* ((off (first operands))
                (target-pos (+ mvm-next-pos off))
                (label (ensure-label-at state target-pos)))
           (emit-jcc buf :o label)))

        ((op= +op-mul+)
         ;; (mul Vd Va Vb) — tagged fixnum multiplication.
         ;;
         ;; Naïve "IMUL tagged_a tagged_b, then SAR 1" overflows when
         ;; the raw product approaches 2^62 (fixnum max).  Reason:
         ;;   tagged_a = a_raw << 1
         ;;   tagged_b = b_raw << 1
         ;;   IMUL → (a_raw * b_raw) << 2
         ;; Fits in 64-bit signed only when (a_raw * b_raw) < 2^62 / 4
         ;; = 2^60.  Past that the intermediate spills into bit 63 and
         ;; the SAR 1 propagates a stale sign — silently corrupting any
         ;; product whose raw value sits in [2^60, 2^62).  This was
         ;; the bug behind (* 293429342220215299 10) returning negative
         ;; junk (see %print-decimal-to-stream + %bignum-divmod-fixnum
         ;; chains on bignum-lo values in [2^60, 2^62)).
         ;;
         ;; Fix: untag ONE operand FIRST (SAR 1 on a) so the intermediate
         ;; is (a_raw * b_raw) << 1 = tagged result directly — no SAR 1
         ;; needed afterward, and overflow happens only when the result
         ;; itself can't fit in a tagged fixnum (= what we want).
         ;;
         ;; x86-64 IMUL r64, r/m64 (two-operand form):  REX.W 0F AF /r
         (let* ((vd (first operands))
                (va (second operands))
                (vb (third operands))
                (d (dest-phys-or-scratch vd)))
           ;; Vb lives in d: untagging Va in d would halve Vb before IMUL reads it
           ;; ((mul V0 V0 V0) gave n*n/2), so Vb goes to R13 first.
           (when (eq (vreg-phys vb) d)
             (emit-push buf 'r13)
             (emit-mov-reg-reg buf 'r13 d))
           ;; Load Va into d and untag.
           (emit-load-vreg buf va d)
           (emit-sar-reg-imm buf d 1)
           ;; IMUL d, Vb (tagged) → tagged result directly.
           (let ((pb (vreg-phys vb)))
             (if (eq pb d)
                 (progn (emit-imul-reg-reg buf d 'r13) (emit-pop buf 'r13))
             (if pb
                 (emit-imul-reg-reg buf d pb)
                 (progn
                   (let ((tmp (if (eq d 'rax) 'r13 'rax)))
                     (emit-push buf tmp)
                     (emit-load-vreg buf vb tmp)
                     (emit-imul-reg-reg buf d tmp)
                     (emit-pop buf tmp))))))
           (maybe-store-scratch buf vd)))

        ((op= +op-mul-checked+)
         ;; Tagged * with bignum overflow promotion.  Multiply in R13 (saved;
         ;; not free) so va/vb vregs stay intact for the slow path.  On signed
         ;; overflow, call GENERIC-MULTIPLY(va,vb) -> bignum.
         ;;
         ;; CALLER-SAVE: GENERIC-MULTIPLY is a full Lisp call that clobbers ALL
         ;; caller-saved registers (V0=rsi V1=rdi V2=r8 V3=r9 V5=rcx V6=rdx
         ;; V7=r10 V8=r11) and may trigger GC.  The register allocator does NOT
         ;; know this inline slow path makes a call, so it never spills live
         ;; vregs around it.  We therefore save/restore every caller-saved GP
         ;; reg + rbx(V4) here — the correct ABI for an inline call that may
         ;; fire on a genuine user-level overflow mid-expression with live
         ;; vregs.  (r12/r14/r15 are global alloc/heap regs the callee
         ;; preserves; GC scans our pushed copies as roots and forwards them,
         ;; so stack save is correct.)  NB: the historic "implicit global
         ;; <param>" compiler corruption was NOT a caller-save gap — it was the
         ;; intern composite-key `(* pkg-hash 2^61-1)` promoting to a bignum
         ;; (lossy in-image logand); fixed in cl-packages.lisp / prelude.lisp
         ;; by switching that site to %fixnum-* (raw wrapping :mul).
         (let* ((vd (first operands)) (va (second operands)) (vb (third operands))
                (d (dest-phys-or-scratch vd))
                (gm-label *x64-genmul-label*)
                (gm-entry (when (and (not gm-label) *x64-jit-mode*)
                            (%x64-jit-genarith-entry "GENERIC-MULTIPLY"))))
           (cond
             ((or gm-label gm-entry)
              (let ((done (make-label)))
                (emit-push buf 'r13)
                (emit-load-vreg buf va 'r13)
                (emit-sar-reg-imm buf 'r13 1)
                (let ((pb (vreg-phys vb)))
                  (if pb (emit-imul-reg-reg buf 'r13 pb)
                      (progn (emit-push buf 'rax) (emit-load-vreg buf vb 'rax)
                             (emit-imul-reg-reg buf 'r13 'rax) (emit-pop buf 'rax))))
                (emit-jcc buf :no done)
                ;; --- overflow slow path: GENERIC-MULTIPLY(va, vb) ---
                ;; Save ALL caller-saved GP regs + rbx (V4) before loading args.
                ;; 1 (r13) + 9 here = 10 pushes = 80 bytes -> 16-aligned at call.
                (emit-push buf 'rsi) (emit-push buf 'rdi)
                (emit-push buf 'r8)  (emit-push buf 'r9)
                (emit-push buf 'rcx) (emit-push buf 'rdx)
                (emit-push buf 'r10) (emit-push buf 'r11)
                (emit-push buf 'rbx)
                (emit-x64-generic-arith-args buf va vb) ; arg0 = va (still intact), arg1 = vb
                (emit-tls-prefix buf)                  ; nargs is per-thread
                (emit-bytes buf #xC7 #x04 #x25 #x50 #x01 #x00 #x10 #x02 #x00 #x00 #x00) ; [nargs]=2
                (if gm-label
                    (emit-call buf gm-label)
                    (progn (emit-mov-reg-imm buf 'rax gm-entry) ; movabs rax, GENERIC-MULTIPLY
                           (emit-call-reg buf 'rax)))
                (emit-mov-reg-reg buf 'r13 'rax)       ; result -> r13
                (emit-pop buf 'rbx)
                (emit-pop buf 'r11) (emit-pop buf 'r10)
                (emit-pop buf 'rdx) (emit-pop buf 'rcx)
                (emit-pop buf 'r9)  (emit-pop buf 'r8)
                (emit-pop buf 'rdi) (emit-pop buf 'rsi)
                (emit-label buf done)
                (emit-mov-reg-reg buf d 'r13)
                (emit-pop buf 'r13)
                (maybe-store-scratch buf vd)))
             ((eq (vreg-phys vb) d)
              ;; Vb lives in D: loading and untagging Va there lost it (or, with
              ;; Va = Vb, untagged both factors).  R13 (saved) takes Vb first.
              (emit-push buf 'r13) (emit-mov-reg-reg buf 'r13 d)
              (emit-load-vreg buf va d) (emit-sar-reg-imm buf d 1)
              (emit-imul-reg-reg buf d 'r13) (emit-pop buf 'r13)
              (maybe-store-scratch buf vd))
             (t
              (emit-load-vreg buf va d) (emit-sar-reg-imm buf d 1)
              (let ((pb (vreg-phys vb)))
                (if pb (emit-imul-reg-reg buf d pb)
                    (let ((tmp (if (eq d 'rax) 'r13 'rax)))
                      (emit-push buf tmp) (emit-load-vreg buf vb tmp)
                      (emit-imul-reg-reg buf d tmp) (emit-pop buf tmp))))
              (maybe-store-scratch buf vd)))))

        ((op= +op-add-checked+)
         ;; Tagged + with bignum overflow promotion.  tag(a)+tag(b)=2(a+b)=tag(a+b)
         ;; directly (no untag needed); ADD sets OF iff a+b leaves fixnum range.
         ;; Sum into R13 (saved) so va/vb vregs stay intact for the slow call.
         ;; Same full caller-save ABI as op-mul-checked (GENERIC-ADD is a full
         ;; Lisp call that clobbers all caller-saved regs and may GC).
         (let* ((vd (first operands)) (va (second operands)) (vb (third operands))
                (d (dest-phys-or-scratch vd))
                (ga-label *x64-genadd-label*)
                (ga-entry (when (and (not ga-label) *x64-jit-mode*)
                            (%x64-jit-genarith-entry "GENERIC-ADD"))))
           (cond
             ((or ga-label ga-entry)
              (let ((done (make-label)))
                (emit-push buf 'r13)
                (emit-load-vreg buf va 'r13)
                (let ((pb (vreg-phys vb)))
                  (if pb (emit-add-reg-reg buf 'r13 pb)
                      (progn (emit-push buf 'rax) (emit-load-vreg buf vb 'rax)
                             (emit-add-reg-reg buf 'r13 'rax) (emit-pop buf 'rax))))
                (emit-jcc buf :no done)
                ;; --- overflow slow path: GENERIC-ADD(va, vb) ---
                (emit-push buf 'rsi) (emit-push buf 'rdi)
                (emit-push buf 'r8)  (emit-push buf 'r9)
                (emit-push buf 'rcx) (emit-push buf 'rdx)
                (emit-push buf 'r10) (emit-push buf 'r11)
                (emit-push buf 'rbx)
                (emit-x64-generic-arith-args buf va vb)
                (emit-tls-prefix buf)                  ; nargs is per-thread
                (emit-bytes buf #xC7 #x04 #x25 #x50 #x01 #x00 #x10 #x02 #x00 #x00 #x00) ; [nargs]=2
                (if ga-label
                    (emit-call buf ga-label)
                    (progn (emit-mov-reg-imm buf 'rax ga-entry) ; movabs rax, GENERIC-ADD
                           (emit-call-reg buf 'rax)))
                (emit-mov-reg-reg buf 'r13 'rax)
                (emit-pop buf 'rbx)
                (emit-pop buf 'r11) (emit-pop buf 'r10)
                (emit-pop buf 'rdx) (emit-pop buf 'rcx)
                (emit-pop buf 'r9)  (emit-pop buf 'r8)
                (emit-pop buf 'rdi) (emit-pop buf 'rsi)
                (emit-label buf done)
                (emit-mov-reg-reg buf d 'r13)
                (emit-pop buf 'r13)
                (maybe-store-scratch buf vd)))
             ((and (eq (vreg-phys vb) d) (not (eq (vreg-phys va) d)))
              ;; Vb lives in D and Va does not: loading Va there lost Vb.
              ;; R13 (saved) takes Vb first (EMIT-ALU-RRR's fix).
              (emit-push buf 'r13) (emit-mov-reg-reg buf 'r13 d)
              (emit-load-vreg buf va d)
              (emit-add-reg-reg buf d 'r13) (emit-pop buf 'r13)
              (maybe-store-scratch buf vd))
             (t
              (emit-load-vreg buf va d)
              (let ((pb (vreg-phys vb)))
                (if pb (emit-add-reg-reg buf d pb)
                    (let ((tmp (if (eq d 'rax) 'r13 'rax)))
                      (emit-push buf tmp) (emit-load-vreg buf vb tmp)
                      (emit-add-reg-reg buf d tmp) (emit-pop buf tmp))))
              (maybe-store-scratch buf vd)))))

        ((op= +op-sub-checked+)
         ;; Tagged - with bignum overflow promotion.  tag(a)-tag(b)=2(a-b)=
         ;; tag(a-b) directly (no untag needed); SUB sets OF iff a-b leaves
         ;; fixnum range (e.g. (- 0 most-negative-fixnum) = 2^62).  Difference
         ;; into R13 (saved) so va/vb vregs stay intact for the slow call.
         ;; Same full caller-save ABI as op-add-checked (GENERIC-SUBTRACT is a
         ;; full Lisp call that clobbers all caller-saved regs and may GC).
         (let* ((vd (first operands)) (va (second operands)) (vb (third operands))
                (d (dest-phys-or-scratch vd))
                (gs-label *x64-gensub-label*)
                (gs-entry (when (and (not gs-label) *x64-jit-mode*)
                            (%x64-jit-genarith-entry "GENERIC-SUBTRACT"))))
           (cond
             ((or gs-label gs-entry)
              (let ((done (make-label)))
                (emit-push buf 'r13)
                (emit-load-vreg buf va 'r13)
                (let ((pb (vreg-phys vb)))
                  (if pb (emit-sub-reg-reg buf 'r13 pb)
                      (progn (emit-push buf 'rax) (emit-load-vreg buf vb 'rax)
                             (emit-sub-reg-reg buf 'r13 'rax) (emit-pop buf 'rax))))
                (emit-jcc buf :no done)
                ;; --- overflow slow path: GENERIC-SUBTRACT(va, vb) ---
                (emit-push buf 'rsi) (emit-push buf 'rdi)
                (emit-push buf 'r8)  (emit-push buf 'r9)
                (emit-push buf 'rcx) (emit-push buf 'rdx)
                (emit-push buf 'r10) (emit-push buf 'r11)
                (emit-push buf 'rbx)
                (emit-x64-generic-arith-args buf va vb)
                (emit-tls-prefix buf)                  ; nargs is per-thread
                (emit-bytes buf #xC7 #x04 #x25 #x50 #x01 #x00 #x10 #x02 #x00 #x00 #x00) ; [nargs]=2
                (if gs-label
                    (emit-call buf gs-label)
                    (progn (emit-mov-reg-imm buf 'rax gs-entry) ; movabs rax, GENERIC-SUBTRACT
                           (emit-call-reg buf 'rax)))
                (emit-mov-reg-reg buf 'r13 'rax)
                (emit-pop buf 'rbx)
                (emit-pop buf 'r11) (emit-pop buf 'r10)
                (emit-pop buf 'rdx) (emit-pop buf 'rcx)
                (emit-pop buf 'r9)  (emit-pop buf 'r8)
                (emit-pop buf 'rdi) (emit-pop buf 'rsi)
                (emit-label buf done)
                (emit-mov-reg-reg buf d 'r13)
                (emit-pop buf 'r13)
                (maybe-store-scratch buf vd)))
             ((and (eq (vreg-phys vb) d) (not (eq (vreg-phys va) d)))
              ;; Vb lives in D and Va does not: loading Va there lost Vb.
              ;; R13 (saved) takes Vb first (EMIT-ALU-RRR's fix).
              (emit-push buf 'r13) (emit-mov-reg-reg buf 'r13 d)
              (emit-load-vreg buf va d)
              (emit-sub-reg-reg buf d 'r13) (emit-pop buf 'r13)
              (maybe-store-scratch buf vd))
             (t
              (emit-load-vreg buf va d)
              (let ((pb (vreg-phys vb)))
                (if pb (emit-sub-reg-reg buf d pb)
                    (let ((tmp (if (eq d 'rax) 'r13 'rax)))
                      (emit-push buf tmp) (emit-load-vreg buf vb tmp)
                      (emit-sub-reg-reg buf d tmp) (emit-pop buf tmp))))
              (maybe-store-scratch buf vd)))))

        ((op= +op-mul26lo+)
         ;; (mul26lo Vd Va Vb) — low 26 bits of untag(Va)*untag(Vb), tagged
         ;; On x64: untag both, IMUL (64-bit result is enough), AND 0x3FFFFFF, retag
         (let* ((vd (first operands))
                (va (second operands))
                (vb (third operands))
                (d (dest-phys-or-scratch vd)))
           (if (eq (vreg-phys vb) d)
               ;; Vb lives in D (D = RAX for VR or a spilled Vd): loading and
               ;; untagging Va in D first lost it (with Va = Vb, untagged it
               ;; twice).  R13 (saved) takes Vb first here.
               (progn
                 (emit-push buf 'r13)
                 (emit-mov-reg-reg buf 'r13 d)
                 (emit-sar-reg-imm buf 'r13 1)  ; untag vb
                 (emit-load-vreg buf va d)
                 (emit-sar-reg-imm buf d 1)     ; untag va
                 (emit-imul-reg-reg buf d 'r13)
                 (emit-pop buf 'r13))
               (progn
                 (emit-load-vreg buf va d)
                 (emit-sar-reg-imm buf d 1)        ; untag va
                 (let ((pb (vreg-phys vb)))
                   (if pb
                       (progn
                         (emit-push buf 'r13)
                         (emit-mov-reg-reg buf 'r13 pb)
                         (emit-sar-reg-imm buf 'r13 1)  ; untag vb
                         (emit-imul-reg-reg buf d 'r13)
                         (emit-pop buf 'r13))
                       (progn
                         (let ((tmp (if (eq d 'rax) 'r13 'rax)))
                           (emit-push buf tmp)
                           (emit-load-vreg buf vb tmp)
                           (emit-sar-reg-imm buf tmp 1)
                           (emit-imul-reg-reg buf d tmp)
                           (emit-pop buf tmp)))))))
           (emit-and-reg-imm buf d #x3FFFFFF)
           (emit-shl-reg-imm buf d 1)         ; retag
           (maybe-store-scratch buf vd)))

        ((op= +op-mul26hi+)
         ;; (mul26hi Vd Va Vb) — bits 26+ of untag(Va)*untag(Vb), tagged
         ;; On x64: untag both, IMUL, SHR 26, retag
         (let* ((vd (first operands))
                (va (second operands))
                (vb (third operands))
                (d (dest-phys-or-scratch vd)))
           (if (eq (vreg-phys vb) d)
               ;; Vb lives in D (D = RAX for VR or a spilled Vd): loading and
               ;; untagging Va in D first lost it (with Va = Vb, untagged it
               ;; twice).  R13 (saved) takes Vb first here.
               (progn
                 (emit-push buf 'r13)
                 (emit-mov-reg-reg buf 'r13 d)
                 (emit-sar-reg-imm buf 'r13 1)  ; untag vb
                 (emit-load-vreg buf va d)
                 (emit-sar-reg-imm buf d 1)     ; untag va
                 (emit-imul-reg-reg buf d 'r13)
                 (emit-pop buf 'r13))
               (progn
                 (emit-load-vreg buf va d)
                 (emit-sar-reg-imm buf d 1)        ; untag va
                 (let ((pb (vreg-phys vb)))
                   (if pb
                       (progn
                         (emit-push buf 'r13)
                         (emit-mov-reg-reg buf 'r13 pb)
                         (emit-sar-reg-imm buf 'r13 1)  ; untag vb
                         (emit-imul-reg-reg buf d 'r13)
                         (emit-pop buf 'r13))
                       (progn
                         (let ((tmp (if (eq d 'rax) 'r13 'rax)))
                           (emit-push buf tmp)
                           (emit-load-vreg buf vb tmp)
                           (emit-sar-reg-imm buf tmp 1)
                           (emit-imul-reg-reg buf d tmp)
                           (emit-pop buf tmp)))))))
           (emit-shr-reg-imm buf d 26)
           (emit-shl-reg-imm buf d 1)         ; retag
           (maybe-store-scratch buf vd)))

        ((or (op= +op-mulsplit-lo+) (op= +op-mulsplit-hi+))
         ;; (mulsplit-lo/hi Vd Va Vb k) — the SIGNED 128-bit product
         ;; untag(Va)*untag(Vb) split at bit K: LO = bits [0,K), HI = product
         ;; >> K (arithmetic), each retagged.  One-operand IMUL writes RDX:RAX
         ;; implicitly and R13 (the closure env) holds the multiplier, so all
         ;; three are saved; every operand is READ before any of them is
         ;; written, and the result is stored only after RAX/RDX are restored,
         ;; so Vd/Va/Vb may each be RAX, RDX or a spill slot.
         (let* ((vd (first operands))
                (va (second operands))
                (vb (third operands))
                (k (fourth operands)))
           (emit-push buf 'r13)
           (emit-push buf 'rdx)
           (emit-push buf 'rax)
           (emit-load-vreg buf vb 'r13)
           (emit-sar-reg-imm buf 'r13 1)        ; untag vb
           (emit-load-vreg buf va 'rax)
           (emit-sar-reg-imm buf 'rax 1)        ; untag va
           (emit-imul1-reg buf 'r13)            ; RDX:RAX = va * vb, signed
           (if (op= +op-mulsplit-hi+)
               (emit-shrd-reg-reg-imm buf 'rax 'rdx k)  ; RAX = (RDX:RAX) >> k
               (progn                                     ; RAX = low k bits
                 (emit-shl-reg-imm buf 'rax (- 64 k))
                 (emit-shr-reg-imm buf 'rax (- 64 k))))
           (emit-shl-reg-imm buf 'rax 1)        ; retag
           (emit-mov-reg-reg buf 'r13 'rax)
           (emit-pop buf 'rax)
           (emit-pop buf 'rdx)
           (emit-store-vreg buf vd 'r13)
           (emit-pop buf 'r13)))

        ((op= +op-mul64lo+)
         ;; (mul64lo Vd Va Vb) — low 64 bits of raw Va*Vb (no tag/untag)
         ;; On x64: MOV RAX, Va; MUL Vb → RDX:RAX; result in RAX
         (let* ((vd (first operands))
                (va (second operands))
                (vb (third operands)))
           ;; Vb in VR (RAX) is gone once Va is loaded there: MUL commutes, so
           ;; take VR as the RAX operand.
           (when (and (eq (vreg-phys vb) 'rax) (not (eq (vreg-phys va) 'rax)))
             (rotatef va vb))
           ;; Save RDX (V6) — MUL clobbers it -- unless Vd is V6 (RDX): the
           ;; restore then overwrote the product.
           (unless (= vd 6) (emit-push buf 'rdx))
           ;; Load Va into RAX
           (emit-load-vreg buf va 'rax)
           ;; Get Vb into a register for MUL
           (let ((pb (vreg-phys vb)))
             (if pb
                 ;; MUL r/m64: REX.W F7 /4  (unsigned multiply RDX:RAX = RAX * r/m)
                 (emit-mul-reg buf pb)
                 (progn
                   (emit-push buf 'r13)
                   (emit-load-vreg buf vb 'r13)
                   (emit-mul-reg buf 'r13)
                   (emit-pop buf 'r13))))
           ;; Result (low 64) is in RAX
           (emit-store-vreg buf vd 'rax)
           (unless (= vd 6) (emit-pop buf 'rdx))))

        ((op= +op-mul64hi+)
         ;; (mul64hi Vd Va Vb) — high 64 bits of raw Va*Vb (no tag/untag)
         ;; On x64: MOV RAX, Va; MUL Vb → RDX:RAX; result in RDX
         (let* ((vd (first operands))
                (va (second operands))
                (vb (third operands)))
           ;; Vb in VR (RAX) is gone once Va is loaded there: MUL commutes, so
           ;; take VR as the RAX operand.
           (when (and (eq (vreg-phys vb) 'rax) (not (eq (vreg-phys va) 'rax)))
             (rotatef va vb))
           ;; Save RDX (V6) unless Vd is V6 (RDX)
           (unless (= vd 6) (emit-push buf 'rdx))
           ;; Load Va into RAX
           (emit-load-vreg buf va 'rax)
           ;; Get Vb into a register for MUL
           (let ((pb (vreg-phys vb)))
             (if pb
                 (emit-mul-reg buf pb)
                 (progn
                   (emit-push buf 'r13)
                   (emit-load-vreg buf vb 'r13)
                   (emit-mul-reg buf 'r13)
                   (emit-pop buf 'r13))))
           ;; Result (high 64) is in RDX
           (emit-store-vreg buf vd 'rdx)
           (unless (= vd 6) (emit-pop buf 'rdx))))

        ((op= +op-acc128+)
         ;; (acc128 Vaddr Vlo Vhi) — mem128[Vaddr] += Vhi:Vlo (raw)
         ;; On x64: ADD [addr], lo; ADC [addr+8], hi
         (let ((vaddr (first operands))
               (vlo (second operands))
               (vhi (third operands)))
           ;; Save scratch regs
           (emit-push buf 'r13)
           ;; Load addr into r13
           (emit-load-vreg buf vaddr 'r13)
           ;; Load lo into RAX (save/restore around it)
           (emit-push buf 'rax)
           (emit-load-vreg buf vlo 'rax)
           ;; ADD [r13], RAX — sets carry flag
           (emit-add-mem-reg buf 'r13 'rax 0)
           ;; Load hi -- from the pushed RAX when hi is VR and lo was not:
           ;; RAX holds lo by now.
           (if (and (eq (vreg-phys vhi) 'rax) (not (eq (vreg-phys vlo) 'rax)))
               (emit-mov-reg-mem buf 'rax 'rsp 0)
               (emit-load-vreg buf vhi 'rax))
           ;; ADC [r13+8], RAX — add with carry
           (emit-adc-mem-reg buf 'r13 'rax 8)
           ;; Restore
           (emit-pop buf 'rax)
           (emit-pop buf 'r13)))

        ((op= +op-div+)
         ;; (div Vd Va Vb) — tagged fixnum division
         ;; IDIV divides RDX:RAX by operand; quotient in RAX.
         ;; Must save both operands to stack first since IDIV clobbers
         ;; RAX and RDX, and CQO clobbers RDX — any of which may hold
         ;; Va or Vb (V5=RCX, V6=RDX, VR=RAX).
         (let ((vd (first operands))
               (va (second operands))
               (vb (third operands)))
           (emit-divmod-operands buf va vb)
           ;; CQO: sign-extend RAX → RDX:RAX (safe: Vb is in RCX)
           (emit-bytes buf #x48 #x99)
           ;; IDIV RCX: RAX = quotient, RDX = remainder
           (emit-bytes buf #x48 #xF7 #xF9)
           ;; Re-tag quotient: SHL RAX, 1
           (emit-shl-reg-imm buf 'rax 1)
           (emit-store-vreg buf vd 'rax)))

        ((op= +op-mod+)
         ;; (mod Vd Va Vb) — tagged fixnum modulus
         ;; Same stack-save approach as div to avoid register clobbering.
         (let ((vd (first operands))
               (va (second operands))
               (vb (third operands)))
           (emit-divmod-operands buf va vb)
           (emit-bytes buf #x48 #x99)         ; CQO
           (emit-bytes buf #x48 #xF7 #xF9)    ; IDIV RCX
           ;; Remainder in RDX → re-tag
           (emit-shl-reg-imm buf 'rdx 1)
           (emit-store-vreg buf vd 'rdx)))

        ((op= +op-neg+)
         ;; (neg Vd Vs) — negate tagged fixnum
         ;; NEG preserves the tag for fixnums: -(n<<1) = (-n)<<1
         (let* ((vd (first operands))
                (vs (second operands))
                (d (dest-phys-or-scratch vd)))
           (emit-load-vreg buf vs d)
           ;; NEG r64: REX.W F7 /3
           (emit-neg-reg buf d)
           (maybe-store-scratch buf vd)))

        ((op= +op-inc+)
         ;; (inc Vd) — add tagged fixnum 1 (= raw 2)
         (let* ((vd (first operands))
                (phys (vreg-phys vd)))
           (if phys
               (emit-add-reg-imm buf phys 2)
               (progn
                 (emit-load-vreg buf vd +scratch-reg+)
                 (emit-add-reg-imm buf +scratch-reg+ 2)
                 (emit-store-vreg buf vd +scratch-reg+)))))

        ((op= +op-dec+)
         ;; (dec Vd) — subtract tagged fixnum 1 (= raw 2)
         (let* ((vd (first operands))
                (phys (vreg-phys vd)))
           (if phys
               (emit-sub-reg-imm buf phys 2)
               (progn
                 (emit-load-vreg buf vd +scratch-reg+)
                 (emit-sub-reg-imm buf +scratch-reg+ 2)
                 (emit-store-vreg buf vd +scratch-reg+)))))

        ;; ============================================
        ;; Bitwise Operations
        ;; ============================================
        ((op= +op-and+)
         ;; (and Vd Va Vb) — bitwise AND (tag-preserving for fixnums)
         (let ((vd (first operands))
               (va (second operands))
               (vb (third operands)))
           (emit-alu-rrr buf #'emit-and-reg-reg vd va vb)))

        ((op= +op-or+)
         ;; (or Vd Va Vb)
         (let ((vd (first operands))
               (va (second operands))
               (vb (third operands)))
           (emit-alu-rrr buf #'emit-or-reg-reg vd va vb)))

        ((op= +op-xor+)
         ;; (xor Vd Va Vb)
         (let ((vd (first operands))
               (va (second operands))
               (vb (third operands)))
           (emit-alu-rrr buf #'emit-xor-reg-reg vd va vb)))

        ((op= +op-shl+)
         ;; (shl Vd Vs imm8) — shift left by immediate
         (let* ((vd (first operands))
                (vs (second operands))
                (count (third operands))
                (d (dest-phys-or-scratch vd)))
           (emit-load-vreg buf vs d)
           ;; x86 masks the count to 6 bits; a left shift of 64 or more is 0 (as :shr).
           (if (>= count 64)
               (emit-mov-reg-imm buf d 0)
               (emit-shl-reg-imm buf d count))
           (maybe-store-scratch buf vd)))

        ((op= +op-shr+)
         ;; (shr Vd Vs imm8) — logical shift right
         (let* ((vd (first operands))
                (vs (second operands))
                (count (third operands))
                (d (dest-phys-or-scratch vd)))
           (emit-load-vreg buf vs d)
           ;; x86 masks the count to 6 bits; a logical shift of 64 or more is 0.
           (if (>= count 64)
               (emit-mov-reg-imm buf d 0)
               (emit-shr-reg-imm buf d count))
           (maybe-store-scratch buf vd)))

        ((op= +op-sar+)
         ;; (sar Vd Vs imm8) — arithmetic shift right
         (let* ((vd (first operands))
                (vs (second operands))
                (count (third operands))
                (d (dest-phys-or-scratch vd)))
           (emit-load-vreg buf vs d)
           ;; x86 masks the count to 6 bits; 63 IS every larger arithmetic
           ;; right shift (the sign fill).
           (emit-sar-reg-imm buf d (min count 63))
           (maybe-store-scratch buf vd)))

        ((or (op= +op-shlv+) (op= +op-sarv+))
         ;; (shlv/sarv Vd Vs Vc) — shift the TAGGED word Vs by the TAGGED fixnum
         ;; count Vc: the VALUE-level contract the aarch64 arm and the
         ;; interpreter already implement (both untag the count).  This arm
         ;; used to load the count into CL still tagged — a shift by 2k — and,
         ;; with Vd in RCX, overwrote the source with the count before
         ;; shifting.  Neither was reachable (no x64 compile path emitted these
         ;; opcodes); compile-ash's runtime variable-count path now does.
         ;; The source is shifted in R13 and the count untagged in RCX, both
         ;; saved, so Vd/Vs/Vc may be any register or spill slot.  SARV leaves
         ;; the tag bit to the caller's mask, as on aarch64.
         (let* ((vd (first operands))
                (vs (second operands))
                (vc (third operands)))
           (emit-push buf 'r13)
           (emit-push buf 'rcx)
           (emit-load-vreg buf vs 'r13)
           (emit-load-vreg buf vc 'rcx)
           (emit-sar-reg-imm buf 'rcx 1)        ; untag the count
           (if (op= +op-shlv+)
               (emit-shl-reg-cl buf 'r13)
               (emit-sar-reg-cl buf 'r13))
           (emit-pop buf 'rcx)
           (emit-store-vreg buf vd 'r13)
           (emit-pop buf 'r13)))

        ((op= +op-ldb+)
         ;; (ldb Vd Vs pos:imm8 size:imm8) — bit field extract
         ;; Shift right by pos, mask to size bits
         (let* ((vd (first operands))
                (vs (second operands))
                (pos (third operands))
                (size (fourth operands))
                (d (dest-phys-or-scratch vd))
                (mask (1- (ash 1 size))))
           (emit-load-vreg buf vs d)
           (when (> pos 0)
             (emit-shr-reg-imm buf d pos))
           ;; AND takes a sign-extended imm32, so a mask of 32 bits or more
           ;; came out as -1 (or worse): clear the top bits by shifts instead.
           (cond ((>= size 64))
                 ((>= size 32)
                  (emit-shl-reg-imm buf d (- 64 size))
                  (emit-shr-reg-imm buf d (- 64 size)))
                 (t (emit-and-reg-imm buf d mask)))
           (maybe-store-scratch buf vd)))

        ;; ============================================
        ;; Comparison
        ;; ============================================
        ((op= +op-cmp+)
         ;; (cmp Va Vb) — sets CPU flags
         (let ((va (first operands))
               (vb (second operands)))
           (let ((pa (vreg-phys va))
                 (pb (vreg-phys vb)))
             (cond
               ;; Both physical
               ((and pa pb)
                (emit-cmp-reg-reg buf pa pb))
               ;; Va physical, Vb spilled
               ((and pa (null pb))
                (emit-push buf 'r13)          ; not RAX: Va may be VR
                (emit-load-vreg buf vb 'r13)
                (emit-cmp-reg-reg buf pa 'r13)
                (emit-pop buf 'r13))
               ;; Va spilled, Vb physical
               ((and (null pa) pb)
                (emit-push buf 'r13)          ; not RAX: Vb may be VR
                (emit-load-vreg buf va 'r13)
                (emit-cmp-reg-reg buf 'r13 pb)
                (emit-pop buf 'r13))
               ;; Both spilled
               (t
                (emit-push buf 'rax)
                (emit-push buf 'r13)
                (emit-load-vreg buf va 'rax)
                (emit-load-vreg buf vb 'r13)
                (emit-cmp-reg-reg buf 'rax 'r13)
                (emit-pop buf 'r13)
                (emit-pop buf 'rax))))))

        ;; (cmp-imm Va imm32) / (test-imm Va imm32): the sign-extended
        ;; immediate straight into CMP / TEST r/m64, imm.
        ((or (op= +op-cmp-imm+) (op= +op-test-imm+))
         (let* ((va (first operands))
                (imm (%imm32-signed (second operands)))
                (pa (vreg-phys va))
                (r (or pa 'rax)))
           (unless pa
             (emit-push buf 'rax)
             (emit-load-vreg buf va 'rax))
           (if (op= +op-cmp-imm+)
               (emit-cmp-reg-imm buf r imm)
               (emit-test-reg-imm buf r imm))
           (unless pa
             (emit-pop buf 'rax))))

        ((op= +op-test+)
         ;; (test Va Vb) — AND, sets flags, discards result
         (let ((va (first operands))
               (vb (second operands)))
           (let ((pa (vreg-phys va))
                 (pb (vreg-phys vb)))
             (cond
               ((and pa pb)
                (emit-test-reg-reg buf pa pb))
               ((and pa (null pb))
                (emit-push buf 'r13)          ; not RAX: Va may be VR
                (emit-load-vreg buf vb 'r13)
                (emit-test-reg-reg buf pa 'r13)
                (emit-pop buf 'r13))
               ((and (null pa) pb)
                (emit-push buf 'r13)          ; not RAX: Vb may be VR
                (emit-load-vreg buf va 'r13)
                (emit-test-reg-reg buf 'r13 pb)
                (emit-pop buf 'r13))
               (t
                (emit-push buf 'rax)
                (emit-push buf 'r13)
                (emit-load-vreg buf va 'rax)
                (emit-load-vreg buf vb 'r13)
                (emit-test-reg-reg buf 'rax 'r13)
                (emit-pop buf 'r13)
                (emit-pop buf 'rax))))))

        ;; ============================================
        ;; Branches
        ;; ============================================
        ;;
        ;; MVM branch offsets are 16-bit signed, relative to the end
        ;; of the branch instruction in the MVM bytecode stream.
        ;; We compute the absolute MVM target position and emit a
        ;; Jcc/JMP to the corresponding native label.

        ((op= +op-br+)
         ;; (br off16) — unconditional branch
         (let* ((off (first operands))
                (target-pos (+ mvm-next-pos off))
                (label (ensure-label-at state target-pos)))
           (emit-jmp buf label)))

        ((op= +op-beq+)
         (let* ((off (first operands))
                (target-pos (+ mvm-next-pos off))
                (label (ensure-label-at state target-pos)))
           (emit-jcc buf :e label)))

        ((op= +op-bne+)
         (let* ((off (first operands))
                (target-pos (+ mvm-next-pos off))
                (label (ensure-label-at state target-pos)))
           (emit-jcc buf :ne label)))

        ((op= +op-blt+)
         (let* ((off (first operands))
                (target-pos (+ mvm-next-pos off))
                (label (ensure-label-at state target-pos)))
           (emit-jcc buf :l label)))

        ((op= +op-bge+)
         (let* ((off (first operands))
                (target-pos (+ mvm-next-pos off))
                (label (ensure-label-at state target-pos)))
           (emit-jcc buf :ge label)))

        ((op= +op-ble+)
         (let* ((off (first operands))
                (target-pos (+ mvm-next-pos off))
                (label (ensure-label-at state target-pos)))
           (emit-jcc buf :le label)))

        ((op= +op-bgt+)
         (let* ((off (first operands))
                (target-pos (+ mvm-next-pos off))
                (label (ensure-label-at state target-pos)))
           (emit-jcc buf :g label)))

        ((op= +op-bnull+)
         ;; (bnull Vs off16) — compare Vs against R15 (NIL), branch if equal
         (let* ((vs (first operands))
                (off (second operands))
                (target-pos (+ mvm-next-pos off))
                (label (ensure-label-at state target-pos))
                (ps (vreg-phys vs)))
           (if ps
               (emit-cmp-reg-reg buf ps 'r15)
               (progn
                 (emit-push buf 'rax)
                 (emit-load-vreg buf vs 'rax)
                 (emit-cmp-reg-reg buf 'rax 'r15)
                 (emit-pop buf 'rax)))
           (emit-jcc buf :e label)))

        ((op= +op-bnnull+)
         ;; (bnnull Vs off16) — branch if Vs is not NIL
         (let* ((vs (first operands))
                (off (second operands))
                (target-pos (+ mvm-next-pos off))
                (label (ensure-label-at state target-pos))
                (ps (vreg-phys vs)))
           (if ps
               (emit-cmp-reg-reg buf ps 'r15)
               (progn
                 (emit-push buf 'rax)
                 (emit-load-vreg buf vs 'rax)
                 (emit-cmp-reg-reg buf 'rax 'r15)
                 (emit-pop buf 'rax)))
           (emit-jcc buf :ne label)))

        ;; ============================================
        ;; List Operations
        ;; ============================================
        ((op= +op-car+)
         ;; (car Vd Vs) — load car: [Vs - 1] (untag cons ptr)
         ;;
         ;; The bare deref is intentional.  CL semantics say (car X) on a
         ;; non-cons (other than NIL) signals a TYPE-ERROR.  Modus
         ;; achieves that by faulting: the in-process SIGSEGV handler at
         ;; #x0520 converts the SEGV into a condition, handler-case
         ;; catches it, and *.ERROR.* tests get the T they expect.  An
         ;; earlier bug-6 fix attempt added a tag-check + return-NIL
         ;; fast-path here; that closed our 4 markers and -90 ANSI
         ;; *.ERROR.* tests because silently returning NIL is NOT what
         ;; ANSI says car-of-fixnum should do.  See
         ;; fragility-open-problem.md "bug 6 misdiagnosis (2026-04-28)"
         ;; for the full debrief.
         (let* ((vd (first operands))
                (vs (second operands))
                (d (dest-phys-or-scratch vd))
                (ps (vreg-phys vs)))
           (if ps
               (emit-mov-reg-mem buf d ps -1)
               (progn
                 ;; Load Vs into temp, then deref
                 (let ((tmp (if (eq d 'rax) 'r13 'rax)))
                   (emit-push buf tmp)
                   (emit-load-vreg buf vs tmp)
                   (emit-mov-reg-mem buf d tmp -1)
                   (emit-pop buf tmp))))
           (maybe-store-scratch buf vd)))

        ((op= +op-cdr+)
         ;; (cdr Vd Vs) — load cdr: [Vs + 7] (-1 + 8)
         ;; See +op-car+ for why no tag-check here.
         (let* ((vd (first operands))
                (vs (second operands))
                (d (dest-phys-or-scratch vd))
                (ps (vreg-phys vs)))
           (if ps
               (emit-mov-reg-mem buf d ps 7)
               (progn
                 (let ((tmp (if (eq d 'rax) 'r13 'rax)))
                   (emit-push buf tmp)
                   (emit-load-vreg buf vs tmp)
                   (emit-mov-reg-mem buf d tmp 7)
                   (emit-pop buf tmp))))
           (maybe-store-scratch buf vd)))

        ((op= +op-cons+)
         ;; (cons Vd Va Vb) — allocate cons cell via bump allocator
         ;; [R12+0] = car (Va), [R12+8] = cdr (Vb)
         ;; result = R12 | 1 (cons tag), R12 += 16
         (let* ((vd (first operands))
                (va (second operands))
                (vb (third operands))
                (d (dest-phys-or-scratch vd)))
           (if (and (null (vreg-phys va)) (eq (vreg-phys vb) +scratch-reg+))
               ;; The car is spilled, so it is loaded through RAX -- and the
               ;; cdr is VR, which IS RAX: store the cdr first, then the car.
               ;; (Car first made the cdr a copy of the car.)
               (progn
                 (emit-mov-mem-reg buf 'r12 +scratch-reg+ 8)
                 (emit-load-vreg buf va +scratch-reg+)
                 (emit-mov-mem-reg buf 'r12 +scratch-reg+ 0))
               (progn
                 ;; Store car
                 (let ((pa (vreg-phys va)))
                   (if pa
                       (emit-mov-mem-reg buf 'r12 pa 0)
                       (progn
                         (emit-load-vreg buf va +scratch-reg+)
                         (emit-mov-mem-reg buf 'r12 +scratch-reg+ 0))))
                 ;; Store cdr
                 (let ((pb (vreg-phys vb)))
                   (if pb
                       (emit-mov-mem-reg buf 'r12 pb 8)
                       (progn
                         (emit-load-vreg buf vb +scratch-reg+)
                         (emit-mov-mem-reg buf 'r12 +scratch-reg+ 8))))))
           ;; MCGC object-start bit (R12 still = cons base).
           (emit-mcgc-set-start-bit buf 'r12)
           ;; ...and the CONS-KIND bit (this start IS a cons) — out-of-line
           ;; CALL (5B) to the shared setter, which reads R12.
           (emit-mcgc-call-cons-bit buf)
           ;; Result = R12 + 1 (cons tag)
           (emit-lea buf d 'r12 1)
           ;; Advance alloc pointer
           (emit-add-reg-imm buf 'r12 16)
           (maybe-store-scratch buf vd)))

        ((op= +op-setcar+)
         ;; (setcar Vd Vs) — [Vd - 1] = Vs (write through cons tag)
         (let* ((vd (first operands))
                (vs (second operands))
                (pd (vreg-phys vd))
                (ps (vreg-phys vs)))
           (emit-shared-store-guard buf state vd vs)
           (emit-x64-card-barrier buf state vd -1)
           (cond
             ((and pd ps)
              (emit-mov-mem-reg buf pd ps -1))
             ;; One operand spilled: it goes through RAX -- unless the OTHER one
             ;; is VR, which is RAX (the load then overwrote it: the store
             ;; wrote the address into itself, or went to [value + off]).
             ;; R13 then.
             ((and pd (null ps))
              (let ((tmp (if (eq pd 'rax) 'r13 'rax)))
                (emit-push buf tmp)
                (emit-load-vreg buf vs tmp)
                (emit-mov-mem-reg buf pd tmp -1)
                (emit-pop buf tmp)))
             ((and (null pd) ps)
              (let ((tmp (if (eq ps 'rax) 'r13 'rax)))
                (emit-push buf tmp)
                (emit-load-vreg buf vd tmp)
                (emit-mov-mem-reg buf tmp ps -1)
                (emit-pop buf tmp)))
             (t
              (emit-push buf 'rax)
              (emit-push buf 'r13)
              (emit-load-vreg buf vd 'rax)
              (emit-load-vreg buf vs 'r13)
              (emit-mov-mem-reg buf 'rax 'r13 -1)
              (emit-pop buf 'r13)
              (emit-pop buf 'rax)))))

        ((op= +op-setcdr+)
         ;; (setcdr Vd Vs) — [Vd + 7] = Vs
         (let* ((vd (first operands))
                (vs (second operands))
                (pd (vreg-phys vd))
                (ps (vreg-phys vs)))
           (emit-shared-store-guard buf state vd vs)
           (emit-x64-card-barrier buf state vd 7)
           (cond
             ((and pd ps)
              (emit-mov-mem-reg buf pd ps 7))
             ;; One operand spilled: it goes through RAX -- unless the OTHER one
             ;; is VR, which is RAX (the load then overwrote it: the store
             ;; wrote the address into itself, or went to [value + off]).
             ;; R13 then.
             ((and pd (null ps))
              (let ((tmp (if (eq pd 'rax) 'r13 'rax)))
                (emit-push buf tmp)
                (emit-load-vreg buf vs tmp)
                (emit-mov-mem-reg buf pd tmp 7)
                (emit-pop buf tmp)))
             ((and (null pd) ps)
              (let ((tmp (if (eq ps 'rax) 'r13 'rax)))
                (emit-push buf tmp)
                (emit-load-vreg buf vd tmp)
                (emit-mov-mem-reg buf tmp ps 7)
                (emit-pop buf tmp)))
             (t
              (emit-push buf 'rax)
              (emit-push buf 'r13)
              (emit-load-vreg buf vd 'rax)
              (emit-load-vreg buf vs 'r13)
              (emit-mov-mem-reg buf 'rax 'r13 7)
              (emit-pop buf 'r13)
              (emit-pop buf 'rax)))))

        ((op= +op-consp+)
         ;; (consp Vd Vs) — test low bit for cons tag (0x01)
         ;; Must exclude NIL (0xDEAD0001 has cons tag but is not a cons)
         ;; Result: T or NIL in Vd
         (let* ((vd (first operands))
                (vs (second operands))
                (d (dest-phys-or-scratch vd))
                (false-label (make-label))
                (true-label (make-label))
                (end-label (make-label)))
           (emit-load-vreg buf vs d)
           ;; Check for nil first: nil is NOT a cons
           (emit-cmp-reg-reg buf d 'r15)
           (emit-jcc buf :e false-label)
           ;; Test low 4 bits: AND with 0x0F, compare to 0x01
           (let ((scratch d))
             (emit-and-reg-imm buf scratch #x0F)
             (emit-cmp-reg-imm buf scratch 1)
             (emit-jcc buf :e true-label))
           ;; Not a cons: load NIL
           (emit-label buf false-label)
           (emit-mov-reg-reg buf d 'r15)
           (emit-jmp buf end-label)
           ;; Is a cons: load T
           (emit-label buf true-label)
           (emit-li-short buf d #xDEAD1009)
           (emit-label buf end-label)
           (maybe-store-scratch buf vd)))

        ((op= +op-atom+)
         ;; (atom Vd Vs) — opposite of consp, but nil IS an atom
         (let* ((vd (first operands))
                (vs (second operands))
                (d (dest-phys-or-scratch vd))
                (true-label (make-label))
                (end-label (make-label)))
           (emit-load-vreg buf vs d)
           ;; Check for nil first: nil IS an atom
           (emit-cmp-reg-reg buf d 'r15)
           (emit-jcc buf :e true-label)
           ;; Test low 4 bits
           (emit-and-reg-imm buf d #x0F)
           (emit-cmp-reg-imm buf d 1)
           (emit-jcc buf :ne true-label)
           ;; Is a cons → atom returns NIL
           (emit-mov-reg-reg buf d 'r15)
           (emit-jmp buf end-label)
           ;; Not a cons (or nil) → atom returns T
           (emit-label buf true-label)
           (emit-li-short buf d #xDEAD1009)
           (emit-label buf end-label)
           (maybe-store-scratch buf vd)))

        ;; ============================================
        ;; Object Operations
        ;; ============================================
        ((op= +op-alloc-obj+)
         ;; (alloc-obj Vd count:imm16 subtag:imm8)
         ;; Allocate an object with COUNT elements from bump allocator.
         ;; Write header word at [R12]: (count << 8) | subtag
         ;; Result = R12 | 0x09 (object tag), advance R12 by (count+2)*8.
         ;; Elements start at offset 16 (8 byte header + 8 byte padding).
         (let* ((vd (first operands))
                (count (second operands))
                (subtag (third operands))
                (d (dest-phys-or-scratch vd))
                (header (logior (ash count 8) subtag))
                (alloc-bytes (logand (+ (* (+ count 2) 8) 15) (lognot 15))))
           ;; Write header
           (emit-mov-reg-imm buf +scratch-reg+ header)
           (emit-mov-mem-reg buf 'r12 +scratch-reg+ 0)
           ;; ---- Zero-initialise the payload (CRITICAL for GC correctness) ----
           ;; The Cheney scan (emit-gc-trampoline) is a FLAT word-by-word walk
           ;; from to_start..free_ptr that calls scan_word on EVERY word — it
           ;; does NOT respect object headers.  So any uninitialised payload
           ;; word (the +8 padding slot and the data slots) that a callsite has
           ;; not yet written is scanned as a potential root.  If such a garbage
           ;; word has low nibble 1/9 and lands in [from_start, from_end),
           ;; copy_object treats it as a live pointer, reads its target's first
           ;; word as a "header", and (if the size guard passes) writes a
           ;; forwarding pointer into that RANDOM from-space location —
           ;; clobbering whatever real object lives there.  This is the
           ;; allocation-pressure-dependent "#<?N>" heap corruption (a live
           ;; condition / keyword object's header overwritten mid-load).
           ;; Allocators that fill every slot before the next gc-check are safe,
           ;; but %intern-keyword / %make-symbol / %make-float / closures alloc
           ;; then run MORE allocating code (aset, puthash, cons) before slot-0
           ;; is written, opening the window.  Zeroing the payload makes every
           ;; not-yet-written word a fixnum 0 (nibble 0), which scan_word
           ;; ignores.  Header is at +0; the payload words are the +8 padding
           ;; word and the COUNT data words (offsets +16.. ) — COUNT+1 words.
           ;;
           ;; AND, for odd COUNT, the 16-byte ALIGNMENT-TAIL word after the
           ;; data.  It is past the object's data but inside its ALLOC-BYTES,
           ;; so the flat Cheney scan reads it like any other word and
           ;; copy_object copies it with the object.  Left unwritten it holds
           ;; whatever this memory held before -- and when that is a live-
           ;; looking pointer, the collector forwards it, keeps its target, and
           ;; carries the word along forever.  Every symbol is a 3-slot object:
           ;; measured, a cortez corpus read kept whole file texts, their
           ;; string streams and an old READ-CHAR &rest list alive through the
           ;; tail word of the symbols interned after them (CLUEI::NEW-Y +40),
           ;; ~0.2 MB per file until the heap ran out.  (This word was once
           ;; left alone because zeroing it shifted code layout and re-exposed
           ;; a separate define-package corruption; that cascade is gated.)
           ;; RAX (= +scratch-reg+) held the header and is free now; the LEA
           ;; for d happens after.
           (emit-bytes buf #x31 #xC0)               ; xor eax, eax  (rax = 0)
           (let ((off 8))
             (dotimes (i (+ count 1))
               (emit-mov-mem-reg buf 'r12 'rax off)  ; mov [r12+off], rax
               (incf off 8))
             (when (oddp count)
               (emit-mov-mem-reg buf 'r12 'rax off)))  ; the alignment tail
           ;; MCGC object-start bit (R12 still = object base).
           (emit-mcgc-set-start-bit buf 'r12)
           ;; Result = R12 | object-tag
           (emit-lea buf d 'r12 #x09)
           ;; Advance alloc pointer: (count+2)*8, aligned to 16
           (emit-add-reg-imm buf 'r12 alloc-bytes)
           (maybe-store-scratch buf vd)))

        ((op= +op-alloc-array+)
         ;; (alloc-array Vd Vcount) — dynamic array allocation
         ;; Vcount: UNTAGGED element count (compiler SAR'd it)
         ;; Allocates (count+1)*8 bytes, aligned to 16 (header + elements)
         ;; Header = (count << 8) | array-subtag
         ;; Result = R12 | 0x09 (object tag)
         ;;
         ;; Ordering note: do all scratch-RAX work FIRST (header build,
         ;; size calc, R12 advance) and compute d = R12-old + 9 LAST via
         ;; the saved R12-old on the stack.  Earlier code emitted
         ;; `LEA d, [R12+9]` BEFORE a `POP RAX`; when `d == RAX`
         ;; (because vd's phys reg was RAX, or vd was spilled and d
         ;; defaulted to scratch), the pop clobbered the array pointer
         ;; with the restored count.  Resulting array had length 0 and
         ;; the slot stored the aligned size instead of the pointer.
         (let* ((vd (first operands))
                (vcount (second operands))
                (d (dest-phys-or-scratch vd))
                (pc (vreg-phys vcount)))
           ;; Save R12-old on stack for final LEA.
           (emit-push buf 'r12)
           ;; Load count into scratch register.
           (if pc
               (emit-mov-reg-reg buf +scratch-reg+ pc)
               (emit-load-vreg buf vcount +scratch-reg+))
           ;; Save count on stack (will be clobbered by header build).
           (emit-push buf +scratch-reg+)
           ;; Build header: (count << 8) | subtag-array.
           (emit-shl-reg-imm buf +scratch-reg+ 8)
           (emit-or-reg-imm buf +scratch-reg+ #x32)  ; array subtag
           ;; Write header at [R12] (R12 still points to array base).
           (emit-mov-mem-reg buf 'r12 +scratch-reg+ 0)
           ;; MCGC object-start bit (R12 still = array base; the helper
           ;; saves/restores RAX so the header value it holds is irrelevant
           ;; — it is overwritten by the count pop on the next line).
           (emit-mcgc-set-start-bit buf 'r12)
           ;; Restore count, compute allocation size.
           (emit-pop buf +scratch-reg+)
           ;; size = (count + 2) << 3, aligned to 16
           ;; +2 because elements start at offset +16 (header + padding)
           (emit-add-reg-imm buf +scratch-reg+ 2)  ; count + 2
           (emit-shl-reg-imm buf +scratch-reg+ 3)  ; * 8 bytes per word
           (emit-add-reg-imm buf +scratch-reg+ 15)  ; for alignment
           (emit-and-reg-imm buf +scratch-reg+ -16) ; align to 16
           ;; Advance alloc pointer.
           (emit-add-reg-reg buf 'r12 +scratch-reg+)
           ;; Recover R12-old (the array base) and compute d = base | 9.
           (emit-pop buf +scratch-reg+)
           ;; ---- Zero-initialise the payload (CRITICAL for GC correctness) ----
           ;; The caller writes array elements AFTER this opcode returns; any
           ;; alloc it does in between can trigger the Cheney GC, whose flat
           ;; to-space scan would read this object's still-uninitialised
           ;; payload words as candidate roots (see +op-alloc-obj+).  Zero
           ;; them so every not-yet-written word is fixnum 0 (nibble 0),
           ;; ignored by scan_word.  RAX (+scratch-reg+) = base; R12 = new
           ;; top.  Walk RCX from base+8 (skip header) to R12, storing RDX=0.
           ;; RCX/RDX are saved/restored so the surrounding allocator state
           ;; is untouched; RAX survives the loop, so the final LEA is valid.
           (emit-push buf 'rcx)
           (emit-push buf 'rdx)
           (emit-lea buf 'rcx +scratch-reg+ 8)        ; rcx = base + 8
           (emit-bytes buf #x48 #x31 #xD2)            ; xor rdx, rdx
           (emit-zero-word-range buf 'rcx 'r12 'rdx)
           (emit-pop buf 'rdx)
           (emit-pop buf 'rcx)
           (emit-lea buf d +scratch-reg+ #x09)
           (maybe-store-scratch buf vd)))

        ((op= +op-alloc-u8+)
         ;; (alloc-u8 Vd Vcount) — byte-packed (unsigned-byte 8) vector.
         ;; Vcount is a TAGGED fixnum (the element/byte count N).  Object
         ;; layout: header at [R12] = (N << 8) | #x11, then 8-byte padding,
         ;; then N packed bytes starting at +16.  Total size = align16(16+N).
         ;; Modeled on +op-alloc-array+ (same push-R12 / push-count ordering
         ;; to avoid the d==RAX clobber) but the SIZE is bytes not words and
         ;; the header COUNT is the byte count itself.
         (let* ((vd (first operands))
                (vcount (second operands))
                (d (dest-phys-or-scratch vd))
                (pc (vreg-phys vcount)))
           ;; Save R12-old (u8-vector base) for the final LEA.
           (emit-push buf 'r12)
           ;; Load TAGGED count into scratch, untag → N.
           (if pc
               (emit-mov-reg-reg buf +scratch-reg+ pc)
               (emit-load-vreg buf vcount +scratch-reg+))
           (emit-sar-reg-imm buf +scratch-reg+ 1)   ; untag: scratch = N
           ;; Save N on stack (clobbered by header build).
           (emit-push buf +scratch-reg+)
           ;; Build header: (N << 8) | #x11.
           (emit-shl-reg-imm buf +scratch-reg+ 8)
           (emit-or-reg-imm buf +scratch-reg+ #x11)  ; u8-vector subtag
           (emit-mov-mem-reg buf 'r12 +scratch-reg+ 0)
           ;; MCGC object-start bit (R12 still = base).
           (emit-mcgc-set-start-bit buf 'r12)
           ;; Restore N, compute allocation size = align16(16 + N).
           (emit-pop buf +scratch-reg+)              ; scratch = N
           (emit-add-reg-imm buf +scratch-reg+ 16)   ; header+pad = 16
           (emit-add-reg-imm buf +scratch-reg+ 15)   ; round up
           (emit-and-reg-imm buf +scratch-reg+ -16)  ; align to 16
           (emit-add-reg-reg buf 'r12 +scratch-reg+) ; advance alloc ptr
           ;; Recover R12-old (base).
           (emit-pop buf +scratch-reg+)
           ;; ---- Zero-initialise the payload (CRITICAL for GC correctness) ----
           ;; Same rationale as +op-alloc-array+: the caller writes bytes
           ;; AFTER this returns; any intervening alloc can trigger the flat
           ;; Cheney scan, which would read still-uninitialised payload as
           ;; roots.  Zero every 8-byte word from base+8 up to the new R12
           ;; (the whole object is 16-aligned so this covers pad + all N
           ;; payload bytes + any tail).  RAX=base; R12=new top.
           (emit-push buf 'rcx)
           (emit-push buf 'rdx)
           (emit-lea buf 'rcx +scratch-reg+ 8)        ; rcx = base + 8
           (emit-bytes buf #x48 #x31 #xD2)            ; xor rdx, rdx
           (emit-zero-word-range buf 'rcx 'r12 'rdx)
           (emit-pop buf 'rdx)
           (emit-pop buf 'rcx)
           ;; Result = base | object-tag.
           (emit-lea buf d +scratch-reg+ #x09)
           (maybe-store-scratch buf vd)))

        ((op= +op-alloc-f32+)
         ;; (alloc-f32 Vd Vcount) — packed single-float vector (subtag #x12).
         ;; Same shape as +op-alloc-u8+: header (N << 8) | #x12 with N in
         ;; ELEMENTS, 8-byte pad, then N 4-byte lanes at +16; size =
         ;; align16(16 + 4N).  Payload zeroed for the flat scan.
         (let* ((vd (first operands))
                (vcount (second operands))
                (d (dest-phys-or-scratch vd))
                (pc (vreg-phys vcount)))
           (emit-push buf 'r12)
           (if pc
               (emit-mov-reg-reg buf +scratch-reg+ pc)
               (emit-load-vreg buf vcount +scratch-reg+))
           (emit-sar-reg-imm buf +scratch-reg+ 1)   ; scratch = N
           (emit-push buf +scratch-reg+)
           (emit-shl-reg-imm buf +scratch-reg+ 8)
           (emit-or-reg-imm buf +scratch-reg+ #x12)  ; f32-vector subtag
           (emit-mov-mem-reg buf 'r12 +scratch-reg+ 0)
           (emit-mcgc-set-start-bit buf 'r12)
           (emit-pop buf +scratch-reg+)              ; scratch = N
           (emit-shl-reg-imm buf +scratch-reg+ 2)    ; 4N bytes
           (emit-add-reg-imm buf +scratch-reg+ 16)
           (emit-add-reg-imm buf +scratch-reg+ 15)
           (emit-and-reg-imm buf +scratch-reg+ -16)
           (emit-add-reg-reg buf 'r12 +scratch-reg+)
           (emit-pop buf +scratch-reg+)              ; base
           (emit-push buf 'rcx)
           (emit-push buf 'rdx)
           (emit-lea buf 'rcx +scratch-reg+ 8)
           (emit-bytes buf #x48 #x31 #xD2)            ; xor rdx, rdx
           (emit-zero-word-range buf 'rcx 'r12 'rdx)
           (emit-pop buf 'rdx)
           (emit-pop buf 'rcx)
           (emit-lea buf d +scratch-reg+ #x09)
           (maybe-store-scratch buf vd)))

        ((op= +op-f32-ref+)
         ;; (f32-ref Vd Varr Vidx) — the lane's 32 bits as a tagged fixnum.
         ;; Address = Varr + 7 + 4*real_idx.
         (let* ((vd (first operands))
                (varr (second operands))
                (vidx (third operands))
                (d (dest-phys-or-scratch vd)))
           (if (eq (vreg-phys varr) +scratch-reg+)
               ;; the array is VR (RAX): see EMIT-X64-INDEX-VR-ARRAY
               (emit-x64-index-vr-array buf vidx 1 2)
               (progn
                 (let ((pidx (vreg-phys vidx)))
                   (if pidx
                       (emit-mov-reg-reg buf +scratch-reg+ pidx)
                       (emit-load-vreg buf vidx +scratch-reg+)))
                 (emit-sar-reg-imm buf +scratch-reg+ 1)
                 (emit-shl-reg-imm buf +scratch-reg+ 2)    ; 4 * real_idx
                 (let ((pobj (vreg-phys varr)))
                   (if pobj
                       (emit-add-reg-reg buf +scratch-reg+ pobj)
                       (progn
                         (emit-push buf 'r13)
                         (emit-load-vreg buf varr 'r13)
                         (emit-add-reg-reg buf +scratch-reg+ 'r13)
                         (emit-pop buf 'r13))))))
           (emit-bytes buf #x8B #x40 #x07)        ; mov eax, dword [rax+7] (zero-extends)
           (emit-bytes buf #x48 #x01 #xC0)        ; add rax, rax (tag)
           (emit-mov-reg-reg buf d 'rax)
           (maybe-store-scratch buf vd)))

        ((op= +op-f32-set+)
         ;; (f32-set Varr Vidx Vval) — store the low 32 bits of the untagged
         ;; value.  Clobbers only RAX (R13 saved/restored), like +op-u8-set+.
         (let* ((varr (first operands))
                (vidx (second operands))
                (vval (third operands)))
           ;; A value in VR (RAX) is taken into R13 before RAX becomes the
           ;; address: built first, the address was stored as the value.
           (when (eq (vreg-phys vval) +scratch-reg+)
             (emit-push buf 'r13)
             (emit-mov-reg-reg buf 'r13 +scratch-reg+)
             (emit-sar-reg-imm buf 'r13 1))
           (if (eq (vreg-phys varr) +scratch-reg+)
               ;; the array is VR (RAX): see EMIT-X64-INDEX-VR-ARRAY
               (emit-x64-index-vr-array buf vidx 1 2)
               (progn
                 (let ((pidx (vreg-phys vidx)))
                   (if pidx
                       (emit-mov-reg-reg buf +scratch-reg+ pidx)
                       (emit-load-vreg buf vidx +scratch-reg+)))
                 (emit-sar-reg-imm buf +scratch-reg+ 1)
                 (emit-shl-reg-imm buf +scratch-reg+ 2)
                 (let ((pobj (vreg-phys varr)))
                   (if pobj
                       (emit-add-reg-reg buf +scratch-reg+ pobj)
                       (progn
                         (emit-push buf 'r13)
                         (emit-load-vreg buf varr 'r13)
                         (emit-add-reg-reg buf +scratch-reg+ 'r13)
                         (emit-pop buf 'r13))))))
           (unless (eq (vreg-phys vval) +scratch-reg+)
             (emit-push buf 'r13)
             (let ((pv (vreg-phys vval)))
               (if pv
                   (emit-mov-reg-reg buf 'r13 pv)
                   (emit-load-vreg buf vval 'r13)))
             (emit-sar-reg-imm buf 'r13 1))         ; untag
           ;; mov [rax+7], r13d  →  44 89 68 07
           (emit-bytes buf #x44 #x89 #x68 #x07)
           (emit-pop buf 'r13)))

        ((op= +op-f32-load+)
         ;; (f32-load Vd Varr Vidx) — lane → CVTSS2SD → fresh boxed
         ;; single-float (#x64).  Same boxing tail as +op-fadd+.
         (let* ((vd (first operands))
                (varr (second operands))
                (vidx (third operands)))
           (emit-push buf 'rcx) (emit-push buf 'rdx)     ; V5/V6 homes — preserve
           (if (eq (vreg-phys varr) +scratch-reg+)
               ;; the array is VR (RAX): see EMIT-X64-INDEX-VR-ARRAY
               (emit-x64-index-vr-array buf vidx 1 2)
               (progn
                 (let ((pidx (vreg-phys vidx)))
                   (if pidx
                       (emit-mov-reg-reg buf +scratch-reg+ pidx)
                       (emit-load-vreg buf vidx +scratch-reg+)))
                 (emit-sar-reg-imm buf +scratch-reg+ 1)
                 (emit-shl-reg-imm buf +scratch-reg+ 2)
                 (let ((pobj (vreg-phys varr)))
                   (if pobj
                       (emit-add-reg-reg buf +scratch-reg+ pobj)
                       (progn
                         (emit-push buf 'r13)
                         (emit-load-vreg buf varr 'r13)
                         (emit-add-reg-reg buf +scratch-reg+ 'r13)
                         (emit-pop buf 'r13))))))
           (emit-bytes buf #x8B #x40 #x07)            ; mov eax, dword [rax+7]
           (emit-bytes buf #x66 #x0F #x6E #xC0)       ; movd xmm0, eax
           (emit-bytes buf #xF3 #x0F #x5A #xC0)       ; cvtss2sd xmm0, xmm0
           (emit-mov-reg-imm buf 'rcx #x464)          ; (count=4)<<8 | subtag #x64 single
           (emit-mov-mem-reg buf 'r12 'rcx 0)
           (emit-bytes buf #x66 #x48 #x0F #x7E #xC1)  ; movq rcx, xmm0
           (emit-float-store-bits buf 'r12 'rcx 'rdx)
           (emit-mcgc-set-start-bit buf 'r12)
           ;; result via RAX so the saved rcx/rdx (a vreg may be homed
           ;; there) can be restored BEFORE the destination is written.
           (emit-lea buf 'rax 'r12 9)
           (emit-add-reg-imm buf 'r12 48)
           (emit-pop buf 'rdx) (emit-pop buf 'rcx)
           ;; VR (the return register) is neither mapped nor a spill: it IS
           ;; rax, so only move when the destination is a real register.
           (let ((d (dest-phys-or-scratch vd)))
             (unless (eq d 'rax) (emit-mov-reg-reg buf d 'rax))
             (maybe-store-scratch buf vd))))

        ((op= +op-f32-store+)
         ;; (f32-store Varr Vidx Vval) — boxed float payload → CVTSD2SS →
         ;; 32-bit lane.  float-load-bits clobbers rcx/rdx, so ALL THREE
         ;; operands are stack-saved first (like +op-fadd+ saves its two):
         ;; the array/index vregs may themselves be homed in rcx/rdx.
         (let* ((varr (first operands))
                (vidx (second operands))
                (vval (third operands)))
           (emit-push buf 'rcx) (emit-push buf 'rdx)     ; V5/V6 homes — preserve
           (if (x64-vr-after-rax-load-p (list varr vidx vval))
               ;; a VR operand after one that is not: EMIT-X64-STAGE-VREGS
               (progn
                 (emit-x64-stage-vregs buf (list varr vidx vval))
                 (emit-pop buf 'rax))
               (progn
                 (emit-load-vreg buf varr 'rax) (emit-push buf 'rax)   ; save arr ptr
                 (emit-load-vreg buf vidx 'rax) (emit-push buf 'rax)   ; save idx
                 (emit-load-vreg buf vval 'rax)))
           (emit-float-load-bits buf 'rax 'rcx 'rdx)   ; rcx = payload bits
           (emit-bytes buf #x66 #x48 #x0F #x6E #xC1)  ; movq xmm0, rcx
           (emit-bytes buf #xF2 #x0F #x5A #xC0)       ; cvtsd2ss xmm0, xmm0
           (emit-bytes buf #x66 #x0F #x7E #xC1)       ; movd ecx, xmm0 (ecx = single bits)
           (emit-pop buf +scratch-reg+)               ; rax = idx
           (emit-sar-reg-imm buf +scratch-reg+ 1)
           (emit-shl-reg-imm buf +scratch-reg+ 2)
           (emit-pop buf 'rdx)                         ; rdx = arr ptr
           (emit-add-reg-reg buf +scratch-reg+ 'rdx)   ; rax = arr + 4*idx
           (emit-bytes buf #x89 #x48 #x07)            ; mov [rax+7], ecx
           (emit-pop buf 'rdx) (emit-pop buf 'rcx)))

        ((op= +op-fsqrt+)
         ;; (fsqrt Vd Vs) — payload → SQRTSD → fresh boxed DOUBLE (#x460);
         ;; the box tail is fround32's.
         (let* ((vd (first operands))
                (vs (second operands)))
           (emit-push buf 'rcx) (emit-push buf 'rdx)     ; V5/V6 homes — preserve
           (emit-load-vreg buf vs 'rax)
           (emit-float-load-bits buf 'rax 'rcx 'rdx)
           (emit-bytes buf #x66 #x48 #x0F #x6E #xC1)  ; movq xmm0, rcx
           (emit-bytes buf #xF2 #x0F #x51 #xC0)       ; sqrtsd xmm0, xmm0
           (emit-mov-reg-imm buf 'rcx #x460)
           (emit-mov-mem-reg buf 'r12 'rcx 0)
           (emit-bytes buf #x66 #x48 #x0F #x7E #xC1)  ; movq rcx, xmm0
           (emit-float-store-bits buf 'r12 'rcx 'rdx)
           (emit-mcgc-set-start-bit buf 'r12)
           (emit-lea buf 'rax 'r12 9)
           (emit-add-reg-imm buf 'r12 48)
           (emit-pop buf 'rdx) (emit-pop buf 'rcx)
           (let ((d (dest-phys-or-scratch vd)))
             (unless (eq d 'rax) (emit-mov-reg-reg buf d 'rax))
             (maybe-store-scratch buf vd))))

        ((op= +op-fround32+)
         ;; (fround32 Vd Vs) — payload → CVTSD2SS → CVTSS2SD → fresh boxed
         ;; single-float.  Replaces the Lisp %round-to-single.
         (let* ((vd (first operands))
                (vs (second operands)))
           (emit-push buf 'rcx) (emit-push buf 'rdx)     ; V5/V6 homes — preserve
           (emit-load-vreg buf vs 'rax)
           (emit-float-load-bits buf 'rax 'rcx 'rdx)
           (emit-bytes buf #x66 #x48 #x0F #x6E #xC1)  ; movq xmm0, rcx
           (emit-bytes buf #xF2 #x0F #x5A #xC0)       ; cvtsd2ss xmm0, xmm0
           (emit-bytes buf #xF3 #x0F #x5A #xC0)       ; cvtss2sd xmm0, xmm0
           (emit-mov-reg-imm buf 'rcx #x464)
           (emit-mov-mem-reg buf 'r12 'rcx 0)
           (emit-bytes buf #x66 #x48 #x0F #x7E #xC1)  ; movq rcx, xmm0
           (emit-float-store-bits buf 'r12 'rcx 'rdx)
           (emit-mcgc-set-start-bit buf 'r12)
           ;; result via RAX so the saved rcx/rdx (a vreg may be homed
           ;; there) can be restored BEFORE the destination is written.
           (emit-lea buf 'rax 'r12 9)
           (emit-add-reg-imm buf 'r12 48)
           (emit-pop buf 'rdx) (emit-pop buf 'rcx)
           ;; VR (the return register) is neither mapped nor a spill: it IS
           ;; rax, so only move when the destination is a real register.
           (let ((d (dest-phys-or-scratch vd)))
             (unless (eq d 'rax) (emit-mov-reg-reg buf d 'rax))
             (maybe-store-scratch buf vd))))

        ;; ==== Unboxed single-float FP register class (F0..F5 = xmm2..xmm7) ====
        ;; xmm0 is scratch.  rcx/rdx are V5/V6 homes, so any op that runs
        ;; float-load-bits / the box tail saves and restores them.

        ((op= +op-fp-unbox+)
         ;; (fp-unbox Fd Vsrc) — boxed float payload → CVTSD2SS xmmD, xmm0
         (let* ((fd (x64-fpp (first operands)))
                (vsrc (second operands)))
           (emit-load-vreg buf vsrc 'rax)
           (emit-push buf 'rcx) (emit-push buf 'rdx)
           (emit-float-load-bits buf 'rax 'rcx 'rdx)
           (emit-bytes buf #x66 #x48 #x0F #x6E #xC1)                  ; movq xmm0, rcx
           (x64-sse-rr buf #xF2 nil #x5A fd 0)                        ; cvtsd2ss xmmD, xmm0
           (emit-pop buf 'rdx) (emit-pop buf 'rcx)))

        ((op= +op-fp-box+)
         ;; (fp-box Vd Fs) — CVTSS2SD xmm0, xmmS → fresh boxed single (#x464)
         (let* ((vd (first operands))
                (fs (x64-fpp (second operands))))
           (emit-push buf 'rcx) (emit-push buf 'rdx)
           (x64-sse-rr buf #xF3 nil #x5A 0 fs)                          ; cvtss2sd xmm0, xmmS
           (emit-mov-reg-imm buf 'rcx #x464)
           (emit-mov-mem-reg buf 'r12 'rcx 0)
           (emit-bytes buf #x66 #x48 #x0F #x7E #xC1)                  ; movq rcx, xmm0
           (emit-float-store-bits buf 'r12 'rcx 'rdx)
           (emit-mcgc-set-start-bit buf 'r12)
           (emit-lea buf 'rax 'r12 9)
           (emit-add-reg-imm buf 'r12 48)
           (emit-pop buf 'rdx) (emit-pop buf 'rcx)
           ;; VR (the return register) is neither mapped nor a spill: it IS
           ;; rax, so only move when the destination is a real register.
           (let ((d (dest-phys-or-scratch vd)))
             (unless (eq d 'rax) (emit-mov-reg-reg buf d 'rax))
             (maybe-store-scratch buf vd))))

        ((op= +op-fp-lane-load+)
         ;; (fp-lane-load Fd Varr Vidx) — MOVSS xmmD, [arr + 4*idx + 7]
         (let* ((fd (x64-fpp (first operands)))
                (varr (second operands))
                (vidx (third operands)))
           (if (eq (vreg-phys varr) +scratch-reg+)
               ;; the array is VR (RAX): see EMIT-X64-INDEX-VR-ARRAY
               (emit-x64-index-vr-array buf vidx 1 2)
               (progn
                 (emit-load-vreg buf vidx +scratch-reg+)
                 (emit-sar-reg-imm buf +scratch-reg+ 1)
                 (emit-shl-reg-imm buf +scratch-reg+ 2)
                 (let ((pobj (vreg-phys varr)))
                   (if pobj
                       (emit-add-reg-reg buf +scratch-reg+ pobj)
                       (progn
                         (emit-push buf 'r13)
                         (emit-load-vreg buf varr 'r13)
                         (emit-add-reg-reg buf +scratch-reg+ 'r13)
                         (emit-pop buf 'r13))))))
           (x64-sse-rax7 buf #xF3 #x10 fd)))                                ; movss xmmD, [rax+7]

        ((op= +op-fp-lane-store+)
         ;; (fp-lane-store Varr Vidx Fs) — MOVSS [arr + 4*idx + 7], xmmS
         (let* ((varr (first operands))
                (vidx (second operands))
                (fs (x64-fpp (third operands))))
           (if (eq (vreg-phys varr) +scratch-reg+)
               ;; the array is VR (RAX): see EMIT-X64-INDEX-VR-ARRAY
               (emit-x64-index-vr-array buf vidx 1 2)
               (progn
                 (emit-load-vreg buf vidx +scratch-reg+)
                 (emit-sar-reg-imm buf +scratch-reg+ 1)
                 (emit-shl-reg-imm buf +scratch-reg+ 2)
                 (let ((pobj (vreg-phys varr)))
                   (if pobj
                       (emit-add-reg-reg buf +scratch-reg+ pobj)
                       (progn
                         (emit-push buf 'r13)
                         (emit-load-vreg buf varr 'r13)
                         (emit-add-reg-reg buf +scratch-reg+ 'r13)
                         (emit-pop buf 'r13))))))
           (x64-sse-rax7 buf #xF3 #x11 fs)))                                ; movss [rax+7], xmmS

        ((or (op= +op-fp-add+) (op= +op-fp-sub+) (op= +op-fp-mul+) (op= +op-fp-div+))
         ;; (fp-<op> Fd Fa Fb) — single-precision: xmm0 ← B; D ← A; D op= xmm0
         (let* ((fd (x64-fpp (first operands)))
                (fa (x64-fpp (second operands)))
                (fb (x64-fpp (third operands)))
                (sse (cond ((op= +op-fp-add+) #x58)     ; ADDSS
                           ((op= +op-fp-sub+) #x5C)     ; SUBSS
                           ((op= +op-fp-mul+) #x59)     ; MULSS
                           (t                 #x5E))))  ; DIVSS
           (x64-sse-rr buf nil nil #x28 0 fb)                                ; movaps xmm0, xmmB
           (unless (= fd fa)
             (x64-sse-rr buf nil nil #x28 fd fa))                            ; movaps xmmD, xmmA
           (x64-sse-rr buf #xF3 nil sse fd 0)))                              ; opss xmmD, xmm0

        ;; ==== f32x4 vector class on the FP vregs (F0..F5 = xmm2..xmm7) ====
        ;; Encodings assembler-verified (movups/addps…/shufps/movss).

        ;; ---- Unboxed DOUBLE-float class (fpd-*): the single-float ops above in
        ;; double precision, with REX emitted for xmm8..13 (x64-fpp maps FP vregs
        ;; 6..11 there).  RAX/RCX/RDX/xmm0 are scratch, as in the single ops.
        ((op= +op-fpd-unbox+)
         (let* ((fd (x64-fpp (first operands)))
                (vsrc (second operands)))
           (emit-load-vreg buf vsrc 'rax)
           (emit-push buf 'rcx) (emit-push buf 'rdx)
           (emit-float-load-bits buf 'rax 'rcx 'rdx)
           (x64-sse-rr buf #x66 t #x6E fd 1)                 ; movq xmmD, rcx
           (emit-pop buf 'rdx) (emit-pop buf 'rcx)))

        ((or (op= +op-fpd-lt+) (op= +op-fpd-le+))
         ;; (fpd-lt/-le Vd Fa Fb) -- UCOMISD Fb, Fa: Fb > Fa is "above" (CF=0,
         ;; ZF=0) and Fb >= Fa "above or equal" (CF=0); an unordered pair
         ;; sets CF, so a NaN answers 0 as CL requires.  SETcc, zero-extend,
         ;; tag as a fixnum.
         (let ((vd (first operands))
               (fa (x64-fpp (second operands)))
               (fb (x64-fpp (third operands))))
           (x64-sse-rr buf #x66 nil #x2E fb fa)                 ; ucomisd xmmB, xmmA
           (emit-bytes buf #x0F (if (op= +op-fpd-lt+) #x97 #x93) #xC0)   ; seta / setae al
           (emit-bytes buf #x0F #xB6 #xC0)                      ; movzx eax, al
           (emit-shl-reg-imm buf 'rax 1)
           (let ((d (dest-phys-or-scratch vd)))
             (unless (eq d 'rax) (emit-mov-reg-reg buf d 'rax))
             (maybe-store-scratch buf vd))))

        ;; ---- the FP-register ops a float tree was missing (see mvm.lisp).
        ;; RAX/RCX/xmm0 are scratch, as in the ops above; x64-sse-rr carries the
        ;; REX bits for xmm8..13.
        ((op= +op-fp-op1+)
         (let ((fd (x64-fpp (first operands))) (fs (x64-fpp (second operands)))
               (sub (third operands)))
           (case sub
             (0 (x64-sse-rr buf #x66 nil #x7E fs 0)                ; movd eax, xmmS
                (emit-bytes buf #x25 #xFF #xFF #xFF #x7F)          ; and eax, #x7FFFFFFF
                (x64-sse-rr buf #x66 nil #x6E fd 0))               ; movd xmmD, eax
             (1 (x64-sse-rr buf #x66 t #x7E fs 0)                  ; movq rax, xmmS
                (emit-bytes buf #x48 #x0F #xBA #xF0 #x3F)          ; btr rax, 63
                (x64-sse-rr buf #x66 t #x6E fd 0))                 ; movq xmmD, rax
             (2 (x64-sse-rr buf #xF3 nil #x5A fd fs))              ; cvtss2sd xmmD, xmmS
             (t (x64-sse-rr buf #xF2 nil #x5A fd fs)))))           ; cvtsd2ss xmmD, xmmS
        ((op= +op-fp-op2+)
         (let ((fd (x64-fpp (first operands))) (fa (x64-fpp (second operands)))
               (fb (x64-fpp (third operands))) (sub (fourth operands)))
           (x64-sse-rr buf nil nil #x28 0 fb)                      ; movaps xmm0, xmmB
           (unless (= fd fa) (x64-sse-rr buf nil nil #x28 fd fa))  ; movaps xmmD, xmmA
           (x64-sse-rr buf (if (< sub 2) #xF3 #xF2) nil (if (evenp sub) #x5F #x5D) fd 0)))   ; max/min ss/sd
        ((op= +op-fp-cmp+)
         ;; UCOMISS Fb, Fa: as fpd-lt/-le (unordered -> CF -> 0)
         (let ((vd (first operands))
               (fa (x64-fpp (second operands)))
               (fb (x64-fpp (third operands)))
               (sub (fourth operands)))
           (x64-sse-rr buf nil nil #x2E fb fa)                     ; ucomiss xmmB, xmmA
           (emit-bytes buf #x0F (if (= sub 0) #x97 #x93) #xC0)     ; seta / setae al
           (emit-bytes buf #x0F #xB6 #xC0)                         ; movzx eax, al
           (emit-shl-reg-imm buf 'rax 1)
           (let ((d (dest-phys-or-scratch vd)))
             (unless (eq d 'rax) (emit-mov-reg-reg buf d 'rax))
             (maybe-store-scratch buf vd))))
        ((op= +op-fp-toi+)
         ;; round-even: CVTSS2SI under the default MXCSR (round to nearest
         ;; even); truncate: CVTTSS2SI; floor/ceiling: ROUNDSS imm 1/2 into
         ;; xmm0 (SSE4.1), then CVTTSS2SI.  Doubles: F2 / ROUNDSD.
         (let* ((vd (first operands)) (fs (x64-fpp (second operands))) (sub (third operands))
                (dbl (>= sub 4)) (k (logand sub 3)) (pre (if dbl #xF2 #xF3)))
           (cond ((= k 0) (x64-sse-rr buf pre t #x2D 0 fs))        ; cvt(s|d)2si rax, xmmS
                 ((= k 1) (x64-sse-rr buf pre t #x2C 0 fs))        ; cvtt(s|d)2si rax, xmmS
                 (t (emit-bytes buf #x66)
                    (when (>= fs 8) (emit-bytes buf #x41))
                    (emit-bytes buf #x0F #x3A (if dbl #x0B #x0A) (logior #xC0 (logand fs 7))
                                (if (= k 2) 1 2))                  ; round(s|d) xmm0, xmmS, floor|ceil
                    (x64-sse-rr buf pre t #x2C 0 0)))              ; cvtt(s|d)2si rax, xmm0
           (emit-shl-reg-imm buf 'rax 1)
           (let ((d (dest-phys-or-scratch vd)))
             (unless (eq d 'rax) (emit-mov-reg-reg buf d 'rax))
             (maybe-store-scratch buf vd))))

        ((or (op= +op-fpd-li+) (op= +op-fp-li+))
         ;; MOV rax, hi:lo; MOVQ xmmD, rax; FP-LI then CVTSD2SS xmmD, xmmD.
         (let ((fd (x64-fpp (first operands))))
           (emit-mov-reg-imm buf 'rax (logior (ash (logand (second operands) #xFFFFFFFF) 32)
                                              (logand (third operands) #xFFFFFFFF)))
           (x64-sse-rr buf #x66 t #x6E fd 0)                    ; movq xmmD, rax
           (when (op= +op-fp-li+)
             (x64-sse-rr buf #xF2 nil #x5A fd fd))))            ; cvtsd2ss xmmD, xmmD

        ((op= +op-fp-spill+)
         (x64-fp-spill buf (x64-fpp (first operands)) (second operands) (third operands)))
        ((op= +op-fp-reload+)
         (x64-fp-reload buf (x64-fpp (first operands)) (second operands) (third operands)))

        ((op= +op-fpd-scale+)
         ;; (fpd-scale Fd Vk) -- Fd *= 2^k: rax = ((k >> 1) + 1023) << 52,
         ;; MOVQ xmm0, rax (FP scratch), MULSD xmmD, xmm0.
         (let ((fd (x64-fpp (first operands))))
           (emit-load-vreg buf (second operands) 'rax)
           (emit-sar-reg-imm buf 'rax 1)
           (emit-bytes buf #x48 #x05 #xFF #x03 #x00 #x00)       ; add rax, 1023
           (emit-shl-reg-imm buf 'rax 52)
           (x64-sse-rr buf #x66 t #x6E 0 0)                     ; movq xmm0, rax
           (x64-sse-rr buf #xF2 nil #x59 fd 0)))                ; mulsd xmmD, xmm0

        ((op= +op-fpd-itof+)
         ;; (fpd-itof Fd Vs) -- SAR 1, CVTSI2SD xmmD, rax: a fixnum straight into
         ;; the FP register, with no box.
         (let ((fd (x64-fpp (first operands))))
           (emit-load-vreg buf (second operands) 'rax)
           (emit-sar-reg-imm buf 'rax 1)
           (x64-sse-rr buf #xF2 t #x2A fd 0)))               ; cvtsi2sd xmmD, rax

        ((op= +op-fpd-box+)
         (let* ((vd (first operands))
                (fs (x64-fpp (second operands))))
           (emit-push buf 'rcx) (emit-push buf 'rdx)
           (emit-mov-reg-imm buf 'rcx #x460)                 ; (count 4)<<8 | #x60 double
           (emit-mov-mem-reg buf 'r12 'rcx 0)
           (x64-sse-rr buf #x66 t #x7E fs 1)                 ; movq rcx, xmmS
           (emit-float-store-bits buf 'r12 'rcx 'rdx)
           (emit-mcgc-set-start-bit buf 'r12)
           (emit-lea buf 'rax 'r12 9)
           (emit-add-reg-imm buf 'r12 48)
           (emit-pop buf 'rdx) (emit-pop buf 'rcx)
           (let ((d (dest-phys-or-scratch vd)))
             (unless (eq d 'rax) (emit-mov-reg-reg buf d 'rax))
             (maybe-store-scratch buf vd))))

        ;; ---- packed double-float vector lanes (#x18): MOVSD xmm <-> [arr + 8*idx + 7].
        ;; The tagged index is 2*idx, so the offset is 4*tagged: SHL 2, no untag.  Only
        ;; RAX and R13 (saved) are touched, as EMIT-F32-LANE-ADDR.
        ((or (op= +op-fpd-lane-load+) (op= +op-fpd-lane-store+))
         (let* ((ld (op= +op-fpd-lane-load+))
                (fr (x64-fpp (if ld (first operands) (third operands))))
                (varr (if ld (second operands) (first operands)))
                (vidx (if ld (third operands) (second operands))))
           (if (eq (vreg-phys varr) +scratch-reg+)
               ;; the array is VR (RAX): see EMIT-X64-INDEX-VR-ARRAY
               (emit-x64-index-vr-array buf vidx 0 2)
               (progn
                 (emit-load-vreg buf vidx +scratch-reg+)
                 (emit-shl-reg-imm buf +scratch-reg+ 2)
                 (let ((pobj (vreg-phys varr)))
                   (if pobj
                       (emit-add-reg-reg buf +scratch-reg+ pobj)
                       (progn
                         (emit-push buf 'r13)
                         (emit-load-vreg buf varr 'r13)
                         (emit-add-reg-reg buf +scratch-reg+ 'r13)
                         (emit-pop buf 'r13))))))
           (x64-sse-rax7 buf #xF2 (if ld #x10 #x11) fr)))           ; movsd xmmR, [rax+7] / [rax+7], xmmR

        ((or (op= +op-fpd-add+) (op= +op-fpd-sub+) (op= +op-fpd-mul+) (op= +op-fpd-div+))
         (let* ((fd (x64-fpp (first operands)))
                (fa (x64-fpp (second operands)))
                (fb (x64-fpp (third operands)))
                (sse (cond ((op= +op-fpd-add+) #x58)     ; ADDSD
                           ((op= +op-fpd-sub+) #x5C)     ; SUBSD
                           ((op= +op-fpd-mul+) #x59)     ; MULSD
                           (t                  #x5E))))  ; DIVSD
           (x64-sse-rr buf nil nil #x28 0 fb)                ; movaps xmm0, xmmB
           (unless (= fd fa) (x64-sse-rr buf nil nil #x28 fd fa))   ; movaps xmmD, xmmA
           (x64-sse-rr buf #xF2 nil sse fd 0)))              ; opsd xmmD, xmm0

        ((op= +op-v4-lane-load+)
         ;; (v4-lane-load Fd Varr Vidx) — MOVUPS xmmD, [arr + 4*idx + 7]
         (let* ((fd (x64-fpp (first operands))))
           (emit-f32-lane-addr buf (second operands) (third operands))
           (x64-sse-rax7 buf nil #x10 fd)))                           ; movups xmmD, [rax+7]

        ((op= +op-v4-lane-store+)
         ;; (v4-lane-store Varr Vidx Fs) — MOVUPS [arr + 4*idx + 7], xmmS
         (let* ((fs (x64-fpp (third operands))))
           (emit-f32-lane-addr buf (first operands) (second operands))
           (x64-sse-rax7 buf nil #x11 fs)))                           ; movups [rax+7], xmmS

        ((op= +op-v4-dup+)
         ;; (v4-dup Fd Fs) — movaps D, S ; shufps D, D, 0
         (let* ((fd (x64-fpp (first operands))) (fs (x64-fpp (second operands))))
           (unless (= fd fs)
             (x64-sse-rr buf nil nil #x28 fd fs))                     ; movaps xmmD, xmmS
           (x64-sse-rr buf nil nil #xC6 fd fd) (emit-bytes buf #x00)))  ; shufps xmmD, xmmD, 0

        ((op= +op-v4-dup-lane-load+)
         ;; (v4-dup-lane-load Fd Varr Vidx) — movss D, [lane] ; shufps D, D, 0
         (let* ((fd (x64-fpp (first operands))))
           (emit-f32-lane-addr buf (second operands) (third operands))
           (x64-sse-rax7 buf #xF3 #x10 fd)                           ; movss xmmD, [rax+7]
           (x64-sse-rr buf nil nil #xC6 fd fd) (emit-bytes buf #x00)))  ; shufps xmmD, xmmD, 0

        ((or (op= +op-v4-add+) (op= +op-v4-sub+) (op= +op-v4-mul+) (op= +op-v4-div+))
         ;; (v4-<op> Fd Fa Fb) — packed single: xmm0 ← B; D ← A; D op= xmm0
         (let* ((fd (x64-fpp (first operands)))
                (fa (x64-fpp (second operands)))
                (fb (x64-fpp (third operands)))
                (sse (cond ((op= +op-v4-add+) #x58)     ; ADDPS
                           ((op= +op-v4-sub+) #x5C)     ; SUBPS
                           ((op= +op-v4-mul+) #x59)     ; MULPS
                           (t                 #x5E))))  ; DIVPS
           (x64-sse-rr buf nil nil #x28 0 fb)                                ; movaps xmm0, xmmB
           (unless (= fd fa)
             (x64-sse-rr buf nil nil #x28 fd fa))                            ; movaps xmmD, xmmA
           (x64-sse-rr buf nil nil sse fd 0)))                               ; opps xmmD, xmm0

        ((op= +op-fp-mov+)
         ;; (fp-mov Fd Fs) — movaps xmmD, xmmS (scalar or 4-lane; 128-bit copy)
         (let* ((fd (x64-fpp (first operands))) (fs (x64-fpp (second operands))))
           (unless (= fd fs)
             (x64-sse-rr buf nil nil #x28 fd fs))))                   ; movaps xmmD, xmmS

        ((op= +op-u8-ref+)
         ;; (u8-ref Vd Varr Vidx) — load one byte from a u8 vector.
         ;; Byte address = (Varr - 9) + 16 + real_idx.
         ;; Vidx is a TAGGED fixnum (real_idx*2), so real_idx = Vidx >> 1.
         ;; Result is a TAGGED fixnum (byte << 1), matching mem-ref :u8.
         (let* ((vd (first operands))
                (varr (second operands))
                (vidx (third operands))
                (d (dest-phys-or-scratch vd)))
           ;; scratch = real_idx = Vidx >> 1
           (if (eq (vreg-phys varr) +scratch-reg+)
               ;; the array is VR (RAX): see EMIT-X64-INDEX-VR-ARRAY
               (emit-x64-index-vr-array buf vidx 1 0)
               (progn
                 (let ((pidx (vreg-phys vidx)))
                   (if pidx
                       (emit-mov-reg-reg buf +scratch-reg+ pidx)
                       (emit-load-vreg buf vidx +scratch-reg+)))
                 (emit-sar-reg-imm buf +scratch-reg+ 1)
                 ;; scratch += Varr; effective byte addr = scratch + 7 (= -9+16).
                 (let ((pobj (vreg-phys varr)))
                   (if pobj
                       (emit-add-reg-reg buf +scratch-reg+ pobj)
                       (progn
                         (emit-push buf 'r13)
                         (emit-load-vreg buf varr 'r13)
                         (emit-add-reg-reg buf +scratch-reg+ 'r13)
                         (emit-pop buf 'r13))))))
           ;; movzx d, byte [scratch + 7]; add d, d (tag)
           (emit-movzx-byte-disp buf d +scratch-reg+ 7)
           (emit-add-reg-reg buf d d)
           (maybe-store-scratch buf vd)))

        ((op= +op-u8-set+)
         ;; (u8-set Varr Vidx Vval) — store the low byte of Vval into a u8
         ;; vector.  Byte address = (Varr - 9) + 16 + real_idx = Varr + idx + 7.
         ;; Vidx and Vval are TAGGED fixnums; untag both (SAR 1) before use.
         ;;
         ;; CLOBBER CONTRACT: this op must clobber ONLY +scratch-reg+ (RAX) —
         ;; the same convention as +op-aset+ — so the register allocator can
         ;; keep a live value in any V-phys-reg (RDX included) across it.  The
         ;; original template held the value in RDX, which corrupted a live
         ;; caller value when a u8-set (e.g. a byte-packed STRING literal built
         ;; at a call site) executed while RDX held an argument.  We instead
         ;; build the ADDRESS in RAX and hold the VALUE in R13, push/pop-saved
         ;; exactly like +op-aset+ uses R13 for spilled operands.  R13b store:
         ;; `mov [rax+7], r13b` = 44 88 68 07.
         (let* ((varr (first operands))
                (vidx (second operands))
                (vval (third operands)))
           ;; A value in VR (RAX) is taken into R13 before RAX becomes the
           ;; address: built first, the address was stored as the value.
           (when (eq (vreg-phys vval) +scratch-reg+)
             (emit-push buf 'r13)
             (emit-mov-reg-reg buf 'r13 +scratch-reg+)
             (emit-sar-reg-imm buf 'r13 1))
           ;; RAX (scratch) = real_idx = Vidx >> 1
           (if (eq (vreg-phys varr) +scratch-reg+)
               ;; the array is VR (RAX): see EMIT-X64-INDEX-VR-ARRAY
               (emit-x64-index-vr-array buf vidx 1 0)
               (progn
                 (let ((pidx (vreg-phys vidx)))
                   (if pidx
                       (emit-mov-reg-reg buf +scratch-reg+ pidx)
                       (emit-load-vreg buf vidx +scratch-reg+)))
                 (emit-sar-reg-imm buf +scratch-reg+ 1)
                 ;; RAX += Varr (effective addr = RAX + 7)
                 (let ((pobj (vreg-phys varr)))
                   (if pobj
                       (emit-add-reg-reg buf +scratch-reg+ pobj)
                       (progn
                         (emit-push buf 'r13)
                         (emit-load-vreg buf varr 'r13)
                         (emit-add-reg-reg buf +scratch-reg+ 'r13)
                         (emit-pop buf 'r13))))))
           ;; R13 = untagged value (R13 saved/restored so no V-reg is clobbered).
           (unless (eq (vreg-phys vval) +scratch-reg+)
             (emit-push buf 'r13)
             (let ((pv (vreg-phys vval)))
               (if pv
                   (emit-mov-reg-reg buf 'r13 pv)
                   (emit-load-vreg buf vval 'r13)))
             (emit-sar-reg-imm buf 'r13 1))         ; untag value
           ;; mov [rax+7], r13b  →  44 88 68 07
           (emit-bytes buf #x44 #x88 #x68 #x07)
           (emit-pop buf 'r13)))

        ((op= +op-set-cenv+)
         ;; Set R13 (closure-env reg) from Vs.  R13 is reserved for
         ;; passing the closure env-list across funcall — caller writes
         ;; it before the indirect call, callee reads it at entry.
         (let* ((vs (first operands))
                (ps (vreg-phys vs)))
           (if ps
               (emit-mov-reg-reg buf 'r13 ps)
               (progn
                 (emit-load-vreg buf vs +scratch-reg+)
                 (emit-mov-reg-reg buf 'r13 +scratch-reg+)))))

        ((op= +op-get-cenv+)
         ;; Read R13 into Vd.  Closure body prologue uses this exactly
         ;; once at entry to copy the env-list into a local before any
         ;; nested funcall could overwrite R13.
         (let* ((vd (first operands))
                (d (dest-phys-or-scratch vd)))
           (emit-mov-reg-reg buf d 'r13)
           (maybe-store-scratch buf vd)))

        ((op= +op-set-nargs+)
         ;; Store nargs (imm8) at fixed slot #x10000150 — the nargs
         ;; convention slot used by callees with &rest to know how
         ;; many args the caller passed. Encoded as:
         ;;   mov dword [0x10000150], imm32
         (let ((n (first operands)))
           (setq *x64-last-set-nargs* n)
           ;; PER-THREAD WINDOW: nargs is state of the call in flight, so two
           ;; threads calling &rest functions must not share one slot.
           (emit-tls-prefix buf)
           (emit-bytes buf #xC7 #x04 #x25)         ; mov [disp32], imm32
           (emit-bytes buf #x50 #x01 #x00 #x10)    ; disp32 = #x10000150
           (emit-bytes buf (logand n #xFF) #x00 #x00 #x00)))

        ((op= +op-get-nargs+)
         ;; Load the nargs slot into RAX (scratch), tag as fixnum
         ;; (shl 1), then move to Vd.  Tagging here keeps :get-nargs
         ;; compatible with the rest of the IR's tagged-value world
         ;; — comparisons against :li (which takes already-tagged
         ;; immediates) and :cons just work.
         (let* ((vd (first operands))
                (d (dest-phys-or-scratch vd)))
           ;; mov eax, dword [0x10000150]   (per-thread — see +OP-SET-NARGS+)
           (emit-tls-prefix buf)
           (emit-bytes buf #xA1)                   ; mov eax, m32 (special form)
           (emit-bytes buf #x50 #x01 #x00 #x10
                            #x00 #x00 #x00 #x00)   ; abs64 (mov eax variant)
           ;; shl rax, 1  — tag as fixnum
           (emit-bytes buf #x48 #xD1 #xE0)
           (unless (eq d 'rax)
             (emit-mov-reg-reg buf d 'rax))
           (maybe-store-scratch buf vd)))

        ;; ================================================================
        ;; IEEE 64-bit float arithmetic — SSE2 lowering.
        ;;
        ;; Float OBJECTS in modus are subtag #x60, FOUR slots (#201), each
        ;; holding one 16-bit chunk of the IEEE double, stored TAGGED (<< 1):
        ;;   slot 0 = bits 63..48   slot 1 = bits 47..32
        ;;   slot 2 = bits 31..16   slot 3 = bits 15..0
        ;; Every chunk is 0..65535, so the stored word is 0..131070: positive,
        ;; low-bit-0 (the conservative GC reads it as a fixnum, never as a
        ;; pointer) and it FITS A 32-BIT MACHINE WORD.  The old 2 x 32-bit
        ;; layout stored hi32 << 1, which overflows a 32-bit slot and loses the
        ;; double's sign bit — that is why i386 had no floats.  See
        ;; docs/i386-float-blocker.md; compiler.lisp +float-slots+ and
        ;; mvm/float-slot-overrides.lisp must agree with this.
        ;;
        ;; Per-op pattern:
        ;;   1. Stack-save both operand pointers (avoids vreg/scratch aliasing).
        ;;   2. Pop each, EMIT-FLOAT-LOAD-BITS to reassemble the four chunks
        ;;      into a single u64 of IEEE bits, MOVQ into XMM.
        ;;   3. ADDSD / SUBSD / MULSD / DIVSD xmm0, xmm1.
        ;;   4. Allocate a fresh 4-slot float object via the R12 bump
        ;;      (header at [R12], padding at [R12+8], slots at [R12+16..40]).
        ;;   5. MOVQ rcx, xmm0; EMIT-FLOAT-STORE-BITS splits into four tagged
        ;;      chunks; LEA dest, [R12+9]; ADD R12, 48.
        ;;
        ;; XMM0/XMM1 are caller-saved on System V; modus's allocator doesn't
        ;; otherwise use XMM regs so we can clobber freely.
        ;; ================================================================
        ((or (op= +op-fadd+) (op= +op-fsub+) (op= +op-fmul+) (op= +op-fdiv+))
         (let* ((vd (first operands))
                (va (second operands))
                (vb (third operands))
                (sse-opcode (cond ((op= +op-fadd+) #x58)   ; ADDSD
                                  ((op= +op-fsub+) #x5C)   ; SUBSD
                                  ((op= +op-fmul+) #x59)   ; MULSD
                                  (t                #x5E)))) ; DIVSD
           (emit-push buf 'rcx) (emit-push buf 'rdx)     ; V5/V6 homes — preserve
           ;; Stack-save operands (a Vb in VR after Va: EMIT-X64-STAGE-VREGS).
           (emit-x64-stage-vregs buf (list va vb))

           ;; Pop Vb pointer → load its IEEE bits into xmm1.
           (emit-pop buf 'rax)
           (emit-float-load-bits buf 'rax 'rcx 'rdx)
           (emit-bytes buf #x66 #x48 #x0F #x6E #xC9)  ; MOVQ xmm1, rcx

           ;; Pop Va pointer → load its IEEE bits into xmm0.
           (emit-pop buf 'rax)
           (emit-float-load-bits buf 'rax 'rcx 'rdx)
           (emit-bytes buf #x66 #x48 #x0F #x6E #xC1)  ; MOVQ xmm0, rcx

           ;; Float op: ADDSD/SUBSD/MULSD/DIVSD xmm0, xmm1
           ;;   F2 0F <op> C1  (ModR/M: 11 000 001 — xmm0 dest, xmm1 src)
           (emit-bytes buf #xF2 #x0F sse-opcode #xC1)

           ;; Allocate fresh 4-slot float object at R12.
           (emit-mov-reg-imm buf 'rcx #x460)            ; (count=4)<<8 | subtag #x60
           (emit-mov-mem-reg buf 'r12 'rcx 0)           ; header at [R12]

           ;; Extract result bits: MOVQ rcx, xmm0
           (emit-bytes buf #x66 #x48 #x0F #x7E #xC1)

           ;; Four tagged 16-bit chunks into slots 0..3.
           (emit-float-store-bits buf 'r12 'rcx 'rdx)

           ;; MCGC object-start bit (R12 still = float base).
           (emit-mcgc-set-start-bit buf 'r12)
           ;; Result tagged pointer = R12 + 9; advance R12 by 48 bytes.
           ;; result via RAX so the saved rcx/rdx (a vreg may be homed
           ;; there) can be restored BEFORE the destination is written.
           (emit-lea buf 'rax 'r12 9)
           (emit-add-reg-imm buf 'r12 48)
           (emit-pop buf 'rdx) (emit-pop buf 'rcx)
           ;; VR (the return register) is neither mapped nor a spill: it IS
           ;; rax, so only move when the destination is a real register.
           (let ((d (dest-phys-or-scratch vd)))
             (unless (eq d 'rax) (emit-mov-reg-reg buf d 'rax))
             (maybe-store-scratch buf vd))))

        ((op= +op-itof+)
         ;; (itof Vd Vs) — tagged integer → freshly-allocated float object.
         (let* ((vd (first operands))
                (vs (second operands)))
           ;; RCX/RDX are the homes of V5/V6, live compiler temps: the arm
           ;; used them as scratch without saving them (a cons held in V5
           ;; across (%float-from-int x) came back as float bits).
           (emit-push buf 'rcx) (emit-push buf 'rdx)     ; V5/V6 homes — preserve
           ;; Load tagged int into RAX, untag (SAR 1), CVTSI2SD xmm0, rax
           (emit-load-vreg buf vs 'rax)
           (emit-sar-reg-imm buf 'rax 1)
           ;; CVTSI2SD xmm0, rax: F2 REX.W 0F 2A C0
           (emit-bytes buf #xF2 #x48 #x0F #x2A #xC0)
           ;; Allocate + store-back (same tail as fadd)
           (emit-mov-reg-imm buf 'rcx #x460)
           (emit-mov-mem-reg buf 'r12 'rcx 0)
           (emit-bytes buf #x66 #x48 #x0F #x7E #xC1)   ; MOVQ rcx, xmm0
           (emit-float-store-bits buf 'r12 'rcx 'rdx)
           ;; MCGC object-start bit (R12 still = float base).
           (emit-mcgc-set-start-bit buf 'r12)
           ;; Result via RAX so RCX/RDX are restored before Vd is written.
           (emit-lea buf 'rax 'r12 9)
           (emit-add-reg-imm buf 'r12 48)
           (emit-pop buf 'rdx) (emit-pop buf 'rcx)
           (let ((d (dest-phys-or-scratch vd)))
             (unless (eq d 'rax) (emit-mov-reg-reg buf d 'rax))
             (maybe-store-scratch buf vd))))

        ((op= +op-ftoi+)
         ;; (ftoi Vd Vs) — float → tagged integer (truncate toward zero).
         (let* ((vd (first operands))
                (vs (second operands)))
           ;; RCX/RDX (V5/V6 homes) are float-load-bits' scratch: saved, and
           ;; restored before Vd is written (Vd may be V5/V6).
           (emit-push buf 'rcx) (emit-push buf 'rdx)     ; V5/V6 homes — preserve
           ;; Load Vs float bits → xmm0
           (emit-load-vreg buf vs 'rax)
           (emit-float-load-bits buf 'rax 'rcx 'rdx)
           (emit-bytes buf #x66 #x48 #x0F #x6E #xC1)   ; MOVQ xmm0, rcx
           ;; CVTTSD2SI rax, xmm0: F2 REX.W 0F 2C C0
           (emit-bytes buf #xF2 #x48 #x0F #x2C #xC0)
           ;; Tag as fixnum: shl rax, 1
           (emit-shl-reg-imm buf 'rax 1)
           (emit-pop buf 'rdx) (emit-pop buf 'rcx)
           (let ((d (dest-phys-or-scratch vd)))
             (unless (eq d 'rax) (emit-mov-reg-reg buf d 'rax))
             (maybe-store-scratch buf vd))))

        ((op= +op-fcmp+)
         ;; (fcmp Va Vb) — UCOMISD-style float compare, sets x86 flags.
         ;; After this, :beq/:blt/:bgt/etc. work (UCOMISD sets ZF/PF/CF).
         (let* ((va (first operands))
                (vb (second operands)))
           ;; RCX/RDX (V5/V6 homes) are float-load-bits' scratch: saved
           ;; first, restored by POP after UCOMISD (POP keeps the flags).
           (emit-push buf 'rcx) (emit-push buf 'rdx)     ; V5/V6 homes — preserve
           ;; (a Vb in VR after Va: EMIT-X64-STAGE-VREGS)
           (emit-x64-stage-vregs buf (list va vb))
           ;; Vb → xmm1
           (emit-pop buf 'rax)
           (emit-float-load-bits buf 'rax 'rcx 'rdx)
           (emit-bytes buf #x66 #x48 #x0F #x6E #xC9)   ; MOVQ xmm1, rcx
           ;; Va → xmm0
           (emit-pop buf 'rax)
           (emit-float-load-bits buf 'rax 'rcx 'rdx)
           (emit-bytes buf #x66 #x48 #x0F #x6E #xC1)   ; MOVQ xmm0, rcx
           ;; UCOMISD xmm0, xmm1: 66 0F 2E C1
           (emit-bytes buf #x66 #x0F #x2E #xC1)
           (emit-pop buf 'rdx) (emit-pop buf 'rcx)))

        ((op= +op-alloc-string+)
         ;; Like alloc-array but with string subtag #x31.
         ;; Same d/scratch-clobber bug fix as +op-alloc-array+: compute
         ;; d = R12-old + 9 via the saved R12-old at the end, after all
         ;; RAX-clobbering work is done.
         (let* ((vd (first operands))
                (vcount (second operands))
                (d (dest-phys-or-scratch vd))
                (pc (vreg-phys vcount)))
           (emit-push buf 'r12)              ; save R12-old
           (if pc (emit-mov-reg-reg buf +scratch-reg+ pc)
               (emit-load-vreg buf vcount +scratch-reg+))
           (emit-push buf +scratch-reg+)
           (emit-shl-reg-imm buf +scratch-reg+ 8)
           (emit-or-reg-imm buf +scratch-reg+ #x31)  ; STRING subtag
           (emit-mov-mem-reg buf 'r12 +scratch-reg+ 0)
           ;; MCGC object-start bit (R12 still = string base).
           (emit-mcgc-set-start-bit buf 'r12)
           (emit-pop buf +scratch-reg+)      ; restore count
           (emit-add-reg-imm buf +scratch-reg+ 2)
           (emit-shl-reg-imm buf +scratch-reg+ 3)
           (emit-add-reg-imm buf +scratch-reg+ 15)
           (emit-and-reg-imm buf +scratch-reg+ -16)
           (emit-add-reg-reg buf 'r12 +scratch-reg+)
           (emit-pop buf +scratch-reg+)      ; recover R12-old
           ;; ---- Payload zero-init DELIBERATELY NOT done here ----
           ;; ROOT-CAUSE UPDATE (Fable5 string/GC seat): the prior "string
           ;; headers count BYTES" hypothesis is FALSE.  Strings store one
           ;; char-code per 8-byte WORD (compile-quote / %codes-to-string fill
           ;; via :obj-set / aset), so the element count IS a word count and
           ;; alloc-string's `(count+2)*8` advance AGREES exactly with
           ;; copy_object's `(count+2)*8` copy size (emit-gc-trampoline).  There
           ;; is NO byte/word size disagreement — copy is correct for #x31.
           ;;
           ;; A clean layout-isolation probe (emit the identical push/pop/loop
           ;; instructions but zero an EMPTY range — `lea rcx,[r12]`) keeps the
           ;; gauntlet at 243/44, while the REAL zeroing collapses it to 87.
           ;; So the regression is the FUNCTIONAL zeroing of string CONTENT,
           ;; NOT layout shift and NOT a GC-scan/size bug (disproving the prior
           ;; seat's "fix the size accounting first" plan — there's nothing to
           ;; fix there).  Runtime size-gating localised TWO independent
           ;; functional regressions:
           ;;   - zeroing the 4096-word file read buffer (%make-string-array
           ;;     4096 in %make-file-stream-full, cl-fileio.lisp) corrupts the
           ;;     package-name symbol read at gauntlet form 80; and
           ;;   - zeroing only SHORT strings still desyncs the reader by form
           ;;     ~125.
           ;; Both are reader/heap-content interactions exposed by turning the
           ;; payload garbage into NUL (char-code 0), not GC-root false-
           ;; positives, and neither reproduces under plain read/alloc stress.
           ;; Root-causing the desync needs a MODUS_GC_DEBUG-traced build; until
           ;; then the safe state is byte-identical-to-baseline (no zeroing, no
           ;; added instructions → no layout shift).  The residual #<?90> at
           ;; gauntlet 233/236 (corrupted-subtag objects) survives and is a
           ;; SEPARATE site — it is present at baseline with string-zero OFF, so
           ;; it is not caused by un-zeroed string bodies.  See handoff.
           (emit-lea buf d +scratch-reg+ #x09)
           (maybe-store-scratch buf vd)))

        ((op= +op-obj-ref+)
         ;; (obj-ref Vd Vobj idx:imm8) — load slot at offset
         (let* ((vd (first operands))
                (vobj (second operands))
                (idx (third operands))
                (d (dest-phys-or-scratch vd)))
           (if (= vobj +vreg-vfp+)
               ;; Frame slot access: use safe RBP-relative offset below spill area
               (emit-mov-reg-mem buf d 'rbp (+ +frame-slot-base+ (* idx -8)))
               ;; Normal object slot access
               ;; Slot address = (Vobj - 9) + 8 + idx*8 = Vobj + (idx*8 - 1)
               (let ((offset (+ (* idx 8) -1 8))
                     (po (vreg-phys vobj)))
                 (if po
                     (emit-mov-reg-mem buf d po offset)
                     (progn
                       (let ((tmp (if (eq d 'rax) 'r13 'rax)))
                         (emit-push buf tmp)
                         (emit-load-vreg buf vobj tmp)
                         (emit-mov-reg-mem buf d tmp offset)
                         (emit-pop buf tmp))))))
           (maybe-store-scratch buf vd)))

        ((op= +op-obj-set+)
         ;; (obj-set Vobj idx:imm8 Vs) — store slot
         (let* ((vobj (first operands))
                (idx (second operands))
                (vs (third operands)))
           (unless (= vobj +vreg-vfp+)
             (emit-shared-store-guard buf state vobj vs)
             (emit-x64-card-barrier buf state vobj (+ (* idx 8) 7)))
           (if (= vobj +vreg-vfp+)
               ;; Frame slot store: use safe RBP-relative offset below spill area
               (let ((ps (vreg-phys vs)))
                 (if ps
                     (emit-mov-mem-reg buf 'rbp ps (+ +frame-slot-base+ (* idx -8)))
                     (progn
                       (emit-push buf 'rax)
                       (emit-load-vreg buf vs 'rax)
                       (emit-mov-mem-reg buf 'rbp 'rax (+ +frame-slot-base+ (* idx -8)))
                       (emit-pop buf 'rax))))
               ;; Normal object slot store
               ;; Slot address = (Vobj - 9) + 16 + idx*8 = Vobj + (idx*8 + 7)
               (let ((offset (+ (* idx 8) -1 8))
                     (po (vreg-phys vobj))
                     (ps (vreg-phys vs)))
                 (cond
                   ((and po ps)
                    (emit-mov-mem-reg buf po ps offset))
                   ;; as SETCAR: R13 when the other operand is VR
                   ((and po (null ps))
                    (let ((tmp (if (eq po 'rax) 'r13 'rax)))
                      (emit-push buf tmp)
                      (emit-load-vreg buf vs tmp)
                      (emit-mov-mem-reg buf po tmp offset)
                      (emit-pop buf tmp)))
                   ((and (null po) ps)
                    (let ((tmp (if (eq ps 'rax) 'r13 'rax)))
                      (emit-push buf tmp)
                      (emit-load-vreg buf vobj tmp)
                      (emit-mov-mem-reg buf tmp ps offset)
                      (emit-pop buf tmp)))
                   (t
                    (emit-push buf 'rax)
                    (emit-push buf 'r13)
                    (emit-load-vreg buf vobj 'rax)
                    (emit-load-vreg buf vs 'r13)
                    (emit-mov-mem-reg buf 'rax 'r13 offset)
                    (emit-pop buf 'r13)
                    (emit-pop buf 'rax)))))))

        ((op= +op-obj-tag+)
         ;; (obj-tag Vd Vs) — extract low 4 bits
         (let* ((vd (first operands))
                (vs (second operands))
                (d (dest-phys-or-scratch vd)))
           (emit-load-vreg buf vs d)
           (emit-and-reg-imm buf d #x0F)
           ;; Tag result as fixnum: SHL 1
           (emit-shl-reg-imm buf d 1)
           (maybe-store-scratch buf vd)))

        ((op= +op-obj-subtag+)
         ;; (obj-subtag Vd Vs) — the header's low byte, tagged; 0 when Vs is no object
         ;; (0 equals no subtag a caller compares with).  See EMIT-X64-HEADER-READ.
         (let ((vd (first operands)) (vs (second operands)))
           (emit-x64-header-read buf vs (dest-phys-or-scratch vd) :subtag
                                 (%x64-fact-about state vs))
           (maybe-store-scratch buf vd)))

        ;; ============================================
        ;; Variable-Index Array Operations
        ;; ============================================
        ((op= +op-aref+)
         ;; (aref Vd Vobj Vidx) — variable-index array load
         ;; Element at [Vobj + Vidx*4 + 7]
         ;; (Vidx is tagged fixnum: real_idx*2, *4 gives real_idx*8)
         ;; Offset: (Vobj - 9) + 16 + idx*8 = Vobj + idx*8 + 7
         (let* ((vd (first operands))
                (vobj (second operands))
                (vidx (third operands))
                (d (dest-phys-or-scratch vd)))
           (if (eq (vreg-phys vobj) +scratch-reg+)
           ;; The OBJECT is in RAX (VR): the index cannot go through RAX, which
           ;; the arm below does first -- it then added the scaled index to
           ;; itself and read [8*real_idx + 7].  R13 carries the address here.
           ;; (No build emits this pattern today; found by mvmproof's template
           ;; test.)
           (progn
             (emit-push buf 'r13)
             (emit-load-vreg buf vidx 'r13)
             (emit-shl-reg-imm buf 'r13 2)
             (emit-add-reg-reg buf 'r13 +scratch-reg+)
             (emit-mov-reg-mem buf d 'r13 7)
             (emit-pop buf 'r13))
           (progn
           ;; Compute address in scratch: Vidx*4  (= real_idx*8)
           (let ((pidx (vreg-phys vidx)))
             (if pidx
                 (emit-mov-reg-reg buf +scratch-reg+ pidx)
                 (emit-load-vreg buf vidx +scratch-reg+)))
           (emit-shl-reg-imm buf +scratch-reg+ 2)
           (if (= vobj +vreg-vfp+)
               ;; VARIABLE-INDEX FRAME SLOT load: d = [rbp - 96 - real_idx*8].
               ;; Mirrors the constant-index VFP case in +op-obj-ref+ (frame
               ;; slots grow downward from +frame-slot-base+).  This is what
               ;; makes emit-rest-prologue's >32 loop able to walk frame slots.
               (progn
                 (emit-neg-reg buf +scratch-reg+)              ; -real_idx*8
                 (emit-add-reg-reg buf +scratch-reg+ 'rbp)     ; rbp - real_idx*8
                 (emit-mov-reg-mem buf d +scratch-reg+ +frame-slot-base+))
               ;; Normal object element: [Vobj + real_idx*8 + 7]
               (progn
                 (let ((pobj (vreg-phys vobj)))
                   (if pobj
                       (emit-add-reg-reg buf +scratch-reg+ pobj)
                       (progn
                         (emit-push buf 'r13)
                         (emit-load-vreg buf vobj 'r13)
                         (emit-add-reg-reg buf +scratch-reg+ 'r13)
                         (emit-pop buf 'r13))))
                 (emit-mov-reg-mem buf d +scratch-reg+ 7)))))
           (maybe-store-scratch buf vd)))

        ((op= +op-aset+)
         ;; (aset Vobj Vidx Vs) — variable-index array store
         ;; Store Vs at [Vobj + Vidx*4 + 7]
         (let* ((vobj (first operands))
                (vidx (second operands))
                (vs (third operands)))
           (emit-shared-store-guard buf state vobj vs)
           (if (or (eq (vreg-phys vobj) +scratch-reg+) (eq (vreg-phys vs) +scratch-reg+))
           ;; The OBJECT or the VALUE is in RAX (VR): the arm below builds the
           ;; address in RAX, so the object was gone before it was added, or
           ;; the address was stored as the value.  R13 carries the address
           ;; here, and a spilled operand goes through a saved RAX.
           (progn
             (emit-push buf 'r13)
             (emit-load-vreg buf vidx 'r13)
             (emit-shl-reg-imm buf 'r13 2)
             (let ((pobj (vreg-phys vobj)))
               (if pobj
                   (emit-add-reg-reg buf 'r13 pobj)
                   (progn
                     (emit-push buf 'rax)
                     (emit-load-vreg buf vobj 'rax)
                     (emit-add-reg-reg buf 'r13 'rax)
                     (emit-pop buf 'rax))))
             (let ((g (translate-state-card-label state)))
               (when g
                 (emit-push buf 'rax)
                 (emit-lea buf 'rax 'r13 7)
                 (emit-x64-card-mark-inline buf)
                 (emit-pop buf 'rax)))
             (let ((ps (vreg-phys vs)))
               (if ps
                   (emit-mov-mem-reg buf 'r13 ps 7)
                   (progn
                     (emit-push buf 'rax)
                     (emit-load-vreg buf vs 'rax)
                     (emit-mov-mem-reg buf 'r13 'rax 7)
                     (emit-pop buf 'rax))))
             (emit-pop buf 'r13))
           (progn
           ;; Compute address in scratch: Vidx*4
           (let ((pidx (vreg-phys vidx)))
             (if pidx
                 (emit-mov-reg-reg buf +scratch-reg+ pidx)
                 (emit-load-vreg buf vidx +scratch-reg+)))
           (emit-shl-reg-imm buf +scratch-reg+ 2)
           ;; Add Vobj
           (let ((pobj (vreg-phys vobj)))
             (if pobj
                 (emit-add-reg-reg buf +scratch-reg+ pobj)
                 (progn
                   (emit-push buf 'r13)
                   (emit-load-vreg buf vobj 'r13)
                   (emit-add-reg-reg buf +scratch-reg+ 'r13)
                   (emit-pop buf 'r13))))
           ;; GENERATIONAL GC: mark the slot's card (RAX = scratch + 7).
           (let ((g (translate-state-card-label state)))
             (when g
               (emit-push buf 'rax)
               (emit-lea buf 'rax +scratch-reg+ 7)
               (emit-x64-card-mark-inline buf)
               (emit-pop buf 'rax)))
           ;; Store Vs at [scratch + 7]
           (let ((ps (vreg-phys vs)))
             (if ps
                 (emit-mov-mem-reg buf +scratch-reg+ ps 7)
                 (progn
                   (emit-push buf 'r13)
                   (emit-load-vreg buf vs 'r13)
                   (emit-mov-mem-reg buf +scratch-reg+ 'r13 7)
                   (emit-pop buf 'r13))))))))

        ((op= +op-array-len+)
         ;; (array-len Vd Vobj) — the header's count (header >> 8), tagged; 0 when Vobj
         ;; is no object, so a bounds check or (>= (array-length x) 1) fails.
         (let ((vd (first operands)) (vobj (second operands)))
           (emit-x64-header-read buf vobj (dest-phys-or-scratch vd) :length
                                 (%x64-fact-about state vobj))
           (maybe-store-scratch buf vd)))

        ;; ============================================
        ;; Raw Memory Operations
        ;; ============================================
        ((op= +op-load+)
         ;; (load Vd Vaddr width:imm8) — raw memory read
         ;; Width: 0=u8, 1=u16, 2=u32, 3=u64
         (let* ((vd (first operands))
                (vaddr (second operands))
                (raw-width (third operands))
                (width (logand raw-width 3))
                ;; 4 is +WIDTH-TLS-BIT+ (mvm/mvm.lisp), written as a LITERAL
                ;; because this file is also read INSIDE the image, where the
                ;; MODUS.MVM build-time constants are not in scope.
                (tls (and *x64-tls-window* (logtest raw-width 4)))
                (d (dest-phys-or-scratch vd)))
           ;; Get address into a temp
           (let ((pa (vreg-phys vaddr)))
             (unless pa
               (emit-load-vreg buf vaddr 'rax)
               (setf pa 'rax))
             ;; PER-THREAD WINDOW: one FS override byte, emitted before the
             ;; REX prefix as the encoding requires.  With the window off (or
             ;; the bit clear) not a byte changes.
             (when tls (emit-fs-prefix buf))
             (ecase width
               (0 ;; u8: MOVZX r64, byte [addr]
                ;; REX.W 0F B6 /r (ModRM: [reg])
                (emit-movzx-byte buf d pa))
               (1 ;; u16: MOVZX r64, word [addr]
                (emit-movzx-word buf d pa))
               (2 ;; u32: MOV r32, [addr] (zero-extends to 64)
                (emit-mov-reg32-mem buf d pa))
               (3 ;; u64: MOV r64, [addr]
                (emit-mov-reg-mem buf d pa 0))))
           (maybe-store-scratch buf vd)))

        ((op= +op-store+)
         ;; (store Vaddr Vs width:imm8) — raw memory write
         (let* ((vaddr (first operands))
                (vs (second operands))
                (raw-width (third operands))
                (width (logand raw-width 3))
                ;; 4 is +WIDTH-TLS-BIT+ (mvm/mvm.lisp), written as a LITERAL
                ;; because this file is also read INSIDE the image, where the
                ;; MODUS.MVM build-time constants are not in scope.
                (tls (and *x64-tls-window* (logtest raw-width 4)))
                (pa (vreg-phys vaddr))
                (ps (vreg-phys vs)))
           ;; Need address in one register, value in another.  A spilled
           ;; ADDRESS goes through RAX -- unless the VALUE is VR, which IS
           ;; RAX: loading the address there overwrote the value, and the
           ;; store wrote the address into itself.  So R13 carries the
           ;; address then (a value in RAX is not spilled, so R13 is free).
           ;; Found as (setf (mem-ref K :u64) v) with its address temp
           ;; spilled (V9+, a deep function): main's binding log was handed
           ;; its own word addresses as next-free and depth (ansi MISC.367),
           ;; and the next collection walked ~134 M entries off the BSS.
           (let ((atmp (and (not pa) (if (eq ps 'rax) 'r13 'rax))))
             (when atmp
               (emit-push buf atmp)
               (emit-load-vreg buf vaddr atmp)
               (setf pa atmp))
             (unless ps
               (emit-push buf 'r13)
               (emit-load-vreg buf vs 'r13)
               (setf ps 'r13))
             ;; PER-THREAD WINDOW: see the matching note in +OP-LOAD+.
             (when tls (emit-fs-prefix buf))
             (ecase width
               (0 (emit-mov-mem-byte buf pa ps))
               (1 (emit-mov-mem-word buf pa ps))
               (2 (emit-mov-mem-dword buf pa ps))
               (3 (emit-mov-mem-reg buf pa ps 0)))
             ;; Restore temps if we pushed them
             (when (vreg-spills-p vs) (emit-pop buf 'r13))
             (when atmp (emit-pop buf atmp)))))

        ((op= +op-fence+)
         ;; MFENCE: 0F AE F0
         (emit-bytes buf #x0F #xAE #xF0))

        ;; ============================================
        ;; Function Calling
        ;; ============================================
        ((op= +op-call+)
         ;; (call target:imm32)
         ;; Target operand is the bytecode offset of the called function.
         (let* ((target-offset (first operands))
                (fn-table (translate-state-function-table state))
                (label (when fn-table (gethash target-offset fn-table))))
           (if label
               (emit-call buf label)
               ;; WS4 STAGE 3: when the runtime JIT is active (*x64-jit-mode*),
               ;; a target that is a SYNTHETIC out-of-module offset (>= #x40000000
               ;; = the interp's +mvm-runtime-call-base+, resolved by NAME) gets
               ;; an ABSOLUTE indirect call patched at JIT time:
               ;;   movabs rax, 0   (48 B8 <imm64>)  ; imm64 @ pos+2
               ;;   call   rax       (FF D0)
               ;; RAX = scratch/VR, dead across a call, not an arg reg (V0..V3 =
               ;; RSI/RDI/R8/R9) → safe to clobber.  *x64-jit-mode* is nil at
               ;; image-build time (defvar default) and the IMAGE compiler's call
               ;; targets are always small offsets, so this whole branch is
               ;; unreachable during the image build → codegen byte-identical.
               (if (and *x64-jit-mode* target-offset (>= target-offset #x40000000))
                   (let ((imm-off (+ (code-buffer-position buf) 2)))  ; skip 48 B8
                     (push (cons imm-off target-offset) *x64-call-relocs*)
                     (push (cons imm-off *x64-last-set-nargs*) *x64-call-reloc-nargs*)
                     (emit-mov-reg-imm buf 'rax 0)   ; movabs rax, 0 (patched)
                     (emit-call-reg buf 'rax))        ; call rax
                   ;; Unknown target — emit CALL rel32 placeholder (unchanged).
                   (emit-call buf (make-label))))))

        ((op= +op-call-ind+)
         ;; (call-ind Vs) — indirect call through register.
         ;; Vs holds a tagged function pointer (tag = 3, see TAG-PLAN.md).
         ;; Strip the tag with SUB reg, 3 before the indirect call.
         ;; If Vs was untagged (e.g. came from an obj-ref slot that
         ;; stored a raw addr — closure slot-0 should now be tagged
         ;; too) the call would land 3 bytes before the function and
         ;; almost certainly fault, which is fine — it's a type error
         ;; the caller has to fix.
         (let* ((vs (first operands))
                (ps (vreg-phys vs))
                (call-reg (or ps +scratch-reg+)))
           (unless ps
             (emit-load-vreg buf vs +scratch-reg+))
           (emit-sub-reg-imm buf call-reg 3)
           (emit-call-reg buf call-reg)))

        ((op= +op-ret+)
         ;; Return: restore RBX, tear down frame and return
         (emit-mov-reg-mem buf 'rbx 'rbp -8)
         (emit-mov-reg-reg buf 'rsp 'rbp)
         (emit-pop buf 'rbp)
         (emit-ret buf))

        ((op= +op-tailcall+)
         ;; (tailcall target:imm32) — tear down frame and jump
         ;; Target operand is the bytecode offset of the called function.
         (let* ((target-offset (first operands))
                (fn-table (translate-state-function-table state))
                (label (when fn-table (gethash target-offset fn-table))))
           ;; Restore RBX, tear down frame -- exactly +OP-RET+'s epilogue
           (emit-mov-reg-mem buf 'rbx 'rbp -8)
           (emit-mov-reg-reg buf 'rsp 'rbp)
           (emit-pop buf 'rbp)
           ;; Jump instead of call: the callee returns to OUR caller.
           (cond
             (label (emit-jmp buf label))
             ;; an out-of-module callee under the runtime JIT: +OP-CALL+'s
             ;; patched absolute target, jumped to.  RAX is dead (RET's frame
             ;; teardown above does not touch it) and is not an argument.
             ((and *x64-jit-mode* target-offset (>= target-offset #x40000000))
              (let ((imm-off (+ (code-buffer-position buf) 2)))
                (push (cons imm-off target-offset) *x64-call-relocs*)
                (push (cons imm-off *x64-last-set-nargs*) *x64-call-reloc-nargs*)
                (emit-mov-reg-imm buf 'rax 0)
                (emit-jmp-reg buf 'rax)))
             (t (emit-jmp buf (make-label))))))

        ;; ============================================
        ;; GC and Allocation
        ;; ============================================
        ((op= +op-alloc-cons+)
         ;; (alloc-cons Vd) — bump-allocate cons cell, tag as cons
         ;; Result = R12 | 1, R12 += 16
         (let* ((vd (first operands))
                (d (dest-phys-or-scratch vd)))
           ;; MCGC object-start bit (R12 = cons base before advance).
           (emit-mcgc-set-start-bit buf 'r12)
           ;; ...and the CONS-KIND bit (this start IS a cons) — out-of-line
           ;; CALL (5B) to the shared setter, which reads R12.
           (emit-mcgc-call-cons-bit buf)
           (emit-mov-reg-reg buf d 'r12)
           (emit-or-reg-imm buf d 1)      ; tag as cons
           (emit-add-reg-imm buf 'r12 16)  ; advance alloc pointer
           (maybe-store-scratch buf vd)))

        ((op= +op-gc-check+)
         ;; Check R12 (alloc ptr) against R14 (alloc limit)
         ;; If R12 >= R14, call GC (or NOP if no GC configured).
         ;; Under pinning the call routes to the page-GC trampoline (which
         ;; refills R12/R14 from the rebuilt free-list); otherwise the legacy
         ;; Cheney trampoline.  Same post-write semantics: the <= GUARD
         ;; overshoot for small objects lands in free pages of the same run.
         (let* ((page-lbl (and (mcgc-pinning-on-p) (mcgc-page-gc-label)))
                (gc-lbl (or page-lbl (translate-state-gc-label state))))
           (when gc-lbl
             (let ((skip-label (make-label)))
               (emit-cmp-reg-reg buf 'r12 'r14)
               (emit-jcc buf :l skip-label)    ; if alloc < limit, skip
               (emit-call buf gc-lbl)
               (emit-label buf skip-label)))))

        ((op= +op-gc-check-n+)
         ;; STAGE 1a PARTIAL — lowers exactly like +op-gc-check+ for now, so
         ;; behaviour is bit-for-bit what it was before :gc-check-n existed.
         ;; The size operand is decoded (table-driven) and discarded.
         ;;
         ;;   lea  rax, [r12 + nbytes]   ; where R12 WILL be after the alloc
         ;;   cmp  rax, r14
         ;;   jl   skip
         ;;   call gc
         ;; skip:
         ;;
         ;; ★ WHY RAX IS SAFE HERE, AND ONLY HERE.
         ;; fuse-gc-checks emits :gc-check-n ONLY before :alloc-obj, never
         ;; before :cons.  That restriction is what licenses this clobber:
         ;; +op-alloc-obj+ stages the header through RAX and then does
         ;; `xor eax,eax` to zero-fill the payload, so anything in RAX is
         ;; destroyed by the allocation regardless — it cannot have been live
         ;; across this point in correct code.
         ;;
         ;; The same argument FAILS for :cons, which is why cons is excluded.
         ;; translate-i386's gc-check arm states it plainly: "Use scratch0
         ;; (ECX), NOT EAX! EAX is VR and may hold a live value (e.g. the car
         ;; arg popped before GC-CHECK + CONS)."  compile-cons emits
         ;; `:pop dest` / `:gc-check` / `:cons dest dest temp`, so with dest =
         ;; VR the CAR is live in RAX going in; and the cons emitter only
         ;; touches RAX when a source is spilled, so a value can survive
         ;; across it too.  I wrote this lowering for cons first and it would
         ;; have silently corrupted conses under register pressure.
         ;;
         ;; If fuse-gc-checks is ever widened past :alloc-obj, this breaks.
         ;; (:sap-new's sites emit this check themselves; only an :shr or :xor of
         ;; V0 comes between, and :sap-new writes RAX before it reads anything
         ;; but its address, which is in V0.)
         (let* ((nbytes (first operands))
                (page-lbl (and (mcgc-pinning-on-p) (mcgc-page-gc-label)))
                (gc-lbl (or page-lbl (translate-state-gc-label state))))
           (when gc-lbl
             (let ((skip-label (make-label))
                   (ex (translate-state-exhausted-label state)))
               (emit-lea buf +scratch-reg+ 'r12 nbytes)
               (emit-cmp-reg-reg buf +scratch-reg+ 'r14)
               (emit-jcc buf :l skip-label)
               (emit-call buf gc-lbl)
               ;; AND AGAIN AFTER THE COLLECTION: an object that still does not fit
               ;; would run past the limit into memory the next collection copies
               ;; over -- silent corruption.  Say so and stop.
               (when ex
                 (emit-lea buf +scratch-reg+ 'r12 nbytes)
                 (emit-cmp-reg-reg buf +scratch-reg+ 'r14)
                 (emit-jcc buf :l skip-label)
                 (emit-call buf ex))
               (emit-label buf skip-label)))))

        ((op= +op-gc-check-r+)
         ;; RUNTIME-size check (ALLOC-CHECK-PLAN): the count is in a register,
         ;; so compute the post-allocation pointer from it.
         ;;   mov  rax, <count>
         ;;   kind 0 (UNTAGGED slots — array/string; the compiler SAR'd the
         ;;           count before the check):    shl rax, 3
         ;;   kind 1 (TAGGED bytes — u8; that allocator untags itself):
         ;;                                       sar rax, 1
         ;;   add  rax, 32           ; header+pad + up-to-16 align overshoot
         ;;   add  rax, r12
         ;;   cmp  rax, r14
         ;;   jl   skip / call gc
         ;; The per-kind untag/no-untag split is LOAD-BEARING: untagging an
         ;; already-untagged count halves it and UNDER-checks, breaking the
         ;; superset property.  See +op-gc-check-r+ in mvm.lisp.
         ;; The +32 OVERESTIMATES the aligned size by up to 16 bytes —
         ;; deliberately, to preserve the superset property without an AND.
         ;;
         ;; RAX is dead here by the same construction as the :gc-check-n arm:
         ;; fuse-gc-checks emits :gc-check-r only IMMEDIATELY before
         ;; :alloc-array/:alloc-string/:alloc-u8/:alloc-f32, and each of those
         ;; begins by staging its COUNT through RAX (`mov rax, pc` /
         ;; emit-load-vreg into +scratch-reg+).  The count VREG itself is NOT
         ;; clobbered — only RAX — so the allocator still reads it intact.
         ;;
         ;; UNLESS THE COUNT VREG *IS* RAX.  Then the check above overwrote the
         ;; count with R12+size, and the allocator's `mov rax, rax` built the
         ;; header from an ADDRESS, advanced R12 by ~8x that, and its zero-fill
         ;; ran off the heap (MEMORY-FAULT-ERROR in %JIT-BRIDGE-ENSURE's
         ;; (make-array (%jit-bridge-cap)) once the size stopped being a
         ;; constant).  So when pc is RAX, the count is saved across the check.
         (let* ((vcount (first operands))
                (kind (second operands))
                (pc (vreg-phys vcount))
                (keep (eq pc +scratch-reg+))
                (page-lbl (and (mcgc-pinning-on-p) (mcgc-page-gc-label)))
                (gc-lbl (or page-lbl (translate-state-gc-label state))))
           (when gc-lbl
             (let ((skip-label (make-label))
                   (ex (translate-state-exhausted-label state)))
               (flet ((end-of-alloc ()
                        ;; RAX = where R12 will be after the allocation
                        (cond (keep (emit-mov-reg-mem buf +scratch-reg+ 'rsp 0)) ; the pushed count
                              (pc (emit-mov-reg-reg buf +scratch-reg+ pc))
                              (t (emit-load-vreg buf vcount +scratch-reg+)))
                        (if (= kind 0)
                            (emit-shl-reg-imm buf +scratch-reg+ 3)   ; untagged slots
                            (emit-sar-reg-imm buf +scratch-reg+ 1))  ; tagged bytes
                        (emit-add-reg-imm buf +scratch-reg+ 32)
                        (emit-add-reg-reg buf +scratch-reg+ 'r12)))
                 (when keep (emit-push buf +scratch-reg+))
                 (end-of-alloc)
                 (emit-cmp-reg-reg buf +scratch-reg+ 'r14)
                 (emit-jcc buf :l skip-label)
                 (emit-call buf gc-lbl)
                 ;; and again after the collection (the :gc-check-n arm above)
                 (when ex
                   (end-of-alloc)
                   (emit-cmp-reg-reg buf +scratch-reg+ 'r14)
                   (emit-jcc buf :l skip-label)
                   (emit-call buf ex)))
               (emit-label buf skip-label)
               (when keep (emit-pop buf +scratch-reg+))))))

        ((op= +op-mcgc-collect+)
         ;; (%mcgc-collect) — force a full page collection UNCONDITIONALLY when
         ;; pinning is on (the gc-check is R12<R14-gated; an explicit collect
         ;; must run even with room left, so the pin-stress probe can force GCs
         ;; with pinned objects live).  When pinning is OFF this is a no-op
         ;; (flag-off stays byte-identical: page-lbl is nil).
         (let ((page-lbl (and (mcgc-pinning-on-p) (mcgc-page-gc-label))))
           (if page-lbl
               (emit-call buf page-lbl)
               (emit-nop buf))))

        ((op= +op-write-barrier+)
         ;; (write-barrier Vobj) -- a stub: there is no card table, so this
         ;; is one NOP and Vobj is not read.  It must not load a spilled Vobj
         ;; (V9-V15) into a register to work on: RAX is VR, which is live
         ;; here (SET-CAR / SET-CDR leave their value in it).
         (emit-nop buf))

        ;; ============================================
        ;; SAP (System Area Pointer)
        ;; ============================================
        ;; SAP object layout: [header:8][raw-address:8][unused:16] = 32 bytes.
        ;; 32, NOT 16: its header says one slot, and the size every walk derives
        ;; from a header is align16((count + 2) * 8) -- copy_object, the leaf skip
        ;; of EMIT-X64-FLAT-WALK, %GEN-HEADER-SIZE.  Allocated as 16, a walk of
        ;; memory in place (another thread's region) stepped over the object after
        ;; it and never saw that object's pointers; and a survivor was bigger than
        ;; what was copied (test/sap-in-region.lisp).
        ;; Tagged SAP pointer: (raw_obj_addr | 0x09)
        ;; To get raw address: strip tag (AND -16, SHL to byte addr), load [+8]

        ((op= +op-sap-new+)
         ;; (sap-new Vd Vaddr) - allocate SAP, store raw address from Vaddr
         ;; Vaddr contains a raw u64 address (from :u64 load or syscall result)
         (let* ((vd (first operands))
                (vaddr (second operands))
                (d (dest-phys-or-scratch vd))
                (pa (vreg-phys vaddr)))
           ;; An address in VR (RAX) is stored before RAX takes the header
           ;; (was: the header word stored as the address).
           (when (eq pa +scratch-reg+)
             (emit-mov-mem-reg buf 'r12 pa 8))
           ;; Write header at R12: (1 << 8) | 0x16 = 0x116
           (emit-mov-reg-imm buf +scratch-reg+ #x116)
           (emit-mov-mem-reg buf 'r12 +scratch-reg+ 0)
           ;; Write raw address at R12+8
           (unless pa
             (emit-load-vreg buf vaddr 'rax)
             (setf pa 'rax))
           (unless (eq (vreg-phys vaddr) +scratch-reg+)
             (emit-mov-mem-reg buf 'r12 pa 8))
           ;; the padding (the layout note above): no stale word left in it
           (emit-mov-reg-imm buf +scratch-reg+ 0)
           (emit-mov-mem-reg buf 'r12 +scratch-reg+ 16)
           (emit-mov-mem-reg buf 'r12 +scratch-reg+ 24)
           ;; MCGC object-start bit (R12 still = SAP base).
           (emit-mcgc-set-start-bit buf 'r12)
           ;; Result = R12 | 0x09 (object tag)
           (emit-lea buf d 'r12 #x09)
           (emit-add-reg-imm buf 'r12 32)
           (maybe-store-scratch buf vd)))

        ((op= +op-sap-ref8+)
         ;; (sap-ref8 Vd Vsap Voff) - load u8 at sap.addr + off → tagged fixnum
         (let* ((vd (first operands))
                (vsap (second operands))
                (voff (third operands))
                (d (dest-phys-or-scratch vd))
                (ps (vreg-phys vsap)))
           ;; Extract raw address from SAP: strip tag, load [obj+8]
           ;; RCX is V5's home and the offset's scratch here: saved, and
           ;; restored before Vd is written (Vd may be V5).
           (emit-push buf 'rcx)
           ;; An offset in VR (RAX) is pushed before RAX becomes the address
           ;; and popped into RCX below (was: the address added to itself).
           (when (eq (vreg-phys voff) 'rax) (emit-push buf 'rax))
           (unless ps (emit-load-vreg buf vsap +scratch-reg+) (setf ps +scratch-reg+))
           ;; AND with -16 strips object tag bits, then *2 gives byte addr (ASH 1)
           ;; But simpler: (sap & ~0xF) gives raw obj base (since tag is in low 4 bits)
           ;; Then raw_obj_byte_addr = (sap & ~0xF) * 2... no, tagged ptr is already
           ;; a byte address with tag in low bits on 64-bit.
           ;; Actually: object tag is 0x09. Raw byte addr = tagged_ptr - 9.
           ;; Then raw_address = mem[raw_byte_addr + 8]
           (emit-lea buf 'rax ps -9)         ; rax = raw object base
           (emit-mov-reg-mem buf 'rax 'rax 8) ; rax = raw address from SAP
           ;; Add offset (untag: SAR 1)
           (let ((po (vreg-phys voff)))
             (unless po (emit-load-vreg buf voff 'rcx) (setf po 'rcx))
             ;; offset is tagged fixnum, SAR 1 to get byte offset
             ;; rax + (po >> 1) → effective address
             (if (eq po 'rax) (emit-pop buf 'rcx) (emit-mov-reg-reg buf 'rcx po))
             (emit-sar-reg-imm buf 'rcx 1)
             (emit-add-reg-reg buf 'rax 'rcx))
           ;; Load u8, zero-extend, tag as fixnum (SHL 1)
           (emit-bytes buf #x0F #xB6 #x00)   ; movzx eax, byte [rax]
           (emit-bytes buf #x48 #x01 #xC0)    ; add rax, rax (tag)
           (emit-pop buf 'rcx)
           (emit-mov-reg-reg buf d 'rax)
           (maybe-store-scratch buf vd)))

        ((op= +op-sap-ref32+)
         ;; (sap-ref32 Vd Vsap Voff) - load u32 → tagged fixnum
         (let* ((vd (first operands))
                (vsap (second operands))
                (voff (third operands))
                (d (dest-phys-or-scratch vd))
                (ps (vreg-phys vsap)))
           ;; RCX is V5's home and the offset's scratch here: saved, and
           ;; restored before Vd is written (Vd may be V5).
           (emit-push buf 'rcx)
           ;; An offset in VR (RAX) is pushed before RAX becomes the address
           ;; and popped into RCX below (was: the address added to itself).
           (when (eq (vreg-phys voff) 'rax) (emit-push buf 'rax))
           (unless ps (emit-load-vreg buf vsap +scratch-reg+) (setf ps +scratch-reg+))
           (emit-lea buf 'rax ps -9)
           (emit-mov-reg-mem buf 'rax 'rax 8)
           (let ((po (vreg-phys voff)))
             (unless po (emit-load-vreg buf voff 'rcx) (setf po 'rcx))
             (if (eq po 'rax) (emit-pop buf 'rcx) (emit-mov-reg-reg buf 'rcx po))
             (emit-sar-reg-imm buf 'rcx 1)
             (emit-add-reg-reg buf 'rax 'rcx))
           ;; Load u32, zero-extend to 64-bit, tag as fixnum
           (emit-bytes buf #x8B #x00)         ; mov eax, [rax] (32-bit, zero-extends)
           (emit-bytes buf #x48 #x01 #xC0)    ; add rax, rax (tag)
           (emit-pop buf 'rcx)
           (emit-mov-reg-reg buf d 'rax)
           (maybe-store-scratch buf vd)))

        ((op= +op-sap-ref64+)
         ;; (sap-ref64 Vd Vsap Voff) - load raw u64 (NOT tagged)
         (let* ((vd (first operands))
                (vsap (second operands))
                (voff (third operands))
                (d (dest-phys-or-scratch vd))
                (ps (vreg-phys vsap)))
           ;; RCX is V5's home and the offset's scratch here: saved, and
           ;; restored before Vd is written (Vd may be V5).
           (emit-push buf 'rcx)
           ;; An offset in VR (RAX) is pushed before RAX becomes the address
           ;; and popped into RCX below (was: the address added to itself).
           (when (eq (vreg-phys voff) 'rax) (emit-push buf 'rax))
           (unless ps (emit-load-vreg buf vsap +scratch-reg+) (setf ps +scratch-reg+))
           (emit-lea buf 'rax ps -9)
           (emit-mov-reg-mem buf 'rax 'rax 8)
           (let ((po (vreg-phys voff)))
             (unless po (emit-load-vreg buf voff 'rcx) (setf po 'rcx))
             (if (eq po 'rax) (emit-pop buf 'rcx) (emit-mov-reg-reg buf 'rcx po))
             (emit-sar-reg-imm buf 'rcx 1)
             (emit-add-reg-reg buf 'rax 'rcx))
           ;; Load raw u64
           (emit-bytes buf #x48 #x8B #x00)    ; mov rax, [rax]
           (emit-pop buf 'rcx)
           (emit-mov-reg-reg buf d 'rax)
           (maybe-store-scratch buf vd)))

        ((op= +op-sap-set8+)
         ;; (sap-set8 Vsap Voff Vval) - store byte at sap.addr + off
         (let* ((vsap (first operands))
                (voff (second operands))
                (vval (third operands))
                (ps (vreg-phys vsap)))
           ;; RCX/RDX are the homes of V5/V6 and the offset's and value's
           ;; scratch here: saved first, restored after the store.
           (emit-push buf 'rcx) (emit-push buf 'rdx)
           ;; A value in VR (RAX) or V5 (RCX) is pushed before the address and
           ;; the offset take those registers, and popped into RDX below.
           (when (member (vreg-phys vval) '(rax rcx)) (emit-push buf (vreg-phys vval)))
           ;; An offset in VR (RAX) is pushed before RAX becomes the address
           ;; and popped into RCX below (was: the address added to itself).
           (when (eq (vreg-phys voff) 'rax) (emit-push buf 'rax))
           (unless ps (emit-load-vreg buf vsap +scratch-reg+) (setf ps +scratch-reg+))
           (emit-lea buf 'rax ps -9)
           (emit-mov-reg-mem buf 'rax 'rax 8)
           (let ((po (vreg-phys voff)))
             (unless po (emit-load-vreg buf voff 'rcx) (setf po 'rcx))
             (if (eq po 'rax) (emit-pop buf 'rcx) (emit-mov-reg-reg buf 'rcx po))
             (emit-sar-reg-imm buf 'rcx 1)
             (emit-add-reg-reg buf 'rax 'rcx))
           ;; Value: untag (SAR 1), store byte
           (let ((pv (vreg-phys vval)))
             (unless pv (emit-load-vreg buf vval 'rdx) (setf pv 'rdx))
             (if (member pv '(rax rcx)) (emit-pop buf 'rdx) (emit-mov-reg-reg buf 'rdx pv))
             (emit-sar-reg-imm buf 'rdx 1)
             ;; mov [rax], dl
             (emit-bytes buf #x88 #x10))
           (emit-pop buf 'rdx) (emit-pop buf 'rcx)))

        ((op= +op-sap-set32+)
         ;; (sap-set32 Vsap Voff Vval) - store u32 at sap.addr + off
         (let* ((vsap (first operands))
                (voff (second operands))
                (vval (third operands))
                (ps (vreg-phys vsap)))
           ;; RCX/RDX are the homes of V5/V6 and the offset's and value's
           ;; scratch here: saved first, restored after the store.
           (emit-push buf 'rcx) (emit-push buf 'rdx)
           ;; A value in VR (RAX) or V5 (RCX) is pushed before the address and
           ;; the offset take those registers, and popped into RDX below.
           (when (member (vreg-phys vval) '(rax rcx)) (emit-push buf (vreg-phys vval)))
           ;; An offset in VR (RAX) is pushed before RAX becomes the address
           ;; and popped into RCX below (was: the address added to itself).
           (when (eq (vreg-phys voff) 'rax) (emit-push buf 'rax))
           (unless ps (emit-load-vreg buf vsap +scratch-reg+) (setf ps +scratch-reg+))
           (emit-lea buf 'rax ps -9)
           (emit-mov-reg-mem buf 'rax 'rax 8)
           (let ((po (vreg-phys voff)))
             (unless po (emit-load-vreg buf voff 'rcx) (setf po 'rcx))
             (if (eq po 'rax) (emit-pop buf 'rcx) (emit-mov-reg-reg buf 'rcx po))
             (emit-sar-reg-imm buf 'rcx 1)
             (emit-add-reg-reg buf 'rax 'rcx))
           (let ((pv (vreg-phys vval)))
             (unless pv (emit-load-vreg buf vval 'rdx) (setf pv 'rdx))
             (if (member pv '(rax rcx)) (emit-pop buf 'rdx) (emit-mov-reg-reg buf 'rdx pv))
             (emit-sar-reg-imm buf 'rdx 1)
             ;; mov [rax], edx
             (emit-bytes buf #x89 #x10))
           (emit-pop buf 'rdx) (emit-pop buf 'rcx)))

        ((op= +op-sap-set64+)
         ;; (sap-set64 Vsap Voff Vval) - store raw u64 at sap.addr + off
         (let* ((vsap (first operands))
                (voff (second operands))
                (vval (third operands))
                (ps (vreg-phys vsap)))
           ;; RCX/RDX are the homes of V5/V6 and the offset's and value's
           ;; scratch here: saved first, restored after the store.
           (emit-push buf 'rcx) (emit-push buf 'rdx)
           ;; A value in VR (RAX) or V5 (RCX) is pushed before the address and
           ;; the offset take those registers, and popped into RDX below.
           (when (member (vreg-phys vval) '(rax rcx)) (emit-push buf (vreg-phys vval)))
           ;; An offset in VR (RAX) is pushed before RAX becomes the address
           ;; and popped into RCX below (was: the address added to itself).
           (when (eq (vreg-phys voff) 'rax) (emit-push buf 'rax))
           (unless ps (emit-load-vreg buf vsap +scratch-reg+) (setf ps +scratch-reg+))
           (emit-lea buf 'rax ps -9)
           (emit-mov-reg-mem buf 'rax 'rax 8)
           (let ((po (vreg-phys voff)))
             (unless po (emit-load-vreg buf voff 'rcx) (setf po 'rcx))
             (if (eq po 'rax) (emit-pop buf 'rcx) (emit-mov-reg-reg buf 'rcx po))
             (emit-sar-reg-imm buf 'rcx 1)
             (emit-add-reg-reg buf 'rax 'rcx))
           (let ((pv (vreg-phys vval)))
             (unless pv (emit-load-vreg buf vval 'rdx) (setf pv 'rdx))
             ;; the store below is from RDX: the value goes there (it stored
             ;; whatever RDX held unless the value was V6 or spilled)
             (cond ((member pv '(rax rcx)) (emit-pop buf 'rdx))
                   ((not (eq pv 'rdx)) (emit-mov-reg-reg buf 'rdx pv)))
             ;; Store raw u64 (no untag)
             ;; mov [rax], rdx
             (emit-bytes buf #x48 #x89 #x10))
           (emit-pop buf 'rdx) (emit-pop buf 'rcx)))

        ((op= +op-sap-addr+)
         ;; (sap-addr Vd Vsap) - extract address from SAP → tagged fixnum
         ;; Result is tagged (SHL 1) so it can be used as a normal Lisp value
         ;; and passed to syscall3 (which untags all args).
         (let* ((vd (first operands))
                (vsap (second operands))
                (d (dest-phys-or-scratch vd))
                (ps (vreg-phys vsap)))
           (unless ps (emit-load-vreg buf vsap +scratch-reg+) (setf ps +scratch-reg+))
           (emit-lea buf 'rax ps -9)          ; strip object tag
           (emit-mov-reg-mem buf 'rax 'rax 8) ; load raw address
           (emit-bytes buf #x48 #x01 #xC0)    ; add rax, rax (tag as fixnum)
           (emit-mov-reg-reg buf d 'rax)
           (maybe-store-scratch buf vd)))

        ;; ============================================
        ;; Actor / Concurrency
        ;; ============================================
        ((op= +op-save-ctx+)
         ;; (save-ctx Vd) — Vd holds the UNTAGGED save-area address on entry
         ;; and receives the result on exit: 0 on the initial save, tagged
         ;; fixnum 1 (=2 raw) when later resumed via restore-ctx.
         ;;
         ;; Real setjmp-style save.  Save-area layout (offsets from Rpa):
         ;;   [+0x00]=RSP  [+0x18]=RBX  [+0x28]=continuation RIP  [+0x38]=RBP
         ;; HOSTED: R12 (alloc ptr), R14 (heap limit), R15 (nil) are GLOBAL
         ;; state shared by all fibers — NOT saved (rolling R12 back would
         ;; corrupt the allocator).  Only RSP/RBX/RBP + the continuation move.
         ;; Scratch: r11 (Rpa) and rax (both caller-saved, not in the saved set).
         (let ((vd (first operands))
               (cont-label (make-label))
               (done-label (make-label)))
           ;; Load the untagged save-area address into r11 (Rpa).
           (emit-load-vreg buf vd 'r11)
           ;; Save stack pointer, callee-saved RBX, frame pointer RBP.
           (emit-mov-mem-reg buf 'r11 'rsp #x00)
           (emit-mov-mem-reg buf 'r11 'rbx #x18)
           (emit-mov-mem-reg buf 'r11 'rbp #x38)
           ;; LEA rax, [rip + cont-label]; store as the continuation RIP.
           (emit-lea-label buf 'rax cont-label)
           (emit-mov-mem-reg buf 'r11 'rax #x28)
           ;; Initial-save result = 0.
           (emit-mov-reg-imm buf 'rax 0)
           (emit-jmp buf done-label)
           ;; restore-ctx jumps here (on the resumed stack).  Result = 2
           ;; (tagged fixnum 1).
           (emit-label buf cont-label)
           (emit-mov-reg-imm buf 'rax 2)
           (emit-label buf done-label)
           ;; Store the result (rax) into Vd.
           (let ((d (dest-phys-or-scratch vd)))
             (unless (eq d 'rax)
               (emit-mov-reg-reg buf d 'rax))
             (maybe-store-scratch buf vd))))

        ((op= +op-restore-ctx+)
         ;; (restore-ctx Vd) — Vd holds the UNTAGGED save-area address.
         ;; longjmp: reload RBX/RBP/continuation, switch RSP (point of no
         ;; return), then jump to the saved continuation.  Never returns.
         ;; Scratch: rax (continuation) and r11 (base) — caller-saved, not
         ;; in the restored set.
         (let ((vd (first operands)))
           ;; Move the address into r11 first (Vd's phys reg may be one of
           ;; the registers we are about to overwrite).
           (emit-load-vreg buf vd 'r11)
           (emit-mov-reg-mem buf 'rax 'r11 #x28)   ; rax = continuation RIP
           (emit-mov-reg-mem buf 'rbx 'r11 #x18)   ; restore RBX
           (emit-mov-reg-mem buf 'rbp 'r11 #x38)   ; restore RBP
           (emit-mov-reg-mem buf 'rsp 'r11 #x00)   ; switch stack (no return)
           ;; RELEASE THE SCHEDULER LOCK, and only ever HERE — after the stack
           ;; switch, before the jump.  See *X64-SCHED-LOCK-ADDR* for why this
           ;; is the earliest safe instant and why no fence is required.
           ;; MOV qword [addr32], 0   =   48 C7 04 25 <addr32> <imm32>
           (when *x64-sched-lock-addr*
             (emit-bytes buf #x48 #xC7 #x04 #x25)
             (emit-u32 buf *x64-sched-lock-addr*)
             (emit-u32 buf 0))
           (emit-jmp-reg buf 'rax)))               ; jump to continuation

        ((op= +op-yield+)
         ;; Preemption check.  LINUX: NOP (no scheduler, no deadline).
         ;; BARE-METAL: safepoint for the PIT deadline — when the ISR has
         ;; set the pending flag [0x10000D30], call the shared stub that
         ;; consumes it and longjmps through the innermost armed
         ;; handler-case.  YIELD sits at every compiled loop back-edge
         ;; (compiler.lisp emits it per iteration), so hung tests are
         ;; recovered at an instruction boundary where no intern/alloc/GC
         ;; critical section is mid-flight — the ISR-side longjmp used to
         ;; abandon half-written global state (see emit-yield-longjmp-stub).
         ;; HOSTED WITH THREADS: the stop-the-world poll — a back-edge clamps
         ;; the allocation limit so the next allocation parks (see
         ;; STOP-THE-WORLD FOR REGION 0 (x86-64)).
         (when (x64-bare-stw-p) (emit-x64-stw-clamp buf))
         (if (or *x64-linux-mode*
                 (null (translate-state-yield-longjmp-label state)))
             (if (and *x64-linux-mode* *x64-stw*)
                 (emit-x64-stw-clamp buf)
                 (unless (x64-bare-stw-p) (emit-nop buf)))
             (let ((skip (make-label)))
               ;; cmp qword [0x10000D30], 0
               (emit-bytes buf #x48 #x83 #x3C #x25)
               (emit-u32 buf #x10000D30)
               (emit-bytes buf #x00)
               (emit-jcc buf :e skip)
               (emit-call buf (translate-state-yield-longjmp-label state))
               (emit-label buf skip))))

        ((op= +op-safepoint+)
         ;; A YIELD in a function that holds no raw word (compiler.lisp,
         ;; *PARK-SAFEPOINTS*): hosted with threads it polls like YIELD and,
         ;; when a collection is waiting, PARKS HERE instead of at the next
         ;; allocation, which a non-allocating loop never reaches.  Anywhere
         ;; else it is exactly YIELD.
         (when (and (translate-state-safepoint-label state) (x64-bare-stw-p))
           (emit-x64-stw-safepoint buf (translate-state-safepoint-label state)))
         (if (and (translate-state-safepoint-label state) (not (x64-bare-stw-p)))
             (emit-x64-stw-safepoint buf (translate-state-safepoint-label state))
             (if (or *x64-linux-mode*
                     (null (translate-state-yield-longjmp-label state)))
                 (emit-nop buf)
                 (let ((skip (make-label)))
                   (emit-bytes buf #x48 #x83 #x3C #x25)
                   (emit-u32 buf #x10000D30)
                   (emit-bytes buf #x00)
                   (emit-jcc buf :e skip)
                   (emit-call buf (translate-state-yield-longjmp-label state))
                   (emit-label buf skip)))))

        ((op= +op-set-mv-count+)
         ;; Store tagged fixnum count to MV-COUNT address.
         ;; imm8 operand is the raw count (e.g., 1).
         ;; Tagged value = count << 1 (fixnum shift).
         ;; Emit: mov qword [MV_COUNT_ADDR], imm32
         ;; REX.W MOV r/m64, imm32 = 48 C7 05 disp32 imm32  (RIP-relative)
         ;; But we use absolute addressing: MOV [abs], imm isn't available
         ;; on x64. Use: MOV RAX, imm64; MOV [RAX], imm32 pattern.
         ;; Actually simpler: use MOV r/m64,imm32 with SIB=none, disp32
         ;; For absolute address we need: REX.W C7 04 25 addr32 imm32
         ;; Store count as tagged fixnum (count << 1) to match compile-values.
         ;; compile-values does (setf (mem-ref addr :u64) nvals) where nvals
         ;; is compiled as tagged, so the raw bits are nvals<<1.
         ;; set-mv-count must match: store count<<1.
         (let* ((count (first operands))
                (tagged (ash count 1))  ; fixnum shift to match compile-values
                (addr #x10000090))      ; MV-COUNT-ADDR
           ;; MOV qword [addr32], imm32 (sign-extended)
           ;; 48 C7 04 25 <addr32-le> <imm32-le>
           ;; PER-THREAD WINDOW: the MV count belongs to the returning thread.
           (emit-tls-prefix buf)
           (emit-bytes buf #x48 #xC7 #x04 #x25)
           (emit-u32 buf addr)
           (emit-u32 buf tagged)))

        ((op= +op-atomic-xchg+)
         ;; (atomic-xchg Vd Vaddr Vs) — LOCK XCHG [Vaddr], Vs → Vd
         ;; x86 XCHG with memory is implicitly locked.
         (let* ((vd (first operands))
                (vaddr (second operands))
                (vs (third operands)))
           (if (and (eq (vreg-phys vaddr) 'rax) (not (eq (vreg-phys vs) 'rax)))
           ;; The ADDRESS is VR (RAX), where the value is loaded: loaded
           ;; first, the value was exchanged with itself as the address.
           ;; R13 (saved) carries the address here.
           (progn
             (emit-push buf 'r13)
             (emit-mov-reg-reg buf 'r13 'rax)
             (emit-load-vreg buf vs 'rax)
             (emit-xchg-mem-reg buf 'r13 'rax)
             (emit-pop buf 'r13))
           (progn
           ;; Load Vs into RAX
           (emit-load-vreg buf vs 'rax)
           ;; Get address into a temp
           (let ((pa (vreg-phys vaddr)))
             (unless pa
               (emit-push buf 'r13)
               (emit-load-vreg buf vaddr 'r13)
               (setf pa 'r13))
             ;; XCHG [pa], RAX
             ;; REX.W 87 /r (ModRM mod=00 for [reg])
             (emit-xchg-mem-reg buf pa 'rax)
             (when (vreg-spills-p vaddr)
               (emit-pop buf 'r13)))))
           ;; Result (old value) is in RAX
           (emit-store-vreg buf vd 'rax)))

        ;; ============================================
        ;; I/O Port Operations
        ;; ============================================
        ((op= +op-io-read+)
         ;; (io-read Vd port:imm16 width:imm8)
         ;; IN AL/AX/EAX, DX
         (let* ((vd (first operands))
                (port (second operands))
                (width (third operands))
                (d (dest-phys-or-scratch vd)))
           ;; IN takes the port in DX, which is V6's home: saved here and
           ;; restored before Vd is written (Vd may be V6).
           (emit-push buf 'rdx)
           ;; Load port number into DX
           (emit-mov-reg-imm buf 'edx port)
           ;; IN instruction
           (ecase width
             (0 ;; byte: IN AL, DX
              (emit-bytes buf #xEC)
              ;; Zero-extend AL to RAX
              (emit-bytes buf #x48 #x0F #xB6 #xC0)) ; movzx rax, al
             (1 ;; word: IN AX, DX
              (emit-bytes buf #x66 #xED)
              ;; Zero-extend AX to RAX
              (emit-bytes buf #x48 #x0F #xB7 #xC0)) ; movzx rax, ax
             (2 ;; dword: IN EAX, DX (auto zero-extends to RAX)
              (emit-bytes buf #xED)))
           ;; Tag as fixnum: SHL RAX, 1
           (emit-shl-reg-imm buf 'rax 1)
           (emit-pop buf 'rdx)
           ;; Move result to destination
           (unless (eq d 'rax)
             (emit-mov-reg-reg buf d 'rax))
           (maybe-store-scratch buf vd)))

        ((op= +op-io-write+)
         ;; (io-write port:imm16 Vs width:imm8)
         ;; OUT DX, AL/AX/EAX
         (let* ((port (first operands))
                (vs (second operands))
                (width (third operands)))
           ;; OUT takes the port in DX, which is V6's home: saved here and
           ;; restored after the OUT.
           (emit-push buf 'rdx)
           ;; Load port into DX, and the value into RAX and untag it -- the
           ;; value first when it is V6, which IS RDX: the port replaced it.
           (if (eq (vreg-phys vs) 'rdx)
               (progn
                 (emit-load-vreg buf vs 'rax)
                 (emit-mov-reg-imm buf 'edx port))
               (progn
                 (emit-mov-reg-imm buf 'edx port)
                 (emit-load-vreg buf vs 'rax)))
           (emit-sar-reg-imm buf 'rax 1)
           ;; OUT instruction
           (ecase width
             (0 (emit-bytes buf #xEE))       ; OUT DX, AL
             (1 (emit-bytes buf #x66 #xEF))  ; OUT DX, AX
             (2 (emit-bytes buf #xEF)))      ; OUT DX, EAX
           (emit-pop buf 'rdx)))

        ((op= +op-halt+)
         ;; HLT: F4
         (emit-bytes buf #xF4))

        ((op= +op-cli+)
         ;; CLI: FA
         (emit-bytes buf #xFA))

        ((op= +op-sti+)
         ;; STI: FB
         (emit-bytes buf #xFB))

        ;; ============================================
        ;; Per-CPU Data
        ;; ============================================
        ((op= +op-percpu-ref+)
         ;; (percpu-ref Vd offset:imm16)
         ;; Read from GS segment: MOV reg, GS:[offset]
         ;; Prefix 65, REX.W 8B /05 disp32
         (let* ((vd (first operands))
                (offset (second operands))
                (d (dest-phys-or-scratch vd)))
           ;; GS prefix + MOV r64, [disp32]
           ;; 65 REX.W 8B /05 disp32  (RIP-relative, but we use absolute)
           ;; Actually for GS:[disp32] with no base: 65 REX.W 8B 04 25 disp32
           (emit-gs-prefix buf)                   ; GS prefix
           (emit-byte buf (rex-prefix t (reg-extended-p d) nil nil))
           (emit-byte buf #x8B)                    ; MOV r64, r/m64
           ;; ModRM: mod=00 r/m=100 (SIB follows), reg=d
           (emit-byte buf (modrm #b00 (reg-code d) 4))
           ;; SIB: scale=00 index=100(none) base=101(disp32)
           (emit-byte buf #x25)
           (emit-u32 buf offset)
           (maybe-store-scratch buf vd)))

        ((op= +op-percpu-set+)
         ;; (percpu-set offset:imm16 Vs)
         ;; Write to GS segment: MOV GS:[offset], reg
         (let* ((offset (first operands))
                (vs (second operands))
                (ps (vreg-phys vs)))
           (unless ps
             (emit-load-vreg buf vs 'rax)
             (setf ps 'rax))
           ;; GS prefix + MOV [disp32], r64
           (emit-gs-prefix buf)                    ; GS prefix
           (emit-byte buf (rex-prefix t (reg-extended-p ps) nil nil))
           (emit-byte buf #x89)                    ; MOV r/m64, r64
           (emit-byte buf (modrm #b00 (reg-code ps) 4))
           (emit-byte buf #x25)                    ; SIB for disp32
           (emit-u32 buf offset)))

        ;; ============================================
        ;; Function Address (for indirect calls)
        ;; ============================================
        ((op= +op-fn-addr+)
         ;; (fn-addr Vd target:imm32)
         ;; Load the native address of a function into Vd, tagged with
         ;; +tag-function+ (= 3) so funcall dispatch and FUNCTIONP can
         ;; identify it without ambiguity vs cons (tag 1) or object
         ;; (tag 9).  CALL-IND strips the tag before the indirect call.
         ;; Target is the bytecode offset, resolved via function table
         ;; to a native label. Uses LEA [RIP+disp32] for position-independent
         ;; address loading.
         (let* ((vd (first operands))
                (target-offset (second operands))
                (fn-table (translate-state-function-table state))
                (label (or (let ((et (translate-state-entry-table state)))
                             (when et (gethash target-offset et)))
                           (when fn-table (gethash target-offset fn-table))))
                (d (dest-phys-or-scratch vd)))
           (cond
             (label
              (emit-lea-label buf d label)
              ;; OR with 3 to tag (cf. TAG-PLAN.md).  Function code
              ;; is 16-byte (or better) aligned by NOP-padding so
              ;; the low nibble is 0 — OR-3 gives a clean tag value.
              (emit-or-reg-imm buf d 3))
             ;; JIT (Class 2): #'NAME of an OUT-OF-MODULE function — the
             ;; synthetic runtime offset (>= #x40000000, resolved by NAME via
             ;; the rt-table) has no local native label.  Materialize the SAME
             ;; fn OBJECT the interpreter/symbol-function returns via a JIT-time
             ;; relocation: `movabs d, 0` (imm64 patched to the fn's TAGGED
             ;; word) so identity (eq / eql) holds against the canonical object.
             ((and *x64-jit-mode* target-offset (>= target-offset #x40000000))
              (let ((imm-off (+ (code-buffer-position buf) 2)))  ; skip REX+B8
                (push (cons imm-off target-offset) *x64-fn-addr-relocs*)
                (emit-mov-reg-imm buf d 0)))  ; movabs d, 0 (patched at JIT time)
             (t
               ;; Unknown target (the compiler's #xFFFFFFF0 unresolved-name
               ;; sentinel) — load NIL so funcall's NIL-guard signals
               ;; UNDEFINED-FUNCTION.  The old `0' was a live but
               ;; misaligned code-base pointer: CALL-IND's -3 tag strip
               ;; landed in boot-stub padding and executed whatever bytes
               ;; the boot immediates happened to be (the CHUNK-CRASH
               ;; regression class — see compiler.lisp :li-func).
               (emit-mov-reg-imm buf d #xDEAD0001)))
           (maybe-store-scratch buf vd)))

        ;; ---- BULK-MOVE / BULK-FILL (mvm.lisp) ----  REP MOVSB / REP STOSQ / REP STOSB.
        ;; Element addresses as AREF and U8-REF compute them (Vobj+7+idx*8,
        ;; Vobj+7+idx).  The string instructions want RDI/RSI/RCX/RAX, which are
        ;; V1/V0/V5/VR: everything borrowed is pushed first, the operands are
        ;; staged through the stack (so no operand is read after its register
        ;; was reused), and it all comes back off.  Bytes from as/objdump.
        ((op= +op-kernel+)
         ;; KERNEL Vd Vsrc Vi Vval Vn kind (mvm.lisp): the loop runs in rax rcx rdx rsi
         ;; r8-r11, all saved but rax (scratch); the result goes to Vd after the restore.
         (let ((kind (sixth operands)) (top (make-label)) (done (make-label)))
           (dolist (r '(rcx rdx rsi rdi r8 r9 r10 r11)) (emit-push buf r))
           (emit-x64-stage-vregs buf (subseq operands 1 5))
           (emit-bytes buf #x59 #x5A #x58 #x5E)               ; pop rcx/rdx/rax/rsi: n val i src
           (cond
             ((= kind 3) (emit-byte-vector buf *x64-kernel-aes-ctr*))
             ((= kind 4) (emit-byte-vector buf *x64-kernel-ghash*))
             ((= kind 5) (emit-byte-vector buf *x64-kernel-cpuid*))
             ((= kind 6) (emit-byte-vector buf *x64-kernel-cpuid-reg*))
             ((= kind 7) (emit-byte-vector buf *x64-kernel-limbs-mul*))
             ((= kind 8) (emit-byte-vector buf *x64-kernel-limbs-addmul*))
             ((= kind 9) (emit-byte-vector buf *x64-kernel-limbs-submul*))
             ((= kind 10) (emit-byte-vector buf *x64-kernel-limbs-div*))
             ((= kind 2)
              ;; each of the N word slots SRC[I..] (tagged fixnums): x >= VAL ? x - VAL : -1,
              ;; on tagged values (VAL stays tagged).  Fixnums only: no barrier.
              (emit-bytes buf #x48 #x8D #x74 #x86 #x07        ; lea rsi,[rsi+rax*4+7]  (slot I)
                              #x48 #xD1 #xF9                  ; sar rcx,1
                              #x49 #xC7 #xC0 #xFE #xFF #xFF #xFF ; mov r8,-2 (tagged -1)
                              #x48 #x85 #xC9)                 ; test rcx,rcx
              (emit-jcc buf :z done)
              (emit-label buf top)
              (emit-bytes buf #x48 #x8B #x06 #x49 #x89 #xC1     ; mov rax,[rsi]; mov r9,rax
                              #x49 #x29 #xD1 #x48 #x39 #xD0     ; sub r9,rdx; cmp rax,rdx
                              #x4D #x0F #x4C #xC8 #x4C #x89 #x0E ; cmovl r9,r8; mov [rsi],r9
                              #x48 #x83 #xC6 #x08 #x48 #xFF #xC9) ; add rsi,8; dec rcx
              (emit-jcc buf :nz top)
              (emit-label buf done)
              (emit-bytes buf #x31 #xC0))                     ; xor eax,eax: result 0
             ((= kind 0)
               (progn
                 (emit-bytes buf #x48 #xD1 #xF9 #x48 #xD1 #xFA ; sar rcx,1; sar rdx,1
                                 #x48 #x8D #x74 #x46 #x07      ; lea rsi,[rsi+rax*2+7]  (lane I)
                                 #x31 #xC0 #x48 #x85 #xC9)     ; xor eax,eax; test rcx,rcx
                 (emit-jcc buf :z done)
                 (emit-label buf top)
                 (emit-bytes buf #x39 #x14 #x86)               ; cmp [rsi+rax*4],edx
                 (emit-jcc buf :ne done)
                 (emit-bytes buf #x48 #xFF #xC0 #x48 #x39 #xC8) ; inc rax; cmp rax,rcx
                 (emit-jcc buf :c top)
                 (emit-label buf done)))
             (t
               (let ((outer (make-label)) (chunk (make-label)))
                 (emit-bytes buf #x48 #xD1 #xFA                ; sar rdx,1: (B<<16)|A
                                 #x49 #x89 #xD0                ; mov r8,rdx
                                 #x41 #x81 #xE0 #xFF #xFF #x00 #x00 ; and r8d,#xFFFF: A
                                 #x48 #xC1 #xEA #x10           ; shr rdx,16
                                 #x49 #x89 #xD1                ; mov r9,rdx: B
                                 #x48 #xD1 #xF9 #x48 #xD1 #xF8 ; sar rcx,1; sar rax,1
                                 #x48 #x8D #x74 #x06 #x07      ; lea rsi,[rsi+rax+7]  (byte I)
                                 #x41 #xBA #xF1 #xFF #x00 #x00) ; mov r10d,65521
                 (emit-label buf outer)
                 (emit-bytes buf #x48 #x85 #xC9)               ; test rcx,rcx
                 (emit-jcc buf :z done)
                 (emit-bytes buf #x49 #x89 #xCB                ; mov r11,rcx
                                 #x49 #x81 #xFB #xB0 #x15 #x00 #x00) ; cmp r11,5552 (zlib's NMAX)
                 (emit-jcc buf :be chunk)
                 (emit-bytes buf #x41 #xBB #xB0 #x15 #x00 #x00) ; mov r11d,5552
                 (emit-label buf chunk)
                 (emit-bytes buf #x4C #x29 #xD9)               ; sub rcx,r11
                 (emit-label buf top)
                 (emit-bytes buf #x0F #xB6 #x06                ; movzx eax,byte [rsi]
                                 #x49 #x01 #xC0 #x4D #x01 #xC1 ; add r8,rax; add r9,r8
                                 #x48 #xFF #xC6 #x49 #xFF #xCB) ; inc rsi; dec r11
                 (emit-jcc buf :nz top)
                 (emit-bytes buf #x4C #x89 #xC0 #x31 #xD2 #x49 #xF7 #xF2 #x49 #x89 #xD0 ; A mod 65521
                                 #x4C #x89 #xC8 #x31 #xD2 #x49 #xF7 #xF2 #x49 #x89 #xD1) ; B mod 65521
                 (emit-jmp buf outer)
                 (emit-label buf done)
                 (emit-bytes buf #x4C #x89 #xC8 #x48 #xC1 #xE0 #x10 ; mov rax,r9; shl rax,16
                                 #x4C #x09 #xC0))))            ; or rax,r8
           (emit-bytes buf #x48 #xD1 #xE0)                     ; shl rax,1: tag
           (dolist (r '(r11 r10 r9 r8 rdi rsi rdx rcx)) (emit-pop buf r))
           (emit-store-vreg buf (first operands) 'rax)))
        ((and (op= +op-bulk-move+) (= (sixth operands) 4))
         ;; KIND 4: N u32 lanes SRC[SI..] -> 3-byte CPIXELs (the low three bytes, B G R)
         ;; into the u8 vector DST at byte DI.  A byte payload: no guard, no cards.
         (let ((top (make-label)) (done (make-label)))
           (dolist (r '(rax rcx rdx rsi rdi)) (emit-push buf r))
           (emit-x64-stage-vregs buf (subseq operands 0 5))
           (emit-bytes buf #x59 #x58 #x5E #x5A #x5F)          ; pop rcx/rax/rsi/rdx/rdi: n si src di dst
           (emit-bytes buf #x48 #xD1 #xFA #x48 #x8D #x7C #x17 #x07 ; sar rdx,1; lea rdi,[rdi+rdx+7]
                           #x48 #x8D #x74 #x46 #x07            ; lea rsi,[rsi+rax*2+7]  (lane SI)
                           #x48 #xD1 #xF9 #x48 #x85 #xC9)      ; sar rcx,1; test rcx,rcx
           (emit-jcc buf :z done)
           (emit-label buf top)
           (emit-bytes buf #x8B #x06 #x66 #x89 #x07            ; mov eax,[rsi]; mov [rdi],ax
                           #xC1 #xE8 #x10 #x88 #x47 #x02       ; shr eax,16; mov [rdi+2],al
                           #x48 #x83 #xC6 #x04 #x48 #x83 #xC7 #x03 ; add rsi,4; add rdi,3
                           #x48 #xFF #xC9)                     ; dec rcx
           (emit-jcc buf :nz top)
           (emit-label buf done)
           (emit-bytes buf #x5F #x5E #x5A #x59 #x58)))         ; pop rdi/rsi/rdx/rcx/rax
        ((and (op= +op-bulk-move+) (= (sixth operands) 3))
         ;; KIND 3: N bytes of a u8 vector SRC[SI..] -> raw memory at DST+DI (DST a
         ;; fixnum address, DI a byte offset): the socket page copy.  Forward only --
         ;; a raw page and a heap vector never overlap.  No object written: no guard.
         (dolist (r '(rax rcx rdx rsi rdi)) (emit-push buf r))
         (emit-x64-stage-vregs buf (subseq operands 0 5))
         (emit-bytes buf #x59 #x58 #x5E #x5A #x5F)            ; pop rcx/rax/rsi/rdx/rdi: n si src di dst
         (emit-bytes buf #x48 #xD1 #xFF #x48 #xD1 #xFA         ; sar rdi,1; sar rdx,1
                         #x48 #x01 #xD7                        ; add rdi,rdx
                         #x48 #xD1 #xF8 #x48 #x8D #x74 #x06 #x07 ; sar rax,1; lea rsi,[rsi+rax+7]
                         #x48 #xD1 #xF9 #xF3 #xA4              ; sar rcx,1; rep movsb
                         #x5F #x5E #x5A #x59 #x58))            ; pop rdi/rsi/rdx/rcx/rax
        ((and (op= +op-bulk-move+) (= (sixth operands) 2))
         ;; KIND 2: N packed u32 elements SRC[SI..] -> raw memory at DST+DI (DST a
         ;; fixnum address, DI a byte offset), each with its top byte cleared --
         ;; the RFB Raw pixel row.  No object is written, so no guard or cards.
         (let ((top (make-label)) (done (make-label)))
           (dolist (r '(rax rcx rdx rsi rdi)) (emit-push buf r))
           (emit-x64-stage-vregs buf (subseq operands 0 5))
           (emit-bytes buf #x59 #x58 #x5E #x5A #x5F)          ; pop rcx/rax/rsi/rdx/rdi: n si src di dst
           (emit-bytes buf #x48 #xD1 #xFF #x48 #xD1 #xFA       ; sar rdi,1; sar rdx,1
                           #x48 #x01 #xD7                      ; add rdi,rdx
                           #x48 #x8D #x74 #x46 #x07            ; lea rsi,[rsi+rax*2+7]
                           #x48 #xD1 #xF9 #x48 #x85 #xC9)      ; sar rcx,1; test rcx,rcx
           (emit-jcc buf :z done)
           (emit-label buf top)
           (emit-bytes buf #x8B #x06 #x25 #xFF #xFF #xFF #x00  ; mov eax,[rsi]; and eax,#xFFFFFF
                           #x89 #x07                           ; mov [rdi],eax
                           #x48 #x83 #xC6 #x04 #x48 #x83 #xC7 #x04 ; add rsi,4; add rdi,4
                           #x48 #xFF #xC9)                     ; dec rcx
           (emit-jcc buf :nz top)
           (emit-label buf done)
           (emit-bytes buf #x5F #x5E #x5A #x59 #x58)))         ; pop rdi/rsi/rdx/rcx/rax
        ((op= +op-bulk-move+)
         (let ((bytes (= (sixth operands) 1)) (g (translate-state-ssg-label state)))
           (dolist (r '(rax rcx rdx rsi rdi)) (emit-push buf r))
           (emit-x64-stage-vregs buf (subseq operands 0 5))
           (emit-bytes buf #x59 #x58 #x5E #x5A #x5F)          ; pop rcx/rax/rsi/rdx/rdi: n si src di dst
           (if bytes
               (emit-bytes buf #x48 #xD1 #xF8 #x48 #x8D #x74 #x06 #x07   ; sar rax,1; lea rsi,[rsi+rax+7]
                               #x48 #xD1 #xFA #x48 #x8D #x7C #x17 #x07   ; sar rdx,1; lea rdi,[rdi+rdx+7]
                               #x48 #xD1 #xF9)                           ; sar rcx,1
               (progn
                 (emit-bytes buf #x48 #x8D #x74 #x86 #x07)              ; lea rsi,[rsi+rax*4+7]
                 (when g
                   ;; threads live: every source word through the shared-store
                   ;; guard against the destination (RDI, still the object)
                   ;; before anything is stored -- ASET's check, done ahead
                   (let ((novalid (make-label)) (top (make-label)) (done (make-label)))
                     (emit-bytes buf #x83 #x3C #x25) (emit-u32 buf #x10000DB8) (emit-bytes buf #x00)
                     (emit-jcc buf :e novalid)
                     (emit-bytes buf #x51 #x56 #x48 #xD1 #xF9)          ; push rcx; push rsi; sar rcx,1
                     (emit-label buf top)
                     (emit-bytes buf #x48 #x85 #xC9)                    ; test rcx,rcx
                     (emit-jcc buf :z done)
                     (emit-bytes buf #x57 #xFF #x36)                    ; push rdi; push qword [rsi]
                     (emit-call buf g)
                     (emit-bytes buf #x48 #x83 #xC4 #x10 #x48 #x83 #xC6 #x08 #x48 #xFF #xC9) ; add rsp,16; add rsi,8; dec rcx
                     (emit-jmp buf top)
                     (emit-label buf done)
                     (emit-bytes buf #x5E #x59)                         ; pop rsi; pop rcx
                     (emit-label buf novalid)))
                 (emit-bytes buf #x48 #x8D #x7C #x97 #x07 #x48 #xC1 #xE1 #x02) ; lea rdi,[rdi+rdx*4+7]; shl rcx,2
                 (let ((c (translate-state-card-range-label state)))
                   (when c                                     ; cards of [rdi, rdi+rcx)
                     (emit-bytes buf #x50 #x52 #x48 #x89 #xF8 #x48 #x89 #xCA) ; push rax; push rdx; mov rax,rdi; mov rdx,rcx
                     (emit-call buf c)
                     (emit-bytes buf #x5A #x58)))))           ; pop rdx; pop rax
           ;; memmove: backward (STD) only when dst lies inside (src, src+n)
           (emit-bytes buf #x48 #x39 #xF7 #x76 #x19 #x48 #x8D #x04 #x0E #x48 #x39 #xC7 #x73 #x10
                           #x48 #x8D #x74 #x0E #xFF #x48 #x8D #x7C #x0F #xFF #xFD #xF3 #xA4 #xFC
                           #xEB #x02 #xF3 #xA4
                           #x5F #x5E #x5A #x59 #x58)))                     ; pop rdi/rsi/rdx/rcx/rax
        ((op= +op-bulk-fill+)
         (let ((bytes (= (fifth operands) 1)) (g (translate-state-ssg-label state)))
           (dolist (r '(rax rcx rdx rdi)) (emit-push buf r))
           (emit-x64-stage-vregs buf (subseq operands 0 4))
           (emit-bytes buf #x58 #x59 #x5A #x5F)                   ; pop rax/rcx/rdx/rdi: val n i arr
           (if bytes
               (emit-bytes buf #x48 #xD1 #xFA #x48 #x8D #x7C #x17 #x07  ; sar rdx,1; lea rdi,[rdi+rdx+7]
                               #x48 #xD1 #xF9 #x48 #xD1 #xF8 #xF3 #xAA) ; sar rcx,1; sar rax,1; rep stosb
               (progn
                 (when g                                           ; the one value, guarded once
                   (let ((skip (make-label)))
                     (emit-bytes buf #x83 #x3C #x25) (emit-u32 buf #x10000DB8) (emit-bytes buf #x00)
                     (emit-jcc buf :e skip)
                     (emit-bytes buf #x57 #x50)                    ; push rdi (target); push rax (value)
                     (emit-call buf g)
                     (emit-bytes buf #x48 #x83 #xC4 #x10)          ; add rsp,16
                     (emit-label buf skip)))
                 (emit-bytes buf #x48 #x8D #x7C #x97 #x07 #x48 #xD1 #xF9) ; lea rdi,[rdi+rdx*4+7]; sar rcx,1
                 (let ((c (translate-state-card-range-label state)))
                   (when c                                     ; cards of [rdi, rdi+8*rcx)
                     (emit-bytes buf #x50 #x52 #x48 #x89 #xF8          ; push rax; push rdx; mov rax,rdi
                                     #x48 #x8D #x14 #xCD #x00 #x00 #x00 #x00) ; lea rdx,[rcx*8]
                     (emit-call buf c)
                     (emit-bytes buf #x5A #x58)))              ; pop rdx; pop rax
                 (emit-bytes buf #xF3 #x48 #xAB)))             ; rep stosq
           (emit-bytes buf #x5F #x5A #x59 #x58)))                  ; pop rdi/rdx/rcx/rax

        ;; ---- INTEGER LANE class (SIMD 2b): SSE2 (EMIT-X64-VI) ----
        ((and (>= opcode +op-vi-ld+) (<= opcode +op-vi-lane+))
         (emit-x64-vi buf opcode operands))

        ;; ============================================
        ;; Unknown Opcode
        ;; ============================================
        (t
         ;; Emit a trap for unrecognised MVM instructions
         (emit-int buf #x30)
         (emit-byte buf opcode))))))

;;; ============================================================
;;; Additional x86-64 Instruction Emitters
;;; ============================================================
;;;
;;; These instructions are not in x64-asm.lisp but are needed by
;;; the translator.  They emit raw machine code bytes.

(defun emit-imul-reg-reg (buf dst src)
  "IMUL dst, src (two-operand signed multiply).
   REX.W + 0F AF /r"
  (let ((w t)
        (r (reg-extended-p dst))
        (b (reg-extended-p src)))
    (emit-byte buf (rex-prefix w r nil b))
    (emit-bytes buf #x0F #xAF)
    (emit-byte buf (modrm #b11 (reg-code dst) (reg-code src)))))

(defun emit-imul1-reg (buf src)
  "IMUL src — SIGNED multiply RDX:RAX = RAX * src (one-operand form, the full
   128-bit product).  REX.W + F7 /5"
  (emit-byte buf (rex-prefix t nil nil (reg-extended-p src)))
  (emit-byte buf #xF7)
  (emit-byte buf (modrm #b11 5 (reg-code src))))

(defun emit-shrd-reg-reg-imm (buf dst src count)
  "SHRD dst, src, imm8 — DST = low 64 bits of (SRC:DST) >> COUNT.
   REX.W + 0F AC /r ib (r/m = DST, reg = SRC)"
  (emit-byte buf (rex-prefix t (reg-extended-p src) nil (reg-extended-p dst)))
  (emit-bytes buf #x0F #xAC)
  (emit-byte buf (modrm #b11 (reg-code src) (reg-code dst)))
  (emit-byte buf count))

(defun emit-mul-reg (buf src)
  "MUL src — unsigned multiply RDX:RAX = RAX * src (one-operand form).
   REX.W + F7 /4"
  (emit-byte buf (rex-prefix t nil nil (reg-extended-p src)))
  (emit-byte buf #xF7)
  (emit-byte buf (modrm #b11 4 (reg-code src))))

(defun emit-add-mem-reg (buf base src offset)
  "ADD [base+offset], src — add register to memory (sets carry flag).
   REX.W + 01 /r [ModRM + disp]"
  (let ((r (reg-extended-p src))
        (b (reg-extended-p base)))
    (emit-byte buf (rex-prefix t r nil b))
    (emit-byte buf #x01)
    (let ((needs-sib (= (logand (reg-code base) 7) 4)))
      (cond
        ((zerop offset)
         (cond
           ((= (logand (reg-code base) 7) 5) ; RBP/R13 need disp8
            (emit-byte buf (modrm #b01 (reg-code src) (reg-code base)))
            (when needs-sib (emit-byte buf #x24))
            (emit-byte buf 0))
           (needs-sib
            (emit-byte buf (modrm #b00 (reg-code src) 4))
            (emit-byte buf #x24))
           (t
            (emit-byte buf (modrm #b00 (reg-code src) (reg-code base))))))
        ((<= -128 offset 127)
         (emit-byte buf (modrm #b01 (reg-code src) (if needs-sib 4 (reg-code base))))
         (when needs-sib (emit-byte buf #x24))
         (emit-byte buf (logand offset #xFF)))
        (t
         (emit-byte buf (modrm #b10 (reg-code src) (if needs-sib 4 (reg-code base))))
         (when needs-sib (emit-byte buf #x24))
         (emit-s32 buf offset))))))

(defun emit-adc-mem-reg (buf base src offset)
  "ADC [base+offset], src — add with carry register to memory.
   REX.W + 11 /r [ModRM + disp]"
  (let ((r (reg-extended-p src))
        (b (reg-extended-p base)))
    (emit-byte buf (rex-prefix t r nil b))
    (emit-byte buf #x11)
    (let ((needs-sib (= (logand (reg-code base) 7) 4)))
      (cond
        ((zerop offset)
         (cond
           ((= (logand (reg-code base) 7) 5)
            (emit-byte buf (modrm #b01 (reg-code src) (reg-code base)))
            (when needs-sib (emit-byte buf #x24))
            (emit-byte buf 0))
           (needs-sib
            (emit-byte buf (modrm #b00 (reg-code src) 4))
            (emit-byte buf #x24))
           (t
            (emit-byte buf (modrm #b00 (reg-code src) (reg-code base))))))
        ((<= -128 offset 127)
         (emit-byte buf (modrm #b01 (reg-code src) (if needs-sib 4 (reg-code base))))
         (when needs-sib (emit-byte buf #x24))
         (emit-byte buf (logand offset #xFF)))
        (t
         (emit-byte buf (modrm #b10 (reg-code src) (if needs-sib 4 (reg-code base))))
         (when needs-sib (emit-byte buf #x24))
         (emit-s32 buf offset))))))

(defun emit-neg-reg (buf reg)
  "NEG reg (two's complement negate).
   REX.W + F7 /3"
  (emit-byte buf (rex-prefix t nil nil (reg-extended-p reg)))
  (emit-byte buf #xF7)
  (emit-byte buf (modrm #b11 3 (reg-code reg))))

(defun emit-movzx-byte (buf dst base)
  "MOVZX dst, BYTE [base] — zero-extend byte to 64 bits.
   REX.W + 0F B6 /r (ModRM for [base])"
  (let ((r (reg-extended-p dst))
        (b (reg-extended-p base)))
    (emit-byte buf (rex-prefix t r nil b))
    (emit-bytes buf #x0F #xB6)
    ;; ModRM: mod=00, reg=dst, r/m=base
    (let ((needs-sib (= (logand (reg-code base) 7) 4)))
      (cond
        ((= (reg-code base) 5) ; RBP/R13 need disp8
         (emit-byte buf (modrm #b01 (reg-code dst) (reg-code base)))
         (emit-byte buf 0))
        (needs-sib
         (emit-byte buf (modrm #b00 (reg-code dst) 4))
         (emit-byte buf #x24))
        (t
         (emit-byte buf (modrm #b00 (reg-code dst) (reg-code base))))))))

(defun emit-movzx-word (buf dst base)
  "MOVZX dst, WORD [base] — zero-extend word to 64 bits.
   REX.W + 0F B7 /r"
  (let ((r (reg-extended-p dst))
        (b (reg-extended-p base)))
    (emit-byte buf (rex-prefix t r nil b))
    (emit-bytes buf #x0F #xB7)
    (let ((needs-sib (= (logand (reg-code base) 7) 4)))
      (cond
        ((= (reg-code base) 5)
         (emit-byte buf (modrm #b01 (reg-code dst) (reg-code base)))
         (emit-byte buf 0))
        (needs-sib
         (emit-byte buf (modrm #b00 (reg-code dst) 4))
         (emit-byte buf #x24))
        (t
         (emit-byte buf (modrm #b00 (reg-code dst) (reg-code base))))))))

(defun emit-mov-reg32-mem (buf dst base)
  "MOV dst32, [base] — 32-bit load (zero-extends to 64).
   No REX.W prefix (use 32-bit operand size).
   8B /r"
  (let ((r (reg-extended-p dst))
        (b (reg-extended-p base)))
    ;; REX needed only for extended registers, no W bit
    (when (or r b)
      (emit-byte buf (rex-prefix nil r nil b)))
    (emit-byte buf #x8B)
    (let ((needs-sib (= (logand (reg-code base) 7) 4)))
      (cond
        ((= (reg-code base) 5)
         (emit-byte buf (modrm #b01 (reg-code dst) (reg-code base)))
         (emit-byte buf 0))
        (needs-sib
         (emit-byte buf (modrm #b00 (reg-code dst) 4))
         (emit-byte buf #x24))
        (t
         (emit-byte buf (modrm #b00 (reg-code dst) (reg-code base))))))))

(defun emit-mov-mem-byte (buf base src)
  "MOV BYTE [base], src-low-byte.
   REX + 88 /r"
  (let ((r (reg-extended-p src))
        (b (reg-extended-p base)))
    ;; Need REX for SPL/BPL/SIL/DIL or extended regs
    (emit-byte buf (rex-prefix nil r nil b))
    (emit-byte buf #x88)
    (let ((needs-sib (= (logand (reg-code base) 7) 4)))
      (cond
        ((= (reg-code base) 5)
         (emit-byte buf (modrm #b01 (reg-code src) (reg-code base)))
         (emit-byte buf 0))
        (needs-sib
         (emit-byte buf (modrm #b00 (reg-code src) 4))
         (emit-byte buf #x24))
        (t
         (emit-byte buf (modrm #b00 (reg-code src) (reg-code base))))))))

(defun emit-mov-mem-word (buf base src)
  "MOV WORD [base], src — 16-bit store.
   66 prefix + 89 /r"
  (let ((r (reg-extended-p src))
        (b (reg-extended-p base)))
    (emit-byte buf #x66) ; operand size override
    (when (or r b)
      (emit-byte buf (rex-prefix nil r nil b)))
    (emit-byte buf #x89)
    (let ((needs-sib (= (logand (reg-code base) 7) 4)))
      (cond
        ((= (reg-code base) 5)
         (emit-byte buf (modrm #b01 (reg-code src) (reg-code base)))
         (emit-byte buf 0))
        (needs-sib
         (emit-byte buf (modrm #b00 (reg-code src) 4))
         (emit-byte buf #x24))
        (t
         (emit-byte buf (modrm #b00 (reg-code src) (reg-code base))))))))

(defun emit-mov-mem-dword (buf base src)
  "MOV DWORD [base], src — 32-bit store.
   89 /r (no REX.W)"
  (let ((r (reg-extended-p src))
        (b (reg-extended-p base)))
    (when (or r b)
      (emit-byte buf (rex-prefix nil r nil b)))
    (emit-byte buf #x89)
    (let ((needs-sib (= (logand (reg-code base) 7) 4)))
      (cond
        ((= (reg-code base) 5)
         (emit-byte buf (modrm #b01 (reg-code src) (reg-code base)))
         (emit-byte buf 0))
        (needs-sib
         (emit-byte buf (modrm #b00 (reg-code src) 4))
         (emit-byte buf #x24))
        (t
         (emit-byte buf (modrm #b00 (reg-code src) (reg-code base))))))))

(defun emit-xchg-mem-reg (buf base reg)
  "XCHG [base], reg — atomic exchange (implicit LOCK on x86).
   REX.W + 87 /r"
  (let ((r (reg-extended-p reg))
        (b (reg-extended-p base)))
    (emit-byte buf (rex-prefix t r nil b))
    (emit-byte buf #x87)
    (let ((needs-sib (= (logand (reg-code base) 7) 4)))
      (cond
        ((= (reg-code base) 5)
         (emit-byte buf (modrm #b01 (reg-code reg) (reg-code base)))
         (emit-byte buf 0))
        (needs-sib
         (emit-byte buf (modrm #b00 (reg-code reg) 4))
         (emit-byte buf #x24))
        (t
         (emit-byte buf (modrm #b00 (reg-code reg) (reg-code base))))))))

;;; ============================================================
;;; Function Prologue / Epilogue
;;; ============================================================

(defun emit-lea-label (buf phys-reg label)
  "Emit LEA reg, [RIP + disp32] to load a label's native address into a register.
   Uses the same fixup mechanism as emit-call (both are RIP-relative disp32)."
  ;; REX.W + LEA r64, [RIP+disp32]
  ;; Encoding: [REX] 8D [ModR/M: 00 reg 101]  disp32
  (let ((extended (reg-extended-p phys-reg)))
    (emit-byte buf (rex-prefix t extended nil nil))
    (emit-byte buf #x8D)    ; LEA
    ;; ModR/M: mod=00, r/m=101 (RIP-relative), reg=phys-reg
    (emit-byte buf (modrm #b00 (reg-code phys-reg) 5))
    ;; disp32: use same fixup as emit-call/emit-label-ref-rel32
    (if (label-position label)
        (emit-u32 buf (logand #xFFFFFFFF
                              (- (label-position label)
                                 (+ (code-buffer-position buf) 4))))
        (emit-label-ref-rel32 buf label))))

(defun x64-frame-bytes (slots)
  "Frame size below RBP: 96 bytes of callee-save + spill area, then SLOTS
   frame slots.  SLOTS is a multiple of 8, so RSP stays 16-byte aligned."
  (+ (- +frame-slot-base+) (* slots 8)))

(defvar *x64-zero-frames* nil
  "T: a function's prologue zeroes its frame -- the spill area and the frame
   slots -- when the frame has at least *X64-ZERO-FRAMES-MIN-SLOTS* slots and
   the function can be live across a collection (X64-FN-MAY-GC-P).  A frame
   slot is written only when the code stores to it, so until then it holds
   whatever a function that ran there earlier left, and the collector scans
   every live frame conservatively: a stale slot keeps an object alive --
   measured on the hosted builder, APPLY's and BUILD-IMAGE's frames holding two
   dead ~9 M-character source copies (67 MB) through the whole compile.  Set
   for the builder image (build-cli-common, MODUS_BUILDER=1); NIL everywhere
   else, so other images' code is unchanged.")

(defvar *x64-frame-may-gc* t
  "Whether the function whose prologue is being emitted can be live across a
   collection (X64-FN-MAY-GC-P): *X64-ZERO-FRAMES* zeroes only those frames.
   A function that neither calls, allocates, traps nor parks is never on the
   stack when the collector scans it, so its stale slots are never read.")

(defvar *x64-zero-frames-min-slots* 64
  "*X64-ZERO-FRAMES* zeroes frames of at least this many slots.  The big frames
   are the ones that hold stale words: an &REST function's frame has 128 slots
   (the argument copy's floor, mvm.lisp +FRAME-LEGACY-SLOTS+) and writes a few,
   and APPLY and BUILD-IMAGE are such frames -- they are where the hosted
   builder's dead source copies were found.  A small frame's slots are mostly
   written, and zeroing every frame cost the build ~30%.")

(defun x64-fn-may-gc-p (bytecode offset length)
  "Whether the function at OFFSET (LENGTH bytes of BYTECODE) can be live across
   a collection: it calls, allocates, traps (other than FRAME-ENTER and the
   frame no-ops) or parks.  A wrong answer costs only retention, never
   correctness: an unzeroed frame is what every image has."
  (let ((pos offset) (limit (+ offset length)))
    (loop
      (when (>= pos limit) (return nil))
      (multiple-value-bind (opcode operands new-pos) (decode-instruction-mv bytecode pos)
        (let* ((info (gethash opcode *opcode-table*))
               (name (and info (opcode-info-name info))))
          (when (or (null info)
                    (member name '(:call :call-ind :tailcall :gc-check :gc-check-n
                                   :gc-check-r :yield :safepoint))
                    (and (eq name :trap)
                         (let ((code (first operands)))
                           (not (or (frame-enter-code-p code) (< code #x0300)))))
                    (search "llocat" (or (opcode-info-description info) "")))
            (return t)))
        (setq pos new-pos)))))

(defun emit-function-prologue (buf &optional (slots +frame-legacy-slots+))
  "Emit the standard function prologue.
   push rbp / mov rbp,rsp / sub rsp,frame_size / save RBX
   In kernel mode, R12 (alloc ptr), R14 (alloc limit), R15 (nil) are global
   state that must NOT be saved/restored.  RBX (V4) is callee-saved."
  (emit-push buf 'rbp)
  (emit-mov-reg-reg buf 'rbp 'rsp)
  ;; Reserve space for callee-save + spill slots + frame slots
  (emit-sub-reg-imm buf 'rsp (x64-frame-bytes slots))
  ;; Save RBX (V4) as callee-saved register at [RBP-8]
  (emit-mov-mem-reg buf 'rbp 'rbx -8)
  ;; *X64-ZERO-FRAMES*: zero [RSP, RBP-8) -- everything below the RBX save.
  (when (and *x64-zero-frames* *x64-frame-may-gc*
             (>= slots *x64-zero-frames-min-slots*))
    (let ((n (floor (- (x64-frame-bytes slots) 8) 8)))
      (if (<= n 27)
          ;; a small frame (16 slots or fewer): a MOV of 0 to each word; REP
          ;; STOSQ's start-up cost is most of a short call
          (loop for off from -16 downto (* -8 (1+ n)) by 8
                do (if (>= off -128)
                       (emit-bytes buf #x48 #xC7 #x45 (logand off #xFF) 0 0 0 0)
                       (progn (emit-bytes buf #x48 #xC7 #x85)
                              (emit-u32 buf (logand off #xFFFFFFFF))
                              (emit-u32 buf 0))))
          ;; RDI and RCX are V1 and V5 (V1 an argument) and RAX is VR: saved
          ;; around the REP STOSQ
          (progn
            (emit-bytes buf #x50 #x57 #x51)            ; push rax / push rdi / push rcx
            (emit-bytes buf #x48 #x8D #x7C #x24 #x18)  ; lea rdi, [rsp+24]
            (emit-byte buf #xB9) (emit-u32 buf n)      ; mov ecx, n
            (emit-bytes buf #x31 #xC0)                 ; xor eax, eax
            (emit-bytes buf #xF3 #x48 #xAB)            ; rep stosq
            (emit-bytes buf #x59 #x5F #x58))))))       ; pop rcx / pop rdi / pop rax

(defun emit-function-epilogue (buf)
  "Emit the standard function epilogue.
   Restore RBX / mov rsp,rbp / pop rbp / ret."
  (emit-mov-reg-mem buf 'rbx 'rbp -8)
  (emit-mov-reg-reg buf 'rsp 'rbp)
  (emit-pop buf 'rbp)
  (emit-ret buf))

;;; ============================================================
;;; Single Function Translation
;;; ============================================================

(defun translate-function (bytecode offset length target-buf)
  "Translate a single MVM function starting at OFFSET in BYTECODE
   for LENGTH bytes.  Native code is emitted into TARGET-BUF
   (a code-buffer).  Returns the code-buffer."
  (let* ((buf (or target-buf (make-code-buffer)))
         (state (make-translate-state
                 :buf buf
                 :mvm-bytes bytecode
                 :mvm-length length
                 :mvm-offset offset)))
    ;; Emit prologue
    (emit-function-prologue buf (function-frame-slots bytecode offset))
    ;; First pass: scan for branch targets and create labels
    (scan-branch-targets state)
    ;; Second pass: translate instructions
    (let ((pos offset)
          (limit (+ offset length)))
      (loop while (< pos limit)
            do (progn
                 ;; If there is a label at this MVM position, emit it
                 (let ((label (%label-at state pos)))
                   (when label
                     (%x64-forget-facts state)
                     (emit-label buf label)))
                 ;; Decode and translate
                 (multiple-value-bind (opcode operands new-pos)
                     (decode-instruction-mv bytecode pos)
                   (translate-instruction state opcode operands new-pos)
                   (%x64-note-fact state opcode operands)
                   (setf pos new-pos)))))
    ;; Resolve label fixups
    (fixup-labels buf)
    buf))

(defun scan-branch-targets (state)
  "Pre-scan MVM bytecode to identify all branch targets.
   Creates labels for each target position so that forward branches
   can be resolved during the translation pass."
  (let* ((bytes (translate-state-mvm-bytes state))
         (offset (translate-state-mvm-offset state))
         (length (translate-state-mvm-length state)))
    (setf (translate-state-label-flags state)
          (make-array (+ length 1) :element-type '(unsigned-byte 8) :initial-element 0))
    (map-branch-targets (lambda (pos) (ensure-label-at state pos)) bytes offset (+ offset length))))

;;; ============================================================
;;; Full Bytecode Translation
;;; ============================================================

(defvar *x64-gc-enabled* nil
  "When non-nil, emit GC trampoline and wire gc-check to call it.
   Set by Linux x64 builds that include gc.lisp.")

(defun x64-gen-gc-p ()
  "Generational GC is emitted: the collector on, BOTH bitmaps (the old-space walks parse
   objects with them), and the flag.  Every x64 build sets the flag by default
   (build-generic-cli, build-cl-repl-common, modus --compile-uefi); MODUS_X64_GEN=0 clears it.  Nothing in the barrier or
   the collector arms needs Linux: no FS prefix, no syscall, no mmap -- tenure re-carves region
   0's own span, as the bare AArch64 board's does."
  (and *x64-gen-gc* *x64-gc-enabled* (mcgc-kind-bitmap-on-p) t))

(defvar *x64-gc-debug* nil
  "When non-nil, the native GC trampoline writes diagnostic bytes to fd 1
   at entry/exit (see emit-gc-dbg-char).  Build-time knob only.")

(defvar *mcgc-bitmap-enabled* :follow-gc
  "Controls whether allocation sites set the mostly-copying GC's
   object-start bitmap bit for each freshly-allocated object (MCGC stage
   2+).  Through stage 2 the bit is WRITE-ONLY (the old Cheney collector
   ignores it); stage 3's collector consumes it to validate conservative
   roots.

   Value :FOLLOW-GC (the default) ties bitmap emission to
   *x64-gc-enabled* — every x64 GC-enabled build (all of which init the
   MCGC config words via boot-linux-x64 / boot-x64) gets the bitmap, and
   no GC-less build (fixpoint, plain build-mvm) does, so those stay
   byte-identical.  T / NIL force on / off.")

(defun mcgc-bitmap-on-p ()
  ;; Bitmap follows GC by default.  In a SELF-COMPILED image the defvar
  ;; :follow-gc init doesn't run (limitation #7) so *mcgc-bitmap-enabled* is
  ;; NIL, and its install-string setq does NOT reliably persist into the
  ;; self-compiled image's runtime — but *x64-gc-enabled* DOES (proven: modus3
  ;; inherits gc-checks but historically 0 object-start BTS -> unhardened
  ;; collector -> corrupted hash-table bucket -> boot gethash hang).  So treat
  ;; the uninitialized-default NIL as "follow gc" too, guaranteeing modus2
  ;; emits the object-start bitmap into modus3.  Host builds keep the value
  ;; :follow-gc (defvar init runs under SBCL), so their path is byte-identical
  ;; and the ANSI gate is unaffected.  Explicit non-NIL still forces on.
  (cond ((eq *mcgc-bitmap-enabled* :follow-gc) *x64-gc-enabled*)
        ((null *mcgc-bitmap-enabled*)          *x64-gc-enabled*)
        (t                                     *mcgc-bitmap-enabled*)))

(defvar *mcgc-collector-enabled* :follow-gc
  "Controls the MCGC stage-3 collector enhancements to the x64 GC
   trampoline:
     (a) scan_word validates a candidate pointer against the object-start
         bitmap before treating it as a heap reference — a word whose
         from-space target is NOT a recorded object start is rejected
         (kills the conservative false-positive forward-garbage class);
     (b) copy_object SETS the object-start bit for each survivor in
         to-space;
     (c) the trampoline CLEARS the bitmap bits covering the (now-free)
         old from-space at the end of each collection, so stale bits do
         not validate phantom roots on the next GC.
   :FOLLOW-GC ties it to *x64-gc-enabled* (and hence requires the bitmap
   writes of stage 2 and the config words of stage 1).  T / NIL force.")

(defun mcgc-collector-on-p ()
  ;; Same self-compiled-image persistence caveat as mcgc-bitmap-on-p: the
  ;; :follow-gc default doesn't survive into modus2's runtime, but
  ;; *x64-gc-enabled* does.  Treat uninitialized NIL as "follow gc" so modus3's
  ;; emitted collector gets the scan_word conservative-root validation (the
  ;; other half of the hardening).  Host path (value :follow-gc) is unchanged.
  (cond ((eq *mcgc-collector-enabled* :follow-gc) *x64-gc-enabled*)
        ((null *mcgc-collector-enabled*)          *x64-gc-enabled*)
        (t                                        *mcgc-collector-enabled*)))

(defvar *mcgc-kind-bitmap-enabled* nil
  "MASTER gate for the CONS-KIND bitmap feature (the fix for the symbol-
   truncation-via-cons-tagged-scratch corruption).  DEFAULT NIL.

   The kind bitmap lives at [+mcgc-cfg-bitmap-addr+] + *mcgc-kindbitmap-delta*
   (#xFE4000) — a LINUX-x64 layout constant (boot-linux-x64.lisp asserts it).
   Bare-metal x64 (boot-x64.lisp, e.g. build-x64) lays the
   metadata out DIFFERENTLY, so that delta is wrong there.  Until the base is
   made layout-agnostic (a config word filled by each boot, or a lazy compute
   from page_count/freelist_base like emit-mcgc-pincount-init), the feature is
   gated ON only by the Linux builds (build-generic / build-x64-linux).  When
   NIL, NO kind-bitmap code is emitted (set / check / clear), so non-Linux
   x64 and GC-less builds are byte-identical to before this change.")

(defun mcgc-kind-bitmap-on-p ()
  "Kind-bitmap SET + CLEAR side: requires the object-start bitmap AND the
   master flag.  When this is on, cons alloc/copy sites mark cons starts and
   point-(c) clears the kind bits with the reclaimed range."
  ;; Self-compiled-image persistence: *mcgc-kind-bitmap-enabled* (defvar default
  ;; NIL; explicitly set T by build-x64-linux:1744 for the ANSI gate AND by the
  ;; self-host coinit) reads NIL in modus2's gen2 emission (the setq doesn't
  ;; reach it).  Route the NIL case through *x64-gc-enabled* (which DOES persist,
  ;; same as mcgc-bitmap-on-p).  Host/gate set the flag T explicitly, so they
  ;; never hit the NIL branch -> byte-neutral there.
  (and (mcgc-bitmap-on-p)
       (cond ((null *mcgc-kind-bitmap-enabled*) *x64-gc-enabled*)
             (t                                 *mcgc-kind-bitmap-enabled*))))

(defvar *mcgc-kind-check-enabled* t
  "Sub-gate for the scan_word CONS-KIND cross-check (the two
   emit-mcgc-cons-kind-or-jump calls), only meaningful when
   *mcgc-kind-bitmap-enabled*.  T (default) = reject a candidate whose
   pointer tag disagrees with the granule's cons/object kind bit.  NIL keeps
   the SET side + clear but skips ONLY the reject — an A/B proving the CHECK
   (not incidental layout shift) restores correctness.")

(defvar *ws5-force-no-kindcheck* nil
  "WS5 A/B: when T, mcgc-kind-check-on-p returns NIL everywhere (reject off,
   SET side kept).  Set by MODUS_WS5_NOKCHECK=1 at host build time.")

(defun mcgc-kind-check-on-p ()
  ;; Same self-compiled-image caveat: *mcgc-kind-check-enabled* has a TRUTHY
  ;; defvar default (t) which doesn't run in-image (limitation #7), so it reads
  ;; NIL in modus2's gen2 emission.  When the flag is NIL, follow the kind-bitmap
  ;; decision (they belong together).  Normal host/gate runs keep the flag T
  ;; (defvar init runs under SBCL) -> t-branch -> byte-neutral.  CAVEAT: this
  ;; makes the MODUS_MCGC_KINDCHECK=0 debug A/B knob (build-x64-linux:1811, which
  ;; sets the flag NIL to disable ONLY the reject) no longer able to turn the
  ;; check off — acceptable for a dev A/B; flag at gate/commit time.
  ;; WS5-DBG: *ws5-force-no-kindcheck* (set by MODUS_WS5_NOKCHECK=1 at host
  ;; build time) forces kind-check OFF unconditionally — the decisive A/B for
  ;; "is the cons-kind-check reject the self-compile corruption source".  SET
  ;; side kept; only the scan_word reject is suppressed.
  (and (mcgc-kind-bitmap-on-p)
       (not *ws5-force-no-kindcheck*)
       (cond ((null *mcgc-kind-check-enabled*) (mcgc-kind-bitmap-on-p))
             (t                                *mcgc-kind-check-enabled*))))

(defvar *mcgc-pinning-enabled* nil
  "MCGC stage 3-4: the page-pinning mostly-copying collector (FFI/IO +
   Bartlett conservative-root pinning).  DEFAULT NIL — when off, the
   allocator and collector are EXACTLY the validation Cheney collector
   (mcgc-collector-on-p), so the binary is behavior-identical to canonical.
   When T, alloc sites emit the size-aware page pre-check (`emit-mcgc-
   ensure-room`) instead of the post-write gc-check model, refilling R12/R14
   from the run-free-list, and the collector runs the page-based phases.
   Requires *x64-gc-enabled* + the stage 1-2 bitmap/metadata.  Force T only
   in a pinning build/test; canonical stays NIL until stage 4 passes the gate.")

(defun mcgc-pinning-on-p ()
  (and *mcgc-pinning-enabled* *x64-gc-enabled*))

(defvar *mcgc-torun-cap-pages* 0
  "TEST KNOB (0 = off).  When > 0, every to-run SEGMENT the collector pops is
   capped at this many pages, with the run's remainder put back on the free-list.
   Tiny segments force frequent copy_object refills, so an ordinary workload
   exercises the to-run-chain / refill path deterministically (no need to
   engineer real pin fragmentation).  Set via MODUS_MCGC_TORUN_CAP=<pages> in a
   pinning build.  Does nothing unless mcgc-pinning is on.")

;;; Additional MCGC config-word slots for stage 3-4 (page pinning).  These
;;; extend the 0x10000E00.. block initialised by boot-linux-x64.lisp.  The
;;; run-free-list is an array of (start_page:u32, n_pages:u32) entries at
;;; +mcgc-cfg-freelist+ (base from stage 1); freelist_count counts ENTRIES.
(defconstant +mcgc-cfg-freelist-base-addr+  #x10000E20)  ; raw addr of run-free-list
(defconstant +mcgc-cfg-freelist-count-addr+ #x10000E28)  ; # of run entries
(defconstant +mcgc-cfg-alloc-page-addr+     #x10000E30)  ; current alloc page index
(defconstant +mcgc-cfg-data-end-addr+       #x10000E38)  ; raw addr one past data region
(defconstant +mcgc-cfg-descriptor-addr+     #x10000E10)  ; raw addr of page descriptor array
(defconstant +mcgc-cfg-page-count-addr+     #x10000E08)  ; total page count

;;; Stage-4 page-collector scratch words (ELF BSS, zero-init; NOT written by
;;; boot, so they read 0 until the collector's lazy-init seeds them).  Verified
;;; free above the 0x10000E00 config block (0x10000E40..0x10000EF8; 0x10000F00
;;; is *x64-jit-constvec-root*, WS5 #223 — see the top of this file).
(defconstant +mcgc-cfg-run-start-addr+ #x10000E40)  ; raw addr: start of current alloc run
(defconstant +mcgc-cfg-run-end-addr+   #x10000E48)  ; raw addr: one past current alloc run
(defconstant +mcgc-cfg-to-start-addr+  #x10000E50)  ; raw addr: to-run start (this GC)
(defconstant +mcgc-cfg-to-end-addr+    #x10000E58)  ; raw addr: to-run end   (this GC)
(defconstant +mcgc-cfg-init-done-addr+ #x10000E60)  ; 0 until collector lazy-init ran
(defconstant +mcgc-cfg-from-start-addr+ #x10000E68) ; raw addr: from-run start (reclaim)
(defconstant +mcgc-cfg-from-end-addr+   #x10000E70) ; raw addr: from-run end   (reclaim)

;;; Stage-4c/4d page-PINNING config + scratch.  Slots 0x10000E78..0x10000EC0 are
;;; in the verified-free BSS gap (config block ends 0x10000E70; signal-handler
;;; scratch starts 0x10000C30 — non-overlapping).
(defconstant +mcgc-cfg-pincount-addr+  #x10000E78)  ; raw addr: per-page u32 PERSISTENT pin-count array
(defconstant +mcgc-cfg-scan-cursor-addr+ #x10000E80) ; raw addr: pinned-page scan cursor (transient)
(defconstant +mcgc-cfg-pin-init-addr+  #x10000E88)  ; 0 until pincount base computed (lazy)

;;; Stage-4e to-run REFILL: the collector evacuates survivors into a chain of
;;; to-run SEGMENTS, not one contiguous run.  When copy_object's bump ptr (R13)
;;; hits the current segment's end, it pops ANOTHER free run as the next segment
;;; (the "refill") so survivors that exceed the largest single free run (heavy
;;; pin fragmentation) no longer overflow + corrupt.  seg[i] is a 16-byte pair
;;; {start:u64, fill:u64}; the pair array lives just past the pin-count array in
;;; the MAP_ANON metadata slack (base computed at lazy-init).
(defconstant +mcgc-cfg-seg-arr-addr+   #x10000E90)  ; raw base of seg[] {start,fill} pair array
(defconstant +mcgc-cfg-seg-count-addr+ #x10000E98)  ; # active to-run segments this GC
(defconstant +mcgc-cfg-oom-addr+       #x10000EA0)  ; set to 1 if a refill found no free run (true OOM)
(defconstant +mcgc-cfg-uncap-addr+     #x10000EA8)  ; one-shot: next establish ignores the to-run cap
;; NEXT FREE MCGC CONFIG SLOT IS 0x10000EB0.  Do NOT run this block past
;; 0x10000EF8: *x64-jit-constvec-root* (top of this file) owns 0x10000F00.
;; The reverse mistake has already been made once — 0x10000E40 was claimed for
;; the JIT constant vector while +mcgc-cfg-run-start-addr+ above already had it,
;; because boot/boot-linux-x64.lisp's "verified-free gap" comment only lists the
;; eight words IT initialises, not the eleven declared here.  Grep
;; `#x10000[EF]..` across the whole repo before claiming any word in this range.
(defconstant +mcgc-max-segments+ 4096)              ; seg[] capacity (64 KiB of metadata slack)

;;; ============================================================
;;; THE COLLECTOR CONCURRENCY PROBE — how "the collections OVERLAPPED"
;;; stops being an assertion and becomes a measurement
;;; ============================================================
;;;
;;; REMOVING A LOCK IS ONLY TESTED IF THE COLLECTIONS ACTUALLY OVERLAP IN TIME.
;;; Two threads that collect one after the other prove nothing: they would pass
;;; every isolation and survival check with the lock still in place.  The
;;; evidence has to be taken at the TRUE boundaries of a collection, and on
;;; hosted x86-64 the collection IS this trampoline — %GC-COLLECT-HERE only
;;; pulls the allocation limit down so the next :gc-check calls it.  Bracketing
;;; from Lisp would measure a superset.
;;;
;;; So the trampoline itself counts, with LOCKed instructions because two CPUs
;;; are exactly the case being measured:
;;;
;;;   ENTRY   lock inc [cur]; if cur >= 2, lock inc [witness]
;;;   EXIT    lock dec [cur]
;;;
;;; WITNESS > 0 MEANS A COLLECTOR ENTERED WHILE ANOTHER WAS ALREADY INSIDE.
;;; That is the property, stated exactly; it cannot be produced by a serialized
;;; implementation, so a test asserting it FAILS if the lock comes back.
;;;
;;; AND A BARRIER, so the evidence is not left to scheduling luck.  When
;;; [barrier] is non-zero it is a SPIN BUDGET: a collector that finds itself
;;; alone spins re-reading [cur] until another arrives (then bumps [met]) or the
;;; budget runs out (then proceeds anyway).  With the collection lock ON, the
;;; second thread cannot enter, so the first always burns its budget and [met]
;;; stays 0 — which is precisely what makes the acceptance test discriminating.
;;; The budget is BOUNDED so a serialized build fails an assertion instead of
;;; hanging, and the word is ZERO in every image until a test writes it, so a
;;; single-threaded image never spins at all.
;;;
;;; COST WHEN NOTHING IS MEASURING: two LOCKed increments per collection.
;;;
;;; The four words are the last free ones in the BSS gap this file already
;;; documents (0x10000E40..0x10000EFF), below mvm/gc.lisp's scratch-config
;;; (0x10000EC8) and region-alignment ledger (0x10000ED0/ED8).
(defconstant +gc-conc-cur-addr+     #x10000EE0) ; collectors inside the trampoline
(defconstant +gc-conc-witness-addr+ #x10000EE8) ; entries that found cur >= 2
(defconstant +gc-conc-barrier-addr+ #x10000EF0) ; spin budget; 0 = barrier off
(defconstant +gc-conc-met-addr+     #x10000EF8) ; barrier spins that saw a second

(defvar *x64-gc-concurrency-probe* :linux
  "Emit the collector concurrency probe in the GC trampoline.
   :LINUX (default) = only when *X64-LINUX-MODE*, which is the only x64 arm
   that has threads — so BARE-METAL x64 images stay byte-identical.
   T = always, NIL = never.")

(defun gc-concurrency-probe-on-p ()
  (cond ((eq *x64-gc-concurrency-probe* :linux) *x64-linux-mode*)
        (t *x64-gc-concurrency-probe*)))

(defun emit-lock-inc-abs (buf slot)
  "LOCK INC qword [SLOT] — F0 REX.W FF /0, ModRM mod=00 rm=100, SIB=0x25."
  (emit-bytes buf #xF0 #x48 #xFF #x04 #x25)
  (emit-u32 buf slot))

(defun emit-lock-dec-abs (buf slot)
  "LOCK DEC qword [SLOT] — F0 REX.W FF /1."
  (emit-bytes buf #xF0 #x48 #xFF #x0C #x25)
  (emit-u32 buf slot))

(defun emit-gc-concurrency-enter (buf)
  "Trampoline ENTRY probe.  Must be emitted AFTER the register pushes: it
   clobbers RAX and RCX, both of which are on the stack by then."
  (when (gc-concurrency-probe-on-p)
    (let ((no-witness (make-label))
          (no-barrier (make-label))
          (spin (make-label))
          (met (make-label)))
      (emit-lock-inc-abs buf +gc-conc-cur-addr+)
      (emit-mov-reg-abs buf 'rax +gc-conc-cur-addr+)
      (emit-cmp-reg-imm buf 'rax 2)
      (emit-jcc buf :b no-witness)
      (emit-lock-inc-abs buf +gc-conc-witness-addr+)
      (emit-label buf no-witness)
      ;; THE BARRIER.  RCX = spin budget; zero (every image, until a test
      ;; writes the word) skips the whole thing.
      (emit-mov-reg-abs buf 'rcx +gc-conc-barrier-addr+)
      (emit-bytes buf #x48 #x85 #xC9)              ; test rcx, rcx
      (emit-jcc buf :z no-barrier)
      (emit-label buf spin)
      (emit-mov-reg-abs buf 'rax +gc-conc-cur-addr+)
      (emit-cmp-reg-imm buf 'rax 2)
      (emit-jcc buf :ae met)
      (emit-sub-reg-imm buf 'rcx 1)
      (emit-jcc buf :nz spin)
      (emit-jmp buf no-barrier)                    ; budget spent: proceed alone
      (emit-label buf met)
      (emit-lock-inc-abs buf +gc-conc-met-addr+)
      (emit-label buf no-barrier))))

(defun emit-gc-concurrency-exit (buf)
  "Trampoline EXIT probe.  Emitted at the restore label, BEFORE the pops, so
   the count falls exactly when this collection stops being one."
  (when (gc-concurrency-probe-on-p)
    (emit-lock-dec-abs buf +gc-conc-cur-addr+)))

(defconstant +mcgc-page-shift+ 12)                  ; 4 KiB pages
(defconstant +mcgc-page-bytes+ #x1000)              ; 4 KiB
(defconstant +mcgc-guard-bytes+ #x10000)            ; 64 KiB overshoot guard (16 pages)
(defconstant +mcgc-desc-pinned-bit+ 4)              ; descriptor bit2 = pinned-this-GC (transient)

(defun emit-mcgc-ensure-room (buf size-reg)
  "MCGC stage-4 size-aware allocation pre-check for objects that can EXCEED
   the GUARD (array/string with a runtime element count).  SIZE-REG holds the
   byte size of the object about to be written at [R12].  If R12+size would
   cross R14 (the guarded end of the current alloc run), CALL the page-GC
   trampoline (which copies survivors + refills R12/R14 from the rebuilt
   free-list to a fresh run) and retry once.  No-op unless mcgc-pinning-on-p.

   Emitted BEFORE the object is written: a page pool cannot absorb overshoot
   beyond the GUARD.  SIZE-REG must be a callee-saved reg the caller already
   holds (alloc-array/string keep the size in +scratch-reg+=RAX before the
   advance; we read it, but must not clobber it across the GC call, so we
   stash it).  Preserves ALL registers.

   GUARD note: small constant-size objects (cons/obj/float/sap, all <= GUARD)
   do NOT call this — they keep the legacy post-write gc-check, which under
   pinning routes to the same page-GC trampoline.  Their <= GUARD overshoot
   lands in the last 16 free pages of the SAME run, never the next region."
  (when (mcgc-pinning-on-p)
    (let ((ok (make-label))
          (retry (make-label)))
      ;; We need: if (R12 + size) > R14 -> GC ; then re-check (one retry).
      ;; size lives in SIZE-REG (RAX for array/string).  Preserve it across GC.
      (emit-label buf retry)
      (emit-push buf 'rax)                       ; save size (if SIZE-REG=RAX, saved here)
      (when (not (eq size-reg 'rax))
        (emit-mov-reg-reg buf 'rax size-reg))    ; rax = size
      (emit-add-reg-reg buf 'rax 'r12)           ; rax = R12 + size  (prospective end)
      (emit-cmp-reg-reg buf 'rax 'r14)           ; end vs guarded run end
      (emit-jcc buf :be ok)                       ; end <= R14 -> room, fall through
      ;; Not enough room: pop the saved size, run the page GC, retry.
      (emit-pop buf 'rax)                         ; restore size into RAX
      (when (not (eq size-reg 'rax))
        (emit-mov-reg-reg buf size-reg 'rax))    ; restore SIZE-REG
      (let ((gc (mcgc-page-gc-label)))
        (when gc (emit-call buf gc)))
      (emit-jmp buf retry)
      (emit-label buf ok)
      (emit-pop buf 'rax)                         ; restore size
      (when (not (eq size-reg 'rax))
        (emit-mov-reg-reg buf size-reg 'rax)))))

;;; The page-GC trampoline label is created per-translation-unit (like the
;;; Cheney gc-trampoline-label) and stashed here so alloc sites / gc-check
;;; can reach it without threading it through translate-state.
(defvar *mcgc-page-gc-label* nil)
(defun mcgc-page-gc-label () *mcgc-page-gc-label*)

(defvar *x64-genmul-label* nil)  ; GENERIC-MULTIPLY label for op-mul-checked
(defvar *x64-genadd-label* nil)  ; GENERIC-ADD label for op-add-checked
(defvar *x64-gensub-label* nil)  ; GENERIC-SUBTRACT label for op-sub-checked

;;; Label of the shared out-of-line cons-kind-bit setter (emit-mcgc-cons-bit-
;;; subroutine).  Published here so the cons alloc sites (+op-cons+ /
;;; +op-alloc-cons+) can CALL it instead of inlining the ~40-byte BTS
;;; sequence at every cons (~190k sites).  Created + published only when
;;; (mcgc-bitmap-on-p); NIL otherwise (GC-less builds stay byte-identical).
(defvar *mcgc-cons-bit-label* nil)
(defun mcgc-cons-bit-label () *mcgc-cons-bit-label*)

(defvar *x64-native-code-offset* 0
  "Byte offset from load-address where native code begins in the final image.
   For linux-x64: ELF-header(120) + boot-code(192) + JMP(5) = 317 = 0x13D.
   Used to compute actual native addresses for funcall alignment checks.
   A function at code-buffer position P has native address:
     load_addr + *x64-native-code-offset* + P
   funcall checks (addr & 0xF == 1) to detect closures, so we must ensure
   ((*x64-native-code-offset* + P) & 0xF) != 1 for all function start P.")

;;; ============================================================
;;; Code-bounds patch records
;;; ============================================================
;;;
;;; The boot stub writes code_base and code_end (load_addr + native
;;; code section bounds) into fixed memory slots so user-level
;;; functionp / range-check predicates can identify raw fn-addrs by
;;; address rather than by a fragile bit-pattern heuristic.
;;;
;;; The values aren't known when the boot stub is emitted — they
;;; depend on total native-code size.  Strategy: emit `mov rax,
;;; imm64; mov [slot], rax` with placeholder zeros; the cross.lisp
;;; image-assembly path patches the imm64 bytes after the buffer
;;; layout is final.
;;;
;;; *x64-code-base-patch-offset* / *x64-code-end-patch-offset* are
;;; byte offsets within the BOOT-CODE BUFFER (not the final image)
;;; pointing at the 8-byte imm64 of the corresponding `mov rax,
;;; imm64`.  cross.lisp adds the boot-code base offset to convert
;;; them to image offsets at patch time.
;;;
;;; The slots are reserved at fixed BSS-equivalent addresses:
;;;   #x10000160 = code-base   (lowest fn-addr, inclusive)
;;;   #x10000168 = code-end    (one past highest fn-addr, exclusive)

(defconstant +code-base-slot+ #x10000160)
(defconstant +code-end-slot+  #x10000168)

(defvar *x64-code-base-patch-offset* nil)
(defvar *x64-code-end-patch-offset*  nil)

(defun emit-code-bounds-init (buf)
  "Emit the boot-stub init block that records code_base and code_end
   into fixed memory slots.  Call this from the per-build entry stub.

   Records the byte offsets of the two imm64 placeholders into
   *x64-code-base-patch-offset* and *x64-code-end-patch-offset* so
   cross.lisp can patch them with the resolved load_addr-relative
   addresses after the final image layout is known.

   Code emitted (34 bytes total):
     48 B8 ?? ?? ?? ?? ?? ?? ?? ??   ; mov rax, imm64 (code_base)
     48 89 04 25 60 01 00 10         ; mov [#x10000160], rax
     48 B8 ?? ?? ?? ?? ?? ?? ?? ??   ; mov rax, imm64 (code_end)
     48 89 04 25 68 01 00 10         ; mov [#x10000168], rax"
  (let ((start-pos (mvm-buffer-position buf)))
    ;; mov rax, imm64 (code_base placeholder).
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xB8)
    (setf *x64-code-base-patch-offset* (mvm-buffer-position buf))
    (dotimes (i 8) (mvm-emit-byte buf 0))
    ;; mov [imm32], rax — REX.W (48) + opcode (89) + ModR/M (04) + SIB (25) + disp32.
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89)
    (mvm-emit-byte buf #x04) (mvm-emit-byte buf #x25)
    (mvm-emit-u32  buf +code-base-slot+)
    ;; mov rax, imm64 (code_end placeholder).
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xB8)
    (setf *x64-code-end-patch-offset* (mvm-buffer-position buf))
    (dotimes (i 8) (mvm-emit-byte buf 0))
    ;; mov [code-end-slot], rax.
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89)
    (mvm-emit-byte buf #x04) (mvm-emit-byte buf #x25)
    (mvm-emit-u32  buf +code-end-slot+)
    (- (mvm-buffer-position buf) start-pos)))

(defun emit-longjmp-body (buf pop-label)
  "Emit the LONGJMP sequence (TRAP #x0511 body): restore RSP/RBP/IP/RBX
   from [#x10000180..198], pop the per-fork handler stack so the OUTER
   frame becomes active, set RAX = T (#xDEAD1009), and jump.  Used by the
   TRAP #x0511 emission and by the bare-metal safepoint-deadline stub.

   Order matters: we must read OUR state BEFORE the pop helper overwrites
   [180].  We stash it in scratch memory at #x10000C10..#x10000C28.

   BARE-METAL: (a) sets the in-transition flag [0x10000D28] so the PIT
   deadline ISR defers while the scratch/pop/restore sequence is
   mid-flight; (b) zeroes the live-overflow word [0x10000D20] — this
   longjmp unwinds past ALL capped (strictly inner) frames, whose
   CLEAR-HANDLERs will never textually run, so their pending absorbs
   must be discarded or they would wrongly swallow OUTER pops later."
  (unless *x64-linux-mode*
    (emit-bytes buf #x48 #xC7 #x04 #x25) ; mov qword [imm32], 1
    (emit-u32 buf #x10000D28)
    (emit-u32 buf 1))
  ;; Zero the live-overflow word -- bare metal only: it is the only target
  ;; whose pop still absorbs it (emit-handler-helpers-bare).  Hosted Linux
  ;; never stores a capped frame (its overflow is loud), so nothing counts
  ;; into the word there and its pop does not read it.
  (unless *x64-linux-mode*
    (emit-bytes buf #x48 #xC7 #x04 #x25) ; mov qword [imm32], 0
    (emit-u32 buf #x10000D20)
    (emit-u32 buf 0))
  ;; mov rcx, 0x10000180
  (emit-bytes buf #x48 #xB9)
  (emit-u32 buf #x10000180) (emit-u32 buf 0)
  ;; rdx = [rcx]      ; our RSP
  (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x11)
  ;; mov [0x10000C10], rdx
  (emit-tls-prefix buf) (emit-bytes buf #x48 #x89 #x14 #x25)
  (emit-u32 buf #x10000C10)
  ;; rdx = [rcx+8]    ; our RBP
  (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x51 #x08)
  ;; mov [0x10000C18], rdx
  (emit-tls-prefix buf) (emit-bytes buf #x48 #x89 #x14 #x25)
  (emit-u32 buf #x10000C18)
  ;; rdx = [rcx+16]   ; our IP
  (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x51 #x10)
  ;; mov [0x10000C20], rdx
  (emit-tls-prefix buf) (emit-bytes buf #x48 #x89 #x14 #x25)
  (emit-u32 buf #x10000C20)
  ;; rdx = [rcx+24]   ; our saved RBX
  (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x51 #x18)
  ;; mov [0x10000C28], rdx
  (emit-tls-prefix buf) (emit-bytes buf #x48 #x89 #x14 #x25)
  (emit-u32 buf #x10000C28)
  ;; Pop the handler stack back into [180]/+8/+16/+24
  (emit-call buf pop-label)
  ;; Restore from scratch and jump
  ;; mov rdx, [0x10000C20]   ; IP
  (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x14 #x25)
  (emit-u32 buf #x10000C20)
  ;; mov rbp, [0x10000C18]   ; RBP
  (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x2C #x25)
  (emit-u32 buf #x10000C18)
  ;; mov rbx, [0x10000C28]   ; restore caller's V4=RBX
  (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x1C #x25)
  (emit-u32 buf #x10000C28)
  ;; mov rsp, [0x10000C10]   ; RSP
  (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x24 #x25)
  (emit-u32 buf #x10000C10)
  (unless *x64-linux-mode*
    ;; clear the in-transition flag — state is now consistent
    ;; ([180] = parent frame, target regs restored).
    (emit-bytes buf #x48 #xC7 #x04 #x25) ; mov qword [imm32], 0
    (emit-u32 buf #x10000D28)
    (emit-u32 buf 0))
  ;; mov eax, 0xDEAD1009  (T sentinel; 32-bit zero-extends)
  (emit-bytes buf #xB8 #x09 #x10 #xAD #xDE)
  ;; jmp rdx
  (emit-bytes buf #xFF #xE2))

(defun emit-yield-longjmp-stub (buf stub-label pop-label)
  "BARE-METAL safepoint-deadline stub.  YIELD sites (every compiled loop
   back-edge) call here when the PIT deadline ISR has set the pending
   flag [0x10000D30].  The stub consumes the flag and longjmps through
   the innermost armed handler-case — identical to TRAP #x0511, but at a
   SAFE POINT.  The old design longjmped directly from the ISR at an
   arbitrary instruction boundary; when a slow (timing-out) test was
   mid-intern / mid-alloc / mid-GC, the abandoned half-written global
   state poisoned the whole image (observed: intern-table entries of
   0xCC.. garbage — every subsequent symbol lookup #PF'd at the same
   RIP, CR2=0x76CCCCCCCC, and the run wedged in the acosh/asin/gcd
   band).  Linux never had this class because its harness recovers hung
   forks by KILLING them (alarm), never by async longjmp.

   The CALL that reaches this stub pushes a return address; the longjmp
   switches RSP, so it is simply abandoned.  If NO handler is armed
   ([0x10000180]=0) the longjmp body reads a zero frame — but that state
   is unreachable here in practice: the flag is only consumed by running
   compiled code, which implies the runner's handler-cases are armed."
  (emit-label buf stub-label)
  ;; TWO-TIER CONSUMPTION: a longjmp from a loop INSIDE the runtime's own
  ;; machinery (intern bucket walks, global-alist updates, printer loops)
  ;; abandons a mutating critical section mid-flight — the observed
  ;; "zombie tail" (every chunk crashing after the first runtime-region
  ;; consumption at cos.1).  The runner writes the RUNTIME/CORPUS code
  ;; boundary address into [0x10000DA0] (the tagged fn pointer of a
  ;; marker defun that is the first function of the generated runner
  ;; text).  Yields whose CALLER (return address at [rsp]) lies ABOVE
  ;; the boundary are corpus/runner code — always safe to consume.
  ;; Yields BELOW it are runtime internals: only consume when the
  ;; pending count has reached 3 (three deadline periods stuck inside
  ;; the runtime = a genuine runtime hang; the corrupting longjmp is
  ;; then the last resort it always used to be).  [0x10000DA0]=0 (marker
  ;; not wired, e.g. non-ANSI builds) degrades to always-consume.
  (let ((consume (make-label))
        (no-consume (make-label)))
    (emit-bytes buf #x50)                  ; push rax
    (emit-bytes buf #x48 #x8B #x44 #x24 #x08) ; mov rax, [rsp+8] (caller)
    (emit-bytes buf #x48 #x3B #x04 #x25)   ; cmp rax, [imm32]
    (emit-u32 buf #x10000DA0)
    (emit-jcc buf :ae consume)
    ;; runtime region: pending >= 3 ?
    (emit-bytes buf #x48 #x8B #x04 #x25)   ; mov rax, [imm32]
    (emit-u32 buf #x10000D30)
    (emit-bytes buf #x48 #x83 #xF8 #x03)   ; cmp rax, 3
    (emit-jcc buf :ae consume)
    (emit-label buf no-consume)
    (emit-bytes buf #x58)                  ; pop rax
    (emit-bytes buf #xC3)                  ; ret (leave pending for a later yield)
    (emit-label buf consume)
    (emit-bytes buf #x58)                  ; pop rax
    ;; consume the pending flag
    (emit-bytes buf #x48 #xC7 #x04 #x25)   ; mov qword [imm32], 0
    (emit-u32 buf #x10000D30)
    (emit-u32 buf 0)
    (emit-longjmp-body buf pop-label)))

;;; ------------------------------------------------------------------
;;; THE HANDLER-FRAME STACK HAS NO SILENT CEILING
;;; ------------------------------------------------------------------
;;;
;;; Every CATCH / UNWIND-PROTECT / HANDLER-CASE / cross-unit BLOCK keeps one
;;; frame here while its body runs, and a non-local exit unwinds by
;;; longjmping from frame to frame.  The stack used to be a fixed array (512
;;; frames on Linux, 64 on bare metal) whose overflow was a TRANSPARENT NO-OP
;;; (BALANCED-CAP): the frame was dropped, so a THROW / ERROR / RETURN-FROM
;;; out of more than ~500 nested frames silently skipped every cleanup past
;;; the cap -- and on a worker each skipped cleanup was a LET of a special
;;; whose restore never ran, leaving the binding stack one entry deep per
;;; dropped frame.  SBCL runs all of them.
;;;
;;; HOSTED LINUX: the first 512 frames stay where they always were (window
;;; +0x1000..+0x5000, the fast path, byte-for-byte the old one); frame 512
;;; and up go to a per-window EXTENSION, reserved lazily by the push helper
;;; itself (mmap MAP_NORESERVE, so only the pages a deep unwind actually
;;; touches cost memory) and remembered in the window word
;;; +HSTACK-EXT-ADDR+.  The extension holds +HSTACK-EXT-FRAMES+ frames,
;;; which no native stack reaches first (each nested frame costs at least a
;;; call frame of native stack); past it -- or if the reservation is
;;; refused -- the push is LOUD, never dropped: see EMIT-HSTACK-OVERFLOW.
;;;
;;; BARE METAL keeps 64 frames at 0x10000408 (0x10001000 is its heap base),
;;; and its 65th push is now the same loud overflow instead of a dropped
;;; frame.
(defun emit-hstack-overflow (buf pop-label)
  "The loud end of a push that cannot store its frame.  Record the overflow
   for %TAKE-PENDING-FAULT (the same channel a hardware fault uses: this code
   cannot allocate a condition) and LONGJMP to the frame that is armed now --
   the one ENCLOSING the form whose push overflowed.  The overflowing frame
   was never stored and never armed, so nothing is left to pop for it: the
   stack stays balanced, the enclosing UNWIND-PROTECTs run their cleanups and
   the nearest HANDLER-CASE receives a STORAGE-CONDITION, exactly as for
   STACK-EXHAUSTED.  Entered by JMP from inside the push helper; the helper's
   return address and the setjmp site's saved temporaries are abandoned with
   the rest of the stack above the armed frame."
  ;; THIS thread's record (THE FAULT RECORD IS PER THREAD).
  (emit-fault-code-imm buf +hstack-overflow-code+)
  (when *x64-linux-mode*
    ;; Nothing armed: no frame to deliver it to.  Unreachable while depth > 0
    ;; (a push only overflows at depth = capacity, and the frame armed above
    ;; those is [0x10000180]), but if it ever happens say so and stop rather
    ;; than longjmp through a zero frame.
    (let ((armed (make-label)))
      (emit-bytes buf #x48 #xB9)                   ; mov rcx, 0x10000180
      (emit-u32 buf #x10000180) (emit-u32 buf 0)
      (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x11) ; mov rdx, [rcx]
      (emit-bytes buf #x48 #x85 #xD2)              ; test rdx, rdx
      (emit-jcc buf :ne armed)
      (emit-fatal-message buf (format nil "~%modus: the handler-frame stack is exhausted (CATCH / UNWIND-PROTECT / HANDLER-CASE nested too deep) and no handler is armed; stopping.~%"))
      (emit-label buf armed)))
  (emit-longjmp-body buf pop-label))

(defun emit-handler-helpers (buf push-label pop-label)
  "Emit two helper functions used by handler-case setjmp/clear traps:
     __handler_push: push current [#x10000180/+8/+16/+24] state onto the
                     per-thread handler-frame stack (depth at #x10000400).
     __handler_pop:  pop top of stack into [#x10000180/+8/+16/+24]; if stack
                     empty, write 0 to [#x10000180].
   Both preserve all callee-saved regs. They clobber rax/rcx/rdx/r10/r11
   only — caller-saved per SysV ABI (the push's rare extension reservation
   saves everything its syscall touches).

   Memory map:
     #x10000180/+8/+16/+24 — current handler state (RSP/RBP/IP/RBX, 32 bytes)
     #x10000400        — handler-stack depth (qword, init 0 by fork)
     hosted Linux:  frames 0..511 at #x10001000+32*N (window +0x1000..+0x5000),
                    frames 512.. in the extension at [+HSTACK-EXT-ADDR+]
     bare metal:    frames 0..63 at #x10000408+32*N (ends at #x10000C08, just
                    below the #x10000C10 longjmp scratch slots)
   A push past the last frame is LOUD (EMIT-HSTACK-OVERFLOW), never dropped:
   see THE HANDLER-FRAME STACK HAS NO SILENT CEILING above.

   The RBX slot [#x10000198] (saved by SETJMP, restored by every longjmp
   path) MUST be stacked with the rest of the frame: without it, nested
   handler-cases share ONE RBX slot, so after an inner frame is pushed and
   popped, an OUTER longjmp restores the INNER (dead) frame's RBX — the
   caller's V4-cached value is silently replaced and the handler continuation
   runs on corrupt state (the silent-unwind family)."
  (if *x64-linux-mode*
      (emit-handler-helpers-linux buf push-label pop-label)
      (emit-handler-helpers-bare buf push-label pop-label))
  ;; WS5 #203: to *ERROR-OUTPUT*, not stdout.  translate-x64 is baked INTO the
  ;; hosted x64 image (kernel-main calls %jit-boot-init at every boot), so this
  ;; build-time chatter was printing on a SHIPPED binary's stdout on every run —
  ;; the same pollution class as the implicit-global WARN, one layer down.  On
  ;; the SBCL build host *error-output* is stderr, so build logs keep it.
  ;; Not per JIT page: every runtime-compiled form printed it.
  (unless *x64-jit-mode*
    (format *error-output* "~&  Handler-stack helpers emitted (push/pop)~%")))

(defun emit-hstack-copy-armed-to-frame (buf frame-in-window-p)
  "[r11+0..24] := [0x10000180..0x10000198] (this thread's armed frame).
   FRAME-IN-WINDOW-P: R11 is a window address (the store carries the FS
   override too); otherwise R11 is absolute (the extension).  Clobbers RAX."
  (dolist (off '(0 8 16 24))
    (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x04 #x25) ; mov rax, [src]
    (emit-u32 buf (+ #x10000180 off))
    (when frame-in-window-p (emit-tls-prefix buf))
    (if (zerop off)
        (emit-bytes buf #x49 #x89 #x03)                 ; mov [r11], rax
        (emit-bytes buf #x49 #x89 #x43 off))))          ; mov [r11+off], rax

(defun emit-hstack-copy-frame-to-armed (buf frame-in-window-p)
  "[0x10000180..0x10000198] := [r11+0..24], through R10 so RAX is untouched
   (the pop preserves it: a handler-case body's value may live there)."
  (dolist (off '(0 8 16 24))
    (when frame-in-window-p (emit-tls-prefix buf))
    (if (zerop off)
        (emit-bytes buf #x4D #x8B #x13)                 ; mov r10, [r11]
        (emit-bytes buf #x4D #x8B #x53 off))            ; mov r10, [r11+off]
    (emit-tls-prefix buf) (emit-bytes buf #x4C #x89 #x14 #x25) ; mov [dst], r10
    (emit-u32 buf (+ #x10000180 off))))

(defun emit-handler-helpers-linux (buf push-label pop-label)
  "Hosted Linux push/pop: 512 window frames, then the lazily reserved
   per-window extension, then a loud overflow.  The window path is the old
   one instruction for instruction plus the depth test; only a push or pop
   at depth >= 512 takes the extension path."
  ;; ---- __handler_push ----
  (let ((ext (make-label)) (have-ext (make-label)) (reserve (make-label))
        (overflow (make-label)))
    (emit-label buf push-label)
    ;; r10 = depth (PER-THREAD WINDOW: every window access in both helpers
    ;; carries the FS override, so a thread pushes and pops ITS OWN frame
    ;; stack.  One shared stack is how thread A's ERROR longjmped onto thread
    ;; B's stack.)
    (emit-tls-prefix buf) (emit-bytes buf #x4C #x8B #x14 #x25) ; mov r10, [depth]
    (emit-u32 buf #x10000400)
    (emit-bytes buf #x49 #x81 #xFA)                  ; cmp r10, 512
    (emit-u32 buf +hstack-win-frames+)
    (emit-jcc buf :ae ext)
    ;; window frame: r11 = depth*32 + 0x10001000 (FS-relative)
    (emit-bytes buf #x4D #x6B #xDA #x20)             ; imul r11, r10, 32
    (emit-bytes buf #x49 #x81 #xC3)                  ; add r11, imm32
    (emit-u32 buf #x10001000)
    (emit-hstack-copy-armed-to-frame buf t)
    (emit-bytes buf #x49 #xFF #xC2)                  ; inc r10
    (emit-tls-prefix buf) (emit-bytes buf #x4C #x89 #x14 #x25) ; mov [depth], r10
    (emit-u32 buf #x10000400)
    ;; r11 = 0: frame stored — SETJMP arms [0x10000180].
    (emit-bytes buf #x4D #x31 #xDB)                  ; xor r11, r11
    (emit-bytes buf #xC3)                            ; ret
    ;; extension frame: r11 = [ext] + (depth-512)*32 (ABSOLUTE)
    (emit-label buf ext)
    (emit-tls-prefix buf) (emit-bytes buf #x4C #x8B #x1C #x25) ; mov r11, [ext]
    (emit-u32 buf +hstack-ext-addr+)
    (emit-bytes buf #x4D #x85 #xDB)                  ; test r11, r11
    (emit-jcc buf :e reserve)
    (emit-label buf have-ext)
    (emit-bytes buf #x4C #x89 #xD0)                  ; mov rax, r10
    (emit-bytes buf #x48 #x2D)                       ; sub rax, 512
    (emit-u32 buf +hstack-win-frames+)
    (emit-bytes buf #x48 #x3D)                       ; cmp rax, ext frames
    (emit-u32 buf +hstack-ext-frames+)
    (emit-jcc buf :ae overflow)
    ;; a lower per-window limit, when one is set (the overflow's own test:
    ;; no native stack reaches the real capacity).  RCX is free: the setjmp
    ;; site saved it.
    (let ((no-limit (make-label)))
      (emit-tls-prefix buf) (emit-bytes buf #x48 #x8B #x0C #x25) ; mov rcx, [limit]
      (emit-u32 buf +hstack-ext-limit-addr+)
      (emit-bytes buf #x48 #x85 #xC9)                ; test rcx, rcx
      (emit-jcc buf :e no-limit)
      (emit-bytes buf #x48 #x39 #xC8)                ; cmp rax, rcx
      (emit-jcc buf :ae overflow)
      (emit-label buf no-limit))
    (emit-bytes buf #x48 #xC1 #xE0 #x05)             ; shl rax, 5
    (emit-bytes buf #x49 #x01 #xC3)                  ; add r11, rax
    (emit-hstack-copy-armed-to-frame buf nil)
    (emit-bytes buf #x49 #xFF #xC2)                  ; inc r10
    (emit-tls-prefix buf) (emit-bytes buf #x4C #x89 #x14 #x25) ; mov [depth], r10
    (emit-u32 buf #x10000400)
    (emit-bytes buf #x4D #x31 #xDB)                  ; xor r11, r11
    (emit-bytes buf #xC3)                            ; ret
    ;; first push past the window on this window: reserve the extension.
    ;; mmap(0, frames*32, PROT_READ|PROT_WRITE,
    ;;      MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0).  SYSCALL destroys
    ;; RCX/R11; every other register it reads or the caller might hold is
    ;; saved (R10 is the depth, and an mmap argument).
    (emit-label buf reserve)
    (emit-bytes buf #x51 #x52 #x56 #x57)             ; push rcx/rdx/rsi/rdi
    (emit-bytes buf #x41 #x50 #x41 #x51 #x41 #x52)   ; push r8/r9/r10
    (emit-bytes buf #x31 #xFF)                       ; xor edi, edi
    (emit-bytes buf #xBE)                            ; mov esi, bytes
    (emit-u32 buf (* 32 +hstack-ext-frames+))
    (emit-bytes buf #xBA #x03 #x00 #x00 #x00)        ; mov edx, 3
    (emit-bytes buf #x41 #xBA #x22 #x40 #x00 #x00)   ; mov r10d, 0x4022
    (emit-bytes buf #x49 #xC7 #xC0 #xFF #xFF #xFF #xFF) ; mov r8, -1
    (emit-bytes buf #x45 #x31 #xC9)                  ; xor r9d, r9d
    (emit-bytes buf #xB8 #x09 #x00 #x00 #x00)        ; mov eax, 9 (mmap)
    (emit-x64-syscall buf)                       ; syscall
    (emit-bytes buf #x41 #x5A #x41 #x59 #x41 #x58)   ; pop r10/r9/r8
    (emit-bytes buf #x5F #x5E #x5A #x59)             ; pop rdi/rsi/rdx/rcx
    (emit-bytes buf #x48 #x3D #x00 #xF0 #xFF #xFF)   ; cmp rax, -4096
    (emit-jcc buf :a overflow)                       ; -errno: refused
    (emit-tls-prefix buf) (emit-bytes buf #x48 #x89 #x04 #x25) ; mov [ext], rax
    (emit-u32 buf +hstack-ext-addr+)
    (emit-bytes buf #x49 #x89 #xC3)                  ; mov r11, rax
    (emit-jmp buf have-ext)
    (emit-label buf overflow)
    (emit-hstack-overflow buf pop-label))
  ;; ---- __handler_pop ----
  ;; Preserves RAX (and R10/R11, which are V7/V8): CLEAR-HANDLER runs right
  ;; after a handler-case body whose value may live in any of them.
  (let ((empty (make-label)) (done (make-label)) (ext (make-label)))
    (emit-label buf pop-label)
    (emit-bytes buf #x50)                            ; push rax
    (emit-bytes buf #x41 #x52)                       ; push r10
    (emit-bytes buf #x41 #x53)                       ; push r11
    (emit-tls-prefix buf) (emit-bytes buf #x4C #x8B #x14 #x25) ; mov r10, [depth]
    (emit-u32 buf #x10000400)
    (emit-bytes buf #x4D #x85 #xD2)                  ; test r10, r10
    (emit-jcc buf :e empty)
    (emit-bytes buf #x49 #xFF #xCA)                  ; dec r10
    (emit-tls-prefix buf) (emit-bytes buf #x4C #x89 #x14 #x25) ; mov [depth], r10
    (emit-u32 buf #x10000400)
    (emit-bytes buf #x49 #x81 #xFA)                  ; cmp r10, 512
    (emit-u32 buf +hstack-win-frames+)
    (emit-jcc buf :ae ext)
    (emit-bytes buf #x4D #x6B #xDA #x20)             ; imul r11, r10, 32
    (emit-bytes buf #x49 #x81 #xC3)                  ; add r11, 0x10001000
    (emit-u32 buf #x10001000)
    (emit-hstack-copy-frame-to-armed buf t)
    (emit-jmp buf done)
    ;; extension frame (the push that stored it reserved the extension)
    (emit-label buf ext)
    (emit-tls-prefix buf) (emit-bytes buf #x4C #x8B #x1C #x25) ; mov r11, [ext]
    (emit-u32 buf +hstack-ext-addr+)
    (emit-bytes buf #x4C #x89 #xD0)                  ; mov rax, r10
    (emit-bytes buf #x48 #x2D)                       ; sub rax, 512
    (emit-u32 buf +hstack-win-frames+)
    (emit-bytes buf #x48 #xC1 #xE0 #x05)             ; shl rax, 5
    (emit-bytes buf #x49 #x01 #xC3)                  ; add r11, rax
    (emit-hstack-copy-frame-to-armed buf nil)
    (emit-jmp buf done)
    (emit-label buf empty)
    ;; [0x10000180] = 0  (legacy "no handler" sentinel)
    (emit-tls-prefix buf) (emit-bytes buf #x48 #xC7 #x04 #x25) ; mov qword [imm32], 0
    (emit-u32 buf #x10000180)
    (emit-u32 buf 0)
    (emit-label buf done)
    (emit-bytes buf #x41 #x5B)                       ; pop r11
    (emit-bytes buf #x41 #x5A)                       ; pop r10
    (emit-bytes buf #x58)                            ; pop rax
    (emit-bytes buf #xC3)))                          ; ret

;;; THE BARE FRAME STACK'S SIZE.  64 frames in the low block (0x10000408..0x10000C08, against
;;; the heap at 0x10001000) is less than an ordinary library install nests: compiling a
;;; defmacro under INSTALL-TARBALL's per-file and per-form HANDLER-CASEs ran the UEFI image out
;;; (measured: sb-gray's %GRAY-WRAP, then three of the T420 desk's DEFUNs, then the reader of the
;;; next file -- HANDLER-STACK-EXHAUSTED, the loud overflow doing its job).  So a bare image that
;;; is not an SEV-SNP guest keeps 1024 frames (32 KB) in RAM below the I/O pages instead, at
;;; 0x0FD00000; an SNP guest keeps the old 64 (that RAM's state there is the SNP stub's
;;; business).  Keyed off flags every bare x64 build already sets (the UEFI DDC replays them),
;;; so no new build knob.  The push/pop helpers below and boot-x64's #PF rescue (which pops inline) ask these; they
;;; live HERE because the bare JIT emits the helpers again at run time, in the image.
;; ... and the attested builder (build-cl-repl-common *X64-BUILDER-HEAP-P*) is an SNP guest that
;; needs the big stack: a build nests HANDLER-CASEs deeper than 64 (measured: the 65th push on
;; the first DEFUNs of lib/image-config.lisp, under its LOAD).  Its in-image JIT says big too
;; (the image's *X64-SNP-MODE* is NIL), so its AOT and JIT code agree.  NIL: unchanged.
(defvar *x64-bare-hstack-big-force* nil)
(defun x64-bare-hstack-big-p ()
  (and (not *x64-linux-mode*)
       (or *x64-bare-hstack-big-force*
           (not (and (boundp 'modus.mvm::*x64-snp-mode*) (symbol-value 'modus.mvm::*x64-snp-mode*))))))
(defun x64-bare-hstack-base () (if (x64-bare-hstack-big-p) #x0FD00000 #x10000408))
(defun x64-bare-hstack-frames () (if (x64-bare-hstack-big-p) 1024 64))

(defun emit-handler-helpers-bare (buf push-label pop-label)
  "Bare-metal push/pop: 64 frames at 0x10000408, diagnostics at
   0x10000D00.., and a LOUD 65th push (EMIT-HSTACK-OVERFLOW).

   The live-overflow word [0x10000D20] and the pop's absorb of it are kept:
   a push no longer counts into it (it never returns capped), but the inline
   pops in boot/boot-x64.lisp's ISRs and every longjmp still zero it, and a
   zero word makes the absorb a no-op."
  ;; ---- __handler_push ----
  (let ((skip (make-label))
        (capped (make-label))
        (nomax (make-label)))
    (emit-label buf push-label)
    (emit-tls-prefix buf) (emit-bytes buf #x4C #x8B #x14 #x25)
    (emit-u32 buf #x10000400)
    (if (= (x64-bare-hstack-frames) 64)
        (emit-bytes buf #x49 #x83 #xFA #x40)         ; cmp r10, 64
        (progn (emit-bytes buf #x49 #x81 #xFA)       ; cmp r10, imm32
               (emit-u32 buf (x64-bare-hstack-frames))))
    (emit-jcc buf :ge capped)
    ;; r11 = depth*32 + the frame base
    (emit-bytes buf #x4D #x6B #xDA #x20)             ; imul r11, r10, 32
    (emit-bytes buf #x49 #x81 #xC3)                  ; add r11, imm32
    (emit-u32 buf (x64-bare-hstack-base))
    (emit-hstack-copy-armed-to-frame buf t)
    ;; depth++ ; [0x10000400] = r10
    (emit-bytes buf #x49 #xFF #xC2)                  ; inc r10
    (emit-tls-prefix buf) (emit-bytes buf #x4C #x89 #x14 #x25) ; mov [imm32], r10
    (emit-u32 buf #x10000400)
    ;; DIAG: max-depth watermark at [0x10000D08]
    (emit-bytes buf #x4C #x8B #x1C #x25)             ; mov r11, [imm32]
    (emit-u32 buf #x10000D08)
    (emit-bytes buf #x4D #x39 #xD3)                  ; cmp r11, r10
    (emit-jcc buf :ge nomax)
    (emit-bytes buf #x4C #x89 #x14 #x25)             ; mov [imm32], r10
    (emit-u32 buf #x10000D08)
    (emit-label buf nomax)
    ;; r11 = 0: frame stored — SETJMP arms [0x10000180].
    (emit-bytes buf #x4D #x31 #xDB)                  ; xor r11, r11
    (emit-label buf skip)
    (emit-bytes buf #xC3)                            ; ret
    ;; 65th frame: LOUD.  [0x10000D00] still counts the events.
    (emit-label buf capped)
    (emit-bytes buf #x48 #xFF #x04 #x25)             ; inc qword [imm32]
    (emit-u32 buf #x10000D00)
    (emit-hstack-overflow buf pop-label))
  ;; ---- __handler_pop ----
  ;; Preserves RAX across the call. CLEAR-HANDLER is emitted after a
  ;; handler-case body succeeds; if dest == VR == RAX, the body's result
  ;; lives in RAX, and clobbering it would hand back a popped RSP
  ;; (masquerading as an unknown-subtag object like #<?184>).
  (let ((empty (make-label))
        (done (make-label))
        (no-ovf (make-label)))
    (emit-label buf pop-label)
    (emit-bytes buf #x50)                            ; push rax
    ;; R10 / R11 are V7 / V8, and CLEAR-HANDLER runs right after a
    ;; handler-case body whose value may live in one of them: preserve both.
    (emit-bytes buf #x41 #x52)                       ; push r10
    (emit-bytes buf #x41 #x53)                       ; push r11
    ;; Live-overflow absorb (see the docstring): a non-zero [0x10000D20]
    ;; means this pop matches a push that stored nothing.
    (emit-bytes buf #x4C #x8B #x14 #x25)             ; mov r10, [imm32]
    (emit-u32 buf #x10000D20)
    (emit-bytes buf #x4D #x85 #xD2)                  ; test r10, r10
    (emit-jcc buf :e no-ovf)
    (emit-bytes buf #x49 #xFF #xCA)                  ; dec r10
    (emit-bytes buf #x4C #x89 #x14 #x25)             ; mov [imm32], r10
    (emit-u32 buf #x10000D20)
    (emit-jmp buf done)
    (emit-label buf no-ovf)
    ;; r10 = depth = [0x10000400]
    (emit-tls-prefix buf) (emit-bytes buf #x4C #x8B #x14 #x25)
    (emit-u32 buf #x10000400)
    (emit-bytes buf #x4D #x85 #xD2)                  ; test r10, r10
    (emit-jcc buf :e empty)
    (emit-bytes buf #x49 #xFF #xCA)                  ; dec r10
    (emit-tls-prefix buf) (emit-bytes buf #x4C #x89 #x14 #x25)
    (emit-u32 buf #x10000400)
    ;; r11 = depth*32 + the frame base
    (emit-bytes buf #x4D #x6B #xDA #x20)             ; imul r11, r10, 32
    (emit-bytes buf #x49 #x81 #xC3)                  ; add r11, imm32
    (emit-u32 buf (x64-bare-hstack-base))
    (emit-hstack-copy-frame-to-armed buf t)
    (emit-jmp buf done)
    (emit-label buf empty)
    ;; DIAG: pop-at-empty counter at [0x10000D10] — each hit means the
    ;; stack drained below the structural base (imbalance evidence).
    (emit-bytes buf #x48 #xFF #x04 #x25)             ; inc qword [imm32]
    (emit-u32 buf #x10000D10)
    ;; [0x10000180] = 0  (legacy "no handler" sentinel)
    (emit-tls-prefix buf) (emit-bytes buf #x48 #xC7 #x04 #x25) ; mov qword [imm32], 0
    (emit-u32 buf #x10000180)
    (emit-u32 buf 0)
    (emit-label buf done)
    (emit-bytes buf #x41 #x5B)                       ; pop r11
    (emit-bytes buf #x41 #x5A)                       ; pop r10
    (emit-bytes buf #x58)                            ; pop rax
    (emit-bytes buf #xC3)))                          ; ret

;;; ------------------------------------------------------------------
;;; GC WATCH (build knob MODUS_GC_WATCH; default off, collector byte-identical).
;;; Answers "which word made the collector copy THIS object?".  The raw I/O
;;; staging page (#x1DE00000, file I/O scratch -- idle during a collection) is
;;; the log:  +0 = watched raw address (0 = off), +8 = hits, +16.. = the
;;; ADDRESS of each scanned word whose value, tag stripped, is the watched
;;; address (first 500).  Set +0 to an object's from-space address just before
;;; a collection and read the log after: a to-space slot is a heap referrer, a
;;; stack address is a root-window word, a #x1000xxxx address a fixed root.
(defvar *x64-gc-watch* nil)
(defconstant +x64-gc-watch-page+ #x1DE00000)

(defun emit-gc-watch-probe (buf)
  "At scan_word after RSI = the value and [RSP] = the word's address.
   Clobbers RAX and RDX only (scan_word saved RDX; RAX is recomputed)."
  (when *x64-gc-watch*
    (let ((skip (make-label)))
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-and-reg-imm buf 'rax -16)
      (emit-cmp-reg-imm buf 'rax 0)
      (emit-jcc buf :e skip)
      (emit-mov-reg-imm buf 'rdx +x64-gc-watch-page+)
      (emit-mov-reg-mem buf 'rdx 'rdx 0)             ; rdx = watched address
      (emit-cmp-reg-reg buf 'rax 'rdx)
      (emit-jcc buf :ne skip)
      (emit-mov-reg-imm buf 'rdx +x64-gc-watch-page+)
      (emit-mov-reg-mem buf 'rax 'rdx 8)
      (emit-add-reg-imm buf 'rax 1)
      (emit-mov-mem-reg buf 'rdx 'rax 8)             ; hits++ (rax = new count)
      (emit-cmp-reg-imm buf 'rax 500)
      (emit-jcc buf :a skip)
      (emit-shl-reg-imm buf 'rax 3)
      (emit-add-reg-reg buf 'rax 'rdx)               ; rax = page + count*8
      (emit-mov-reg-mem buf 'rdx 'rsp 0)             ; rdx = the word's address
      (emit-mov-mem-reg buf 'rax 'rdx 8)             ; entry[count-1] at page+16+(count-1)*8
      (emit-label buf skip))))

(defun emit-gc-dbg-char (buf ch)
  "DEBUG (gated by *x64-gc-debug*): write byte CH to fd 1, preserving all
   registers used by the GC trampoline.  syscall clobbers RCX/R11 plus the
   arg regs; we push/pop everything we touch."
  (when *x64-gc-debug*
    ;; Save every reg the write syscall touches.
    (emit-push buf 'rax) (emit-push buf 'rdi) (emit-push buf 'rsi)
    (emit-push buf 'rdx) (emit-push buf 'rcx) (emit-push buf 'r11)
    ;; Put the byte in a scratch stack slot so RSI can point at it.
    (emit-bytes buf #x48 #x83 #xEC #x08)            ; sub rsp, 8
    (emit-bytes buf #x48 #xC7 #x04 #x24)            ; mov qword [rsp], imm32
    (emit-u32 buf ch)
    (emit-bytes buf #x48 #x89 #xE6)                 ; mov rsi, rsp (buf)
    (emit-bytes buf #x48 #xC7 #xC7 #x01 #x00 #x00 #x00) ; mov rdi, 1 (fd)
    (emit-bytes buf #x48 #xC7 #xC2 #x01 #x00 #x00 #x00) ; mov rdx, 1 (len)
    (emit-bytes buf #x48 #xC7 #xC0 #x01 #x00 #x00 #x00) ; mov rax, 1 (sys_write)
    (emit-x64-syscall buf)                      ; syscall
    (emit-bytes buf #x48 #x83 #xC4 #x08)            ; add rsp, 8
    (emit-pop buf 'r11) (emit-pop buf 'rcx) (emit-pop buf 'rdx)
    (emit-pop buf 'rsi) (emit-pop buf 'rdi) (emit-pop buf 'rax)))

(defun emit-mcgc-validate-or-jump (buf addr-reg reject-label)
  "MCGC stage-3 scan_word gate.  ADDR-REG holds a RAW (tag-stripped)
   from-space address that passed the from-space bounds check.  If the
   object-start bitmap bit for that address is CLEAR (i.e. the address is
   not a recorded object start — a conservative false positive or an
   interior pointer), jump to REJECT-LABEL.  Otherwise fall through.

   ADDR-REG must be RAX (the value scan_word already holds there).  Uses
   RDX and R8 as temps (saved/restored); preserves RAX/RBX/RCX/RSI/R13.

   granule = (addr - page_base) >> 4 ; CF = BT [bitmap_base], granule."
  (unless (eq addr-reg 'rax)
    (error "emit-mcgc-validate-or-jump: ADDR-REG must be RAX"))
  (emit-push buf 'rdx)
  (emit-push buf 'r8)
  (emit-mov-reg-reg buf 'rdx 'rax)
  (emit-bytes buf #x48 #x2B #x14 #x25)              ; sub rdx, [abs32] (page_base)
  (emit-u32 buf +mcgc-cfg-page-base-addr+)
  (emit-shr-reg-imm buf 'rdx 4)                     ; rdx = granule index
  (emit-bytes buf #x4C #x8B #x04 #x25)              ; mov r8, [abs32] (bitmap_base)
  (emit-u32 buf +mcgc-cfg-bitmap-addr+)
  (emit-bytes buf #x49 #x0F #xA3 #x10)              ; bt [r8], rdx  (CF=bit)
  (emit-pop buf 'r8)
  (emit-pop buf 'rdx)
  (emit-jcc buf :nc reject-label))                  ; bit clear → reject

(defun emit-x64-bts-qword (buf base idx tmp)
  "Set bit IDX counting from address BASE -- what BTS [BASE], IDX does -- as a
   load, a register BTS and a store of the qword that holds the bit.  The
   64-bit memory form with a register bit offset reads and writes that same
   qword, but as microcode, about ten uops: on the cons-kind bit alone, set on
   every cons, it was 1.3% of cortez's boot of TI Explorer.  Neither form is
   atomic.  Clobbers BASE, IDX and TMP; all three must be distinct."
  (emit-mov-reg-reg buf tmp idx)
  (emit-shr-reg-imm buf tmp 6)                      ; qword index
  (emit-byte buf (logior #x48 (if (reg-extended-p base) #x05 0) (if (reg-extended-p tmp) #x02 0)))
  (emit-bytes buf #x8D (logior #x04 (ash (logand (reg-code base) 7) 3))   ; lea base, [base+tmp*8]
              (logior #xC0 (ash (logand (reg-code tmp) 7) 3) (logand (reg-code base) 7)))
  ;; a register BTS takes the bit number modulo 64 by itself
  (emit-mov-reg-mem buf tmp base 0)                 ; tmp = [base]
  (emit-byte buf (logior #x48 (if (reg-extended-p idx) #x04 0) (if (reg-extended-p tmp) #x01 0)))
  (emit-bytes buf #x0F #xAB (logior #xC0 (ash (logand (reg-code idx) 7) 3) (logand (reg-code tmp) 7)))  ; bts tmp, idx
  (emit-mov-mem-reg buf base tmp 0))                ; [base] = tmp

(defun emit-mcgc-set-copy-bit (buf addr-reg)
  "MCGC stage-3: set the object-start bitmap bit for a survivor COPIED to
   to-space, whose RAW start address is in ADDR-REG (must not be one of
   the temps RAX/RDX/R8 — copy_object passes R13's old value via a
   caller-chosen reg).  Saves/restores RAX, RDX, R8."
  (when (member addr-reg '(rax rdx r8))
    (error "emit-mcgc-set-copy-bit: ADDR-REG must not be RAX/RDX/R8"))
  (emit-push buf 'rax)
  (emit-push buf 'rdx)
  (emit-push buf 'r8)
  (emit-mov-reg-reg buf 'rdx addr-reg)
  (emit-bytes buf #x48 #x2B #x14 #x25)              ; sub rdx, [abs32] (page_base)
  (emit-u32 buf +mcgc-cfg-page-base-addr+)
  (emit-shr-reg-imm buf 'rdx 4)                     ; granule
  (emit-bytes buf #x4C #x8B #x04 #x25)              ; mov r8, [abs32] (bitmap_base)
  (emit-u32 buf +mcgc-cfg-bitmap-addr+)
  (emit-x64-bts-qword buf 'r8 'rdx 'rax)            ; bts [r8], rdx
  (emit-pop buf 'r8)
  (emit-pop buf 'rdx)
  (emit-pop buf 'rax))

(defun emit-mcgc-cons-bit-subroutine (buf label)
  "Emit (once) the shared out-of-line CONS-KIND-bit setter.
   Input: R12 = raw cons base (exactly what the cons alloc sites hold).
   Sets the cons-kind bit for that granule; PRESERVES ALL registers (uses
   RAX/RCX/RDX internally, saved/restored) and does NOT modify R12.  Cons
   alloc sites CALL this (5 bytes) instead of inlining ~40 bytes each."
  (emit-label buf label)
  (emit-push buf 'rax)
  (emit-push buf 'rcx)
  (emit-push buf 'rdx)
  (emit-mov-reg-reg buf 'rax 'r12)
  (emit-bytes buf #x48 #x2B #x04 #x25)          ; sub rax, [page_base]
  (emit-u32 buf +mcgc-cfg-page-base-addr+)
  (emit-shr-reg-imm buf 'rax 4)                 ; granule
  (emit-bytes buf #x48 #x8B #x0C #x25)          ; mov rcx, [bitmap_base]
  (emit-u32 buf +mcgc-cfg-bitmap-addr+)
  (emit-x64-add-kind-delta buf 'rcx)            ; add rcx, [kind delta]
  (emit-x64-bts-qword buf 'rcx 'rax 'rdx)       ; bts [rcx], rax
  (emit-pop buf 'rdx)
  (emit-pop buf 'rcx)
  (emit-pop buf 'rax)
  (emit-ret buf))

(defun emit-mcgc-call-cons-bit (buf)
  "At a CONS alloc site (R12 = cons base), CALL the shared cons-kind-bit
   subroutine (emit-mcgc-cons-bit-subroutine) to mark the granule as a cons
   start.  Out-of-line keeps the per-cons cost to one 5-byte CALL.  No-op
   unless (mcgc-kind-bitmap-on-p) (so non-Linux-x64 / GC-less builds stay
   byte-identical)."
  (when (mcgc-kind-bitmap-on-p)
    (emit-call buf (mcgc-cons-bit-label))))

(defun emit-mcgc-set-cons-bit-copy (buf addr-reg)
  "Set the CONS-KIND bitmap bit for a CONS survivor COPIED to to-space
   (RAW dest start in ADDR-REG, e.g. R13).  Mirrors emit-mcgc-set-copy-bit
   (saves RAX/RDX/R8, preserves RCX=from_end and the other GC live regs);
   ADDR-REG must not be RAX/RDX/R8.  No-op unless (mcgc-kind-bitmap-on-p)."
  (when (mcgc-kind-bitmap-on-p)
    (when (member addr-reg '(rax rdx r8))
      (error "emit-mcgc-set-cons-bit-copy: ADDR-REG must not be RAX/RDX/R8"))
    (emit-push buf 'rax)
    (emit-push buf 'rdx)
    (emit-push buf 'r8)
    (emit-mov-reg-reg buf 'rdx addr-reg)
    (emit-bytes buf #x48 #x2B #x14 #x25)          ; sub rdx, [page_base]
    (emit-u32 buf +mcgc-cfg-page-base-addr+)
    (emit-shr-reg-imm buf 'rdx 4)                 ; granule
    (emit-bytes buf #x4C #x8B #x04 #x25)          ; mov r8, [bitmap_base]
    (emit-u32 buf +mcgc-cfg-bitmap-addr+)
    (emit-x64-add-kind-delta buf 'r8)             ; add r8, [kind delta]
    (emit-x64-bts-qword buf 'r8 'rdx 'rax)        ; bts [r8], rdx
    (emit-pop buf 'r8)
    (emit-pop buf 'rdx)
    (emit-pop buf 'rax)))

(defun emit-mcgc-cons-kind-or-jump (buf addr-reg want-cons reject-label)
  "scan_word kind cross-check.  ADDR-REG (must be RAX) = a RAW from-space
   address already validated as a recorded object start.  Reads the CONS-
   KIND bit for that granule and rejects a TAG/KIND mismatch:
     WANT-CONS = T   (caller saw a cons-tagged candidate): reject (jump
                      REJECT-LABEL) if the bit is CLEAR — the start is an
                      OBJECT, so the cons tag is a conservative false
                      positive (the symbol_base|1 truncation bug).
     WANT-CONS = NIL (caller saw an object-tagged candidate): reject if the
                      bit is SET — the start is a CONS, so the object tag is
                      a false positive (the symmetric case).
   Uses RDX and R8 as temps (saved/restored); preserves RAX/RBX/RCX/RSI/R13.
   Kind bitmap base = [bitmap_base] + *mcgc-kindbitmap-delta*."
  (unless (eq addr-reg 'rax)
    (error "emit-mcgc-cons-kind-or-jump: ADDR-REG must be RAX"))
  (emit-push buf 'rdx)
  (emit-push buf 'r8)
  (emit-mov-reg-reg buf 'rdx 'rax)
  (emit-bytes buf #x48 #x2B #x14 #x25)              ; sub rdx, [page_base]
  (emit-u32 buf +mcgc-cfg-page-base-addr+)
  (emit-shr-reg-imm buf 'rdx 4)                     ; granule
  (emit-bytes buf #x4C #x8B #x04 #x25)              ; mov r8, [bitmap_base]
  (emit-u32 buf +mcgc-cfg-bitmap-addr+)
  (emit-x64-add-kind-delta buf 'r8)                 ; add r8, [kind delta]
  (emit-bytes buf #x49 #x0F #xA3 #x10)              ; bt [r8], rdx  (CF = cons-kind bit)
  (emit-pop buf 'r8)
  (emit-pop buf 'rdx)
  (if want-cons
      (emit-jcc buf :nc reject-label)               ; cons tag but bit clear (object) → reject
      (emit-jcc buf :c reject-label)))              ; object tag but bit set (cons) → reject

(defvar *x64-gc-region-percpu* nil
  "STAGE 3: where the ACTIVE-REGION WORD lives, for the NATIVE collector.

   NIL (the default, and what every image built so far gets) — it is the single
   word at +GC-REGION-ADDR+, and EMIT-LOAD-GC-REGION emits exactly the
   `mov reg,[abs32]' it has emitted since stage 1: same instruction, same
   bytes, no extra memory reference.

   T — it is this CPU's entry of the per-CPU array based at +GC-REGION-ADDR+,
   reached through the GS segment's :CPU-ID slot (+GC-PERCPU-CPU-ID-OFF+).
   That is THREE instructions and one extra load, and it is OFF by default for
   a reason that is not taste: on hosted Linux the GS base is 0, so `GS:[16]'
   reads absolute address 16 and takes SIGSEGV.  Turning this on is only
   correct on a target that has actually installed a per-CPU block, and it must
   be turned on together with mvm/gc.lisp's gate word +GC-REGION-PERCPU-ADDR+
   so the Lisp and native sides read the SAME cell.

   :RUNTIME — emit BOTH forms and branch between them on the gate word itself,
   which is exactly what mvm/gc.lisp's %GC-REGION-CELL already does in Lisp.
   THIS IS WHAT A HOSTED IMAGE NEEDS, and T is not.  ./modus is one binary that
   has to serve two populations: ordinary single-threaded runs, where the GS
   base is 0 and an unguarded `GS:[16]' is a SIGSEGV on the first collection,
   and threaded runs, where every thread has installed a per-CPU block and the
   collector MUST read this thread's cell.  A build-time T would make the first
   population crash; :RUNTIME lets the same image be both, with the mode word as
   the single switch that flips the Lisp side and the native side together.

   The cost is one compare and one branch, and it is paid THREE TIMES PER
   COLLECTION — the only callers are inside the GC trampoline (region base at
   entry, again for the Cheney scan, again for the semispace swap), never in an
   allocation fast path.")

(defun emit-load-gc-region (buf reg)
  "REG := the base address of the ACTIVE region's GC control block.

   The metadata this collector runs on is PER-REGION (mvm/compiler.lisp's
   +GC-OFF-*+ block): from/to semispaces, semispace size, root-stack base and
   collection count are eight OFFSETS into a 64-byte block, and which block is
   live is the word at +GC-REGION-ADDR+ — one word, or (stage 3, and only when
   *X64-GC-REGION-PERCPU* is on) this CPU's entry of the array based there.

   ZERO MEANS REGION 0.  Nothing writes that word until something creates a
   second region, so on Linux the ELF BSS zero-fill and on bare metal the
   unwritten-metadata-reads-as-zero assumption this tree already relies on both
   answer `region 0' — whose block is the historic one at +GC-REGION-0-BASE+.
   That is why stage 1 needed no boot-descriptor edit on any of the four
   targets, three of which cannot be booted where this was written."
  (flet ((emit-percpu-form ()
           ;; PER-CPU: reg = cpu_id (TAGGED, i.e. 2*id) -> 8*id -> [reg + table].
           ;; The table is +GC-REGION-MAX-CPUS+ entries based at
           ;; +GC-REGION-ADDR+, so entry 0 IS the historic word at the historic
           ;; address.
           (when (or (= (logand (reg-code reg) 7) 4)
                     (= (logand (reg-code reg) 7) 5))
             (error "emit-load-gc-region: the per-CPU form indexes off REG, so ~
                     REG's low three bits must not be 4 (SIB escape) or 5 ~
                     (RIP/disp32 escape); got ~S" reg))
           ;; MOV reg, GS:[cpu_id]          65 REX.W 8B /r SIB=25 disp32
           (emit-gs-prefix buf)
           (emit-byte buf (logior #x48 (if (reg-extended-p reg) #x04 0)))
           (emit-byte buf #x8B)
           (emit-byte buf (logior #x04 (ash (logand (reg-code reg) 7) 3)))
           (emit-byte buf #x25)
           (emit-u32 buf modus.mvm::+gc-percpu-cpu-id-off+)
           ;; SHL reg, 2                    2*id -> 8*id
           (emit-shl-reg-imm buf reg 2)
           ;; MOV reg, [reg + table]        REX.W 8B /r mod=10 disp32
           (emit-byte buf (logior #x48 (if (reg-extended-p reg) #x05 0)))
           (emit-byte buf #x8B)
           (emit-byte buf (logior #x80
                                  (ash (logand (reg-code reg) 7) 3)
                                  (logand (reg-code reg) 7)))
           (emit-u32 buf modus.mvm::+gc-region-addr+)))
    (cond
      ((eq *x64-gc-region-percpu* :runtime)
       ;; BOTH FORMS, selected by the SAME gate word mvm/gc.lisp's
       ;; %GC-REGION-CELL branches on — so the collector and the mutator cannot
       ;; end up reading different cells, whatever the mode is.  See the defvar
       ;; for why a hosted image needs this rather than a build-time T.
       (let ((percpu (make-label))
             (joined (make-label)))
         ;; CMP dword [+GC-REGION-PERCPU-ADDR+], 0   83 3C 25 disp32 imm8
         (emit-bytes buf #x83 #x3C #x25)
         (emit-u32 buf modus.mvm::+gc-region-percpu-addr+)
         (emit-byte buf #x00)
         (emit-jcc buf :ne percpu)
         (emit-mov-reg-abs buf reg modus.mvm::+gc-region-addr+)
         (emit-jmp buf joined)
         (emit-label buf percpu)
         (emit-percpu-form)
         (emit-label buf joined)))
      (*x64-gc-region-percpu* (emit-percpu-form))
      (t (emit-mov-reg-abs buf reg modus.mvm::+gc-region-addr+))))
  (let ((have-region (make-label)))
    (emit-cmp-reg-imm buf reg 0)
    (emit-jcc buf :ne have-region)
    (emit-mov-reg-imm buf reg modus.mvm::+gc-region-0-base+)
    (emit-label buf have-region)))

;;; ============================================================
;;; STOP-THE-WORLD FOR REGION 0 (x86-64)
;;; ============================================================
;;;
;;; The x86-64 half of translate-aarch64's STOP-THE-WORLD FOR REGION 0, which
;;; has the design and the reasons; docs/macos-hosting.md, "Stop the world".
;;; Same table, records, token and stop flag.  The differences are x86-64's:
;;;   - region metadata is RAW here (aarch64 stores it <<1);
;;;   - the other threads' regions and the lock arena are walked with the
;;;     Cheney scan's own flat walk (EMIT-X64-FLAT-WALK), not object by object;
;;;   - a clamped thread cannot say how much it wanted (the no-size gc-check
;;;     runs before a CONS with the car live in RAX, so nothing can be put
;;;     there).  So after parking, the trampoline puts the real limit back and
;;;     RETURNS TO THE CHECK: every gc-check form ends `cmp <r>, r14 ; jl ;
;;;     call', 14 bytes, and re-running the compare against the real limit is
;;;     the caller asking again.  The bytes are checked first; anything else
;;;     simply collects.
;;; The collector keeps its state in a frame below RBP (the register save):
;;;   [rbp-8] table  [rbp-16] token  [rbp-24] 1 = a STW collection
;;;   [rbp-32] loop index  [rbp-40] window base  [rbp-48] this thread's record

(defvar *x64-stw* nil
  "Emit stop-the-world for region-0 collections: the trampoline's handshake
   and extra roots, the loop back-edge poll, and the safe-region traps.
   Hosted threaded images only (build-generic-cli.lisp and the CLI JIT's
   co-init set it).")

;;; (THE FAULT RECORD IS PER THREAD, at +FAULT-REC-CODE-ADDR+: after *X64-STW*.)
(defun x64-fault-rec-p ()
  "The fault record is per thread (THE FAULT RECORD IS PER THREAD)."
  (and *x64-linux-mode* *x64-tls-window* *x64-stw*))

;;; A FAULT INSIDE A COLLECTION STOPS THE PROCESS.  While a thread runs the
;;; collector the heap is half-copied -- objects forwarded, roots partly
;;; updated, the allocation pointer in to-space -- and for a region-0
;;; collection every other thread is parked on it.  A fault there (a stack
;;; overflow in the trampoline's own frames, a wild pointer the scan follows)
;;; that the stub recovered into the nearest HANDLER-CASE would run Lisp on
;;; that heap.  So the trampoline marks the thread's window word +0x5628 from
;;; after its park handshake to its restore, and the stub, seeing it, writes a
;;; line and stops (+FAULT-IN-GC-EXIT-CODE+).  Per thread, so it covers a
;;; worker collecting its OWN region as well as region 0: the check it
;;; replaces tested the stop flag and owner word of the dormant
;;; operandi-on-modus protocol (X64-STW-P), which is never emitted, so it
;;; covered neither.  +0x5630 is a test-only knob: non-zero makes this
;;; thread's next collection read address 8 (test/fault-in-gc.lisp).
;;; (+FAULT-REC-GC-ADDR+ and its kin: before TRANSLATE-INSTRUCTION, which
;;; uses them -- build-checks CHECK K.)

(defun emit-fault-report (buf where suffix exit-code)
  "Write one line about THIS thread's recorded fault (+FAULT-REC-CODE-ADDR+
   and on, which must be complete) to stderr and exit_group(EXIT-CODE):
     modus: <what> WHERE on <the main thread | worker N> (tid T):
            address #x.., pc #x..; SUFFIX
   From the fault stub, on the thread's alternate stack, which holds the line.
   Clobbers everything: it never returns."
  (flet ((lit (text)
           ;; rsi := the bytes (CALL over them), copy to [rdi].
           (let ((after (make-label)) (bytes (map 'list #'char-code text)))
             (emit-call buf after)
             (dolist (b bytes) (emit-byte buf b))
             (emit-label buf after)
             (emit-bytes buf #x5E)                                ; pop rsi
             (emit-bytes buf #xB9) (emit-u32 buf (length bytes))  ; mov ecx, len
             (emit-bytes buf #xF3 #xA4)))                         ; rep movsb
         (dec ()
           ;; RAX in decimal at [rdi]: digits backwards from r8+500.
           (let ((top (make-label)))
             (emit-bytes buf #x4D #x8D #x90) (emit-u32 buf 500)   ; lea r10, [r8+500]
             (emit-bytes buf #x4D #x89 #xD3)                      ; mov r11, r10
             (emit-bytes buf #xB9 #x0A #x00 #x00 #x00)            ; mov ecx, 10
             (emit-label buf top)
             (emit-bytes buf #x31 #xD2)                           ; xor edx, edx
             (emit-bytes buf #x48 #xF7 #xF1)                      ; div rcx
             (emit-bytes buf #x80 #xC2 #x30)                      ; add dl, '0'
             (emit-bytes buf #x49 #xFF #xCA)                      ; dec r10
             (emit-bytes buf #x41 #x88 #x12)                      ; mov [r10], dl
             (emit-bytes buf #x48 #x85 #xC0)                      ; test rax, rax
             (emit-jcc buf :ne top)
             (emit-bytes buf #x4C #x89 #xD6)                      ; mov rsi, r10
             (emit-bytes buf #x4C #x89 #xD9)                      ; mov rcx, r11
             (emit-bytes buf #x4C #x29 #xD1)                      ; sub rcx, r10
             (emit-bytes buf #xF3 #xA4)))                         ; rep movsb
         (hex ()
           ;; RAX in hex, no leading zeros, at [rdi].
           (let ((top (make-label)) (emit (make-label)) (next (make-label))
                 (digit (make-label)) (store (make-label)))
             (emit-bytes buf #xC6 #x07 #x23 #xC6 #x47 #x01 #x78)  ; "#x"
             (emit-bytes buf #x48 #x83 #xC7 #x02)                 ; add rdi, 2
             (emit-bytes buf #x49 #x89 #xC3)                      ; mov r11, rax
             (emit-bytes buf #xB9 #x3C #x00 #x00 #x00)            ; mov ecx, 60
             (emit-bytes buf #x45 #x31 #xD2)                      ; xor r10d, r10d
             (emit-label buf top)
             (emit-bytes buf #x4C #x89 #xD8)                      ; mov rax, r11
             (emit-bytes buf #x48 #xD3 #xE8)                      ; shr rax, cl
             (emit-bytes buf #x83 #xE0 #x0F)                      ; and eax, 15
             (emit-bytes buf #x45 #x85 #xD2) (emit-jcc buf :ne emit) ; started?
             (emit-bytes buf #x85 #xC0) (emit-jcc buf :ne emit)      ; non-zero?
             (emit-bytes buf #x85 #xC9) (emit-jcc buf :ne next)      ; last digit?
             (emit-label buf emit)
             (emit-bytes buf #x41 #xBA #x01 #x00 #x00 #x00)       ; mov r10d, 1
             (emit-bytes buf #x83 #xF8 #x0A) (emit-jcc buf :b digit)
             (emit-bytes buf #x83 #xC0 #x37) (emit-jmp buf store) ; 'A'-10
             (emit-label buf digit)
             (emit-bytes buf #x83 #xC0 #x30)                      ; '0'
             (emit-label buf store)
             (emit-bytes buf #x88 #x07)                           ; mov [rdi], al
             (emit-bytes buf #x48 #xFF #xC7)                      ; inc rdi
             (emit-label buf next)
             (emit-bytes buf #x83 #xE9 #x04)                      ; sub ecx, 4
             (emit-jcc buf :ns top))))
    (emit-bytes buf #x48 #x81 #xEC) (emit-u32 buf 512)           ; sub rsp, 512
    (emit-bytes buf #x48 #x83 #xE4 #xF0)                         ; and rsp, -16
    (emit-bytes buf #x49 #x89 #xE0)                              ; mov r8, rsp
    (emit-bytes buf #x4C #x89 #xC7)                              ; mov rdi, r8
    (lit (format nil "~%modus: "))
    (let ((done (make-label)))
      (dolist (k '((#x0B0B . "stack exhausted (the control stack overflowed)")
                   (#x0F0F . "handler-frame stack exhausted")
                   (11 . "memory fault (SIGSEGV)")
                   (7 . "bus error (SIGBUS)")
                   (8 . "arithmetic fault (SIGFPE)")
                   (4 . "illegal instruction (SIGILL)")))
        (let ((next (make-label)))
          (emit-fs-prefix buf) (emit-bytes buf #x81 #x3C #x25) (emit-u32 buf +fault-rec-code-addr+) (emit-u32 buf (car k))
          (emit-jcc buf :ne next)                                ; cmp dword fs:[code], k
          (lit (cdr k))
          (emit-jmp buf done)
          (emit-label buf next)))
      (lit "hardware fault (signal ")
      (emit-fs-prefix buf) (emit-bytes buf #x8B #x04 #x25) (emit-u32 buf +fault-rec-code-addr+) ; mov eax, fs:[code]
      (dec)
      (lit ")")
      (emit-label buf done))
    (lit (format nil " ~A on " where))
    ;; Which thread: self base 0 is main; else the slot whose window block it
    ;; is (net/hosted-sync %THR-TLS-BLOCK: page + 0x94000 + slot*0x8000).
    (let ((worker (make-label)) (anon (make-label)) (thr-done (make-label)))
      (emit-fs-prefix buf) (emit-bytes buf #x48 #x8B #x04 #x25) (emit-u32 buf #x10000C30) ; mov rax, fs:[self]
      (emit-bytes buf #x48 #x85 #xC0) (emit-jcc buf :ne worker)
      (lit "the main thread")
      (emit-jmp buf thr-done)
      (emit-label buf worker)
      (emit-bytes buf #x48 #x05) (emit-u32 buf #x10000000)       ; add rax, 0x10000000
      (emit-bytes buf #x48 #x8B #x0C #x25) (emit-u32 buf #x10000DA8) ; mov rcx, [thread page]
      (emit-bytes buf #x48 #x81 #xC1) (emit-u32 buf #x94000)     ; add rcx, 0x94000
      (emit-bytes buf #x48 #x29 #xC8)                            ; sub rax, rcx
      (emit-jcc buf :b anon)
      (emit-bytes buf #x48 #xC1 #xE8 #x0F)                       ; shr rax, 15
      (emit-bytes buf #x48 #x83 #xF8 #x10) (emit-jcc buf :ae anon)
      (emit-bytes buf #x50)                                      ; push rax
      (lit "worker ")
      (emit-bytes buf #x58)                                      ; pop rax
      (dec)
      (emit-jmp buf thr-done)
      (emit-label buf anon)
      (lit "a worker thread")
      (emit-label buf thr-done))
    (lit " (tid ")
    (emit-bytes buf #xB8 #xBA #x00 #x00 #x00)                    ; mov eax, 186 (gettid)
    (emit-x64-syscall buf)
    (dec)
    (lit "): address ")
    (emit-fs-prefix buf) (emit-bytes buf #x48 #x8B #x04 #x25) (emit-u32 buf +fault-rec-addr-addr+)
    (hex)
    (lit ", pc ")
    (emit-fs-prefix buf) (emit-bytes buf #x48 #x8B #x04 #x25) (emit-u32 buf +fault-rec-pc-addr+)
    (hex)
    (lit (format nil "; ~A~%" suffix))
    (emit-bytes buf #x48 #x89 #xFA)                              ; mov rdx, rdi
    (emit-bytes buf #x4C #x29 #xC2)                              ; sub rdx, r8
    (emit-bytes buf #x4C #x89 #xC6)                              ; mov rsi, r8
    (emit-bytes buf #xBF #x02 #x00 #x00 #x00)                    ; mov edi, 2
    (emit-bytes buf #xB8 #x01 #x00 #x00 #x00)                    ; mov eax, 1 (write)
    (emit-x64-syscall buf)
    (emit-bytes buf #xBF) (emit-u32 buf exit-code)               ; mov edi, code
    (emit-bytes buf #xB8 #xE7 #x00 #x00 #x00)                    ; mov eax, 231 (exit_group)
    (emit-x64-syscall buf)))

(defun emit-diag-store (buf addr)
  "mov [ADDR], rax -- one of the #x0520 stub's absolute FRAGILITY DIAG words
   (0x10000C38..C58).  Every faulting thread writes the same words, so in a
   threaded image (X64-FAULT-REC-P) they are skipped unless the
   MODUS_FAULT_DUMP build wants them: the per-thread record holds the fault
   address and PC there, and nothing else reads these."
  (when (or (not (x64-fault-rec-p)) *x64-fault-dump*)
    (emit-bytes buf #x48 #x89 #x04 #x25)
    (emit-u32 buf addr)))

(defun emit-fault-code-imm (buf code)
  "Record CODE as this thread's pending fault: the per-thread word in a
   threaded hosted image, 0x10000CB0 elsewhere."
  (if (x64-fault-rec-p)
      (progn
        (emit-fs-prefix buf) (emit-bytes buf #xC7 #x04 #x25) (emit-u32 buf +fault-rec-code-addr+) (emit-u32 buf code)
        (emit-fs-prefix buf) (emit-bytes buf #xC7 #x04 #x25) (emit-u32 buf (+ +fault-rec-code-addr+ 4)) (emit-u32 buf 0))
      (progn
        (emit-bytes buf #xC7 #x04 #x25) (emit-u32 buf #x10000CB0) (emit-u32 buf code))))

(defconstant +x64-stw-flag-addr+ #x10000FC8)
(defconstant +x64-stw-frame+ 64)

;;; PREEMPTION ON BARE METAL (docs/x64-bare-threads.md, phase 1).  A thread's time
;;; slice is a TSC deadline in its per-CPU block; the threads layer's timer ISR
;;; (vessel net/bare-threads-x64.lisp) sets the PREEMPT word when the running
;;; thread's deadline has passed.  A loop back-edge then clamps R14 as it does for
;;; a stop-the-world request (EMIT-X64-STW-CLAMP), and the next allocation enters
;;; the collector's entry, where every register is saved: there the entry calls the
;;; routine whose address is in the PREEMPT STUB word, which switches to the
;;; scheduler and back.  Never from inside the interrupt.
(defconstant +x64-preempt-addr+ #x10000D40
  "ABSOLUTE word (bare x64 with threads): non-zero when the running thread's time
   slice is over.  Set by the timer ISR, cleared by the collector entry.")
(defconstant +x64-preempt-stub-addr+ #x10000D48
  "ABSOLUTE word (bare x64 with threads): the raw address of the preempt routine,
   0 until the threads layer installs it.")

(defun x64-bare-stw-p ()
  "Stop-the-world on BARE METAL (MODUS_X64_THREADS): its waits spin and its
   back-edges also poll the preempt word."
  (and *x64-stw* (not *x64-linux-mode*)))

(defun x64-stw-poll (buf hit skip)
  "The back-edge poll: jump to HIT when a collection has the world stopped or (bare
   metal) the running thread's slice is over, else to SKIP."
  (x64-stw-flag-test buf)
  (emit-jcc buf :ne hit)
  (when (x64-bare-stw-p)
    (emit-bytes buf #x48 #x83 #x3C #x25)                    ; cmp qword [preempt], 0
    (emit-u32 buf +x64-preempt-addr+)
    (emit-byte buf 0)
    (emit-jcc buf :ne hit))
  (emit-jmp buf skip))

(defun x64-stw-rm (buf opcodes regfield base off &key (imm8 nil) (imm32 nil))
  "REX.W <OPCODES> with ModRM reg=REGFIELD (0-15), r/m = [BASE + OFF]."
  (let* ((bc (reg-code base)) (bx (reg-extended-p base))
         (rx (>= regfield 8)))
    (emit-byte buf (logior #x48 (if rx #x04 0) (if bx #x01 0)))
    (dolist (o opcodes) (emit-byte buf o))
    (let ((mod (cond ((and (zerop off) (/= bc 5)) 0)
                     ((<= -128 off 127) 1)
                     (t 2))))
      (emit-byte buf (logior (ash mod 6) (ash (logand regfield 7) 3) bc))
      (when (= bc 4) (emit-byte buf #x24))
      (case mod (1 (emit-byte buf (logand off #xFF))) (2 (emit-s32 buf off))))
    (when imm8 (emit-byte buf (logand imm8 #xFF)))
    (when imm32 (emit-s32 buf imm32))))

(defun x64-stw-store-imm (buf base off imm)
  "mov qword [BASE+OFF], imm32"
  (x64-stw-rm buf '(#xC7) 0 base off :imm32 imm))

(defun x64-stw-cmp-imm (buf base off imm)
  "cmp qword [BASE+OFF], imm8"
  (x64-stw-rm buf '(#x83) 7 base off :imm8 imm))

(defun x64-stw-flag-test (buf)
  "cmp qword [flag], 0"
  (emit-bytes buf #x48 #x83 #x3C #x25)
  (emit-u32 buf +x64-stw-flag-addr+)
  (emit-byte buf 0))

(defun x64-stw-mfence (buf) (emit-bytes buf #x0F #xAE #xF0))


;;; THE WAITS SLEEP.  Both stop-the-world waits -- the collector waiting for
;;; every running thread to stop, and a stopped thread waiting for the
;;; collection to end -- were sched_yield loops: every waiting thread kept a
;;; core busy in system time for the whole collection, and on a loaded box
;;; the spinners took the CPU from the collector and from the very threads it
;;; was waiting for (test/stw-futex-wait.lisp: 6 workers, 300 collections,
;;; 134 s of system time in 48 s).  Both now FUTEX_WAIT (private), on two
;;; words, each with a "somebody may be asleep" word beside it so that the
;;; signalling side issues a wake only when one is needed:
;;;   - the COLLECTOR sleeps on table +0xC0 (CSLEEP), which it sets to 1, then
;;;     re-reads the record it waits for (Dekker against the thread's state
;;;     store), then FUTEX_WAITs while CSLEEP still reads 1.  A thread that
;;;     leaves RUNNING (park, a safe region, exit) with the flag held swaps
;;;     CSLEEP to 0 and, if it was 1, FUTEX_WAKEs it.
;;;   - a WAITER counts itself in table +0xC8 (RSLEEP, the waiters in the
;;;     loop: LOCK INC on the way in, LOCK DEC on the way out), re-reads the
;;;     stop flag, and FUTEX_WAITs on the flag word itself (its low 32 bits:
;;;     the token) while it still holds that token.  The collector clears the
;;;     flag, fences, and wakes every waiter if RSLEEP is not 0.  A COUNT and
;;;     not a flag the release clears: main collects back to back with one
;;;     token, so a waiter can read T, miss that release, and sleep on the
;;;     NEXT collection's T -- it is parked, so that is fine, but only if the
;;;     next release still knows it is there (measured: 1 lost wake in 1900
;;;     sleeps on the Pi 5 with a cleared flag).
;;; Every wait also has a TIMEOUT (+STW-COLLECTOR-TIMEOUT-NS+ /
;;; +STW-WAITER-TIMEOUT-NS+) and re-checks its condition when it returns: a
;;; safety net, never the mechanism.  Table +0xD0 counts the collector's
;;; sleeps and +0xD8 those that timed out with the thread ALREADY STOPPED;
;;; +0xE0 the waiters' sleeps and +0xE8 those that timed out with the flag
;;; ALREADY CLEAR (%STW-WAIT-STATS).  Those two are lost wakes and should
;;; read 0: a timeout while the collection is still running, or the thread
;;; still in a long loop that parks only at its next allocation, is not one.
;;; The table is MAP_ANONYMOUS, so all six words start at 0.
(defconstant +stw-csleep-off+ #xC0)
(defconstant +stw-rsleep-off+ #xC8)
(defconstant +stw-csleeps-off+ #xD0)
(defconstant +stw-ctimeouts-off+ #xD8)
(defconstant +stw-wsleeps-off+ #xE0)
(defconstant +stw-wtimeouts-off+ #xE8)
(defconstant +stw-collector-timeout-ns+ 10000000)
(defconstant +stw-waiter-timeout-ns+ 20000000)

(defun x64-stw-table-rax (buf)
  "RAX = the thread table (stop-the-world is known to be armed)."
  (emit-mov-reg-abs buf 'rax #x10000DA8)
  (emit-add-reg-imm buf 'rax #x13000))

(defun x64-stw-lock-inc (buf base off)
  "lock inc qword [BASE+OFF]"
  (emit-byte buf #xF0)
  (x64-stw-rm buf '(#xFF) 0 base off))

(defun x64-stw-futex (buf op timeout-ns)
  "futex(RDI, OP, EDX, TIMEOUT-NS ? {0, TIMEOUT-NS} : NULL).  RDI and EDX are
   the caller's.  Result in RAX.  Clobbers RAX RCX RSI R10 R11.
   BARE METAL (no kernel to sleep in): a PAUSE and RAX = 0, i.e. a wait that
   returned at once.  Every caller re-tests its condition and waits again, so
   the waits become spins and the wakes cost nothing (docs/x64-bare-threads.md)."
  (unless *x64-linux-mode*
    (emit-bytes buf #xF3 #x90)                              ; pause
    (emit-bytes buf #x31 #xC0)                              ; xor eax, eax
    (return-from x64-stw-futex nil))
  (when timeout-ns
    (emit-byte buf #x68) (emit-u32 buf timeout-ns)          ; push tv_nsec
    (emit-bytes buf #x6A #x00)                              ; push 0 (tv_sec)
    (emit-bytes buf #x49 #x89 #xE2))                        ; mov r10, rsp
  (unless timeout-ns
    (emit-bytes buf #x45 #x31 #xD2))                        ; xor r10d, r10d
  (emit-bytes buf #xBE) (emit-u32 buf op)                   ; mov esi, op
  (emit-bytes buf #xB8 #xCA #x00 #x00 #x00)                 ; mov eax, 202
  (emit-x64-syscall buf)                                ; syscall
  (when timeout-ns
    (emit-bytes buf #x48 #x83 #xC4 #x10)))                  ; add rsp, 16

(defun x64-stw-wake-collector (buf)
  "Right after this thread stored a state that is not RUNNING: if a
   collection holds the flag and its collector may be asleep (CSLEEP), wake
   it.  The MFENCE orders the state store before the flag load (the
   collector's side: CSLEEP := 1 by XCHG, then the state load).
   Clobbers RAX RCX RDX RSI RDI R10 R11."
  (let ((skip (make-label)))
    (x64-stw-mfence buf)
    (x64-stw-flag-test buf)
    (emit-jcc buf :e skip)
    (x64-stw-table-rax buf)
    (emit-bytes buf #x31 #xC9)                              ; xor ecx, ecx
    (x64-stw-rm buf '(#x87) 1 'rax +stw-csleep-off+)        ; xchg [rax+CSLEEP], rcx
    (emit-cmp-reg-imm buf 'rcx 0)
    (emit-jcc buf :e skip)
    (x64-stw-rm buf '(#x8D) 7 'rax +stw-csleep-off+)        ; lea rdi, [rax+CSLEEP]
    (emit-bytes buf #xBA #x01 #x00 #x00 #x00)               ; mov edx, 1
    (x64-stw-futex buf 129 nil)                             ; FUTEX_WAKE_PRIVATE, 1
    (emit-label buf skip)))

(defun x64-stw-wait-release (buf)
  "Wait, in FUTEX_WAIT on the stop flag, until the flag is clear.
   Clobbers RAX RCX RDX RSI RDI R10 R11."
  (let ((again (make-label)) (out (make-label)))
    (x64-stw-table-rax buf)
    (x64-stw-lock-inc buf 'rax +stw-rsleep-off+)            ; a waiter (a fence)
    (emit-label buf again)
    (emit-mov-reg-abs buf 'rdx +x64-stw-flag-addr+)         ; the token (low 32 bits)
    (emit-cmp-reg-imm buf 'rdx 0)
    (emit-jcc buf :e out)
    (x64-stw-table-rax buf)                                 ; RAX is the futex result after a pass
    (x64-stw-lock-inc buf 'rax +stw-wsleeps-off+)
    (emit-bytes buf #xBF) (emit-u32 buf +x64-stw-flag-addr+) ; mov edi, flag
    (x64-stw-futex buf 128 +stw-waiter-timeout-ns+)         ; FUTEX_WAIT_PRIVATE
    ;; Timed out with the flag already clear: a wake went missing.
    (emit-cmp-reg-imm buf 'rax -110)                        ; ETIMEDOUT
    (emit-jcc buf :ne again)
    (x64-stw-flag-test buf)
    (emit-jcc buf :ne again)
    (x64-stw-table-rax buf)
    (x64-stw-lock-inc buf 'rax +stw-wtimeouts-off+)
    (emit-jmp buf again)
    (emit-label buf out)
    (x64-stw-table-rax buf)
    (emit-byte buf #xF0)
    (x64-stw-rm buf '(#xFF) 1 'rax +stw-rsleep-off+)))      ; lock dec [RSLEEP]

(defun x64-stw-table (buf reg skip)
  "REG = the thread table if stop-the-world is ARMED, else jump to SKIP."
  (emit-mov-reg-abs buf reg #x10000DA8)
  (emit-cmp-reg-imm buf reg 0)
  (emit-jcc buf :e skip)
  (emit-add-reg-imm buf reg #x13000)
  (x64-stw-cmp-imm buf reg #x50 0)
  (emit-jcc buf :e skip))

(defun x64-stw-token-and-rec (buf table token rec)
  "TOKEN = 2*cpu+2, REC = this thread's record.  The CPU id is per-CPU slot
   GS:[cpu-id], tagged (2*cpu), as EMIT-LOAD-GC-REGION reads it."
  (emit-gs-prefix buf)
  (emit-byte buf (logior #x48 (if (reg-extended-p token) #x04 0)))
  (emit-byte buf #x8B)
  (emit-byte buf (logior #x04 (ash (reg-code token) 3)))
  (emit-byte buf #x25)
  (emit-u32 buf modus.mvm::+gc-percpu-cpu-id-off+)
  (emit-mov-reg-reg buf rec token)
  (emit-shl-reg-imm buf rec 6)                    ; 2*cpu*64 = cpu*0x80
  (emit-add-reg-reg buf rec table)
  (emit-add-reg-imm buf rec #x100)
  (emit-add-reg-imm buf token 2))

(defun emit-x64-stw-park (buf park)
  "The PARK subroutine: R9 = this thread's record.  Publish SP and the active
   region's frontier (R12), then PARKED; wake the collector if it sleeps;
   wait (FUTEX_WAIT, THE WAITS SLEEP) for the flag to clear; RUNNING.
   Clobbers RAX, RCX, R8, R11.  RDI RSI RDX R10, which the futex calls use,
   are saved BEFORE SP is published, so they lie inside the window the
   collector scans and come back forwarded."
  (progn
    (emit-label buf park)
    (dolist (r '(rdi rsi rdx r10)) (emit-push buf r))
    (emit-mov-mem-reg buf 'r9 'rsp #x70)
    (emit-load-gc-region buf 'r8)
    ;; Not into REGION 0's block: its collector never reads it there, and a
    ;; thread back from a syscall mid-collection parks here AFTER the world
    ;; stopped -- possibly after the collector wrote region 0's new frontier
    ;; (EMIT-X64-STW-RELEASE), which this stale R12 would overwrite.
    (let ((r0 (make-label)))
      (emit-cmp-reg-imm buf 'r8 modus.mvm::+gc-region-0-base+)
      (emit-jcc buf :e r0)
      (emit-mov-mem-reg buf 'r8 'r12 modus.mvm::+gc-off-saved-alloc+)
      (emit-label buf r0))
    ;; RUNNING, then the flag once more: another collector may have taken it
    ;; since it was seen clear, and counted this thread as parked.
    (let ((again (make-label)))
      (emit-label buf again)
      (x64-stw-store-imm buf 'r9 #x68 1)
      (x64-stw-wake-collector buf)
      (x64-stw-wait-release buf)
      (x64-stw-store-imm buf 'r9 #x68 3)
      (x64-stw-mfence buf)
      (x64-stw-flag-test buf)
      (emit-jcc buf :ne again))
    (dolist (r '(r10 rdx rsi rdi)) (emit-pop buf r))
    (emit-ret buf)))

(defun emit-x64-stw-refresh (buf changed)
  "Region 0 active and collected since this thread stopped (its collection
   count differs from the snapshot, +STW-R0-COUNT-ADDR+)?  Another thread
   collected it (the lock-arena refill, a worker's %GC-COLLECT-REGION-0):
   reload R12/R14 from region 0's block, take the count as seen, and jump to
   CHANGED.  RAX, RCX, RDX scratch (see translate-aarch64's
   EMIT-AARCH64-STW-REFRESH).

   It used to ask whether R12 lay outside [from, from+size]: right after one
   flip, but after TWO (main asleep, or waiting on the runtime lock while
   workers refill the arena) the stale R12 is inside the from-space again, and
   main went on allocating from an old frontier, OVER the objects those
   collections had copied above it.  A slot naming one then pointed into the
   middle of main's new objects, the next collection took it for no object at
   all (copy-bogus) and cleaned its card (gc-major-threads, audited after
   every major: young pointers on clean cards in 1 run in 4; a TYPE-ERROR in
   1 in 75)."
  (let ((same (make-label)))
    (emit-load-gc-region buf 'rax)
    (emit-cmp-reg-imm buf 'rax modus.mvm::+gc-region-0-base+)
    (emit-jcc buf :ne same)
    (emit-mov-reg-mem buf 'rcx 'rax modus.mvm::+gc-off-count+)
    (emit-fs-cmp-reg buf 'rcx (x64-r0-count-addr))
    (emit-jcc buf :e same)
    (emit-fs-store-reg buf (x64-r0-count-addr) 'rcx)
    (emit-mov-reg-mem buf 'r12 'rax modus.mvm::+gc-off-saved-alloc+)
    (emit-mov-reg-mem buf 'r14 'rax modus.mvm::+gc-off-saved-limit+)
    (emit-jmp buf changed)
    (emit-label buf same)))

(defun emit-x64-slice-refill (buf check skip)
  "Trampoline ENTRY, a LOCK-ARENA SLICE that is full: give it a fresh chunk of the arena.
   A slice is the one region whose from- and to-space are the same (%RT-SLICE-ENSURE), and
   collecting it is meaningless: the shared tables that hold its objects are no root of it, so the
   'collection' cleared the object-start and cons bits of live conses and freed the chunk under
   them.  The next region-0 collection then took each pointer to one for a stray word, left it
   naming the arena, and zeroed the arena.  (TI Explorer's boot under cortez: a global's cell
   lost, 'The value 0 is not of type LIST' in a listener, one boot in eight.)

   The holder of the runtime lock is the only thread in a slice, so the frontier is ours.  To
   CHECK with R10 = the old R12 when the call site is a gc-check, which compares again; any other
   caller just returns, as from a collection.  Every register it uses is on the stack."
  (when *x64-linux-mode*
    (let ((sized (make-label)) (known (make-label)) (have (make-label)) (room (make-label))
          (small (make-label)) (plain (make-label)))
      (emit-load-gc-region buf 'rax)
      (emit-mov-reg-mem buf 'rsi 'rax modus.mvm::+gc-off-from-start+)
      (emit-mov-reg-mem buf 'rcx 'rax modus.mvm::+gc-off-to-start+)
      (emit-cmp-reg-reg buf 'rsi 'rcx)
      (emit-jcc buf :ne skip)
      (emit-mov-reg-abs buf 'rdi +x64-lock-arena-words-slot+)
      (emit-test-reg-reg buf 'rdi 'rdi)
      (emit-jcc buf :e skip)
      (emit-mov-reg-mem buf 'rcx 'rdi 0)
      (emit-cmp-reg-reg buf 'rsi 'rcx)
      (emit-jcc buf :b skip)
      (emit-mov-reg-mem buf 'rcx 'rdi 16)
      (emit-cmp-reg-reg buf 'rsi 'rcx)
      (emit-jcc buf :ae skip)
      ;; RDX = the bytes wanted: `cmp rax, r14' names an end, `cmp r12, r14' does not.
      ;; R11 = 1 at a gc-check.
      (emit-mov-reg-mem buf 'r8 'rbp 96)
      (emit-mov-reg-mem buf 'r8 'r8 -14)
      (emit-shl-reg-imm buf 'r8 24)
      (emit-shr-reg-imm buf 'r8 24)
      (emit-mov-reg-imm buf 'rdx 0)
      (emit-mov-reg-imm buf 'r11 0)
      (emit-mov-reg-imm buf 'rcx #x8C0FF0394C)
      (emit-cmp-reg-reg buf 'r8 'rcx)
      (emit-jcc buf :e sized)
      (emit-mov-reg-imm buf 'rcx #x8C0FF4394D)
      (emit-cmp-reg-reg buf 'r8 'rcx)
      (emit-jcc buf :e known)
      (emit-jmp buf have)
      (emit-label buf sized)
      (emit-mov-reg-mem buf 'rdx 'rbp 88)
      (emit-sub-reg-reg buf 'rdx 'r12)
      (emit-label buf known)
      (emit-mov-reg-imm buf 'r11 1)
      (emit-label buf have)
      ;; The chunk: 1 MB, or for a big request 9/8 of it and 128 KB more -- its limit is a 16th
      ;; short of its end (%GC-GUARDED-LIMIT) -- in whole 64 KB.
      (emit-mov-reg-imm buf 'rcx #x100000)
      (emit-cmp-reg-imm buf 'rdx #xE0000)
      (emit-jcc buf :b small)
      (emit-mov-reg-reg buf 'rcx 'rdx)
      (emit-shr-reg-imm buf 'rcx 3)
      (emit-add-reg-reg buf 'rcx 'rdx)
      (emit-add-reg-imm buf 'rcx #x2FFFF)
      (emit-shr-reg-imm buf 'rcx 16)
      (emit-shl-reg-imm buf 'rcx 16)
      (emit-label buf small)
      (emit-mov-reg-mem buf 'r8 'rdi 8)            ; the arena's frontier
      (emit-mov-reg-reg buf 'r9 'r8)
      (emit-add-reg-reg buf 'r9 'rcx)
      (emit-mov-reg-mem buf 'rsi 'rdi 16)          ; and its end
      (emit-cmp-reg-reg buf 'r9 'rsi)
      (emit-jcc buf :be room)
      (emit-fatal-message buf (format nil "~%Modus: heap exhausted -- a section under the runtime lock allocated more than the lock arena holds~%")
                          137)
      (emit-label buf room)
      (emit-mov-mem-reg buf 'rdi 'r9 8)
      (emit-mov-reg-reg buf 'r10 'r12)             ; the old R12, for the saved RAX
      (emit-mov-reg-reg buf 'r12 'r8)
      (emit-mov-mem-reg buf 'rax 'r8 modus.mvm::+gc-off-from-start+)
      (emit-mov-mem-reg buf 'rax 'r8 modus.mvm::+gc-off-to-start+)
      (emit-mov-mem-reg buf 'rax 'r8 modus.mvm::+gc-off-saved-alloc+)
      (emit-mov-mem-reg buf 'rax 'rcx modus.mvm::+gc-off-space-size+)
      (emit-shr-reg-imm buf 'rcx 4)
      (emit-mov-reg-reg buf 'r14 'r9)
      (emit-sub-reg-reg buf 'r14 'rcx)
      (emit-mov-mem-reg buf 'rax 'r14 modus.mvm::+gc-off-saved-limit+)
      (emit-cmp-reg-imm buf 'r11 0)
      (emit-jcc buf :e plain)
      (emit-jmp buf check)
      (emit-label buf plain)
      (emit-mov-reg-reg buf 'rsp 'rbp)
      (dolist (r '(rbp r13 r11 r10 rdx rcx rbx r9 r8 rdi rsi rax))
        (emit-pop buf r))
      (emit-ret buf))))

(defun emit-x64-stw-entry (buf park)
  "Trampoline ENTRY, after the register save and `mov rbp, rsp'.  Parks for
   another thread's collection; then, if a back-edge poll CLAMPED R14 (0; a
   real limit never is), takes the real limit back from the region's
   saved-limit and returns to the caller's gc-check compare (see the block
   comment).  Every register it uses is on the stack."
  (when *x64-stw*
    (let ((skip (make-label)) (no-park (make-label)) (collect (make-label))
          (reloaded (make-label)) (check (make-label)) (go-on (make-label)))
      (x64-stw-table buf 'rax skip)
      (x64-stw-token-and-rec buf 'rax 'r8 'r9)
      (emit-mov-reg-abs buf 'rcx +x64-stw-flag-addr+)
      (emit-cmp-reg-imm buf 'rcx 0)
      (emit-jcc buf :e no-park)
      (emit-cmp-reg-reg buf 'rcx 'r8)
      (emit-jcc buf :e no-park)
      (emit-mov-reg-reg buf 'r10 'r12)            ; R12 before the park
      (emit-x64-r0-count-snapshot buf 'rcx)
      (emit-call buf park)
      (emit-x64-stw-refresh buf reloaded)
      (emit-label buf no-park)
      ;; BARE METAL: the slice is over (PREEMPTION ON BARE METAL).  The routine
      ;; switches this thread out and returns when it is switched back, with R12
      ;; and R14 region 0's (the other threads allocated meanwhile); on the main
      ;; thread, which is never preempted, it returns at once.  Then as a reload.
      (when (x64-bare-stw-p)
        (let ((no-pre (make-label)) (have-limit (make-label)))
          (emit-bytes buf #x48 #x83 #x3C #x25)              ; cmp qword [preempt], 0
          (emit-u32 buf +x64-preempt-addr+)
          (emit-byte buf 0)
          (emit-jcc buf :e no-pre)
          (emit-mov-abs-imm32 buf +x64-preempt-addr+ 0)
          (emit-mov-reg-abs buf 'rcx +x64-preempt-stub-addr+)
          (emit-cmp-reg-imm buf 'rcx 0)
          (emit-jcc buf :e no-pre)
          (emit-mov-reg-reg buf 'r10 'r12)                  ; R12 before the switch
          (emit-bytes buf #xFF #xD1)                        ; call rcx
          (emit-cmp-reg-imm buf 'r14 0)
          (emit-jcc buf :ne have-limit)
          (emit-load-gc-region buf 'rax)
          (emit-mov-reg-mem buf 'r14 'rax modus.mvm::+gc-off-saved-limit+)
          (emit-label buf have-limit)
          (emit-jmp buf check)
          (emit-label buf no-pre)))
      (emit-mov-reg-imm buf 'r10 0)                ; no reload
      (emit-cmp-reg-imm buf 'r14 0)
      (emit-jcc buf :ne skip)
      (emit-load-gc-region buf 'rax)
      (emit-mov-reg-mem buf 'r14 'rax modus.mvm::+gc-off-saved-limit+)
      (emit-jmp buf check)
      ;; Region 0 moved under us: R10 = the old R12, for the saved RAX below.
      (emit-label buf reloaded)
      (emit-label buf check)
      ;; No room under it — or no real limit at all: a region switch between
      ;; the clamp and here saved the clamped 0 as the region's limit, and
      ;; returning to the check would only call back here, forever.  Collect;
      ;; the collection sets the limit afresh.
      (emit-cmp-reg-reg buf 'r12 'r14)
      (emit-jcc buf :ae collect)
      ;; The call site: `cmp r12,r14' (4D 39 F4) or `cmp rax,r14' (4C 39 F0),
      ;; then `jl rel32' (0F 8C), then this call — 14 bytes back.
      (emit-mov-reg-mem buf 'rdx 'rbp 96)          ; return address
      (emit-mov-reg-mem buf 'rax 'rdx -14)
      (emit-shl-reg-imm buf 'rax 24)
      (emit-shr-reg-imm buf 'rax 24)               ; the five bytes
      (emit-mov-reg-imm buf 'rcx #x8C0FF4394D)
      (let ((rewind (make-label)))
        (emit-cmp-reg-reg buf 'rax 'rcx)
        (emit-jcc buf :e rewind)
        (emit-mov-reg-imm buf 'rcx #x8C0FF0394C)
        (emit-cmp-reg-reg buf 'rax 'rcx)
        (emit-jcc buf :ne collect)
        ;; `cmp rax, r14': RAX is R12 + size — move it with a reloaded R12.
        (emit-cmp-reg-imm buf 'r10 0)
        (emit-jcc buf :e rewind)
        (emit-mov-reg-mem buf 'rax 'rbp 88)          ; saved RAX
        (emit-sub-reg-reg buf 'rax 'r10)
        (emit-add-reg-reg buf 'rax 'r12)
        (emit-mov-mem-reg buf 'rbp 'rax 88)
        (emit-label buf rewind))
      (emit-sub-reg-imm buf 'rdx 14)
      (emit-mov-mem-reg buf 'rbp 'rdx 96)
      (emit-mov-reg-reg buf 'rsp 'rbp)
      (dolist (r '(rbp r13 r11 r10 rdx rcx rbx r9 r8 rdi rsi rax))
        (emit-pop buf r))
      (emit-ret buf)
      (emit-label buf collect)
      (emit-label buf skip)
      (emit-x64-slice-refill buf check go-on)
      (emit-label buf go-on))))

(defun emit-x64-stw-collector-begin (buf park)
  "Before the metadata loads: allocate the STW frame, and if the active region
   is REGION 0 with threads armed, take the stop flag and wait until every
   other live thread is parked or safe."
  (when *x64-stw*
    (let ((normal (make-label)) (acquire (make-label)) (acquired (make-label))
          (next (make-label)) (wait (make-label)) (evac (make-label)))
      (emit-sub-reg-imm buf 'rsp +x64-stw-frame+)
      (x64-stw-store-imm buf 'rbp -24 0)
      (x64-stw-table buf 'rax normal)
      (emit-load-gc-region buf 'rcx)
      (emit-cmp-reg-imm buf 'rcx modus.mvm::+gc-region-0-base+)
      (emit-jcc buf :ne normal)
      (emit-mov-mem-reg buf 'rbp 'rax -8)
      (x64-stw-token-and-rec buf 'rax 'r8 'r9)
      (emit-mov-mem-reg buf 'rbp 'r8 -16)
      (emit-mov-mem-reg buf 'rbp 'r9 -48)
      ;; take the flag: 0 -> token
      (emit-label buf acquire)
      (emit-mov-reg-imm buf 'rax 0)
      (emit-mov-reg-mem buf 'rcx 'rbp -16)
      (emit-bytes buf #xF0 #x48 #x0F #xB1 #x0C #x25)  ; lock cmpxchg [flag], rcx
      (emit-u32 buf +x64-stw-flag-addr+)
      (emit-jcc buf :e acquired)
      (emit-mov-reg-mem buf 'r9 'rbp -48)
      (emit-call buf park)                          ; another collector's turn
      (emit-jmp buf acquire)
      (emit-label buf acquired)
      (x64-stw-store-imm buf 'rbp -24 1)
      ;; wait for every other live thread
      (emit-mov-reg-imm buf 'rdi 0)
      (emit-label buf next)
      (emit-mov-reg-mem buf 'rax 'rbp -8)              ; records 0 .. count-1
      (emit-stw-load-nrecs buf 'rax 'rax)
      (emit-cmp-reg-reg buf 'rdi 'rax)
      (emit-jcc buf :ae evac)
      (emit-mov-reg-reg buf 'rsi 'rdi)
      (emit-shl-reg-imm buf 'rsi 7)
      (emit-add-reg-imm buf 'rsi #x100)
      (emit-mov-reg-mem buf 'rax 'rbp -8)
      (emit-add-reg-reg buf 'rsi 'rax)               ; rsi = rec i
      (emit-add-reg-imm buf 'rdi 1)
      (emit-mov-reg-reg buf 'rax 'rdi)
      (emit-shl-reg-imm buf 'rax 1)                  ; (i+1)*2 = token of i
      (emit-mov-reg-mem buf 'rcx 'rbp -16)
      (emit-cmp-reg-reg buf 'rax 'rcx)
      (emit-jcc buf :e next)                         ; me
      (emit-label buf wait)
      (x64-stw-cmp-imm buf 'rsi #x68 3)
      (emit-jcc buf :ne next)                        ; parked, safe or absent
      ;; Still RUNNING: sleep until it stops (THE WAITS SLEEP).  No spin
      ;; first: neither PAUSE spins (1k, 10k) nor a per-collection budget of
      ;; sched_yields (20, 200) beat sleeping at once, measured alternating
      ;; on the loaded dev box (the spread between runs of ONE binary was
      ;; 4x; between the variants, none that held up).
      (let ((woke (make-label)))
        (emit-mov-reg-mem buf 'rax 'rbp -8)          ; table
        (emit-bytes buf #xB9 #x01 #x00 #x00 #x00)    ; mov ecx, 1
        (x64-stw-rm buf '(#x87) 1 'rax +stw-csleep-off+) ; xchg [CSLEEP], rcx (a fence)
        (x64-stw-cmp-imm buf 'rsi #x68 3)
        (emit-jcc buf :ne next)                      ; it stopped meanwhile
        (emit-push buf 'rdi) (emit-push buf 'rsi)
        (x64-stw-lock-inc buf 'rax +stw-csleeps-off+)
        (x64-stw-rm buf '(#x8D) 7 'rax +stw-csleep-off+) ; lea rdi, [CSLEEP]
        (emit-bytes buf #xBA #x01 #x00 #x00 #x00)    ; mov edx, 1
        (x64-stw-futex buf 128 +stw-collector-timeout-ns+) ; FUTEX_WAIT_PRIVATE
        (emit-pop buf 'rsi) (emit-pop buf 'rdi)
        ;; Timed out with the thread already stopped: a wake went missing.
        (emit-cmp-reg-imm buf 'rax -110)
        (emit-jcc buf :ne woke)
        (x64-stw-cmp-imm buf 'rsi #x68 3)
        (emit-jcc buf :e woke)
        (emit-mov-reg-mem buf 'rax 'rbp -8)
        (x64-stw-lock-inc buf 'rax +stw-ctimeouts-off+)
        (emit-label buf woke))
      (emit-jmp buf wait)
      (emit-label buf evac)
      ;; The world is stopped: nobody needs to wake this collector now.
      (emit-mov-reg-mem buf 'rax 'rbp -8)
      (x64-stw-store-imm buf 'rax +stw-csleep-off+ 0)
      (emit-x64-stw-evac-begin buf)
      (emit-label buf normal))))

(defun emit-x64-stw-own-window-top (buf)
  "A STW collector's own stack window ends at ITS stack top (record +0x78).
   RDX is stack_base here."
  (when *x64-stw*
    (let ((skip (make-label)))
      (x64-stw-cmp-imm buf 'rbp -24 0)
      (emit-jcc buf :e skip)
      (emit-mov-reg-mem buf 'rsi 'rbp -48)
      (emit-mov-reg-mem buf 'rdx 'rsi #x78)
      (emit-label buf skip))))

(defun emit-x64-mv-extras-clamp (buf)
  "R10 = the extra values a count word claims, at least 1: at most the slots
   there are (+MV-EXTRAS-MAX+).  A count can be stale, or bigger than what was
   stored; the slots themselves are always safe to scan."
  (let ((ok (make-label)) (n (modus.mvm::mv-extras-scan-max)))
    (emit-cmp-reg-imm buf 'r10 n)
    (emit-jcc buf :le ok)
    (emit-mov-reg-imm buf 'r10 n)
    (emit-label buf ok)))

(defun emit-x64-window-root-scan (buf scan-word-label)
  "Scan the per-thread window whose BASE is at [rbp-40]: its MV extras and its
   dynamic bindings -- for base 0 (main) those in main's binding stack.
   Same layout as the collector's own loops (EMIT-DYNBIND-ROOT-SCAN)."
  (let ((mv-loop (make-label)) (mv-done (make-label))
        (db-loop (make-label)) (db-done (make-label)) (db-inwin (make-label)))
    (emit-mov-reg-mem buf 'rdi 'rbp -40)
    (emit-mov-reg-mem buf 'r10 'rdi #x10000090)
    (emit-shr-reg-imm buf 'r10 1)
    (emit-sub-reg-imm buf 'r10 1)
    (emit-cmp-reg-imm buf 'r10 0)
    (emit-jcc buf :le mv-done)
    (emit-x64-mv-extras-clamp buf)
    (emit-add-reg-imm buf 'rdi #x10000098)
    (emit-label buf mv-loop)
    (emit-mov-reg-reg buf 'rax 'rdi)
    (emit-call buf scan-word-label)
    (emit-add-reg-imm buf 'rdi 8)
    (emit-sub-reg-imm buf 'r10 1)
    (emit-cmp-reg-imm buf 'r10 0)
    (emit-jcc buf :g mv-loop)
    (emit-label buf mv-done)
    (emit-mov-reg-mem buf 'rdi 'rbp -40)
    (emit-cmp-reg-imm buf 'rdi 0)
    (let ((have (make-label)))
      (emit-jcc buf :ne have)
      ;; base 0 = main: its binding stack (prelude, THE MAIN THREAD'S BINDING
      ;; STACK), if it has one
      (when *x64-tls-window* (emit-main-dynb-seg buf 'rdi))
      (emit-cmp-reg-imm buf 'rdi 0)
      (emit-jcc buf :e db-done)
      (emit-label buf have))
    (emit-mov-reg-mem buf 'r10 'rdi #x10000C58)
    (emit-shr-reg-imm buf 'r10 1)
    (emit-cmp-reg-imm buf 'r10 0)
    (emit-jcc buf :le db-done)
    (emit-mov-reg-mem buf 'rax 'rdi #x10000C60)
    (emit-shr-reg-imm buf 'rax 1)
    (emit-cmp-reg-imm buf 'rax 0)
    (emit-jcc buf :e db-inwin)
    (emit-mov-reg-reg buf 'rdi 'rax)
    (emit-add-reg-imm buf 'rdi 8)
    (emit-jmp buf db-loop)
    (emit-label buf db-inwin)
    (emit-add-reg-imm buf 'rdi #x10000C78)
    (emit-label buf db-loop)
    (emit-mov-reg-reg buf 'rax 'rdi)
    (emit-call buf scan-word-label)
    (emit-add-reg-imm buf 'rdi 16)
    (emit-sub-reg-imm buf 'r10 1)
    (emit-cmp-reg-imm buf 'r10 0)
    (emit-jcc buf :g db-loop)
    (emit-label buf db-done)))

(defvar *x64-stw-scan-mode*
  1   ; MODUS_STW_SCANMODE (read by lib/load-mvm.lisp, every host)
  "Which of the pieces ported from operandi's own STW thread scan
   EMIT-X64-STW-EXTRA-ROOTS emits: bit 1 = a thread running an actor is
   scanned over the ACTOR's stack (window +0x50C0/+0x50C8), bit 2 = its
   rec+0x40 region [from, parked +0x30), bit 4 = its per-CPU ACTIVE region.
   DEFAULT 1, MEASURED: test/hosted-actor-runtime.lisp passes 35/35 with bit 1
   alone, and HANGS (the initiator waits forever on a record still RUNNING,
   every worker in futex_wait) with bit 2 or bits 2+4 added -- the region
   scans are wrong on this collector, not merely redundant.  Kept as a
   build-time knob so the next person can re-measure instead of re-deriving.")

(defun emit-x64-stw-extra-roots (buf scan-word-label)
  "A STW collection's extra roots, before the Cheney scan: every other
   parked or safe thread's stack window and per-thread window, then every
   carved thread region up to its published frontier, then the lock arena."
  (when *x64-stw*
    (let ((skip (make-label)) (tloop (make-label)) (sloop (make-label))
          (sdone (make-label)) (rloop (make-label)) (rnext (make-label))
          (rdone (make-label)) (adone (make-label)))
      (x64-stw-cmp-imm buf 'rbp -24 0)
      (emit-jcc buf :e skip)
      ;; ---- threads ----
      (x64-stw-store-imm buf 'rbp -32 0)
      (emit-label buf tloop)
      (emit-mov-reg-mem buf 'rdi 'rbp -32)
      ;; every record the table has (EMIT-STW-LOAD-NRECS): with a constant 16 here a
      ;; bare x64 thread in record 16 or above was stopped but never scanned, so what
      ;; only its stack held kept its old address (vessel test/x64-threads/many-records.l)
      (emit-mov-reg-mem buf 'rax 'rbp -8)
      (emit-stw-load-nrecs buf 'rax 'rax)
      (emit-cmp-reg-reg buf 'rdi 'rax)
      (emit-jcc buf :ae rloop)
      (emit-mov-reg-reg buf 'rsi 'rdi)
      (emit-shl-reg-imm buf 'rsi 7)
      (emit-add-reg-imm buf 'rsi #x100)
      (emit-mov-reg-mem buf 'rax 'rbp -8)
      (emit-add-reg-reg buf 'rsi 'rax)               ; rsi = rec
      (emit-add-reg-imm buf 'rdi 1)
      (emit-mov-mem-reg buf 'rbp 'rdi -32)
      (emit-shl-reg-imm buf 'rdi 1)
      (emit-mov-reg-mem buf 'rax 'rbp -16)
      (emit-cmp-reg-reg buf 'rdi 'rax)
      (emit-jcc buf :e tloop)                        ; me
      (x64-stw-cmp-imm buf 'rsi #x68 0)
      (emit-jcc buf :e tloop)                        ; not participating
      ;; RUNNING is scanned like the rest.  Every thread was waited for, but one
      ;; that wakes now says RUNNING before it looks at the flag, and SAFE again
      ;; after (%GC-SAFE-LEAVE; PARK does the same): it runs none of its code in
      ;; between, and its published stack holds.  Skipped, as it was (\"cannot
      ;; be\"), it went on with a whole stack of old addresses.  No stack
      ;; published yet: a thread being born, holding nothing.
      (x64-stw-cmp-imm buf 'rsi #x70 0)
      (emit-jcc buf :e tloop)
      (emit-mov-reg-mem buf 'rax 'rsi #x38)
      (emit-mov-mem-reg buf 'rbp 'rax -40)           ; window base
      (emit-mov-reg-mem buf 'rdi 'rsi #x70)          ; [SP, top)
      (emit-mov-reg-mem buf 'r11 'rsi #x78)
      ;; A thread RUNNING AN ACTOR (net/hosted-actor-runtime) stands on the
      ;; actor's stack, whose bounds its current window publishes at
      ;; +0x50C8/+0x50C0; when the parked SP lies inside them, that top is
      ;; the scan's top (operandi's rule, ported here from its own STW scan).
      (let ((tgo (make-label)))
        ;; (hosted only: main's window +0x50C0 is a heap word on bare x64)
        (when (and (logtest *x64-stw-scan-mode* 1) *x64-linux-mode*)
        (emit-mov-reg-mem buf 'rax 'rsi #x38)          ; window delta
        (emit-mov-reg-mem buf 'r8 'rax #x100050C0)     ; context top
        (emit-cmp-reg-imm buf 'r8 0)
        (emit-jcc buf :e tgo)
        (emit-cmp-reg-reg buf 'rdi 'r8)
        (emit-jcc buf :ae tgo)
        (emit-mov-reg-mem buf 'rax 'rax #x100050C8)    ; context bottom
        (emit-cmp-reg-reg buf 'rdi 'rax)
        (emit-jcc buf :b tgo)
        (emit-mov-reg-reg buf 'r11 'r8))
        (emit-label buf tgo))
      (emit-label buf sloop)
      (emit-cmp-reg-reg buf 'rdi 'r11)
      (emit-jcc buf :ae sdone)
      (emit-mov-reg-reg buf 'rax 'rdi)
      (emit-call buf scan-word-label)
      (emit-add-reg-imm buf 'rdi 8)
      (emit-jmp buf sloop)
      (emit-label buf sdone)
      (emit-x64-window-root-scan buf scan-word-label)
      ;; The region this thread ALLOCATES IN (rec+0x40): for a thread running
      ;; an actor that is the actor's region, which the thread-region loop
      ;; below never visits.  Live part [from, parked alloc), clamped to the
      ;; semispace; a thread region seen here and below is scanned twice,
      ;; which is harmless.
      (when (logtest *x64-stw-scan-mode* 2)
      (let ((rnone (make-label)) (rin (make-label)))
        (emit-push buf 'rsi)
        (emit-mov-reg-mem buf 'rsi 'rsi #x40)          ; rsi = its RCB
        (emit-cmp-reg-imm buf 'rsi 0)
        (emit-jcc buf :e rnone)
        (emit-mov-reg-mem buf 'rdi 'rsi modus.mvm::+gc-off-from-start+)
        (emit-cmp-reg-imm buf 'rdi 0)
        (emit-jcc buf :e rnone)
        (emit-mov-reg-mem buf 'r8 'rsi modus.mvm::+gc-off-space-size+)
        (emit-add-reg-reg buf 'r8 'rdi)                ; r8 = from_end
        (emit-mov-reg-mem buf 'r10 'rsi #x30)          ; parked alloc
        (emit-cmp-reg-reg buf 'r10 'rdi)
        (emit-jcc buf :b rin)
        (emit-cmp-reg-reg buf 'r10 'r8)
        (emit-jcc buf :be rin)
        (emit-label buf rin)
        (emit-cmp-reg-reg buf 'r10 'rdi)
        (let ((ok (make-label)))
          (emit-jcc buf :ae ok)
          (emit-mov-reg-reg buf 'r10 'r8)
          (emit-label buf ok))
        (emit-cmp-reg-reg buf 'r10 'r8)
        (let ((ok2 (make-label)))
          (emit-jcc buf :be ok2)
          (emit-mov-reg-reg buf 'r10 'r8)
          (emit-label buf ok2))
        (emit-stw-scan-range buf scan-word-label)
        (emit-label buf rnone)
        (emit-pop buf 'rsi)))
      ;; AND ITS ACTIVE REGION when that is not rec+0x40: a thread running an
      ;; actor allocates in the ACTOR's region, whose block is neither its own
      ;; nor in the carved list below.  The park stub published R12 into the
      ;; active block's +0x30, so [from, +0x30) is exact.  The active block
      ;; is this thread's per-CPU cell (+GC-REGION-ADDR+ + 8*cpu, cpu at
      ;; rec+0x20) -- operandi's rule, ported from its own STW scan.
      (when (logtest *x64-stw-scan-mode* 4)
      (let ((anone (make-label)))
        (emit-push buf 'rsi)
        (emit-mov-reg-mem buf 'rax 'rsi #x40)          ; its own RCB
        (emit-mov-reg-mem buf 'rsi 'rsi #x20)          ; cpu id
        (emit-shl-reg-imm buf 'rsi 3)
        (emit-add-reg-imm buf 'rsi modus.mvm::+gc-region-addr+)
        (emit-mov-reg-mem buf 'rsi 'rsi 0)             ; active RCB
        (emit-cmp-reg-imm buf 'rsi 0)
        (emit-jcc buf :e anone)
        (emit-cmp-reg-reg buf 'rsi 'rax)
        (emit-jcc buf :e anone)                        ; its own: done above
        (emit-mov-reg-mem buf 'rdi 'rsi modus.mvm::+gc-off-from-start+)
        (emit-cmp-reg-imm buf 'rdi 0)
        (emit-jcc buf :e anone)
        (emit-mov-reg-mem buf 'r8 'rsi modus.mvm::+gc-off-space-size+)
        (emit-add-reg-reg buf 'r8 'rdi)                ; from_end
        (emit-mov-reg-mem buf 'r10 'rsi #x30)          ; published frontier
        (emit-cmp-reg-reg buf 'r10 'rdi)
        (let ((ok (make-label)))
          (emit-jcc buf :ae ok)
          (emit-mov-reg-reg buf 'r10 'r8)
          (emit-label buf ok))
        (emit-cmp-reg-reg buf 'r10 'r8)
        (let ((ok2 (make-label)))
          (emit-jcc buf :be ok2)
          (emit-mov-reg-reg buf 'r10 'r8)
          (emit-label buf ok2))
        (emit-stw-scan-range buf scan-word-label)
        (emit-label buf anone)
        (emit-pop buf 'rsi)))
      (emit-jmp buf tloop)
      ;; ---- carved thread regions [from, frontier) ----
      (emit-label buf rloop)
      (x64-stw-store-imm buf 'rbp -32 0)
      (emit-label buf rnext)
      (emit-mov-reg-mem buf 'rdi 'rbp -32)
      (emit-mov-reg-mem buf 'rax 'rbp -8)
      (emit-mov-reg-mem buf 'rsi 'rax #x60)          ; region count
      (emit-cmp-reg-reg buf 'rdi 'rsi)
      (emit-jcc buf :ae rdone)
      (emit-mov-reg-mem buf 'rsi 'rax #x58)          ; band
      (emit-add-reg-imm buf 'rsi #xA000)
      (emit-mov-reg-reg buf 'rax 'rdi)
      (emit-shl-reg-imm buf 'rax 6)
      (emit-add-reg-reg buf 'rsi 'rax)               ; rsi = rcb
      (emit-add-reg-imm buf 'rdi 1)
      (emit-mov-mem-reg buf 'rbp 'rdi -32)
      (emit-mov-reg-mem buf 'r10 'rsi modus.mvm::+gc-off-from-start+)
      (emit-cmp-reg-imm buf 'r10 0)
      (emit-jcc buf :e rnext)
      (emit-mov-reg-mem buf 'r11 'rsi modus.mvm::+gc-off-saved-alloc+)
      ;; A frontier outside [from, from+size] is stale (another semispace, a
      ;; region never entered): skip rather than walk it.
      (emit-cmp-reg-reg buf 'r11 'r10)
      (emit-jcc buf :b rnext)
      (emit-mov-reg-mem buf 'rax 'rsi modus.mvm::+gc-off-space-size+)
      (emit-add-reg-reg buf 'rax 'r10)
      (emit-cmp-reg-reg buf 'r11 'rax)
      (emit-jcc buf :a rnext)
      (emit-x64-flat-walk buf scan-word-label 'r11)
      (emit-jmp buf rnext)
      (emit-label buf rdone)
      ;; ---- the lock arena [base, frontier): band + 0xBC00 / 0xBC08 ----
      ;; (a root set only when this collection is NOT evacuating it)
      (emit-mov-reg-mem buf 'rax 'rbp -8)
      (x64-stw-cmp-imm buf 'rax #x88 0)
      (emit-jcc buf :ne adone)
      (emit-mov-reg-mem buf 'rsi 'rax #x58)
      (emit-add-reg-imm buf 'rsi #xBC00)
      (emit-mov-reg-mem buf 'r10 'rsi 0)
      (emit-cmp-reg-imm buf 'r10 0)
      (emit-jcc buf :e adone)
      (emit-mov-reg-mem buf 'r11 'rsi 8)
      (emit-x64-flat-walk buf scan-word-label 'r11)
      (emit-label buf adone)
      ;; ---- operandi's PARKED ACTORS (net/hosted-actor-runtime): an actor
      ;; that is ready or blocked is on no thread, so no thread window or
      ;; region above reaches its stack, its window segment or its region.
      ;; Its scan lived in operandi's own STW scan subroutine, which this
      ;; tree does not emit (X64-STW-P is NIL); it runs here, inside this
      ;; collection's took-the-world gate.  R9/R10 are its scratch; R12/R14
      ;; are saved too, though it no longer uses them (it must not: a gen
      ;; build's copy_object reads them).
      ;; (hosted only: the table's word #x100050D0 is a heap word on bare x64)
      (when *x64-linux-mode*
        (emit-push buf 'r9) (emit-push buf 'r10) (emit-push buf 'r12) (emit-push buf 'r14)
        (emit-stw-scan-parked-actors buf scan-word-label)
        (emit-pop buf 'r14) (emit-pop buf 'r12) (emit-pop buf 'r10) (emit-pop buf 'r9))
      (emit-label buf skip))))

(defvar *x64-stw-verify*
  nil   ; MODUS_STW_VERIFY (read by lib/load-mvm.lisp, every host)
  "DIAGNOSTIC, off unless MODUS_STW_VERIFY is set at build time: after a
   stop-the-world collection, walk the extra roots again and count every word
   still pointing into the old from-space (table +0x68 count, +0x70 first
   address, +0x78 its value).")

(defun emit-x64-stw-verify-word (buf label)
  "Subroutine: RAX = address of a word.  If the word is a cons/object pointer
   into [RBX, RCX) — the from-space just evacuated — count it.  Preserves
   everything but flags."
  (let ((done (make-label)))
    (emit-label buf label)
    (emit-push buf 'rsi) (emit-push buf 'rdx)
    (emit-mov-reg-mem buf 'rsi 'rax 0)
    (emit-mov-reg-reg buf 'rdx 'rsi)
    (emit-and-reg-imm buf 'rdx 7)
    (emit-cmp-reg-imm buf 'rdx 1)
    (emit-jcc buf :ne done)                      ; tags 1 and 9 both end in 001
    (emit-mov-reg-reg buf 'rdx 'rsi)
    (emit-and-reg-imm buf 'rdx -16)
    (emit-cmp-reg-reg buf 'rdx 'rbx)
    (emit-jcc buf :b done)
    (emit-cmp-reg-reg buf 'rdx 'rcx)
    (emit-jcc buf :ae done)
    (emit-mov-reg-mem buf 'rdx 'rbp -8)          ; table
    (x64-stw-cmp-imm buf 'rdx #x68 0)
    (let ((not-first (make-label)))
      (emit-jcc buf :ne not-first)
      (emit-mov-mem-reg buf 'rdx 'rax #x70)
      (emit-mov-mem-reg buf 'rdx 'rsi #x78)
      (emit-label buf not-first))
    (emit-mov-reg-mem buf 'rsi 'rdx #x68)
    (emit-add-reg-imm buf 'rsi 1)
    (emit-mov-mem-reg buf 'rdx 'rsi #x68)
    (emit-label buf done)
    (emit-pop buf 'rdx) (emit-pop buf 'rsi)
    (emit-ret buf)))

(defun x64-stw-from-space-check (buf not-label)
  "RAX = a candidate's raw address.  Fall through if it is in from-space
   [RBX, RCX) — or, during a stop-the-world collection that EVACUATES THE LOCK
   ARENA, in [arena lo, arena hi) (thread table +0x80/+0x88; translate-aarch64
   has the design, EVACUATING THE LOCK ARENA).  Else jump to NOT-LABEL.  RDX is
   scratch (scan_word saved it)."
  (let ((ok (make-label)) (arena (make-label)))
    (emit-cmp-reg-reg buf 'rax 'rbx)
    (emit-jcc buf :b (if *x64-stw* arena not-label))
    (emit-cmp-reg-reg buf 'rax 'rcx)
    (if *x64-stw*
        (progn
          (emit-jcc buf :b ok)
          (emit-label buf arena)
          (x64-stw-flag-test buf)
          (emit-jcc buf :e not-label)
          (emit-mov-reg-abs buf 'rdx #x10000DA8)
          (emit-add-reg-imm buf 'rdx #x13000)
          (x64-stw-rm buf '(#x3B) 0 'rdx #x80)       ; cmp rax, [rdx+0x80]
          (emit-jcc buf :b not-label)
          (x64-stw-rm buf '(#x3B) 0 'rdx #x88)       ; cmp rax, [rdx+0x88]
          (emit-jcc buf :ae not-label)
          (emit-label buf ok))
        (emit-jcc buf :ae not-label))))

(defun emit-x64-stw-evac-begin (buf)
  "After the world stops: arm arena evacuation (table +0x80/+0x88) unless the
   runtime lock is held or no arena is in use."
  (let ((skip (make-label)))
    (emit-mov-reg-mem buf 'rax 'rbp -8)                 ; table
    (x64-stw-store-imm buf 'rax #x88 0)
    (emit-bytes buf #x8B #x0C #x25)                     ; mov ecx, [runtime mutex]
    (emit-u32 buf #x10000DC0)
    (emit-cmp-reg-imm buf 'rcx 0)
    (emit-jcc buf :ne skip)
    (emit-mov-reg-mem buf 'rsi 'rax #x58)               ; band
    (emit-cmp-reg-imm buf 'rsi 0)
    (emit-jcc buf :e skip)
    (emit-add-reg-imm buf 'rsi #xBC00)
    (emit-mov-reg-mem buf 'rdi 'rsi 0)                  ; lo
    (emit-mov-reg-mem buf 'r8 'rsi 8)                   ; hi (frontier)
    (emit-cmp-reg-imm buf 'rdi 0)
    (emit-jcc buf :e skip)
    (emit-cmp-reg-reg buf 'r8 'rdi)
    (emit-jcc buf :be skip)
    (emit-mov-mem-reg buf 'rax 'rdi #x80)
    (emit-mov-mem-reg buf 'rax 'r8 #x88)
    (emit-label buf skip)))

(defun x64-stw-zero-bytes (buf)
  "REP STOSB: zero RCX bytes at RDI.  Clobbers RAX (AL = 0), RCX, RDI."
  (emit-bytes buf #xFC)
  (emit-bytes buf #x31 #xC0)
  (emit-bytes buf #xF3 #xAA))

(defun emit-x64-stw-evac-finish (buf)
  "After the collection, before the flag clears: with the arena evacuated,
   zero it and its bitmap ranges, rewind its frontier, empty every slice.
   Everything but RBP/RSP/R12-R15 is scratch here (restored by the pops)."
  (let ((skip (make-label)) (sl (make-label)))
    (emit-mov-reg-mem buf 'rsi 'rbp -8)                 ; table
    (x64-stw-cmp-imm buf 'rsi #x88 0)
    (emit-jcc buf :e skip)
    (emit-mov-reg-mem buf 'r8 'rsi #x80)                ; lo
    (emit-mov-reg-mem buf 'r9 'rsi #x88)                ; hi
    (when (mcgc-collector-on-p)
      ;; object-start bitmap: [(lo-pb)>>7, (hi-pb)>>7)
      (emit-mov-reg-reg buf 'rdi 'r8)
      (emit-bytes buf #x48 #x2B #x3C #x25) (emit-u32 buf +mcgc-cfg-page-base-addr+) ; sub rdi,[pb]
      (emit-shr-reg-imm buf 'rdi 7)
      (emit-bytes buf #x48 #x03 #x3C #x25) (emit-u32 buf +mcgc-cfg-bitmap-addr+)   ; add rdi,[bm]
      (emit-mov-reg-reg buf 'rcx 'r9)
      (emit-sub-reg-reg buf 'rcx 'r8)
      (emit-shr-reg-imm buf 'rcx 7)
      (emit-mov-reg-reg buf 'r10 'rdi)
      (emit-mov-reg-reg buf 'r11 'rcx)
      (x64-stw-zero-bytes buf)
      (when (mcgc-kind-bitmap-on-p)
        (emit-mov-reg-reg buf 'rdi 'r10)
        (emit-x64-add-kind-delta buf 'rdi)                                          ; add rdi, delta
        (emit-mov-reg-reg buf 'rcx 'r11)
        (x64-stw-zero-bytes buf)))
    ;; the arena itself
    (emit-mov-reg-reg buf 'rdi 'r8)
    (emit-mov-reg-reg buf 'rcx 'r9)
    (emit-sub-reg-reg buf 'rcx 'r8)
    (x64-stw-zero-bytes buf)
    ;; frontier back to the base; every slice empty
    (emit-mov-reg-mem buf 'rax 'rsi #x58)               ; band
    (emit-add-reg-imm buf 'rax #xB800)                  ; slice blocks
    (emit-mov-mem-reg buf 'rax 'r8 #x408)               ; +0xBC08 = lo
    (emit-mov-reg-imm buf 'rcx 16)
    (emit-label buf sl)
    (x64-stw-store-imm buf 'rax #x30 0)
    (x64-stw-store-imm buf 'rax #x38 0)
    (emit-add-reg-imm buf 'rax #x40)
    (emit-sub-reg-imm buf 'rcx 1)
    (emit-jcc buf :ne sl)
    (x64-stw-store-imm buf 'rsi #x88 0)
    (emit-label buf skip)))

(defun emit-x64-stw-release (buf &optional verify-label)
  "End of a collection: a STW collector clears the stop flag (first, with
   *X64-STW-VERIFY*, re-walking the extra roots through VERIFY-LABEL)."
  (when *x64-stw*
    (let ((skip (make-label)))
      (x64-stw-cmp-imm buf 'rbp -24 0)
      (emit-jcc buf :e skip)
      (when verify-label
        ;; RBX is still the old from_start; RCX went to the bitmap clears.
        (emit-load-gc-region buf 'rcx)
        (emit-mov-reg-mem buf 'rcx 'rcx modus.mvm::+gc-off-space-size+)
        (emit-add-reg-reg buf 'rcx 'rbx)
        (emit-x64-stw-extra-roots buf verify-label))
      (emit-x64-stw-evac-finish buf)
      ;; Region 0's new frontier and limit, for a thread whose R12/R14 were in
      ;; it while another thread collected (EMIT-X64-STW-REFRESH).
      (emit-mov-reg-imm buf 'rax modus.mvm::+gc-region-0-base+)
      (emit-mov-mem-reg buf 'rax 'r12 modus.mvm::+gc-off-saved-alloc+)
      (emit-mov-mem-reg buf 'rax 'r14 modus.mvm::+gc-off-saved-limit+)
      ;; The collector's own R12 is the new frontier: nothing to reload.
      (emit-x64-r0-count-snapshot buf 'rax)
      (emit-mov-abs-imm32 buf +x64-stw-flag-addr+ 0)
      ;; Wake every waiter if any may be asleep (THE WAITS SLEEP): the flag
      ;; store, a fence, then the waiter count.  Every register but
      ;; RBP/RSP/R12-R15 is scratch here (EMIT-X64-STW-EVAC-FINISH).
      (x64-stw-mfence buf)
      (x64-stw-table-rax buf)
      (x64-stw-cmp-imm buf 'rax +stw-rsleep-off+ 0)
      (emit-jcc buf :e skip)
      (emit-bytes buf #xBF) (emit-u32 buf +x64-stw-flag-addr+) ; mov edi, flag
      (emit-bytes buf #xBA) (emit-u32 buf #x7FFFFFFF) ; mov edx, all
      (x64-stw-futex buf 129 nil)                    ; FUTEX_WAKE_PRIVATE
      (emit-label buf skip))))

(defun emit-x64-stw-clamp (buf)
  "A loop back-edge's poll: with the stop flag held, keep the real limit in
   the active region's saved-limit (unless already clamped) and clamp R14 to
   0, so the next allocation enters the trampoline and parks.  Only RAX is
   used, and it is saved."
  (let ((skip (make-label)) (hit (make-label)))
    (if (x64-bare-stw-p)
        (progn (x64-stw-poll buf hit skip) (emit-label buf hit))
        (progn (x64-stw-flag-test buf) (emit-jcc buf :e skip)))
    (emit-cmp-reg-imm buf 'r14 0)
    (emit-jcc buf :e skip)
    (emit-push buf 'rax)
    (emit-load-gc-region buf 'rax)
    (emit-mov-mem-reg buf 'rax 'r14 modus.mvm::+gc-off-saved-limit+)
    (emit-pop buf 'rax)
    (emit-mov-reg-imm buf 'r14 0)
    (emit-label buf skip)))

(defun emit-x64-stw-safepoint (buf sub)
  "A :SAFEPOINT back-edge (compiler.lisp *PARK-SAFEPOINTS*: a function that
   holds no raw word).  The poll is YIELD's, one compare of the stop flag and
   a branch not taken; with the flag held it calls SUB, this unit's
   EMIT-X64-STW-SAFEPOINT-SUB, which parks the thread HERE.  Without it a loop
   that never allocates held every region-0 collection up for as long as it
   ran: a worker spinning on (loop (when *flag* (return)) ...) while main
   waited on that collection to set *flag* hung the process
   (test/stw-spinning-worker.lisp)."
  (let ((skip (make-label)) (hit (make-label)))
    (if (x64-bare-stw-p)
        (progn (x64-stw-poll buf hit skip) (emit-label buf hit))
        (progn (x64-stw-flag-test buf) (emit-jcc buf :e skip)))
    (emit-call buf sub)
    (emit-label buf skip)))

(defun emit-x64-stw-safepoint-sub (buf label gc-lbl)
  "The :SAFEPOINT slow path, one per unit.  Clamp R14 as YIELD's poll does
   (EMIT-X64-STW-CLAMP: the real limit kept in the active region's
   saved-limit), then a gc-check of nothing -- `cmp r12, r14 ; jl ; call
   trampoline', the 14-byte shape the trampoline recognises
   (EMIT-X64-STW-ENTRY).  The trampoline parks, puts the real limit back and
   returns to the compare, which now passes, and this returns to the loop.
   Nothing is allocated; nothing is collected unless the region really is full
   (which the next allocation would do anyway).  Only RAX is used, and saved;
   the trampoline saves the rest."
  (let ((clamped (make-label)) (done (make-label)))
    (emit-label buf label)
    (emit-cmp-reg-imm buf 'r14 0)
    (emit-jcc buf :e clamped)
    (emit-push buf 'rax)
    (emit-load-gc-region buf 'rax)
    (emit-mov-mem-reg buf 'rax 'r14 modus.mvm::+gc-off-saved-limit+)
    (emit-pop buf 'rax)
    (emit-mov-reg-imm buf 'r14 0)
    (emit-label buf clamped)
    (emit-cmp-reg-reg buf 'r12 'r14)
    (emit-jcc buf :l done)
    (emit-call buf gc-lbl)
    (emit-label buf done)
    (emit-ret buf)))

(defun emit-x64-gc-safe-trap (buf enter)
  "%GC-SAFE-ENTER (ENTER true) / %GC-SAFE-LEAVE.  Enter publishes SP and the
   frontier, then SAFE.  Leave marks RUNNING and, with the flag held, goes back
   to SAFE and waits for it to clear.  Result NIL in V0 (RSI).

   THE PUBLISHED STACK STARTS ABOVE THIS FUNCTION'S OWN FRAME, at its save of
   the caller's RBX.  A safe thread RUNS: it enters the kernel, comes back and
   stores the result before %GC-SAFE-LEAVE looks at the flag, and a collector
   that has read a slot writes the forwarded word back over whatever was put
   there meanwhile.  Published from RSP, the slot of the system call's result
   was in that window: a SLEEP waking during a collection found a heap object
   for its result (\"The value (#<FD-STREAM> ..) is not of type REAL\"), 1 run in
   20 of four threads sleeping 1 ms while main collected.
   So the traps' function (%GC-SAFE-BLOCK-3 and its kin) may hold NO heap
   pointer: raw words only.  Its callers' are all in the window, a register of
   theirs being the RBX save, which comes back forwarded."
  (let ((skip (make-label)))
    (dolist (r '(rax rbx rcx rdx rsi rdi r8 r9 r10 r11)) (emit-push buf r))
    (x64-stw-table buf 'rax skip)
    (x64-stw-token-and-rec buf 'rax 'r8 'r9)
    (if enter
        (progn
          ;; Published from the frame's RBX save up: [RBP-8, top).
          (emit-mov-reg-reg buf 'rdx 'rbp)
          (emit-sub-reg-imm buf 'rdx 8)
          (emit-mov-mem-reg buf 'r9 'rdx #x70)
          (emit-load-gc-region buf 'rdx)
          (emit-mov-mem-reg buf 'rdx 'r12 modus.mvm::+gc-off-saved-alloc+)
          (emit-x64-r0-count-snapshot buf 'rcx)
          (x64-stw-store-imm buf 'r9 #x68 2)
          ;; A collector may be asleep waiting for exactly this.
          (x64-stw-wake-collector buf))
        (let ((again (make-label)) (running (make-label)))
          (emit-label buf again)
          (x64-stw-store-imm buf 'r9 #x68 3)
          (x64-stw-mfence buf)
          (x64-stw-flag-test buf)
          (emit-jcc buf :e running)
          ;; SAFE again -- the collector may have seen RUNNING and gone to
          ;; sleep on it -- and wait for the flag to clear.
          (x64-stw-store-imm buf 'r9 #x68 2)
          (x64-stw-wake-collector buf)
          (x64-stw-wait-release buf)
          ;; No look at region 0's block here: this thread is still SAFE, so the
          ;; next collection may be under way, and it counts itself some time
          ;; before it writes its new frontier.  Reading in between took the new
          ;; count with the old frontier, and the look below then saw nothing new
          ;; (proof/a64/gen/stw-model.py finds the run).
          (emit-jmp buf again)
          ;; RUNNING, and the flag is clear -- but a WHOLE collection may have
          ;; come and gone while this thread was safe (a SLEEP), and nothing
          ;; else reloads its R12/R14: it went on allocating in the semispace
          ;; that collection vacated (found by gc-major-threads' card audit:
          ;; main's frontier in to-space right after its (sleep 1)).
          (emit-label buf running)
          (let ((back (make-label)))
            (emit-x64-stw-refresh buf back)
            (emit-label buf back))))
    (emit-label buf skip)
    (dolist (r '(r11 r10 r9 r8 rdi rsi rdx rcx rbx rax)) (emit-pop buf r))
    (emit-mov-reg-reg buf 'rsi 'r15)))

(defun emit-x64-flat-walk (buf scan-word-label bound)
  "Walk heap words from the cursor R10 up to the register BOUND, calling
   scan_word on each and stepping over LEAF objects whole when the bitmaps say
   where they start.  This is the Cheney scan (EMIT-GC-TRAMPOLINE, with BOUND
   = R13, the growing free pointer); stop-the-world also walks the thread
   regions and the lock arena with it, BOUND = R11 (fixed).  scan_word and
   copy_object preserve R10 and R11; RAX/RSI/R8/R9 are its temps."
  (let ((cheney-loop (make-label))
        (cheney-done (make-label)))
    (emit-label buf cheney-loop)
    ;; scan >= free_ptr? done
    (emit-cmp-reg-reg buf 'r10 bound)
    (emit-jcc buf :ae cheney-done)
    ;; LEAF SKIP (#252).  This scan used to be a FLAT walk: every word of
    ;; to-space went through scan_word, including the RAW payload of byte
    ;; vectors, strings, floats, bignums and saps.  A payload word that
    ;; happens to equal a live object's tagged address (any 8 bytes of a
    ;; 10 MB bytecode array will, ~40 times) passes the start-bit gate and
    ;; is "forwarded": the collector rewrites the bytecode with a to-space
    ;; pointer.  Gen0 of the fixpoint chain corrupted its own bytecode at
    ;; every collection; two identical arrays were corrupted identically.
    ;; So, at a recorded object start that is not a cons, read the header
    ;; and, for the leaf subtags %GC-LEAF-SUBTAG-P names, step over the
    ;; whole object with copy_object's own size rule.  Anything else --
    ;; a pointer-bearing object, a cons, or a granule with no start bit --
    ;; is scanned exactly as before.  RAX/RSI/R8/R9 are free here (scan_word
    ;; and copy_object temps); RDX/RCX/RBX/R13/R10 are untouched.
    ;; Needs the CONS-KIND bitmap too: a copied cons carries a start bit, and
    ;; without the kind bit its CAR would be read as a header (a fixnum 48 is
    ;; tagged #x60 -- a "float" -- and the skip would step over live data).
    (when (and (mcgc-bitmap-on-p) (mcgc-kind-bitmap-on-p))
      (let ((scan-it (make-label)) (leaf (make-label))
            (sz-u8 (make-label)) (sz-f32 (make-label)) (sz-adv (make-label))
            (sz-take (make-label)))
        ;; Only at a 16-byte boundary: the start bit is per GRANULE, so the
        ;; word at obj+8 (the +8 pad word, which alloc-string and copy_object
        ;; leave as whatever it was) maps to the same set bit as the header
        ;; and would be read as a header -- a pad word whose low byte happened
        ;; to spell a leaf subtag skipped by a garbage size.  That made
        ;; modus-sh --compile-uefi nondeterministic (9.9 MB output one run,
        ;; TYPE-ERROR the next).  Objects are 16-aligned with the header first.
        (emit-bytes buf #x41 #xF7 #xC2 #x0F #x00 #x00 #x00) ; test r10d, 15
        (emit-jcc buf :ne scan-it)
        (emit-bytes buf #x4C #x89 #xD6)                ; mov rsi, r10
        (emit-bytes buf #x48 #x2B #x34 #x25)           ; sub rsi, [page_base]
        (emit-u32 buf +mcgc-cfg-page-base-addr+)
        (emit-shr-reg-imm buf 'rsi 4)                  ; rsi = granule
        (emit-bytes buf #x4C #x8B #x04 #x25)           ; mov r8, [bitmap_base]
        (emit-u32 buf +mcgc-cfg-bitmap-addr+)
        (emit-bytes buf #x49 #x0F #xA3 #x30)           ; bt [r8], rsi  (CF = object-start bit)
        (emit-jcc buf :nc scan-it)
        (emit-x64-add-kind-delta buf 'r8)              ; add r8, [cons-kind delta]
        (emit-bytes buf #x49 #x0F #xA3 #x30)           ; bt [r8], rsi  (CF = cons-kind bit)
        (emit-jcc buf :c scan-it)                      ; a cons: scan its two words as before
        (emit-mov-reg-mem buf 'rsi 'r10 0)             ; rsi = header
        (emit-mov-reg-reg buf 'r8 'rsi)
        (emit-and-reg-imm buf 'r8 #xFF)                ; r8 = subtag
        ;; NOT #x30: a BIG bignum is a 2-slot #x30 whose slot 1 is a POINTER to
        ;; its limbs array (compile-integer's sentinel -1 shape); skipping it
        ;; left that pointer un-forwarded, and modus-sh --compile-uefi then read
        ;; a stale threshold and compiled 2^130 as a small bignum (the UEFI DDC
        ;; caught it).  Only pointer-free layouts may be skipped.
        ;; The wide string #x31 too: its payload is character codes, never a
        ;; pointer, and +op-alloc-string+ deliberately leaves the +8 pad, the
        ;; alignment tail and any unwritten characters as whatever the memory
        ;; held.  Scanned, a stale word there kept its target alive and was
        ;; carried with the string forever -- measured on a cortez corpus read,
        ;; symbol NAMES ("TYPE-LIST" +8) held old READ-CHAR &rest lists, their
        ;; string streams and whole file texts.
        (dolist (st '(#x10 #x11 #x12 #x13 #x14 #x15 #x16 #x17 #x18 #x31 #x60 #x64 #x65 #x66))
          (emit-cmp-reg-imm buf 'r8 st)
          (emit-jcc buf :e leaf))
        (emit-jmp buf scan-it)
        (emit-label buf leaf)
        (emit-mov-reg-reg buf 'r9 'rsi)
        (emit-shr-reg-imm buf 'r9 8)                   ; r9 = element count
        (emit-cmp-reg-imm buf 'r8 #x11)
        (emit-jcc buf :e sz-u8)
        (emit-cmp-reg-imm buf 'r8 #x13)                ; narrow string: bytes too
        (emit-jcc buf :e sz-u8)
        (emit-cmp-reg-imm buf 'r8 #x12)
        (emit-jcc buf :e sz-f32)
        (emit-cmp-reg-imm buf 'r8 #x15)                ; 32-bit string: 4 bytes/char
        (emit-jcc buf :e sz-f32)
        (emit-cmp-reg-imm buf 'r8 #x17)          ; u32 vector: 4 bytes/element
        (emit-jcc buf :e sz-f32)
        (emit-add-reg-imm buf 'r9 2)                   ; general: (count+2)*8, align 16
        (emit-shl-reg-imm buf 'r9 3)
        (emit-add-reg-imm buf 'r9 15)
        (emit-and-reg-imm buf 'r9 -16)
        (emit-jmp buf sz-adv)
        (emit-label buf sz-f32)
        (emit-shl-reg-imm buf 'r9 2)                   ; 4 bytes per lane, then the u8 rule
        (emit-label buf sz-u8)
        (emit-add-reg-imm buf 'r9 16)                  ; header + pad
        (emit-add-reg-imm buf 'r9 15)
        (emit-and-reg-imm buf 'r9 -16)
        (emit-label buf sz-adv)
        ;; CONSISTENCY GUARD: a start bit can be stale (an allocation that
        ;; overshot into this space before the collection), so a "header"
        ;; read here can be junk.  Take the skip only if it lands exactly on
        ;; the free pointer or on another recorded object start -- every
        ;; copied object has one -- and otherwise fall back to the flat scan.
        (emit-bytes buf #x4C #x89 #xD6)                ; mov rsi, r10
        (emit-add-reg-reg buf 'rsi 'r9)                ; rsi = r10 + size
        (emit-cmp-reg-reg buf 'rsi bound)
        (emit-jcc buf :e sz-take)
        (emit-jcc buf :a scan-it)                      ; past the free pointer: junk
        (emit-bytes buf #x48 #x2B #x34 #x25)           ; sub rsi, [page_base]
        (emit-u32 buf +mcgc-cfg-page-base-addr+)
        (emit-shr-reg-imm buf 'rsi 4)
        (emit-bytes buf #x4C #x8B #x04 #x25)           ; mov r8, [bitmap_base]
        (emit-u32 buf +mcgc-cfg-bitmap-addr+)
        (emit-bytes buf #x49 #x0F #xA3 #x30)           ; bt [r8], rsi
        (emit-jcc buf :nc scan-it)                     ; next granule is not a start: junk
        (emit-label buf sz-take)
        (emit-add-reg-reg buf 'r10 'r9)                ; step over the leaf object
        (emit-jmp buf cheney-loop)
        (emit-label buf scan-it)))
    ;; Scan the word at [r10]
    (emit-bytes buf #x4C #x89 #xD0)            ; mov rax, r10
    (emit-call buf scan-word-label)
    (emit-add-reg-imm buf 'r10 8)
    (emit-jmp buf cheney-loop)
    (emit-label buf cheney-done)))

(defun emit-x64-budget-limit (buf)
  "RAX = the region's guarded end, R12 = the frontier, RSI = the region's block, after a
   collection: RAX := min(RAX, frontier + *X64-GC-BUDGET* + 2 x survivors).  Clobbers R11, RDI."
  (when (and *x64-linux-mode* (> *x64-gc-budget* 0))
    (let ((keep (make-label)))
      (emit-mov-reg-reg buf 'r11 'r12)
      (emit-mov-reg-mem buf 'rdi 'rsi modus.mvm::+gc-off-from-start+)
      (emit-sub-reg-reg buf 'r11 'rdi)
      (emit-shl-reg-imm buf 'r11 1)
      (emit-add-reg-reg buf 'r11 'r12)
      (emit-add-reg-imm buf 'r11 *x64-gc-budget*)
      (emit-cmp-reg-reg buf 'r11 'rax)
      (emit-jcc buf :ae keep)
      (emit-mov-reg-reg buf 'rax 'r11)
      (emit-label buf keep))))

(defun emit-x64-raise-limit (buf)
  "At the head of the sized checks' exhausted routine: RAX = where the frontier will be after an
   object that did not fit below R14 even after a collection.  If only the BUDGET stops it, not the
   region's guarded end, move R14 past it and return to the allocation; else fall through."
  (when (and *x64-linux-mode* (> *x64-gc-budget* 0))
    (let ((full (make-label)) (capped (make-label)) (below (make-label)))
      (emit-push buf 'rcx)
      (emit-push buf 'rdx)
      (emit-load-gc-region buf 'rcx)
      (emit-mov-reg-mem buf 'rdx 'rcx modus.mvm::+gc-off-from-start+)
      (emit-mov-reg-mem buf 'rcx 'rcx modus.mvm::+gc-off-space-size+)
      (emit-add-reg-reg buf 'rdx 'rcx)
      (emit-shr-reg-imm buf 'rcx 4)
      (emit-cmp-reg-imm buf 'rcx (x64-gc-limit-margin))
      (emit-jcc buf :be capped)
      (emit-mov-reg-imm buf 'rcx (x64-gc-limit-margin))
      (emit-label buf capped)
      (emit-sub-reg-reg buf 'rdx 'rcx)              ; rdx = the guarded end
      (emit-cmp-reg-reg buf 'rax 'rdx)
      (emit-jcc buf :ae full)
      (emit-mov-reg-reg buf 'rcx 'rax)
      (emit-add-reg-imm buf 'rcx *x64-gc-budget*)
      (emit-cmp-reg-reg buf 'rcx 'rdx)
      (emit-jcc buf :be below)
      (emit-mov-reg-reg buf 'rcx 'rdx)
      (emit-label buf below)
      (emit-mov-reg-reg buf 'r14 'rcx)
      (emit-pop buf 'rdx)
      (emit-pop buf 'rcx)
      (emit-ret buf)
      (emit-label buf full)
      (emit-pop buf 'rdx)
      (emit-pop buf 'rcx))))

(defun x64-gc-limit-margin ()
  "Upper bound on the bytes the allocation limit stops short of each
   semispace's end (see the LIMIT HEADROOM note in EMIT-GC-TRAMPOLINE); the
   trampoline uses min(this, space_size/16).  16 MB, the existing guard size,
   on hosted Linux AND bare metal: boot-x64's semispaces are adjacent too
   (from-space ends at to_start), so bare had the identical straddle.
   boot-x64 / boot-linux-x64 apply the same margin to the boot-time R14."
  #x1000000)

;;; ============================================================
;;; GENERATIONAL GC: THE COLLECTOR ARMS (docs/generational-gc.md, x64 port)
;;; ============================================================
;;; The AArch64 design, the AArch64 words, the AArch64 state machine; only the
;;; registers differ.  For the whole of a REGION-0 collection with promotion:
;;;   R12 = the old area's bump pointer (0 = this collection promotes nothing)
;;;   R14 = the SURVIVOR MARK: a from-space object below it is promoted
;;;         (0 = none, all ones = everything: a major's phase 1)
;;;   meta+80 = the promotion BOUND (the area's end, clipped by the ceiling)
;;;   meta+88 = the GAP between the two young halves (EMIT-X64-MAJOR-STEP)
;;; R12/R14 are the collector's own until the swap (EMIT-GC-TRAMPOLINE's
;;; register note); scan_word and copy_object preserve both.  Every arm is a
;;; no-op unless (X64-GEN-GC-P), so other builds emit what they always did.

(defun %gen-meta (buf reg skip)
  "REG := the card vector's meta (its data), or jump to SKIP when there is none."
  (emit-mov-reg-abs buf reg +x64-gen-card-root+)
  (emit-test-reg-reg buf reg reg)
  (emit-jcc buf :e skip)
  (emit-add-reg-imm buf reg 7))

(defun %gen-unless-region-0 (buf reg skip)
  "REG := the active region's block; jump to SKIP unless it is region 0's."
  (emit-load-gc-region buf reg)
  (emit-cmp-reg-imm buf reg modus.mvm::+gc-region-0-base+)
  (emit-jcc buf :ne skip))

(defun %gen-load-shr1 (buf reg addr)
  "REG := [ADDR] >> 1 (an old-space / request word, stored <<1)."
  (emit-mov-reg-abs buf reg addr)
  (emit-sar-reg-imm buf reg 1))

(defun %gen-store-shl1 (buf addr reg scratch)
  "[ADDR] := REG << 1."
  (emit-mov-reg-reg buf scratch reg)
  (emit-shl-reg-imm buf scratch 1)
  (emit-mov-abs-reg buf addr scratch))

(defun %gen-clip-ceiling (buf reg base meta scratch)
  "REG := the meta's CEILING (+72) when it lies inside (BASE, REG)."
  (let ((skip (make-label)))
    (emit-mov-reg-mem buf scratch meta 72)
    (emit-cmp-reg-reg buf scratch base)
    (emit-jcc buf :be skip)                       ; 0, or at/below the base
    (emit-cmp-reg-reg buf reg scratch)
    (emit-jcc buf :be skip)
    (emit-mov-reg-reg buf reg scratch)
    (emit-label buf skip)))

(defun emit-x64-promo-setup (buf)
  "R12 / R14 / meta+80 for this collection (above).  RAX, RSI, RDI, RDX."
  (when (x64-gen-gc-p)
    (let ((done (make-label)) (all (make-label)) (bump (make-label)) (second (make-label)))
      (emit-bytes buf #x4D #x31 #xE4)                 ; xor r12, r12
      (emit-bytes buf #x4D #x31 #xF6)                 ; xor r14, r14
      (%gen-unless-region-0 buf 'rax done)
      (%gen-meta buf 'rsi done)
      (emit-mov-reg-abs buf 'rax +x64-gen-cards-addr+)
      (emit-test-reg-reg buf 'rax 'rax)
      (emit-jcc buf :e done)
      (emit-mov-reg-mem buf 'rax 'rsi 24)             ; major state
      (emit-cmp-reg-imm buf 'rax 1)
      (emit-jcc buf :e all)
      (emit-cmp-reg-imm buf 'rax 4)
      (emit-jcc buf :e all)
      (emit-cmp-reg-imm buf 'rax 8)                   ; the second pass of a minor
      (emit-jcc buf :ae second)                       ; (EMIT-X64-MAJOR-STEP)
      (emit-mov-reg-mem buf 'rax 'rsi 56)             ; promotion on?
      (emit-test-reg-reg buf 'rax 'rax)
      (emit-jcc buf :e done)
      (emit-mov-reg-mem buf 'r14 'rsi 16)             ; the survivor mark
      (emit-jmp buf bump)
      (emit-label buf all)                            ; a major's phase 1
      (emit-add-reg-imm buf 'rax 6)
      (emit-mov-mem-reg buf 'rsi 'rax 24)
      (emit-label buf second)
      ;; EVERYTHING, the lock arena included (it can lie above from_end):
      ;; translate-aarch64's EMIT-AARCH64-PROMO-SETUP has the measurement.
      (emit-bytes buf #x49 #xC7 #xC6 #xFF #xFF #xFF #xFF) ; mov r14, -1
      (emit-label buf bump)
      (%gen-load-shr1 buf 'r12 +x64-gen-old-hi-addr+)
      (emit-mov-reg-abs buf 'rax +x64-gen-area-addr+)
      (emit-mov-reg-mem buf 'rdi 'rsi 8)              ; area size
      (emit-add-reg-reg buf 'rdi 'rax)
      (%gen-clip-ceiling buf 'rdi 'rax 'rsi 'rdx)
      (emit-mov-mem-reg buf 'rsi 'rdi 80)             ; the bound
      (emit-label buf done))))

(defun emit-x64-promo-fail (buf)
  "copy_object found no room in the old area: promote nothing more this
   collection, count a failure, and ask for a major (or abort phase 1: 7 -> 3,
   10 -> 6).  RAX and R9 only -- the caller's RDX/RSI/R8 are live."
  (let ((out (make-label)) (abort (make-label)) (store (make-label)))
    (emit-bytes buf #x4D #x31 #xF6)                   ; xor r14, r14
    (%gen-meta buf 'r9 out)
    (emit-bytes buf #x49 #xFF #x41 #x20)              ; inc qword [r9+32]
    (emit-mov-reg-mem buf 'rax 'r9 24)
    (emit-cmp-reg-imm buf 'rax 7)
    (emit-jcc buf :e abort)
    (emit-cmp-reg-imm buf 'rax 10)
    (emit-jcc buf :e abort)
    (emit-test-reg-reg buf 'rax 'rax)
    (emit-jcc buf :ne out)
    (emit-mov-reg-imm buf 'rax 1)
    (emit-jmp buf store)
    (emit-label buf abort)
    (emit-sub-reg-imm buf 'rax 4)
    (emit-label buf store)
    (emit-mov-mem-reg buf 'r9 'rax 24)
    (emit-label buf out)))

;;; A FORWARD is the first word of a from-space object overwritten with
;;; (new-address | #xF).  The low nibble alone does not say so: a cons's car is
;;; a value slot, and the interpreter keeps RAW machine words as values
;;; (interp.lisp REG-SET; its operand stack is a Lisp list), so a raw odd word
;;; can be a car.  Taken for a forward, it returned (word & ~15) | tag -- an
;;; address in no space -- and left the cons uncopied, its memory reused
;;; (test/gc-raw-car.lisp; the 32-bit collectors' fix, same rule).  So a forward
;;; must also NAME A COPY MADE THIS COLLECTION: in [to_start, R13), or with
;;; generational GC in the old area's promotions [old_hi at entry, R12) or (a
;;; major's phase 2, which chases it) in from-space [RBX, RCX).
(defun emit-x64-fwd-test (buf fwd-label)
  "RAX = the first word of the from-space object.  Jump to FWD-LABEL iff it is
   a forward (above); fall through otherwise.  Clobbers R8 and R9 only."
  (let ((no (make-label)) (not-to (make-label)))
    (emit-mov-reg-reg buf 'r8 'rax)
    (emit-and-reg-imm buf 'r8 #x0F)
    (emit-cmp-reg-imm buf 'r8 #x0F)
    (emit-jcc buf :ne no)
    (emit-mov-reg-reg buf 'r8 'rax)
    (emit-and-reg-imm buf 'r8 -16)
    (emit-load-gc-region buf 'r9)
    (emit-mov-reg-mem buf 'r9 'r9 modus.mvm::+gc-off-to-start+)
    (emit-cmp-reg-reg buf 'r8 'r9)
    (emit-jcc buf :b not-to)
    (emit-cmp-reg-reg buf 'r8 'r13)
    (emit-jcc buf :b fwd-label)
    (emit-label buf not-to)
    (when (x64-gen-gc-p)
      (let ((not-old (make-label)))
        (emit-test-reg-reg buf 'r12 'r12)
        (emit-jcc buf :e not-old)
        (%gen-load-shr1 buf 'r9 +x64-gen-old-hi-addr+)
        (emit-cmp-reg-reg buf 'r8 'r9)
        (emit-jcc buf :b not-old)
        (emit-cmp-reg-reg buf 'r8 'r12)
        (emit-jcc buf :b fwd-label)
        (emit-label buf not-old))
      (emit-cmp-reg-reg buf 'r8 'rbx)
      (emit-jcc buf :b no)
      (emit-cmp-reg-reg buf 'r8 'rcx)
      (emit-jcc buf :b fwd-label))
    (emit-label buf no)))

(defun emit-x64-page-fwd-test (buf fwd-label)
  "EMIT-X64-FWD-TEST for the page-based pinning collector, whose to-space is
   this collection's TO-RUN PAGES (descriptor 3), not one range: jump to
   FWD-LABEL iff RAX ends in #xF and names a to-run page.  Clobbers R8, R9."
  (let ((no (make-label)))
    (emit-mov-reg-reg buf 'r8 'rax)
    (emit-and-reg-imm buf 'r8 #x0F)
    (emit-cmp-reg-imm buf 'r8 #x0F)
    (emit-jcc buf :ne no)
    (emit-mov-reg-reg buf 'r9 'rax)
    (emit-and-reg-imm buf 'r9 -16)
    (emit-mov-reg-abs buf 'r8 +mcgc-cfg-page-base-addr+)
    (emit-cmp-reg-reg buf 'r9 'r8)
    (emit-jcc buf :b no)
    (emit-sub-reg-reg buf 'r9 'r8)
    (emit-shr-reg-imm buf 'r9 +mcgc-page-shift+)
    (emit-mov-reg-abs buf 'r8 +mcgc-cfg-page-count-addr+)
    (emit-cmp-reg-reg buf 'r9 'r8)
    (emit-jcc buf :ae no)
    (emit-mov-reg-abs buf 'r8 +mcgc-cfg-descriptor-addr+)
    (emit-bytes buf #x4F #x0F #xB6 #x04 #x08)          ; movzx r8, byte [r8+r9]
    (emit-and-reg-imm buf 'r8 3)
    (emit-cmp-reg-imm buf 'r8 3)
    (emit-jcc buf :e fwd-label)
    (emit-label buf no)))

(defun emit-x64-copy-cdrs (buf done)
  "The cons just copied is the last thing in to-space, [R13-16, R13); RAX = its tagged pointer,
   the result.  Copy the conses its CDR leads to right behind it, each where the walk of the list
   will want it, until one is no cons, not from-space's, or moved already; jump to DONE.
   Left to the scan, breadth first, a list's cells lay as far apart as the heap is wide: 7 ns a
   cell to walk among a hundred other lists, and 20 in cortez, where one packed takes 2.  A cell
   whose CDR is not followed here keeps it as it was, for the scan.  The checks are scan_word's.
   Clobbers RSI, RDX, R8, R9."
  (let ((next (make-label)) (end (make-label)))
    (emit-push buf 'rax)
    (emit-label buf next)
    (emit-mov-reg-mem buf 'rsi 'r13 -8)               ; the last copied cell's cdr
    (emit-mov-reg-reg buf 'rax 'rsi)
    (emit-and-reg-imm buf 'rax #x0F)
    (emit-cmp-reg-imm buf 'rax 1)
    (emit-jcc buf :ne end)
    (emit-and-reg-imm buf 'rsi -16)
    (emit-cmp-reg-reg buf 'rsi 'rbx)
    (emit-jcc buf :b end)
    (emit-cmp-reg-reg buf 'rsi 'rcx)
    (emit-jcc buf :ae end)
    (emit-cmp-reg-reg buf 'rsi 'r14)                  ; one to be promoted goes elsewhere
    (emit-jcc buf :b end)
    (when (mcgc-collector-on-p)
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-mcgc-validate-or-jump buf 'rax end)
      (when (mcgc-kind-check-on-p)
        (emit-mcgc-cons-kind-or-jump buf 'rax t end)))
    (emit-mov-reg-mem buf 'rax 'rsi 0)
    (emit-x64-fwd-test buf end)
    (emit-mov-mem-reg buf 'r13 'rax 0)
    (emit-mov-reg-mem buf 'rax 'rsi 8)
    (emit-mov-mem-reg buf 'r13 'rax 8)
    (when (mcgc-collector-on-p)
      (emit-mcgc-set-copy-bit buf 'r13))
    (emit-mcgc-set-cons-bit-copy buf 'r13)
    (emit-mov-reg-reg buf 'rdx 'r13)
    (emit-or-reg-imm buf 'rdx #x0F)
    (emit-mov-mem-reg buf 'rsi 'rdx 0)                ; forward
    (emit-mov-reg-reg buf 'rdx 'r13)
    (emit-or-reg-imm buf 'rdx 1)
    (emit-mov-mem-reg buf 'r13 'rdx -8)               ; the cell before points at it
    (emit-add-reg-imm buf 'r13 16)
    (emit-jmp buf next)
    (emit-label buf end)
    (emit-pop buf 'rax)
    (emit-jmp buf done)))

(defun emit-x64-gen-copy-object (buf copy-label)
  "copy_object for a build with generational GC: the SIZE first, then the
   destination -- the old area's bump R12 when the source lies below the
   survivor mark R14 and the object fits under the bound, else to-space R13 --
   then one copy.  Same contract as the plain one: RAX = tagged from-space
   pointer in, the new tagged pointer out; clobbers RAX, RSI, RDX, R8, R9;
   preserves RBX, RCX, RDI, R10, R11, RBP (and advances R12 or R13)."
  (let ((is-obj (make-label)) (sized (make-label)) (fwd (make-label))
        (bogus (make-label)) (done (make-label)) (young (make-label))
        (chosen (make-label)) (fail (make-label)) (copy-obj (make-label))
        (u8 (make-label)) (f32 (make-label)) (gen-size (make-label)))
    (emit-label buf copy-label)
    (emit-mov-reg-reg buf 'rdx 'rax)                  ; rdx = tagged source
    (emit-mov-reg-reg buf 'rsi 'rdx)
    (emit-and-reg-imm buf 'rsi -16)                   ; rsi = raw source
    (emit-mov-reg-mem buf 'rax 'rsi 0)
    (emit-x64-fwd-test buf fwd)                       ; already forwarded
    (emit-mov-reg-reg buf 'r8 'rdx)
    (emit-and-reg-imm buf 'r8 #x0F)
    (emit-cmp-reg-imm buf 'r8 1)
    (emit-jcc buf :ne is-obj)
    (emit-mov-reg-imm buf 'r8 16)                     ; a cons
    (emit-jmp buf sized)
    ;; ---- an object: copy_object's size rules ----
    (emit-label buf is-obj)
    (emit-mov-reg-reg buf 'r8 'rax)
    (emit-shr-reg-imm buf 'r8 8)                      ; count
    (emit-mov-reg-reg buf 'r9 'rax)
    (emit-and-reg-imm buf 'r9 #xFF)                   ; subtag
    (emit-cmp-reg-imm buf 'r9 #x11)
    (emit-jcc buf :e u8)
    (emit-cmp-reg-imm buf 'r9 #x13)
    (emit-jcc buf :e u8)
    (emit-cmp-reg-imm buf 'r9 #x12)
    (emit-jcc buf :e f32)
    (emit-cmp-reg-imm buf 'r9 #x15)
    (emit-jcc buf :e f32)
    (emit-cmp-reg-imm buf 'r9 #x17)          ; u32 vector: 4 bytes/element
    (emit-jcc buf :e f32)
    (emit-add-reg-imm buf 'r8 2)
    (emit-shl-reg-imm buf 'r8 3)
    (emit-jmp buf gen-size)
    (emit-label buf f32)
    (emit-shl-reg-imm buf 'r8 2)
    (emit-label buf u8)
    (emit-add-reg-imm buf 'r8 16)
    (emit-label buf gen-size)
    (emit-add-reg-imm buf 'r8 15)
    (emit-and-reg-imm buf 'r8 -16)
    ;; the conservative-scan sanity guard (see the plain copy_object)
    (let ((ok (make-label)))
      (when *x64-stw*
        (emit-cmp-reg-reg buf 'rsi 'rbx)
        (emit-jcc buf :b ok)
        (emit-cmp-reg-reg buf 'rsi 'rcx)
        (emit-jcc buf :ae ok))
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-add-reg-reg buf 'rax 'r8)
      (emit-cmp-reg-reg buf 'rax 'rcx)
      (emit-jcc buf :a bogus)
      (emit-label buf ok))
    ;; ---- the destination: R9 ----
    (emit-label buf sized)
    (emit-cmp-reg-reg buf 'rsi 'r14)
    (emit-jcc buf :ae young)                          ; at/above the mark (or none)
    (emit-mov-reg-abs buf 'rax +x64-gen-card-root+)
    (emit-mov-reg-mem buf 'rax 'rax 87)               ; meta+80: the bound
    (emit-sub-reg-reg buf 'rax 'r12)                  ; room
    (emit-cmp-reg-reg buf 'rax 'r8)
    (emit-jcc buf :b fail)
    (emit-mov-reg-reg buf 'r9 'r12)
    (emit-add-reg-reg buf 'r12 'r8)
    (emit-jmp buf chosen)
    (emit-label buf fail)
    (emit-x64-promo-fail buf)
    (emit-label buf young)
    (emit-mov-reg-reg buf 'r9 'r13)
    (emit-add-reg-reg buf 'r13 'r8)
    (emit-label buf chosen)
    (when (mcgc-collector-on-p)
      (emit-mcgc-set-copy-bit buf 'r9))
    (emit-mov-reg-reg buf 'rax 'rdx)
    (emit-and-reg-imm buf 'rax #x0F)
    (emit-cmp-reg-imm buf 'rax 1)
    (emit-jcc buf :ne copy-obj)
    ;; ---- a cons ----
    (emit-mcgc-set-cons-bit-copy buf 'r9)
    (emit-mov-reg-mem buf 'rax 'rsi 0)
    (emit-mov-mem-reg buf 'r9 'rax 0)
    (emit-mov-reg-mem buf 'rax 'rsi 8)
    (emit-mov-mem-reg buf 'r9 'rax 8)
    (emit-mov-reg-reg buf 'rdx 'r9)
    (emit-or-reg-imm buf 'rdx #x0F)
    (emit-mov-mem-reg buf 'rsi 'rdx 0)                ; forward
    (emit-mov-reg-reg buf 'rax 'r9)
    (emit-or-reg-imm buf 'rax 1)
    (emit-cmp-reg-reg buf 'rsi 'r14)
    (emit-jcc buf :b done)                            ; promoted: the old area's own scan
    (emit-x64-copy-cdrs buf done)
    ;; ---- an object: REP MOVSQ ----
    (emit-label buf copy-obj)
    (emit-push buf 'rdi)
    (emit-push buf 'rcx)
    (emit-mov-reg-reg buf 'rdi 'r9)
    (emit-mov-reg-reg buf 'rcx 'r8)
    (emit-shr-reg-imm buf 'rcx 3)
    (emit-bytes buf #xF3 #x48 #xA5)                   ; rep movsq
    (emit-pop buf 'rcx)
    (emit-pop buf 'rdi)
    (emit-mov-reg-reg buf 'rsi 'rdx)
    (emit-and-reg-imm buf 'rsi -16)
    (emit-mov-reg-reg buf 'rdx 'r9)
    (emit-or-reg-imm buf 'rdx #x0F)
    (emit-mov-mem-reg buf 'rsi 'rdx 0)                ; forward
    (emit-mov-reg-reg buf 'rax 'r9)
    (emit-or-reg-imm buf 'rax 9)
    (emit-jmp buf done)
    ;; ---- already forwarded: the new address, the original tag ----
    (emit-label buf fwd)
    (emit-and-reg-imm buf 'rax -16)
    ;; A forward INTO THIS COLLECTION'S FROM-SPACE is a major's phase-1
    ;; promotion seen from phase 2, whose from-space is the old area: a lock-
    ;; arena object phase 1 evacuated into the old area, named by a slot phase
    ;; 1 did not visit.  That address is about to be vacated too, so chase it
    ;; (it is copied now, or its own phase-2 forward taken).  Returning it
    ;; left the slot in the old area that phase 2 hands to the young pair
    ;; (gc-major-threads: young pointers on clean cards, all at the old
    ;; area's end -- where phase 1 promotes).  Never true outside phase 2: a
    ;; forward otherwise points into to-space or the old area, never from.
    (let ((settled (make-label)))
      (emit-cmp-reg-reg buf 'rax 'rbx)
      (emit-jcc buf :b settled)
      (emit-cmp-reg-reg buf 'rax 'rcx)
      (emit-jcc buf :ae settled)
      (emit-mov-reg-reg buf 'r8 'rdx)
      (emit-and-reg-imm buf 'r8 #x0F)
      (emit-or-reg-reg buf 'rax 'r8)
      (emit-jmp buf copy-label)
      (emit-label buf settled))
    (emit-mov-reg-reg buf 'r8 'rdx)
    (emit-and-reg-imm buf 'r8 #x0F)
    (emit-or-reg-reg buf 'rax 'r8)
    (emit-jmp buf done)
    (emit-label buf bogus)
    (emit-mov-reg-reg buf 'rax 'rdx)
    (emit-label buf done)
    (emit-ret buf)))

(defun %gen-kind-test (buf cons-label)
  "Jump to CONS-LABEL if the object start at RDI carries the CONS-KIND bit.
   RAX, RSI."
  (emit-mov-reg-reg buf 'rax 'rdi)
  (emit-bytes buf #x48 #x2B #x04 #x25)                ; sub rax, [page_base]
  (emit-u32 buf +mcgc-cfg-page-base-addr+)
  (emit-shr-reg-imm buf 'rax 4)
  (emit-mov-reg-abs buf 'rsi +mcgc-cfg-bitmap-addr+)
  (emit-x64-add-kind-delta buf 'rsi)                  ; add rsi, [kind delta]
  (emit-bytes buf #x48 #x0F #xA3 #x06)                ; bt [rsi], rax
  (emit-jcc buf :c cons-label))

(defun %gen-header-size (buf)
  "The header at [RDI]: RSI := subtag, RAX := the object's aligned size.  RDX."
  (let ((u8 (make-label)) (f32 (make-label)) (have (make-label)))
    (emit-mov-reg-mem buf 'rdx 'rdi 0)
    (emit-bytes buf #x0F #xB6 #xF2)                   ; movzx esi, dl
    (emit-shr-reg-imm buf 'rdx 8)
    (emit-cmp-reg-imm buf 'rsi #x11)
    (emit-jcc buf :e u8)
    (emit-cmp-reg-imm buf 'rsi #x13)
    (emit-jcc buf :e u8)
    (emit-cmp-reg-imm buf 'rsi #x12)
    (emit-jcc buf :e f32)
    (emit-cmp-reg-imm buf 'rsi #x15)
    (emit-jcc buf :e f32)
    (emit-cmp-reg-imm buf 'rsi #x17)          ; u32 vector: 4 bytes/element
    (emit-jcc buf :e f32)
    (emit-bytes buf #x48 #x8D #x04 #xD5 #x10 #x00 #x00 #x00) ; lea rax, [rdx*8+16]
    (emit-jmp buf have)
    (emit-label buf f32)
    (emit-shl-reg-imm buf 'rdx 2)
    (emit-label buf u8)
    (emit-bytes buf #x48 #x8D #x42 #x10)              ; lea rax, [rdx+16]
    (emit-label buf have)
    (emit-add-reg-imm buf 'rax 15)
    (emit-and-reg-imm buf 'rax -16)))

(defun %gen-obj-size (buf)
  "RAX := the aligned size of the object at RDI (16 for a cons).  RSI, RDX."
  (let ((cons (make-label)) (done (make-label)))
    (%gen-kind-test buf cons)
    (%gen-header-size buf)
    (emit-jmp buf done)
    (emit-label buf cons)
    (emit-mov-reg-imm buf 'rax 16)
    (emit-label buf done)))

(defun emit-x64-crossing-fill (buf dirty)
  "For the objects in [RDI, R11): their crossing entries, and their cards --
   DIRTY (0) every card an object overlaps, or CLEAN (1) every card whose
   first byte one covers.  R8 cards, R9 crossing, R10 area (kept).
   Clobbers RAX, RCX, RDX, RSI, RDI."
  (let ((l (make-label)) (done (make-label)) (kl (make-label)) (kdone (make-label))
        (cl (make-label)) (cdone (make-label)))
    (emit-label buf l)
    (emit-cmp-reg-reg buf 'rdi 'r11)
    (emit-jcc buf :ae done)
    (%gen-obj-size buf)
    (emit-mov-reg-reg buf 'rdx 'rdi)
    (emit-sub-reg-reg buf 'rdx 'r10)                  ; offset in the area
    (emit-add-reg-reg buf 'rdi 'rax)                  ; next object
    (emit-mov-reg-reg buf 'rsi 'rdx)
    (emit-add-reg-reg buf 'rsi 'rax)
    (emit-sub-reg-imm buf 'rsi 1)
    (emit-shr-reg-imm buf 'rsi 9)                     ; last card
    (emit-mov-reg-reg buf 'rcx 'rdx)
    (unless dirty (emit-add-reg-imm buf 'rcx 511))
    (emit-shr-reg-imm buf 'rcx 9)                     ; first card to mark
    (emit-label buf kl)
    (emit-cmp-reg-reg buf 'rcx 'rsi)
    (emit-jcc buf :a kdone)
    (emit-bytes buf #x41 #xC6 #x04 #x08 (if dirty 0 1)) ; mov byte [r8+rcx], 0/1
    (emit-add-reg-imm buf 'rcx 1)
    (emit-jmp buf kl)
    (emit-label buf kdone)
    (emit-mov-reg-reg buf 'rax 'rdx)
    (emit-shr-reg-imm buf 'rax 4)                     ; the crossing value
    (emit-mov-reg-reg buf 'rcx 'rdx)
    (emit-add-reg-imm buf 'rcx 511)
    (emit-shr-reg-imm buf 'rcx 9)                     ; first card it starts
    (emit-label buf cl)
    (emit-cmp-reg-reg buf 'rcx 'rsi)
    (emit-jcc buf :a cdone)
    (emit-bytes buf #x41 #x89 #x04 #x89)              ; mov [r9+rcx*4], eax
    (emit-add-reg-imm buf 'rcx 1)
    (emit-jmp buf cl)
    (emit-label buf cdone)
    (emit-jmp buf l)
    (emit-label buf done)))

(defun emit-x64-old-card-scan (buf scan-word-label)
  "Scan the old space's DIRTY cards (R11 = old_hi on entry): for each, start
   at the object the crossing table says covers its first byte, walk objects to
   the card's end, and SCAN_WORD only the pointer slots inside the card.  A card
   none of whose slots then points into to-space is cleaned.  R11 is the card,
   RDI the object, R10 the slot; RDX (stack_base) is saved around it.  Frame:
   [0] card start [8] card end [16] slot limit [24] old_hi [32] cards in use
   [40] area [48] crossing [56] next object [64] young flag [72] card bytes
   [80] to_start [88] to-space size, the gap included."
  (let ((l-card (make-label)) (single (make-label)) (next (make-label))
        (done (make-label)) (endok (make-label)) (l-obj (make-label))
        (objdone (make-label)) (is-cons (make-label)) (cskip (make-label))
        (nextobj (make-label)) (lo-ok (make-label)) (hi-ok (make-label))
        (sloop (make-label)) (leaf (make-label)))
    (flet ((ld (reg off) (emit-mov-reg-mem buf reg 'rsp off))
           (st (off reg) (emit-mov-mem-reg buf 'rsp reg off))
           (scan-slot ()
             ;; SCAN_WORD [R10] if it can hold a pointer; then the young check
             (let ((skip (make-label)))
               (emit-mov-reg-mem buf 'rax 'r10 0)
               (emit-and-reg-imm buf 'rax 7)
               (emit-cmp-reg-imm buf 'rax 1)
               (emit-jcc buf :ne skip)
               (emit-mov-reg-reg buf 'rax 'r10)
               (emit-call buf scan-word-label)
               (emit-mov-reg-mem buf 'rax 'r10 0)
               (emit-mov-reg-reg buf 'rsi 'rax)
               (emit-and-reg-imm buf 'rsi 7)
               (emit-cmp-reg-imm buf 'rsi 1)
               (emit-jcc buf :ne skip)
               (let ((young (make-label)))
                 (emit-mov-reg-reg buf 'rsi 'rax)
                 (x64-stw-rm buf '(#x2B) 6 'rsp 80)           ; sub rsi, [to_start]
                 (x64-stw-rm buf '(#x3B) 6 'rsp 88)           ; cmp rsi, [size]
                 (emit-jcc buf :b young)
                 ;; A pointer into the LOCK ARENA is young too: a collection
                 ;; that found the runtime lock held did not evacuate it, and
                 ;; the next one that does moves the object -- through this
                 ;; slot only if its card is still dirty.  Cleaned, the slot
                 ;; was left at the rewound arena (gc-major-threads' card
                 ;; audit, ~1 run in 75 with two interning workers).
                 (emit-mov-reg-abs buf 'rsi +x64-lock-arena-words-slot+)
                 (emit-test-reg-reg buf 'rsi 'rsi)
                 (emit-jcc buf :e skip)
                 (x64-stw-rm buf '(#x3B) 0 'rsi 0)            ; cmp rax, [arena base]
                 (emit-jcc buf :b skip)
                 (x64-stw-rm buf '(#x3B) 0 'rsi #x10)         ; cmp rax, [arena end]
                 (emit-jcc buf :ae skip)
                 (emit-label buf young))
               (emit-mov-reg-imm buf 'rax 1)
               (emit-mov-mem-reg buf 'rsp 'rax 64)
               (emit-label buf skip))))
      (emit-push buf 'rdx)
      (emit-sub-reg-imm buf 'rsp 96)
      (st 24 'r11)
      (emit-mov-reg-abs buf 'rax +x64-gen-cards-addr+)  (st 72 'rax)
      (emit-mov-reg-abs buf 'rax +x64-gen-area-addr+)   (st 40 'rax)
      (emit-mov-reg-abs buf 'rsi +x64-gen-crossing-addr+) (st 48 'rsi)
      (emit-mov-reg-reg buf 'rsi 'r11)
      (emit-sub-reg-reg buf 'rsi 'rax)
      (emit-add-reg-imm buf 'rsi 511)
      (emit-shr-reg-imm buf 'rsi 9)
      (st 32 'rsi)                                    ; cards in use
      (emit-load-gc-region buf 'rax)
      (emit-mov-reg-mem buf 'rsi 'rax modus.mvm::+gc-off-to-start+) (st 80 'rsi)
      ;; and the gap after it, which the lock arena's objects may be copied into
      ;; (EMIT-X64-MAJOR-STEP): with a slot naming one taken for clean, a second
      ;; pass left the slot behind when it moved the object.
      (emit-mov-reg-mem buf 'rsi 'rax modus.mvm::+gc-off-space-size+)
      (ld 'rax 72)
      (x64-stw-rm buf '(#x03) 6 'rax -40)             ; add rsi, [meta+88]
      (st 88 'rsi)
      (emit-bytes buf #x4D #x31 #xDB)                 ; xor r11, r11
      (emit-label buf l-card)
      (ld 'rax 32)
      (emit-cmp-reg-reg buf 'r11 'rax)
      (emit-jcc buf :ae done)
      ;; eight clean cards at once
      (emit-mov-reg-reg buf 'rsi 'r11)
      (emit-add-reg-imm buf 'rsi 8)
      (emit-cmp-reg-reg buf 'rsi 'rax)
      (emit-jcc buf :a single)
      (ld 'rax 72)
      (emit-bytes buf #x4A #x8B #x04 #x18)            ; mov rax, [rax+r11]
      (emit-mov-reg-imm buf 'rsi #x0101010101010101)
      (emit-cmp-reg-reg buf 'rax 'rsi)
      (emit-jcc buf :ne single)
      (emit-add-reg-imm buf 'r11 8)
      (emit-jmp buf l-card)
      (emit-label buf single)
      (ld 'rax 72)
      (emit-bytes buf #x42 #x0F #xB6 #x04 #x18)       ; movzx eax, byte [rax+r11]
      (emit-test-reg-reg buf 'rax 'rax)
      (emit-jcc buf :ne next)
      ;; ---- a dirty card ----
      (emit-mov-reg-reg buf 'rax 'r11)
      (emit-shl-reg-imm buf 'rax 9)
      (ld 'rsi 40)
      (emit-add-reg-reg buf 'rax 'rsi)
      (st 0 'rax)                                     ; card start
      (emit-add-reg-imm buf 'rax 512)
      (ld 'rsi 24)
      (emit-cmp-reg-reg buf 'rax 'rsi)
      (emit-jcc buf :be endok)
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-label buf endok)
      (st 8 'rax)                                     ; card end (<= old_hi)
      (emit-mov-reg-imm buf 'rax 0)
      (st 64 'rax)
      (ld 'rax 48)
      (emit-bytes buf #x42 #x8B #x04 #x98)            ; mov eax, [rax+r11*4]
      (emit-shl-reg-imm buf 'rax 4)
      (ld 'rsi 40)
      (emit-add-reg-reg buf 'rax 'rsi)
      (emit-mov-reg-reg buf 'rdi 'rax)                ; the covering object
      (emit-label buf l-obj)
      (ld 'rax 8)
      (emit-cmp-reg-reg buf 'rdi 'rax)
      (emit-jcc buf :ae objdone)
      (%gen-kind-test buf is-cons)
      (%gen-header-size buf)
      (emit-add-reg-reg buf 'rax 'rdi)
      (st 56 'rax)                                    ; next object
      (dolist (s '(#x10 #x11 #x12 #x13 #x14 #x15 #x16 #x17 #x18 #x31 #x60 #x64 #x65 #x66))
        (emit-cmp-reg-imm buf 'rsi s)
        (emit-jcc buf :e leaf))
      ;; slots [max(obj+16, card start), min(obj+16+count*8, card end))
      (emit-mov-reg-mem buf 'rdx 'rdi 0)
      (emit-shr-reg-imm buf 'rdx 8)
      (emit-lea buf 'r10 'rdi 16)
      (ld 'rax 0)
      (emit-cmp-reg-reg buf 'r10 'rax)
      (emit-jcc buf :ae lo-ok)
      (emit-mov-reg-reg buf 'r10 'rax)
      (emit-label buf lo-ok)
      (emit-bytes buf #x48 #x8D #x44 #xD7 #x10)       ; lea rax, [rdi+rdx*8+16]
      (ld 'rsi 8)
      (emit-cmp-reg-reg buf 'rax 'rsi)
      (emit-jcc buf :be hi-ok)
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-label buf hi-ok)
      (st 16 'rax)
      (emit-label buf sloop)
      (ld 'rax 16)
      (emit-cmp-reg-reg buf 'r10 'rax)
      (emit-jcc buf :ae nextobj)
      (scan-slot)
      (emit-add-reg-imm buf 'r10 8)
      (emit-jmp buf sloop)
      (emit-label buf leaf)
      (emit-label buf nextobj)
      (ld 'rdi 56)
      (emit-jmp buf l-obj)
      ;; a cons: 16 bytes inside one card, so in this card or wholly before it
      (emit-label buf is-cons)
      (ld 'rax 0)
      (emit-cmp-reg-reg buf 'rdi 'rax)
      (emit-jcc buf :b cskip)
      (emit-mov-reg-reg buf 'r10 'rdi)
      (scan-slot)
      (emit-lea buf 'r10 'rdi 8)
      (scan-slot)
      (emit-label buf cskip)
      (emit-add-reg-imm buf 'rdi 16)
      (emit-jmp buf l-obj)
      ;; clean unless a slot still points at a young object
      (emit-label buf objdone)
      (ld 'rax 64)
      (emit-test-reg-reg buf 'rax 'rax)
      (emit-jcc buf :ne next)
      (ld 'rax 72)
      (emit-bytes buf #x42 #xC6 #x04 #x18 #x01)       ; mov byte [rax+r11], 1
      (emit-label buf next)
      (emit-add-reg-imm buf 'r11 1)
      (emit-jmp buf l-card)
      (emit-label buf done)
      (emit-add-reg-imm buf 'rsp 96)
      (emit-pop buf 'rdx))))

(defun emit-x64-old-space-walk (buf scan-word-label)
  "Region 0 with an old space: scan its dirty cards, or with no card table
   walk all of [old_lo, old_hi) as roots.  R10/R11 are the walk's."
  (when (x64-gen-gc-p)
    (let ((skip (make-label)) (cards (make-label)))
      (%gen-unless-region-0 buf 'rax skip)
      (%gen-load-shr1 buf 'r11 +x64-gen-old-hi-addr+)
      (emit-test-reg-reg buf 'r11 'r11)
      (emit-jcc buf :e skip)
      (emit-mov-reg-abs buf 'rax +x64-gen-cards-addr+)
      (emit-test-reg-reg buf 'rax 'rax)
      (emit-jcc buf :ne cards)
      (%gen-load-shr1 buf 'r10 +x64-gen-old-lo-addr+)
      (emit-x64-flat-walk buf scan-word-label 'r11)
      (emit-jmp buf skip)
      (emit-label buf cards)
      (emit-x64-old-card-scan buf scan-word-label)
      (emit-label buf skip))))

(defun emit-x64-gen-cheney (buf scan-word-label)
  "The Cheney scan over BOTH destinations: to-space from R10 to R13, and what
   was promoted this collection, from old_hi at entry to R12, until neither
   grows.  The promotion cursor lives at [rsp]."
  (let ((l (make-label)) (k (make-label)) (chk (make-label)) (out (make-label)))
    (%gen-load-shr1 buf 'rax +x64-gen-old-hi-addr+)
    (emit-test-reg-reg buf 'r12 'r12)
    (emit-jcc buf :ne k)
    (emit-mov-reg-imm buf 'rax 0)
    (emit-label buf k)
    (emit-push buf 'rax)
    (emit-label buf l)
    (emit-x64-flat-walk buf scan-word-label 'r13)
    (emit-test-reg-reg buf 'r12 'r12)
    (emit-jcc buf :e chk)
    (emit-bytes buf #x4C #x87 #x14 #x24)              ; xchg r10, [rsp]
    (emit-x64-flat-walk buf scan-word-label 'r12)
    (emit-bytes buf #x4C #x87 #x14 #x24)              ; xchg r10, [rsp]
    (emit-label buf chk)
    (emit-cmp-reg-reg buf 'r10 'r13)
    (emit-jcc buf :b l)
    (emit-test-reg-reg buf 'r12 'r12)
    (emit-jcc buf :e out)
    (emit-mov-reg-mem buf 'rax 'rsp 0)
    (emit-cmp-reg-reg buf 'rax 'r12)
    (emit-jcc buf :b l)
    (emit-label buf out)
    (emit-add-reg-imm buf 'rsp 8)))

(defun emit-x64-gen-bitmap-clear (buf)
  "Before the swap (a generational build clears here, not after it): both
   bitmaps over the reclaimed from-space [RBX, +count), count the region's
   space_size -- or, in a major's phase 2 (state 2 / 5), the old area's size,
   since the from-space was the whole old area.  RAX, RCX, RDX, RSI, RDI."
  (let ((go (make-label)) (big (make-label)))
    (emit-load-gc-region buf 'rsi)
    (emit-mov-reg-mem buf 'rcx 'rsi modus.mvm::+gc-off-space-size+)
    (emit-cmp-reg-imm buf 'rsi modus.mvm::+gc-region-0-base+)
    (emit-jcc buf :ne go)
    (%gen-meta buf 'rax go)
    (emit-mov-reg-mem buf 'rdx 'rax 24)
    (emit-cmp-reg-imm buf 'rdx 2)
    (emit-jcc buf :e big)
    (emit-cmp-reg-imm buf 'rdx 5)
    (emit-jcc buf :ne go)
    (emit-label buf big)
    (emit-mov-reg-mem buf 'rcx 'rax 8)
    (emit-label buf go)
    (emit-shr-reg-imm buf 'rcx 7)                     ; bitmap bytes
    (emit-mov-reg-reg buf 'rdx 'rcx)
    (dolist (kind '(nil t))
      (emit-bytes buf #xFC)                           ; cld
      (emit-mov-reg-reg buf 'rax 'rbx)
      (emit-bytes buf #x48 #x2B #x04 #x25)            ; sub rax, [page_base]
      (emit-u32 buf +mcgc-cfg-page-base-addr+)
      (emit-shr-reg-imm buf 'rax 7)
      (emit-mov-reg-abs buf 'rdi +mcgc-cfg-bitmap-addr+)
      (when kind
        (emit-x64-add-kind-delta buf 'rdi))           ; add rdi, [kind delta]
      (emit-add-reg-reg buf 'rdi 'rax)
      (emit-mov-reg-reg buf 'rcx 'rdx)
      (emit-bytes buf #x31 #xC0)                      ; xor eax, eax
      (emit-bytes buf #xF3 #xAA))))                   ; rep stosb

(defun emit-x64-promo-finish (buf)
  "After a collection that could promote (R12 /= 0): the promoted objects
   [old_hi at entry, R12) get crossing entries and DIRTY cards, old_hi := R12,
   the survivor mark := R13, and a major is requested when the old area's room
   is below max(reserve, 2 x this collection's young survivors)."
  (let ((skip (make-label)) (nomajor (make-label)) (big (make-label))
        (have (make-label)))
    (emit-test-reg-reg buf 'r12 'r12)
    (emit-jcc buf :e skip)
    (%gen-load-shr1 buf 'rdi +x64-gen-old-hi-addr+)
    (emit-mov-reg-reg buf 'rax 'r12)
    (emit-sub-reg-reg buf 'rax 'rdi)
    (emit-push buf 'rax)                              ; bytes promoted
    (emit-mov-reg-reg buf 'r11 'r12)
    (emit-mov-reg-abs buf 'r8 +x64-gen-cards-addr+)
    (emit-mov-reg-abs buf 'r9 +x64-gen-crossing-addr+)
    (emit-mov-reg-abs buf 'r10 +x64-gen-area-addr+)
    (emit-x64-crossing-fill buf t)
    (%gen-store-shl1 buf +x64-gen-old-hi-addr+ 'r12 'rax)
    (emit-pop buf 'rax)
    (%gen-meta buf 'rsi skip)
    (emit-mov-reg-mem buf 'rdx 'rsi 48)
    (emit-add-reg-reg buf 'rdx 'rax)
    (emit-mov-mem-reg buf 'rsi 'rdx 48)
    (emit-mov-mem-reg buf 'rsi 'r13 16)               ; the survivor mark
    (emit-mov-reg-mem buf 'rax 'rsi 24)
    (emit-test-reg-reg buf 'rax 'rax)
    (emit-jcc buf :ne nomajor)
    (emit-load-gc-region buf 'rdx)
    (emit-mov-reg-reg buf 'rax 'r13)
    (emit-bytes buf #x48 #x2B #x42)                   ; sub rax, [rdx+to_start]
    (emit-byte buf modus.mvm::+gc-off-to-start+)
    (emit-shl-reg-imm buf 'rax 1)                     ; 2 x survivors
    (emit-mov-reg-mem buf 'rdx 'rsi 64)               ; reserve
    (emit-test-reg-reg buf 'rdx 'rdx)
    (emit-jcc buf :ne have)
    (emit-mov-reg-imm buf 'rdx #x400000)
    (emit-label buf have)
    (emit-cmp-reg-reg buf 'rax 'rdx)
    (emit-jcc buf :ae big)
    (emit-mov-reg-reg buf 'rax 'rdx)
    (emit-label buf big)
    (emit-mov-reg-mem buf 'rdx 'rsi 80)
    (emit-sub-reg-reg buf 'rdx 'r12)                  ; room
    (emit-cmp-reg-reg buf 'rdx 'rax)
    (emit-jcc buf :ae nomajor)
    (emit-mov-reg-imm buf 'rax 1)
    (emit-mov-mem-reg buf 'rsi 'rax 24)
    (emit-label buf nomajor)
    (emit-label buf skip)))

(defun emit-x64-tenure (buf)
  "Region 0 with a TENURE REQUEST naming the from-space this collection
   reclaims (RBX; a request computed before some other collection flipped the
   semispaces is stale, and GC-TENURE retries): the survivors [to_start, R13)
   become the old space, and region 0 continues on the requested young pair,
   cut from the semispace just reclaimed (its bitmaps already cleared).  Sets
   what the swap reads: to_start := young from, RBX := young to, R13 := young
   from, and the SIZE field, which no swap ever writes."
  (let ((no (make-label)))
    (%gen-unless-region-0 buf 'rax no)
    (%gen-load-shr1 buf 'rdi +x64-gen-tenure-req+)
    (emit-cmp-reg-reg buf 'rdi 'rbx)
    (emit-jcc buf :ne no)
    (%gen-load-shr1 buf 'rsi (+ +x64-gen-tenure-req+ 8))   ; young to
    (%gen-load-shr1 buf 'rdx (+ +x64-gen-tenure-req+ 16))  ; young size
    (emit-mov-abs-imm32 buf +x64-gen-tenure-req+ 0)
    (emit-mov-mem-reg buf 'rax 'rdx modus.mvm::+gc-off-space-size+)
    (emit-mov-reg-mem buf 'r8 'rax modus.mvm::+gc-off-to-start+)
    (%gen-store-shl1 buf +x64-gen-old-lo-addr+ 'r8 'r9)
    (%gen-store-shl1 buf +x64-gen-old-hi-addr+ 'r13 'r9)
    (emit-mov-mem-reg buf 'rax 'rdi modus.mvm::+gc-off-to-start+)
    (emit-mov-reg-reg buf 'rbx 'rsi)
    (emit-mov-reg-reg buf 'r13 'rdi)
    (emit-label buf no)))

(defun emit-x64-major-step (buf again reenter)
  "End of a region-0 collection: advance the major state (translate-aarch64's
   table).  Phase 1 done -> phase 2 from REENTER: from = the old area, to = the
   other semispace, whole.  Phase 2 done -> re-tenure (2) or un-tenure (5).

   THE LAYOUT.  One semispace is the old area, meta+8 bytes of it; the other
   holds the young pair from its start: [half] [gap] [half].  A major swaps the
   two; the area's size, the halves' and the gap stay as GC-TENURE made them.

   THE GAP (meta+88; 0 without a lock arena) is as big as the lock arena, and as
   much is free above the second half.  An evacuating collection copies the
   arena's objects into a young half too, after region 0's own, and nothing here
   compares with the half's end; with the other half right above, copying into
   the lower one ran over objects not copied yet.

   A SECOND PASS.  Those objects can also leave a small half full, or past its
   end, with the old area nearly empty: \"heap exhausted\" for a heap that is not.
   So a minor whose survivors take more than half a young half collects again at
   once (from AGAIN, state + 8): from = where they are, to = the half just
   emptied, everything promoted.  For that pass the region's size includes the
   gap, which the survivors may have run into.  What the old area has no room
   for stays young, and then, or with less room left than the reserve, a major
   is requested."
  (let ((skip (make-label)) (retry (make-label)) (ph2 (make-label))
        (fin (make-label)) (finun (make-label)) (ylo (make-label))
        (fits (make-label)) (minor (make-label)) (second (make-label))
        (due (make-label)) (ok (make-label)))
    (%gen-unless-region-0 buf 'rax skip)
    (%gen-meta buf 'rsi skip)
    (emit-mov-reg-mem buf 'rdx 'rsi 24)
    (dolist (c (list (cons 3 retry) (cons 6 retry) (cons 7 ph2) (cons 10 ph2)
                     (cons 2 fin) (cons 5 finun)))
      (emit-cmp-reg-imm buf 'rdx (car c))
      (emit-jcc buf :e (cdr c)))
    (emit-jmp buf minor)
    (emit-label buf retry)
    (emit-sub-reg-imm buf 'rdx 2)
    (emit-mov-mem-reg buf 'rsi 'rdx 24)
    (emit-jmp buf skip)
    ;; ---- phase 2, if the whole old space fits the other semispace (it does,
    ;; unless a ceiling is in the way) ----
    (emit-label buf ph2)
    (%gen-load-shr1 buf 'rdi +x64-gen-old-hi-addr+)
    (emit-mov-reg-abs buf 'r9 +x64-gen-area-addr+)
    (emit-sub-reg-reg buf 'rdi 'r9)                   ; old bytes
    (emit-mov-reg-mem buf 'r8 'rax modus.mvm::+gc-off-to-start+)
    (emit-cmp-reg-reg buf 'rbx 'r8)
    (emit-jcc buf :ae ylo)
    (emit-mov-reg-reg buf 'r8 'rbx)
    (emit-label buf ylo)                              ; r8 = Ylo
    (emit-mov-reg-mem buf 'r9 'rsi 8)
    (emit-add-reg-reg buf 'r9 'r8)
    (%gen-clip-ceiling buf 'r9 'r8 'rsi 'r10)
    (emit-sub-reg-reg buf 'r9 'r8)                    ; room
    (emit-cmp-reg-reg buf 'rdi 'r9)
    (emit-jcc buf :be fits)
    (emit-mov-reg-imm buf 'rdx 0)                     ; refused: one more failure
    (emit-mov-mem-reg buf 'rsi 'rdx 24)
    (emit-bytes buf #x48 #xFF #x46 #x20)              ; inc qword [rsi+32]
    (emit-jmp buf skip)
    (emit-label buf fits)
    (emit-sub-reg-imm buf 'rdx 5)
    (emit-mov-mem-reg buf 'rsi 'rdx 24)
    (emit-mov-reg-abs buf 'rbx +x64-gen-area-addr+)  ; from = the old area
    (emit-mov-reg-mem buf 'rcx 'rsi 8)
    (emit-add-reg-reg buf 'rcx 'rbx)                  ; from_end
    (emit-mov-mem-reg buf 'rax 'rbx modus.mvm::+gc-off-from-start+)
    (emit-mov-mem-reg buf 'rax 'r8 modus.mvm::+gc-off-to-start+)
    (emit-mov-reg-reg buf 'r13 'r8)
    (emit-mov-abs-imm32 buf +x64-gen-ncards-addr+ 0)  ; barrier off (count first)
    (emit-mov-abs-imm32 buf +x64-gen-cards-addr+ 0)   ; cards off
    (emit-mov-abs-imm32 buf +x64-gen-old-hi-addr+ 0)  ; no old walk
    (emit-bytes buf #x4D #x31 #xE4)                   ; xor r12, r12
    (emit-bytes buf #x4D #x31 #xF6)                   ; xor r14, r14
    (emit-jmp buf reenter)
    ;; ---- phase 2 done, MAJOR: [to_start, R13) is the new old space ----
    (emit-label buf fin)
    (emit-mov-reg-mem buf 'rdx 'rsi 8)                ; the area's size
    (emit-mov-reg-mem buf 'rdi 'rax modus.mvm::+gc-off-space-size+) ; a half's
    (emit-mov-mem-reg buf 'rsi 'rbx 16)               ; mark: nothing young
    (emit-mov-reg-imm buf 'rcx 0)
    (emit-mov-mem-reg buf 'rsi 'rcx 24)
    (emit-bytes buf #x48 #xFF #x46 #x28)              ; inc qword [rsi+40]: majors
    (emit-lea buf 'r8 'rsi 128)                       ; card bytes
    (emit-mov-reg-mem buf 'r9 'rsi 0)
    (emit-add-reg-reg buf 'r9 'r8)                    ; crossing
    (emit-mov-reg-mem buf 'r10 'rax modus.mvm::+gc-off-to-start+) ; the new area
    (emit-mov-abs-reg buf +x64-gen-area-addr+ 'r10)
    (emit-mov-reg-reg buf 'rcx 'rdx)
    (emit-shr-reg-imm buf 'rcx 9)
    (emit-mov-abs-reg buf +x64-gen-ncards-addr+ 'rcx)
    (emit-mov-abs-reg buf +x64-gen-crossing-addr+ 'r9)
    (%gen-store-shl1 buf +x64-gen-old-lo-addr+ 'r10 'rcx)
    (%gen-store-shl1 buf +x64-gen-old-hi-addr+ 'r13 'rcx)
    (emit-push buf 'rax)
    (emit-push buf 'rdi)
    (emit-mov-reg-reg buf 'rdi 'r10)
    (emit-mov-reg-reg buf 'r11 'r13)
    ;; CLEAN, unless a lock arena is live and this collection did NOT evacuate
    ;; it (the runtime lock was held): then old slots still name arena objects,
    ;; which the next evacuating collection moves -- through those slots only
    ;; if their cards are dirty.  Cleaned here, the next major's phase 1
    ;; skipped them and its phase 2 met a stale forward (EMIT-X64-GEN-COPY-
    ;; OBJECT); a minor would leave them in the rewound arena.  So: all dirty,
    ;; and the next collection's card scan cleans what it can.
    (let ((clean (make-label)) (filled (make-label)))
      (emit-mov-reg-abs buf 'rax +x64-lock-arena-words-slot+)
      (emit-test-reg-reg buf 'rax 'rax)
      (emit-jcc buf :e clean)
      (emit-mov-reg-abs buf 'rax #x10000DA8)
      (emit-test-reg-reg buf 'rax 'rax)
      (emit-jcc buf :e clean)
      (emit-add-reg-imm buf 'rax #x13000)
      (x64-stw-cmp-imm buf 'rax #x88 0)
      (emit-jcc buf :ne clean)                        ; evacuated: no arena pointers left
      (emit-x64-crossing-fill buf t)
      (emit-jmp buf filled)
      (emit-label buf clean)
      (emit-x64-crossing-fill buf nil)
      (emit-label buf filled))
    (emit-pop buf 'rdi)
    (emit-pop buf 'rax)
    (emit-mov-abs-reg buf +x64-gen-cards-addr+ 'r8)   ; cards on
    (emit-mov-mem-reg buf 'rax 'rbx modus.mvm::+gc-off-to-start+) ; young from
    (emit-mov-reg-reg buf 'r13 'rbx)
    (emit-add-reg-reg buf 'rbx 'rdi)
    (emit-mov-reg-mem buf 'rcx 'r8 -40)               ; the gap: meta+88 (RSI is gone)
    (emit-add-reg-reg buf 'rbx 'rcx)                  ; young to, past the gap
    (emit-jmp buf skip)
    ;; ---- phase 2 done, UN-TENURE: one ordinary semispace pair ----
    (emit-label buf finun)
    (emit-mov-reg-imm buf 'rdx 0)
    (emit-mov-mem-reg buf 'rsi 'rdx 24)
    (emit-mov-abs-imm32 buf +x64-gen-old-lo-addr+ 0)
    (emit-mov-abs-imm32 buf +x64-gen-old-hi-addr+ 0)
    (emit-mov-abs-imm32 buf +x64-gen-ncards-addr+ 0)  ; the inline barrier's switch
    (emit-mov-abs-imm32 buf +x64-gen-cards-addr+ 0)
    (emit-mov-abs-imm32 buf +x64-gen-card-root+ 0)
    (emit-mov-reg-mem buf 'rdx 'rsi 8)
    (emit-mov-mem-reg buf 'rax 'rdx modus.mvm::+gc-off-space-size+)
    (emit-jmp buf skip)
    ;; ---- a minor: is more than half of the young half still in use? ----
    (emit-label buf minor)
    (emit-cmp-reg-imm buf 'rdx 8)
    (emit-jcc buf :ae second)
    (emit-mov-reg-mem buf 'r8 'rax modus.mvm::+gc-off-to-start+)
    (emit-mov-reg-reg buf 'r9 'r13)
    (emit-sub-reg-reg buf 'r9 'r8)
    (emit-shl-reg-imm buf 'r9 1)                      ; 2 x survivors
    (emit-mov-reg-mem buf 'r10 'rax modus.mvm::+gc-off-space-size+)
    (emit-cmp-reg-reg buf 'r9 'r10)
    (emit-jcc buf :be skip)
    (emit-add-reg-imm buf 'rdx 8)
    (emit-mov-mem-reg buf 'rsi 'rdx 24)
    (emit-mov-reg-mem buf 'rcx 'rsi 88)
    (emit-add-reg-reg buf 'r10 'rcx)
    (emit-mov-mem-reg buf 'rax 'r10 modus.mvm::+gc-off-space-size+)
    (emit-mov-mem-reg buf 'rax 'r8 modus.mvm::+gc-off-from-start+)
    (emit-mov-mem-reg buf 'rax 'rbx modus.mvm::+gc-off-to-start+)
    (emit-mov-reg-reg buf 'r13 'rbx)                  ; free = the emptied half
    (emit-mov-reg-reg buf 'rbx 'r8)                   ; from = where they are
    (emit-mov-reg-reg buf 'rcx 'rbx)
    (emit-add-reg-reg buf 'rcx 'r10)                  ; from_end
    (emit-jmp buf again)
    ;; ---- its second pass done (R14 = 0: the old area had no room) ----
    (emit-label buf second)
    (emit-sub-reg-imm buf 'rdx 8)
    (emit-jcc buf :ne ok)                             ; one is requested already
    (emit-test-reg-reg buf 'r14 'r14)
    (emit-jcc buf :e due)
    (emit-mov-reg-mem buf 'r8 'rsi 80)
    (emit-sub-reg-reg buf 'r8 'r12)                   ; room
    (emit-mov-reg-mem buf 'r9 'rsi 64)                ; the reserve
    (emit-cmp-reg-reg buf 'r8 'r9)
    (emit-jcc buf :ae ok)
    (emit-label buf due)
    (emit-mov-reg-imm buf 'rdx 1)
    (emit-label buf ok)
    (emit-mov-mem-reg buf 'rsi 'rdx 24)
    (emit-mov-reg-mem buf 'rdx 'rax modus.mvm::+gc-off-space-size+)
    (emit-mov-reg-mem buf 'rcx 'rsi 88)
    (emit-sub-reg-reg buf 'rdx 'rcx)
    (emit-mov-mem-reg buf 'rax 'rdx modus.mvm::+gc-off-space-size+)
    (emit-label buf skip)))

(defun emit-gc-trampoline (buf gc-trampoline-label gc-collect-label)
  "Emit a complete Cheney copying GC in native x64 assembly.

   GC metadata layout — offsets into the ACTIVE region's 64-byte control block,
   found via emit-load-gc-region (region 0's block is at 0x10000040, so the
   effective addresses are unchanged for a single-region image):
     +0x00: from_start   +0x08: to_start   +0x10: space_size
     +0x18: stack_base   +0x20: gc_count
   All metadata values are stored as raw byte addresses (NOT tagged).

   Register convention during GC:
     R13 = free pointer (next write position in to-space)
     RBX = from_start (old from-space base)
     RCX = from_end   (old from-space end = from_start + space_size)
     R12/R14 = scratch during GC, restored to new alloc/limit at end"
  (declare (ignore gc-collect-label))

  ;; Labels for GC subroutines
  (let ((copy-label (make-label))      ; copy_object(RAX) -> RAX=new ptr, R13 advanced
        (scan-word-label (make-label))  ; scan_word(RAX=addr of word) -> update word, R13
        (restore-label (make-label))
        (park-label (make-label))       ; stop-the-world: park this thread
        (verify-label (make-label))     ; stop-the-world diagnostic
        (again (make-label))            ; generational: a minor's second pass
        (reenter (make-label)))         ; generational: a major's phase 2

    (emit-label buf gc-trampoline-label)
    (unless *x64-linux-mode*
      ;; BARE-METAL: set the in-transition flag [0x10000D28] for the WHOLE
      ;; collection.  The PIT deadline ISR longjmps through the innermost
      ;; handler-case on expiry; a longjmp OUT OF MID-GC abandons a
      ;; half-copied heap (semispaces mid-flip, forwarding pointers
      ;; stamped, R12/R14 not yet swapped) — every subsequent alloc/deref
      ;; runs on corrupted state.  Observed as the fast-regime asin/gcd
      ;; band wedges: silent handler-stack drain + wild writes (deadline
      ;; counter = heap pointer) + global-alist walk spins.  The ISR
      ;; DEFERS (counter=1, retry next tick) while this flag is set, so
      ;; the deadline lands only at a consistent point after the GC.
      (emit-bytes buf #x48 #xC7 #x04 #x25)         ; mov qword [imm32], 1
      (emit-u32 buf #x10000D28)
      (emit-u32 buf 1))
    (emit-gc-dbg-char buf #x5B)          ; '[' — trampoline entry

    ;; ---- Save all caller registers ----
    (emit-push buf 'rax)
    (emit-push buf 'rsi)
    (emit-push buf 'rdi)
    (emit-push buf 'r8)
    (emit-push buf 'r9)
    (emit-push buf 'rbx)
    (emit-push buf 'rcx)
    (emit-push buf 'rdx)
    (emit-push buf 'r10)
    (emit-push buf 'r11)
    (emit-push buf 'r13)
    (emit-push buf 'rbp)
    ;; Save RSP for stack root scanning (after all pushes)
    (emit-bytes buf #x48 #x89 #xE5)              ; mov rbp, rsp  (save scan start)
    ;; STOP-THE-WORLD: park for another thread's region-0 collection; a
    ;; clamped back-edge poll with room to spare returns from here.
    (emit-x64-stw-entry buf park-label)
    ;; THIS THREAD IS COLLECTING (A FAULT INSIDE A COLLECTION STOPS THE
    ;; PROCESS), until the restore label.
    (when (x64-fault-rec-p)
      (emit-fs-prefix buf) (emit-bytes buf #x48 #xC7 #x04 #x25) (emit-u32 buf +fault-rec-gc-addr+) (emit-u32 buf 1))

    ;; ---- STOP THE WORLD if this is region 0 with threads live, BEFORE any
    ;; metadata is read: a collector that has to wait for another one reads
    ;; the region's fields afresh afterwards.

    ;; ---- THIS COLLECTION HAS BEGUN.  Say so, where two CPUs can both see it.
    (emit-gc-concurrency-enter buf)
    ;; STOP-THE-WORLD: a region-0 collection with threads armed stops them.
    (emit-x64-stw-collector-begin buf park-label)
    ;; TEST ONLY (test/fault-in-gc.lisp): window word +0x5630 non-zero makes
    ;; this collection read address 8 -- a memory fault in the middle of a
    ;; collection, with the world stopped for a region-0 one.  Cleared first,
    ;; so it fires once.  RCX is on the stack.
    (when (x64-fault-rec-p)
      (let ((no-test (make-label)))
        (emit-fs-prefix buf) (emit-bytes buf #x48 #x83 #x3C #x25) (emit-u32 buf +fault-rec-gc-test-addr+) (emit-bytes buf #x00)
        (emit-jcc buf :e no-test)
        (emit-fs-prefix buf) (emit-bytes buf #x48 #xC7 #x04 #x25) (emit-u32 buf +fault-rec-gc-test-addr+) (emit-u32 buf 0)
        (emit-bytes buf #x48 #x8B #x0C #x25) (emit-u32 buf 8) ; mov rcx, [8]
        (emit-label buf no-test)))

    ;; ---- Load GC metadata FROM THE ACTIVE REGION'S CONTROL BLOCK ----
    ;; RAX = region base (see emit-load-gc-region: 0 in the pointer word means
    ;; region 0, so an image that never created a second region loads exactly
    ;; the addresses this code used to hard-code).  RAX stays the base until the
    ;; stack scan starts using it as an argument register.
    (emit-load-gc-region buf 'rax)
    ;; RBX = from_start (raw byte addr)
    (emit-mov-reg-mem buf 'rbx 'rax modus.mvm::+gc-off-from-start+)
    ;; R13 = to_start -> becomes free pointer
    (emit-mov-reg-mem buf 'r13 'rax modus.mvm::+gc-off-to-start+)
    ;; RCX = from_start + space_size = from_end
    (emit-mov-reg-mem buf 'rcx 'rax modus.mvm::+gc-off-space-size+)
    (emit-add-reg-reg buf 'rcx 'rbx)             ; rcx = from_start + space_size
    ;; RDX = stack_base.  Hoisted out of the stack-scan block below so it can
    ;; share this one load of the region base; scan_word pushes/pops RDX, so it
    ;; survives the whole scan exactly as before.
    (emit-mov-reg-mem buf 'rdx 'rax modus.mvm::+gc-off-stack-base+)
    ;; BYTES CONSED, entry half: += (R12 - from_start) << 1.  R12 is still the
    ;; allocation pointer here (promo-setup below reuses it); RSI is free until
    ;; the stack scan.  See +X64-BYTES-CONSED-ADDR+.
    (when *x64-linux-mode*
      (emit-bytes buf #x4C #x89 #xE6)              ; mov rsi, r12
      (emit-bytes buf #x48 #x29 #xDE)              ; sub rsi, rbx
      (emit-bytes buf #x48 #xD1 #xE6)              ; shl rsi, 1
      (emit-bytes buf #xF0 #x48 #x01 #x34 #x25)    ; lock add [abs32], rsi
      (emit-u32 buf +x64-bytes-consed-addr+))
    ;; GENERATIONAL: R12/R14 for this collection, and the point a major's phase
    ;; 2 runs the collection again from, with new geometry (RBX/RCX/R13 and the
    ;; block's to_start set by EMIT-X64-MAJOR-STEP).
    (when (x64-gen-gc-p)
      (emit-label buf again)
      (emit-x64-promo-setup buf)
      (emit-label buf reenter)
      (emit-load-gc-region buf 'rax)
      (emit-mov-reg-mem buf 'rdx 'rax modus.mvm::+gc-off-stack-base+))
    (emit-x64-stw-own-window-top buf)

    (emit-gc-dbg-char buf #x70)          ; 'p' — pushed regs + metadata loaded, about to scan stack
    ;; ---- Scan THIS REGION'S ROOT WINDOW ----
    ;;
    ;; STAGE 2.  The window is [saved_sp, stack_base) and BOTH ends come out of
    ;; the region's own control block.  Which stack that is depends on whether
    ;; this region's actor is the one running:
    ;;
    ;;   saved_sp == 0  RUNNING.  Its roots are on the LIVE machine stack, from
    ;;                  RBP — which is RSP after the twelve pushes above, so the
    ;;                  whole register file is inside the window — up to
    ;;                  stack_base.  This is the historic behaviour, and it is
    ;;                  what an image that never created a second region gets,
    ;;                  because %gc-region-init writes 0 here and nothing on x64
    ;;                  ever writes this field otherwise.
    ;;   saved_sp != 0  PARKED.  Its actor was switched off some OTHER stack;
    ;;                  the switch spilled that actor's registers there and
    ;;                  recorded its SP here (gc.lisp %gc-region-park).  Scan
    ;;                  THAT window and NOT the live stack — the live stack
    ;;                  belongs to whoever is driving this collection, and its
    ;;                  pointers into this region are, by the term-serialisation
    ;;                  argument, not supposed to exist.
    ;;
    ;; The size gate is only on the parked path: that low end came from memory,
    ;; so a stale or corrupt SP would walk unmapped pages.  Over the cap the
    ;; window collapses to EMPTY (rdi = stack_base, loop exits immediately)
    ;; rather than running wild.  SUB wraps when saved_sp > stack_base, giving a
    ;; huge unsigned difference, so the one unsigned compare catches an inverted
    ;; window too.  RSI is free here (it is scan_word's temp, and the scan has
    ;; not started); RAX still holds the region base.
    (let ((sp-ready (make-label))
          (sp-live (make-label)))
      (emit-mov-reg-mem buf 'rdi 'rax modus.mvm::+gc-off-saved-sp+)
      (emit-cmp-reg-imm buf 'rdi 0)
      (emit-jcc buf :e sp-live)
      (emit-mov-reg-reg buf 'rsi 'rdx)           ; rsi = stack_base
      (emit-sub-reg-reg buf 'rsi 'rdi)           ; rsi = stack_base - saved_sp
      (emit-cmp-reg-imm buf 'rsi modus.mvm::+gc-max-parked-window+)
      (emit-jcc buf :be sp-ready)
      (emit-mov-reg-reg buf 'rdi 'rdx)           ; bogus window -> empty
      (emit-jmp buf sp-ready)
      (emit-label buf sp-live)
      (emit-mov-reg-reg buf 'rdi 'rbp)           ; running: the live SP
      (emit-label buf sp-ready))
    ;; RDI = current scan address
    (let ((stack-loop (make-label))
          (stack-done (make-label)))
      (emit-label buf stack-loop)
      (emit-cmp-reg-reg buf 'rdi 'rdx)           ; rdi >= stack_base?
      (emit-jcc buf :ae stack-done)
      ;; Load the stack word
      (emit-mov-reg-mem buf 'rax 'rdi 0)          ; rax = [rdi]
      ;; Call scan_word subroutine (rax = addr of word to scan)
      (emit-bytes buf #x48 #x89 #xF8)            ; mov rax, rdi  (addr of the word)
      (emit-call buf scan-word-label)
      ;; Advance to next word
      (emit-add-reg-imm buf 'rdi 8)
      (emit-jmp buf stack-loop)
      (emit-label buf stack-done))
    (emit-gc-dbg-char buf #x73)          ; 's' — stack scan done

    ;; ---- Scan globals roots ----
    ;; The global-cell cache vector (prelude %GV-REF-FILL / compiler.lisp
    ;; %COMPILE-GLOBAL-READ-AOT).  Every compiled special read loads its cell
    ;; THROUGH this word, so it is forwarded exactly like the constvec root.
    (emit-mov-reg-imm buf 'rax #x10000FA0)
    (emit-call buf scan-word-label)
    ;; The static-literal vector (compile-quote under *static-symbols-p*,
    ;; docs/static-literals.md phase 2): image code loads cached quoted
    ;; symbols THROUGH this word.  0 until the first such load allocates it.
    (emit-mov-reg-imm buf 'rax #x10000FB0)
    (emit-call buf scan-word-label)
    ;; GENERATIONAL: the card vector (tagged; a major moves it).
    (when (x64-gen-gc-p)
      (emit-mov-reg-imm buf 'rax +x64-gen-card-root+)
      (emit-call buf scan-word-label))
    ;; Globals alist at 0x10000080
    (emit-mov-reg-imm buf 'rax #x10000080)
    (emit-call buf scan-word-label)
    ;; Symbol table at 0x10000088
    (emit-mov-reg-imm buf 'rax #x10000088)
    (emit-call buf scan-word-label)
    ;; Keyword intern table at 0x10000148 (init-keyword-table / %intern-keyword).
    ;; A heap hash-table root: without scanning it, any keyword interned
    ;; before a collection becomes a stale from-space pointer and the next
    ;; KEYWORDP / keyword deref faults.  %intern-keyword re-reads this slot
    ;; after each alloc expecting the GC to have forwarded it.
    (emit-mov-reg-imm buf 'rax #x10000148)
    (emit-call buf scan-word-label)
    ;; Package-by-hash table at 0x10000170 (%init-pkg-by-hash / %intern-symbol-pkg).
    ;; Same convention as the symbol intern table — a heap hash-table whose
    ;; root slot the GC must forward.
    (emit-mov-reg-imm buf 'rax #x10000170)
    (emit-call buf scan-word-label)
    ;; WS5 #223: the JIT constant vector at *x64-jit-constvec-root*.  Same
    ;; convention again — a fixed BSS word holding a tagged heap ARRAY that the
    ;; collector must forward; forwarding the array then makes the ordinary
    ;; Cheney scan of its copied payload forward every const inside it, which is
    ;; what makes a baked-address-free `mov d,[vec + idx*8 + 7]` correct across
    ;; a collection with no re-patching.  The word is 0 until the first const-
    ;; bearing JIT page is built; scan_word rejects tag 0, so scanning it early
    ;; is a no-op.  Gated: emitted ONLY in a JIT-capable image, so a JIT-off
    ;; build's collector is byte-identical.
    (when *x64-jit-constvec-p*
      (emit-mov-reg-imm buf 'rax *x64-jit-constvec-root*)
      (emit-call buf scan-word-label))
    ;; NOTE: the pre-interned signal-condition symbols ('TYPE-ERROR /
    ;; 'PROGRAM-ERROR / 'UNDEFINED-FUNCTION) no longer live in raw slots
    ;; 0xCA0/0xCA8/0xCB0 — those slots were NOT scanned here, so after the
    ;; first collection they DANGLED into recycled from-space (gdb HW
    ;; watchpoint showed a file-stream bpos cell reusing the old TYPE-ERROR
    ;; symbol's memory; every later %signal-type-error then produced a
    ;; condition %condition-p rejected, and the longjmp silently fell
    ;; through every handler frame — the asdf-gauntlet define-package
    ;; silent aborts).  %init-signal-symbols now stores them in SPECIALS
    ;; (*%sig-type-error-sym* etc., cl-conditions.lisp), which the globals-
    ;; alist scan above forwards correctly.  The old rationale for not
    ;; scanning the raw slots ("already forwarded via the symbol intern
    ;; table") was wrong precisely because forwarding the TABLE never
    ;; updates raw slot COPIES of the pointers.
    ;; Multiple-value return buffer: MV-COUNT (tagged fixnum) at 0x10000090,
    ;; the (count-1) "extra" values at 0x10000098, 0x100000A0... .  These
    ;; words can hold heap pointers (a cons/string/symbol returned as a
    ;; secondary value) that %values-list / multiple-value-* read AFTER an
    ;; allocating step — e.g. %values-list conses each element, and the
    ;; cons alloc can trigger GC mid-read, stranding the not-yet-read
    ;; extras.  Scan exactly the live extras: count-1 words from 0x10000098,
    ;; only when count>=2.  RDI = slot addr, R10 = remaining (both survive
    ;; scan_word/copy_object, which preserve RDI/R10).
    (let ((mv-loop (make-label))
          (mv-done (make-label)))
      ;; R10 = (mem[0x10000090] >> 1) - 1  =  number of extra values
      ;; PER-THREAD WINDOW: the collector runs on the thread that hit the
      ;; limit, so the extras it must keep alive are THAT thread's.  With the
      ;; window off emit-tls-base yields 0 and this is the historic address.
      (if *x64-tls-window*
          (progn (emit-tls-base buf 'rax)
                 (emit-add-reg-imm buf 'rax #x10000090))
          (emit-mov-reg-imm buf 'rax #x10000090))
      (emit-mov-reg-mem buf 'r10 'rax 0)         ; r10 = tagged count
      (emit-shr-reg-imm buf 'r10 1)              ; untag -> raw count
      (emit-sub-reg-imm buf 'r10 1)              ; r10 = count - 1 (extras)
      ;; if extras <= 0, nothing to scan (SUB sets SF/ZF: jle when <=0)
      (emit-cmp-reg-imm buf 'r10 0)
      (emit-jcc buf :le mv-done)
      (emit-x64-mv-extras-clamp buf)
      ;; RDI = 0x10000098 (first extra value slot), per-thread
      (if *x64-tls-window*
          (progn (emit-tls-base buf 'rdi)
                 (emit-add-reg-imm buf 'rdi #x10000098))
          (emit-mov-reg-imm buf 'rdi #x10000098))
      (emit-label buf mv-loop)
      (emit-mov-reg-reg buf 'rax 'rdi)           ; rax = slot addr
      (emit-call buf scan-word-label)
      (emit-add-reg-imm buf 'rdi 8)              ; next slot
      (emit-sub-reg-imm buf 'r10 1)              ; remaining--
      (emit-cmp-reg-imm buf 'r10 0)
      (emit-jcc buf :g mv-loop)
      (emit-label buf mv-done))
    ;; THIS THREAD'S DYNAMIC BINDINGS — the other per-thread root set.
    (emit-dynbind-root-scan buf scan-word-label)
    ;; STOP-THE-WORLD: the other threads' stacks and windows, and every heap
    ;; that can point into region 0 — before the scan, which walks whatever
    ;; they forward.
    (emit-x64-stw-extra-roots buf scan-word-label)
    ;; GENERATIONAL: the old space's dirty cards (or all of it) are roots.
    (emit-x64-old-space-walk buf scan-word-label)
    (emit-gc-dbg-char buf #x72)          ; 'r' — roots scan done (globals+kw+pkg+mv+dynbind)

    ;; ---- Cheney scan loop ----
    ;; R10 = scan pointer (starts at to_start).  RAX is dead here (the MV loop
    ;; above finished with it), so it carries the region base again.
    (emit-load-gc-region buf 'rax)
    (emit-mov-reg-mem buf 'r10 'rax modus.mvm::+gc-off-to-start+)   ; r10 = to_start

    (if (x64-gen-gc-p)
        (progn
          ;; to-space AND this collection's promotions; then, before the swap,
          ;; the bitmap clears and the generational bookkeeping, which may
          ;; change what the swap installs (or run phase 2 from REENTER).
          (emit-x64-gen-cheney buf scan-word-label)
          (emit-x64-gen-bitmap-clear buf)
          (emit-x64-promo-finish buf)
          (emit-x64-tenure buf)
          (emit-x64-major-step buf again reenter))
        (emit-x64-flat-walk buf scan-word-label 'r13))
    (emit-gc-dbg-char buf #x63)          ; 'c' — cheney scan done

    ;; ---- Swap THIS REGION's semispaces ----
    ;; RSI carries the region base from here to the end of the collection: RSI is
    ;; dead once the Cheney scan is done (it is scan_word's temp), REP STOSB in
    ;; the bitmap clears below uses RDI/RCX/AL and leaves it alone, and it is
    ;; restored from the stack by the epilogue like every other register.
    (emit-load-gc-region buf 'rsi)
    ;; new from_start = old to_start
    (emit-mov-reg-mem buf 'rax 'rsi modus.mvm::+gc-off-to-start+)
    (emit-mov-mem-reg buf 'rsi 'rax modus.mvm::+gc-off-from-start+)
    ;; new to_start = old from_start (in RBX)
    (emit-mov-mem-reg buf 'rsi 'rbx modus.mvm::+gc-off-to-start+)

    ;; ---- Update R12 and R14 ----
    ;; R12 = free_ptr (R13)
    (emit-bytes buf #x4D #x89 #xEC)              ; mov r12, r13
    ;; R14 = new from_start + space_size (new from_start was old to_start, just
    ;; written back into this region's block)
    (emit-mov-reg-mem buf 'rax 'rsi modus.mvm::+gc-off-from-start+)
    (emit-mov-reg-mem buf 'r11 'rsi modus.mvm::+gc-off-space-size+)
    (emit-add-reg-reg buf 'rax 'r11)
    ;; LIMIT HEADROOM.  :gc-check tests R12 < R14 BEFORE an allocation whose
    ;; size it does not know, so the allocation after a passing check runs up
    ;; to its own size PAST R14.  The two semispaces are ADJACENT (the lower
    ;; one ends exactly where the upper one starts), so with R14 at the very
    ;; end of the LOWER semispace that overshoot lands in the to-space -- and
    ;; the next collection copies survivors to to_start, i.e. ON TOP of the
    ;; straddling object's tail.  Measured: a 5-slot vector allocated at
    ;; to_start-16 came back with a cons (symbol . NIL) and the next vector
    ;; written over its slots (natrium Ed25519 verify, TYPE-ERROR in
    ;; FE25519-MUL; deterministic for a given environment size, 24 of 32
    ;; padded environments).  The 16 MB guard past the mapping only ever
    ;; protected the UPPER semispace.  Stop LIMIT-MARGIN short of each
    ;; semispace's end instead, so an overshoot lands in bytes nothing copies
    ;; into.  Same residual as before: one allocation larger than the margin.
    ;; The margin is min(LIMIT-MARGIN, space_size/16): a carved per-thread or
    ;; selftest region can be 16 MB, and a flat 16 MB would put its limit AT
    ;; its start (every allocation a collection -- region-gc-depth measured
    ;; 8002).  R11 holds space_size here and is dead after this.
    (when (> (x64-gc-limit-margin) 0)
      (let ((capped (make-label)))
        (emit-shr-reg-imm buf 'r11 4)                     ; r11 = space_size / 16
        (emit-cmp-reg-imm buf 'r11 (x64-gc-limit-margin))
        (emit-jcc buf :be capped)
        (emit-mov-reg-imm buf 'r11 (x64-gc-limit-margin))
        (emit-label buf capped)
        (emit-sub-reg-reg buf 'rax 'r11)))
    (emit-x64-budget-limit buf)
    (emit-bytes buf #x49 #x89 #xC6)              ; mov r14, rax
    ;; POISON THE EVACUATED SEMISPACE (MODUS_X64_GC_POISON=1, a debugging build): everything
    ;; live was copied out, so nothing may point into [old from_start, +space_size) now.  Fill
    ;; it with a non-canonical address carrying a cons tag, and a stale pointer faults where
    ;; it is first followed instead of reading what the next allocations put there -- how the
    ;; arm32, 68k and PowerPC collector defects were found.  RAX/RCX/RDI were pushed at entry.
    (when *x64-gc-poison*
      (emit-bytes buf #xFC)                      ; cld
      (emit-mov-reg-reg buf 'rdi 'rbx)           ; rdi = old from_start
      (emit-mov-reg-mem buf 'rcx 'rsi modus.mvm::+gc-off-space-size+)
      (emit-shr-reg-imm buf 'rcx 3)              ; qwords
      (emit-mov-reg-imm buf 'rax #xDEADDEADDEADDE01)
      (emit-bytes buf #xF3 #x48 #xAB))           ; rep stosq
    ;; HEAP EXHAUSTED.  When the survivors alone reach the new limit, the next
    ;; :gc-check collects again, copies the same live set back, and so on
    ;; forever: one core at 100%, memory flat, no output -- what a cl-bench
    ;; run that outgrew the semispace looked like for an hour (HTABLE-STRING-
    ;; FAIR's setup on top of LARGE's 512 MB of keys).  Say so and stop.
    (when *x64-linux-mode*
      (let ((room (make-label)))
        (emit-cmp-reg-reg buf 'r12 'r14)
        (emit-jcc buf :b room)                   ; free ptr below the limit: fine
        (emit-fatal-message buf (format nil "~%Modus: heap exhausted -- the live data does not fit the heap after a full collection~%")
                            137)
        (emit-label buf room)))

    ;; ---- MCGC point (c): clear the reclaimed from-space's object-start bitmap ----
    ;; RBX = old from_start: the semispace just fully evacuated by this
    ;; collection.  It is now dead (everything live was copied out) and about to
    ;; sit idle as to_start until the NEXT collection copies survivors into it.
    ;; Its object-start bits are stale.  Clear them now so that — two collections
    ;; hence, when this region is copied into and then scanned as from-space —
    ;; only CURRENT-generation object starts validate in scan_word.  Without this
    ;; the bitmap monotonically saturates (every granule that EVER held a start
    ;; stays set), and the conservative-root gate decays toward a no-op, slowly
    ;; re-admitting the false-positive forward-stamp corruption it exists to stop.
    ;; With it, each region's bitmap at scan time is exactly {survivors copied in
    ;; by the preceding GC} ∪ {allocations since} — sharp forever.
    ;;
    ;; Byte-exact REP STOSB (not STOSQ): the two semispaces' bitmap sub-ranges
    ;; are byte-adjacent at space_size/128, which is NOT 8-aligned, so a qword
    ;; clear would bleed into the sibling semispace's still-live bits.
    ;;   dest  = bitmap_base + (rbx - page_base) >> 7
    ;;   count = space_size >> 7  bytes   (1 bit / 16-byte granule, /8 = /128)
    ;; RAX/RCX/RDI were all pushed at trampoline entry and are restored below.
    (when (and (mcgc-collector-on-p) (not (x64-gen-gc-p)))   ; gen: cleared before the swap
      (emit-bytes buf #xFC)                          ; cld (forward STOS)
      (emit-mov-reg-reg buf 'rax 'rbx)               ; rax = old from_start
      (emit-bytes buf #x48 #x2B #x04 #x25)           ; sub rax, [page_base]
      (emit-u32 buf +mcgc-cfg-page-base-addr+)
      (emit-shr-reg-imm buf 'rax 7)                  ; rax = byte offset into bitmap
      (emit-bytes buf #x48 #x8B #x3C #x25)           ; mov rdi, [bitmap_base]
      (emit-u32 buf +mcgc-cfg-bitmap-addr+)
      (emit-bytes buf #x48 #x01 #xC7)                ; add rdi, rax  (rdi = dest)
      ;; RSI = this region's control block (loaded at the swap above)
      (emit-mov-reg-mem buf 'rcx 'rsi modus.mvm::+gc-off-space-size+)
      (emit-shr-reg-imm buf 'rcx 7)                  ; rcx = byte count = space_size/128
      (emit-bytes buf #x31 #xC0)                     ; xor eax, eax  (AL = fill 0)
      (emit-bytes buf #xF3 #xAA))                    ; rep stosb
    ;; Clear the CONS-KIND bitmap for the SAME reclaimed range.  Without this
    ;; a granule reused cons->object across cycles keeps a stale cons-kind
    ;; bit, and scan_word would then REJECT the object's real obj-tagged root
    ;; (kind=cons mismatch) → dangling.  Separately gated (Linux-x64 only)
    ;; from the start-bitmap clear above.  dest = bitmap_base + kind_delta +
    ;; (rbx-page_base)>>7.
    (when (and (mcgc-kind-bitmap-on-p) (not (x64-gen-gc-p)))
      (emit-bytes buf #xFC)                          ; cld
      (emit-mov-reg-reg buf 'rax 'rbx)               ; rax = old from_start
      (emit-bytes buf #x48 #x2B #x04 #x25)           ; sub rax, [page_base]
      (emit-u32 buf +mcgc-cfg-page-base-addr+)
      (emit-shr-reg-imm buf 'rax 7)                  ; byte offset into bitmap
      (emit-bytes buf #x48 #x8B #x3C #x25)           ; mov rdi, [bitmap_base]
      (emit-u32 buf +mcgc-cfg-bitmap-addr+)
      (emit-x64-add-kind-delta buf 'rdi)             ; add rdi, [kind delta]
      (emit-bytes buf #x48 #x01 #xC7)                ; add rdi, rax  (rdi = dest)
      ;; RSI = this region's control block (loaded at the swap above)
      (emit-mov-reg-mem buf 'rcx 'rsi modus.mvm::+gc-off-space-size+)
      (emit-shr-reg-imm buf 'rcx 7)                  ; byte count = space_size/128
      (emit-bytes buf #x31 #xC0)                     ; xor eax, eax
      (emit-bytes buf #xF3 #xAA))                    ; rep stosb

    ;; BYTES CONSED, exit half: -= (new R12 - new from_start) << 1, the
    ;; survivors the next cycle's count starts above.  RSI = this region's
    ;; block; RAX and R11 are restored by the epilogue.
    (when *x64-linux-mode*
      (emit-bytes buf #x4C #x89 #xE0)              ; mov rax, r12
      (emit-mov-reg-mem buf 'r11 'rsi modus.mvm::+gc-off-from-start+)
      (emit-sub-reg-reg buf 'rax 'r11)
      (emit-bytes buf #x48 #xD1 #xE0)              ; shl rax, 1
      (emit-bytes buf #xF0 #x48 #x29 #x04 #x25)    ; lock sub [abs32], rax
      (emit-u32 buf +x64-bytes-consed-addr+))

    ;; ---- Increment THIS REGION's collection count ----
    ;; inc qword [rsi + gc_count].  Per-region, so "how many times has region N
    ;; been collected" is answerable — which is what makes a per-region
    ;; collection observable from outside the collector.
    (emit-bytes buf #x48 #xFF #x46)               ; inc qword [rsi+disp8]
    (emit-byte buf modus.mvm::+gc-off-count+)

    (emit-x64-stw-release buf (and *x64-stw-verify* verify-label))
    ;; ---- Restore registers ----
    (emit-jmp buf restore-label)
    (when *x64-stw* (emit-x64-stw-park buf park-label))
    (when (and *x64-stw* *x64-stw-verify*) (emit-x64-stw-verify-word buf verify-label))

    ;; STOP-THE-WORLD subroutines (hosted threaded image only)
    ;; operandi's STW subroutines (stop/scan/resume/park) are not emitted:
    ;; X64-STW-P answers NIL -- macos-hosting's protocol above is the live one.

    ;; ===========================================================
    ;; SUBROUTINE: scan_word
    ;; Input: RAX = address of the 8-byte word to scan
    ;; Uses: RAX, RSI (temp), preserves RBX, RCX, R13
    ;; If the word is a heap pointer into from-space, copy the object
    ;; and update the word with the new pointer.
    ;; ===========================================================
    (emit-label buf scan-word-label)
    (emit-push buf 'rdx)                          ; save RDX (stack scan uses it for stack_base)
    (emit-push buf 'rax)                          ; save word address
    (let ((sw-not-ptr (make-label))
          (sw-done (make-label))
          (sw-is-cons (make-label))
          (sw-is-obj (make-label)))
      ;; Load the actual value at [rax]
      (emit-mov-reg-mem buf 'rsi 'rax 0)          ; rsi = [rax] = the value
      (emit-gc-watch-probe buf)
      ;; Check tag: low 4 bits
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-and-reg-imm buf 'rax #x0F)           ; rax = tag
      ;; Is it a cons (tag = 0x01)?
      (emit-cmp-reg-imm buf 'rax 1)
      (emit-jcc buf :e sw-is-cons)
      ;; Is it an object (tag = 0x09)?
      (emit-cmp-reg-imm buf 'rax 9)
      (emit-jcc buf :e sw-is-obj)
      ;; Not a pointer — skip
      (emit-jmp buf sw-not-ptr)

      ;; ---- Cons pointer ----
      (emit-label buf sw-is-cons)
      ;; Check if in from-space: from_start <= (rsi & ~0xF) < from_end
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-and-reg-imm buf 'rax -16)            ; strip tag bits
      (x64-stw-from-space-check buf sw-not-ptr)  ; from_start <= rax < from_end (or the arena)
      ;; MCGC: reject unless RAX is a recorded object start.
      (when (mcgc-collector-on-p)
        (emit-mcgc-validate-or-jump buf 'rax sw-not-ptr)
        ;; ...AND unless that start is actually a CONS.  A conservative
        ;; scratch word holding object_base|1 (cons tag on an object's base)
        ;; passes the start gate but must NOT be copied as a 16-byte cons —
        ;; that truncates the object and strands its real obj-tagged ref.
        (when (mcgc-kind-check-on-p)
          (emit-mcgc-cons-kind-or-jump buf 'rax t sw-not-ptr)))
      ;; In from-space. RSI = tagged cons ptr. Call copy_object.
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-call buf copy-label)
      ;; RAX = new tagged pointer. Update the stack/heap word.
      (emit-pop buf 'rsi)                         ; rsi = original word address
      (emit-mov-mem-reg buf 'rsi 'rax 0)          ; [word_addr] = new ptr
      (emit-push buf 'rsi)                        ; keep stack balanced for sw-done
      (emit-jmp buf sw-done)

      ;; ---- Object pointer ----
      (emit-label buf sw-is-obj)
      ;; Check if in from-space
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-and-reg-imm buf 'rax -16)            ; strip tag bits
      (x64-stw-from-space-check buf sw-not-ptr)  ; from_start <= rax < from_end (or the arena)
      ;; MCGC: reject unless RAX is a recorded object start (same gate as the
      ;; cons path).  The Cheney scan walks copied objects' payload FLATLY and
      ;; calls scan_word on every word; a payload word that coincidentally
      ;; carries object tag 9 and lands in from-space would otherwise be
      ;; "copied" as a phantom object.  Every real object start has its bit set
      ;; (alloc sites in stage 2 + set-copy-bit on survivors), so this only
      ;; rejects false positives.
      (when (mcgc-collector-on-p)
        (emit-mcgc-validate-or-jump buf 'rax sw-not-ptr)
        ;; ...AND unless that start is actually an OBJECT (cons-kind bit
        ;; clear).  Symmetric to the cons path: a scratch word holding
        ;; cons_base|9 (object tag on a cons's base) must not be copied as a
        ;; variable-size object — it would read a cons car as a header.
        (when (mcgc-kind-check-on-p)
          (emit-mcgc-cons-kind-or-jump buf 'rax nil sw-not-ptr)))
      ;; In from-space. Call copy_object.
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-call buf copy-label)
      ;; Update the word
      (emit-pop buf 'rsi)
      (emit-mov-mem-reg buf 'rsi 'rax 0)
      (emit-push buf 'rsi)
      (emit-jmp buf sw-done)

      ;; Not a pointer or not in from-space
      (emit-label buf sw-not-ptr)
      (emit-label buf sw-done)
      (emit-pop buf 'rax)                         ; discard saved word address
      (emit-pop buf 'rdx)                         ; restore RDX (stack_base for caller)
      (emit-ret buf))

    ;; ===========================================================
    ;; SUBROUTINE: copy_object
    ;; Input: RAX = tagged pointer (cons or object) in from-space
    ;; Output: RAX = new tagged pointer in to-space
    ;; Side effect: R13 (free ptr) advanced, forwarding ptr left in from-space
    ;; Preserves: RBX, RCX, RDI, R10, RBP
    ;; Clobbers: RAX, RSI, RDX, R8
    ;; ===========================================================
    (if (x64-gen-gc-p)
        (emit-x64-gen-copy-object buf copy-label)
      (progn
    (emit-label buf copy-label)
    (let ((copy-cons (make-label))
          (copy-obj (make-label))
          (copy-fwd (make-label))
          (copy-bogus (make-label))
          (copy-done (make-label)))
      ;; Determine type from tag
      (emit-mov-reg-reg buf 'rdx 'rax)           ; rdx = tagged ptr
      (emit-and-reg-imm buf 'rax #x0F)
      (emit-cmp-reg-imm buf 'rax 1)
      (emit-jcc buf :e copy-cons)
      ;; Must be object (tag 9)
      (emit-jmp buf copy-obj)

      ;; ---- Copy cons ----
      (emit-label buf copy-cons)
      ;; RDX = tagged cons ptr. Raw addr = rdx & ~0xF (same as rdx-1 for aligned ptrs)
      (emit-mov-reg-reg buf 'rsi 'rdx)
      (emit-and-reg-imm buf 'rsi -16)            ; rsi = raw addr of cons
      (emit-mov-reg-mem buf 'rax 'rsi 0)          ; rax = car word
      (emit-x64-fwd-test buf copy-fwd)
      ;; Not forwarded. Copy 16 bytes to free_ptr (R13)
      ;; Copy car
      (emit-mov-reg-mem buf 'rax 'rsi 0)          ; rax = [rsi+0] = car
      (emit-bytes buf #x49 #x89 #x45 #x00)       ; mov [r13+0], rax
      ;; Copy cdr
      (emit-mov-reg-mem buf 'rax 'rsi 8)          ; rax = [rsi+8] = cdr
      (emit-bytes buf #x49 #x89 #x45 #x08)       ; mov [r13+8], rax
      ;; New tagged pointer = r13 | 1 (cons tag)
      (emit-bytes buf #x4C #x89 #xE8)            ; mov rax, r13
      (emit-or-reg-imm buf 'rax 1)               ; rax = r13 | 1
      ;; Leave forwarding pointer in from-space: [rsi] = r13 | 0xF
      (emit-bytes buf #x4C #x89 #xEA)            ; mov rdx, r13
      (emit-or-reg-imm buf 'rdx #x0F)            ; rdx = r13 | 0xF
      (emit-mov-mem-reg buf 'rsi 'rdx 0)          ; [rsi] = forward ptr
      ;; MCGC: set the object-start bit for the survivor at its NEW
      ;; (to-space) location (R13 = raw dest start, not yet advanced) so
      ;; the next collection — when to-space becomes from-space — validates
      ;; this object as a real start.  R13 is not RAX/RDX/R8, and the helper
      ;; saves/restores RAX/RDX/R8 (RAX=new tagged ptr, RDX=forward word).
      (when (mcgc-collector-on-p)
        (emit-mcgc-set-copy-bit buf 'r13)
        ;; This survivor is a CONS — mark its kind bit so the next GC's
        ;; scan_word accepts cons-tagged refs to it and rejects object-tagged
        ;; ones.  (Object survivors leave the kind bit 0; the bitmap is
        ;; cleared for the reclaimed region in point-(c) each cycle.)
        (emit-mcgc-set-cons-bit-copy buf 'r13))
      ;; Advance free pointer
      (emit-add-reg-imm buf 'r13 16)
      (emit-jmp buf copy-done)

      ;; ---- Already forwarded ----
      (emit-label buf copy-fwd)
      ;; RAX = forwarding word = new_addr | 0xF
      ;; Extract new addr and apply original tag
      (emit-and-reg-imm buf 'rax -16)            ; strip forward tag
      ;; RDX still has original tagged ptr. Extract tag from it.
      (emit-mov-reg-reg buf 'r8 'rdx)
      (emit-and-reg-imm buf 'r8 #x0F)            ; r8 = original tag
      (emit-or-reg-reg buf 'rax 'r8)             ; rax = new_addr | orig_tag
      (emit-jmp buf copy-done)

      ;; ---- Copy object ----
      (emit-label buf copy-obj)
      ;; RDX = tagged object ptr. Raw addr = rdx & ~0xF
      (emit-mov-reg-reg buf 'rsi 'rdx)
      (emit-and-reg-imm buf 'rsi -16)            ; rsi = raw addr of object
      ;; Check if already forwarded
      (emit-mov-reg-mem buf 'rax 'rsi 0)          ; rax = header word
      (emit-x64-fwd-test buf copy-fwd)
      ;; Not forwarded. Read element count from header.
      ;; Header = [subtag:8][unused:7][element-count:49]
      ;; Element count = header >> 8
      (emit-mov-reg-reg buf 'r8 'rax)            ; r8 = header
      (emit-shr-reg-imm buf 'r8 8)               ; r8 = element count
      ;; ---- Byte-packed (unsigned-byte 8) vector special-case (subtag #x11)
      ;; For a u8 vector the element count is a BYTE count and the object
      ;; size is align16(16 + N), NOT the word formula align16((N+2)*8).
      ;; RAX still holds the full header; R9 is a free scratch (not in the
      ;; copy_object register contract — rax/rdx/rsi/rcx/r8/r13/rdi).  Test
      ;; the low subtag byte; if #x11, compute the byte size and skip the
      ;; word-size path.  All other subtags fall through unchanged (purely
      ;; additive).
      (let ((u8-size (make-label))
            (f32-size (make-label))
            (size-done (make-label)))
        (emit-mov-reg-reg buf 'r9 'rax)          ; r9 = header
        (emit-and-reg-imm buf 'r9 #xFF)          ; r9 = subtag byte
        (emit-cmp-reg-imm buf 'r9 #x11)          ; u8-vector?
        (emit-jcc buf :e u8-size)
        (emit-cmp-reg-imm buf 'r9 #x13)          ; narrow string: bytes too
        (emit-jcc buf :e u8-size)
        (emit-cmp-reg-imm buf 'r9 #x12)          ; f32-vector? (4 bytes/lane)
        (emit-jcc buf :e f32-size)
        (emit-cmp-reg-imm buf 'r9 #x15)          ; 32-bit string: 4 bytes/char
        (emit-jcc buf :e f32-size)
        (emit-cmp-reg-imm buf 'r9 #x17)          ; u32 vector: 4 bytes/element
        (emit-jcc buf :e f32-size)
        ;; ---- General (word) object: size = (count + 2) * 8, align 16 ----
        (emit-add-reg-imm buf 'r8 2)             ; count + 2
        (emit-shl-reg-imm buf 'r8 3)             ; * 8
        (emit-add-reg-imm buf 'r8 15)            ; + 15
        (emit-and-reg-imm buf 'r8 -16)           ; & ~15 (align to 16)
        (emit-jmp buf size-done)
        ;; ---- f32 vector: byte count = 4N, then the u8 formula ----
        (emit-label buf f32-size)
        (emit-shl-reg-imm buf 'r8 2)
        ;; ---- u8 vector: size = align16(16 + N) ----
        (emit-label buf u8-size)
        (emit-add-reg-imm buf 'r8 16)            ; 16 (header + padding) + N
        (emit-add-reg-imm buf 'r8 15)            ; + 15
        (emit-and-reg-imm buf 'r8 -16)           ; & ~15 (align to 16)
        (emit-label buf size-done))
      ;; ---- Conservative-scan sanity guard (CRITICAL) ----
      ;; The stack-root scan is conservative: it treats ANY stack word with
      ;; low nibble 1/9 that lands in [from_start, from_end) as a heap
      ;; pointer.  Dead stack slots (garbage left by prior deeper calls), and
      ;; the uninitialised payload words of fresh make-string/make-array
      ;; objects scanned during the Cheney phase, can coincidentally satisfy
      ;; this and point at a NON-object.  Its first word, read as a "header",
      ;; yields a bogus element count; the old code then `rep movsq`'d that
      ;; bogus size, either running off to-space (re-entering GC / corrupting
      ;; the trampoline's return chain — gdb-free repro `[ p X [ ! p s r c ]`)
      ;; or silently double-copying and corrupting a live root on the 2nd GC
      ;; (held let-vars vanished, the gauntlet's define-package reexport died
      ;; mid-loop).
      ;;
      ;; INVARIANT: a real object lives ENTIRELY within from-space, i.e.
      ;;   from_start <= raw_addr  (already checked by scan_word) AND
      ;;   raw_addr + size <= from_end (RCX).
      ;; This single bound subsumes the "size <= space_size" check (any
      ;; in-from-space object with a sane end has a sane size) and also
      ;; catches the absurd-size case (raw_addr + huge_size overruns RCX, no
      ;; 64-bit wrap since raw_addr ~2^47 and size <= 2^52).  If the bound
      ;; fails this is NOT a real object: bail via copy-bogus, returning the
      ;; original tagged ptr unchanged (scan_word rewrites the dead slot to
      ;; itself — a no-op; the from-space bytes are untouched).
      ;; RAX is free here (header already consumed into R8), so no spill:
      (let ((sized (make-label)))
        ;; (An object outside [from_start, from_end) is an evacuated lock-arena
        ;; object: its bound is not from_end, and scan_word already vetted it.)
        (when *x64-stw*
          (emit-cmp-reg-reg buf 'rsi 'rbx)
          (emit-jcc buf :b sized)
          (emit-cmp-reg-reg buf 'rsi 'rcx)
          (emit-jcc buf :ae sized))
        (emit-mov-reg-reg buf 'rax 'rsi)           ; rax = raw addr
        (emit-add-reg-reg buf 'rax 'r8)            ; rax = raw addr + size
        (emit-cmp-reg-reg buf 'rax 'rcx)           ; raw_addr+size vs from_end
        (emit-jcc buf :a copy-bogus)               ; > from_end? not a real object — bail
        (emit-label buf sized))
      ;; Copy R8 bytes from RSI to R13 using REP MOVSQ
      ;; Save RDI and RCX (used by caller for stack scan / from_end)
      (emit-push buf 'rdi)
      (emit-push buf 'rcx)
      ;; Save old R13 (start of dest) for new tagged pointer
      (emit-push buf 'r13)
      ;; MCGC: set the object-start bit for the survivor at its NEW dest
      ;; (R13 = raw dest start, still pristine before REP MOVSQ advances
      ;; RDI).  R13 is not RAX/RDX/R8; the helper saves/restores RAX/RDX/R8
      ;; (R8 = size, RDX = tagged source) and leaves RDI/RCX untouched.
      (when (mcgc-collector-on-p)
        (emit-mcgc-set-copy-bit buf 'r13))
      ;; Set up REP MOVSQ: RSI=source, RDI=dest, RCX=count
      (emit-bytes buf #x4C #x89 #xEF)            ; mov rdi, r13 (dest)
      (emit-mov-reg-reg buf 'rcx 'r8)
      (emit-shr-reg-imm buf 'rcx 3)              ; count in qwords
      ;; RSI = source (already set)
      (emit-bytes buf #xF3 #x48 #xA5)            ; rep movsq
      ;; R13 = RDI (new free pointer, after copied data)
      (emit-bytes buf #x49 #x89 #xFD)            ; mov r13, rdi
      ;; Restore old R13 into RAX for new tagged pointer
      (emit-pop buf 'rax)                          ; rax = old r13 = dest start
      (emit-or-reg-imm buf 'rax 9)               ; tag as object
      ;; Restore RSI to point back to source for forwarding ptr
      ;; RSI was advanced by REP MOVSQ, restore from RDX
      (emit-mov-reg-reg buf 'rsi 'rdx)
      (emit-and-reg-imm buf 'rsi -16)            ; rsi = raw source addr again
      ;; Leave forwarding pointer: [rsi] = dest_start | 0xF
      (emit-mov-reg-reg buf 'rdx 'rax)           ; rdx = new tagged ptr (addr | 9)
      (emit-and-reg-imm buf 'rdx -16)            ; strip object tag
      (emit-or-reg-imm buf 'rdx #x0F)            ; add forward tag
      (emit-mov-mem-reg buf 'rsi 'rdx 0)          ; [old_addr] = forward ptr
      ;; Restore caller's RCX and RDI
      (emit-pop buf 'rcx)
      (emit-pop buf 'rdi)
      (emit-jmp buf copy-done)

      ;; ---- Bogus object: not a real heap object (conservative-scan false
      ;; positive).  Return the original tagged ptr unchanged in RAX so the
      ;; caller (scan_word) rewrites the dead stack slot to itself.  No copy,
      ;; no forwarding-pointer write — the from-space bytes are untouched. ----
      (emit-label buf copy-bogus)
      (emit-mov-reg-reg buf 'rax 'rdx)            ; rax = original tagged ptr
      (emit-label buf copy-done)
      ;; RAX = new tagged pointer
      (emit-ret buf))))

    ;; ---- Restore label ----
    (emit-label buf restore-label)
    ;; RSP should equal RBP (saved after all pushes). Force it for safety.
    (emit-mov-reg-reg buf 'rsp 'rbp)
    ;; The heap is consistent again: this thread is no longer collecting.
    (when (x64-fault-rec-p)
      (emit-fs-prefix buf) (emit-bytes buf #x48 #xC7 #x04 #x25) (emit-u32 buf +fault-rec-gc-addr+) (emit-u32 buf 0))
    ;; ---- ...and it has ended.  Before the pops, so RAX is still scratch.
    (emit-gc-concurrency-exit buf)
    (emit-pop buf 'rbp)
    (emit-pop buf 'r13)
    (emit-pop buf 'r11)
    (emit-pop buf 'r10)
    (emit-pop buf 'rdx)
    (emit-pop buf 'rcx)
    (emit-pop buf 'rbx)
    (emit-pop buf 'r9)
    (emit-pop buf 'r8)
    (emit-pop buf 'rdi)
    (emit-pop buf 'rsi)
    (emit-pop buf 'rax)
    (unless *x64-linux-mode*
      ;; BARE-METAL: clear the in-transition flag — heap consistent again.
      (emit-bytes buf #x48 #xC7 #x04 #x25)         ; mov qword [imm32], 0
      (emit-u32 buf #x10000D28)
      (emit-u32 buf 0))
    (emit-gc-dbg-char buf #x5D)          ; ']' — trampoline exit (after restore)
    (emit-ret buf)))

;;; ============================================================
;;; MCGC stage-4 page-collector helper emitters
;;; ============================================================

(defun emit-mov-reg-abs (buf reg slot)
  "REG = qword [SLOT] (absolute 32-bit address)."
  ;; REX.W (+ REX.R if reg is r8-r15) ; opcode 8B ; modrm reg=reg, rm=100 (SIB) ; SIB 25 ; disp32
  (emit-byte buf (logior #x48 (if (reg-extended-p reg) #x04 0)))
  (emit-byte buf #x8B)
  (emit-byte buf (logior #x04 (ash (logand (reg-code reg) 7) 3)))
  (emit-byte buf #x25)
  (emit-u32 buf slot))

(defun emit-mov-abs-reg (buf slot reg)
  "qword [SLOT] = REG (absolute 32-bit address)."
  (emit-byte buf (logior #x48 (if (reg-extended-p reg) #x04 0)))
  (emit-byte buf #x89)
  (emit-byte buf (logior #x04 (ash (logand (reg-code reg) 7) 3)))
  (emit-byte buf #x25)
  (emit-u32 buf slot))

(defun emit-mov-abs-imm32 (buf slot imm)
  "qword [SLOT] = sign-extended imm32."
  (emit-bytes buf #x48 #xC7 #x04 #x25)
  (emit-u32 buf slot)
  (emit-u32 buf imm))

(defun emit-mcgc-fill-descriptor-range (buf start-addr-reg end-addr-reg val zero-reg)
  "Set descriptor[page] = VAL (a byte 0/1/2) for every page whose data byte is
   in [START-ADDR-REG, END-ADDR-REG).  Clobbers RAX, RCX, RDI.  START/END
   read-only via copy.  The descriptor array is one byte per page, indexed by
   page = (addr - page_base) >> 12, so a contiguous data range maps to a
   CONTIGUOUS descriptor byte range [descriptor_base+start_page,
   descriptor_base+end_page) — filled with a single REP STOSB (O(pages) bytes,
   but ~100x faster than a per-page interpreted loop)."
  (declare (ignore zero-reg))
  ;; rax = start_page = (start - page_base) >> 12
  (emit-mov-reg-reg buf 'rax start-addr-reg)
  (emit-bytes buf #x48 #x2B #x04 #x25)             ; sub rax, [page_base]
  (emit-u32 buf +mcgc-cfg-page-base-addr+)
  (emit-shr-reg-imm buf 'rax +mcgc-page-shift+)
  ;; rcx = end_page = (end - page_base) >> 12  ; then rcx = count = end_page - start_page
  (emit-mov-reg-reg buf 'rcx end-addr-reg)
  (emit-bytes buf #x48 #x2B #x0C #x25)             ; sub rcx, [page_base]
  (emit-u32 buf +mcgc-cfg-page-base-addr+)
  (emit-shr-reg-imm buf 'rcx +mcgc-page-shift+)
  (emit-sub-reg-reg buf 'rcx 'rax)                 ; rcx = page count
  ;; rdi = descriptor_base + start_page
  (emit-mov-reg-abs buf 'rdi +mcgc-cfg-descriptor-addr+)
  (emit-add-reg-reg buf 'rdi 'rax)
  ;; al = VAL ; rep stosb
  (emit-bytes buf #xFC)                            ; cld
  (emit-bytes buf #xB0 (logand val #xFF))          ; mov al, imm8
  (emit-bytes buf #xF3 #xAA))                      ; rep stosb

(defun emit-mcgc-clear-bitmap-range (buf start-addr-reg end-addr-reg)
  "Byte-clear the object-start bitmap covering data range [START,END).
   bitmap byte offset of addr A = (A - page_base) >> 7  (1 bit / 16 bytes).
   Uses REP STOSB.  Clobbers RAX, RCX, RDI.  Range endpoints are page-aligned
   (multiples of 4096), so (A-page_base)>>7 is a whole byte and the two
   semispace-half bitmaps never share a byte at a page boundary."
  ;; rdi = bitmap_base + ((start - page_base) >> 7)
  (emit-mov-reg-reg buf 'rax start-addr-reg)
  (emit-bytes buf #x48 #x2B #x04 #x25)            ; sub rax, [page_base]
  (emit-u32 buf +mcgc-cfg-page-base-addr+)
  (emit-shr-reg-imm buf 'rax 7)                   ; byte offset into bitmap
  (emit-mov-reg-abs buf 'rdi +mcgc-cfg-bitmap-addr+)
  (emit-add-reg-reg buf 'rdi 'rax)                ; rdi = dest
  ;; rcx = (end - start) >> 7  bytes
  (emit-mov-reg-reg buf 'rcx end-addr-reg)
  (emit-sub-reg-reg buf 'rcx start-addr-reg)
  (emit-shr-reg-imm buf 'rcx 7)
  (emit-bytes buf #xFC)                            ; cld
  (emit-bytes buf #x31 #xC0)                       ; xor eax, eax
  (emit-bytes buf #xF3 #xAA))                      ; rep stosb

;;; ============================================================
;;; MCGC stage-4c/4d page-PINNING helper emitters
;;; ============================================================

(defun emit-mcgc-pincount-init (buf)
  "Lazily compute the per-page PERSISTENT pin-count array base and store it to
   +mcgc-cfg-pincount-addr+.  The array lives in the metadata region just past
   the run-free-list:  pincount_base = freelist_base + page_count*4.  (The boot
   stub MAP_ANON-zeroes the whole metadata region, so the array reads 0 until a
   %pin-object writes it.)  Idempotent via +mcgc-cfg-pin-init-addr+.  Clobbers
   RAX/RCX/RDX — call it where those are dead (collector lazy-init, %pin entry)."
  (let ((done (make-label)))
    (emit-mov-reg-abs buf 'rax +mcgc-cfg-pin-init-addr+)
    (emit-bytes buf #x48 #x85 #xC0)                 ; test rax, rax
    (emit-jcc buf :ne done)
    ;; rax = freelist_base ; rcx = page_count ; rax += rcx*4
    (emit-mov-reg-abs buf 'rax +mcgc-cfg-freelist-base-addr+)
    (emit-mov-reg-abs buf 'rcx +mcgc-cfg-page-count-addr+)
    (emit-shl-reg-imm buf 'rcx 2)                   ; page_count * 4 (u32 each)
    (emit-add-reg-reg buf 'rax 'rcx)
    (emit-mov-abs-reg buf +mcgc-cfg-pincount-addr+ 'rax)
    (emit-mov-abs-imm32 buf +mcgc-cfg-pin-init-addr+ 1)
    (emit-label buf done)))

(defun emit-mcgc-mark-page-pinned (buf raw-addr-reg)
  "Set the transient pinned bit (bit2) in descriptor[page(RAW-ADDR-REG)].
   RAW-ADDR-REG holds a tag-STRIPPED data address inside the region.  Reads
   descriptor byte, ORs in +mcgc-desc-pinned-bit+, writes back.  Uses RAX/RDX
   as temps (saved/restored); RAW-ADDR-REG must not be RAX/RDX."
  (when (member raw-addr-reg '(rax rdx))
    (error "emit-mcgc-mark-page-pinned: RAW-ADDR-REG must not be RAX/RDX"))
  (emit-gc-dbg-char buf #x4D)          ; 'M' mark-page-pinned [DEBUG]
  (emit-push buf 'rax)
  (emit-push buf 'rdx)
  ;; rdx = page index = (addr - page_base) >> 12
  (emit-mov-reg-reg buf 'rdx raw-addr-reg)
  (emit-bytes buf #x48 #x2B #x14 #x25)             ; sub rdx, [page_base]
  (emit-u32 buf +mcgc-cfg-page-base-addr+)
  (emit-shr-reg-imm buf 'rdx +mcgc-page-shift+)
  ;; rax = descriptor_base ; descriptor byte addr = rax + rdx
  (emit-mov-reg-abs buf 'rax +mcgc-cfg-descriptor-addr+)
  (emit-add-reg-reg buf 'rax 'rdx)                 ; rax = &descriptor[page]
  ;; [rax] |= 4   (or byte ptr [rax], 4)
  (emit-bytes buf #x80 #x08 +mcgc-desc-pinned-bit+) ; or byte [rax], imm8
  (emit-pop buf 'rdx)
  (emit-pop buf 'rax))

(defun emit-mcgc-page-pinned-or-jump (buf raw-addr-reg target-label)
  "If the PAGE containing RAW-ADDR-REG (tag-stripped data addr) is pinned —
   either the transient descriptor bit2 is set OR its persistent pin-count>0 —
   JUMP to TARGET-LABEL.  Otherwise fall through.  Used in scan_word: a field
   whose target page is pinned must KEEP its address (no forward).  Uses RDX/R8
   as temps (saved/restored), preserves everything else incl. RAW-ADDR-REG.
   RAW-ADDR-REG must not be RDX/R8."
  (when (member raw-addr-reg '(rdx r8))
    (error "emit-mcgc-page-pinned-or-jump: RAW-ADDR-REG must not be RDX/R8"))
  (emit-push buf 'rdx)
  (emit-push buf 'r8)
  ;; rdx = page index
  (emit-mov-reg-reg buf 'rdx raw-addr-reg)
  (emit-bytes buf #x48 #x2B #x14 #x25)             ; sub rdx, [page_base]
  (emit-u32 buf +mcgc-cfg-page-base-addr+)
  (emit-shr-reg-imm buf 'rdx +mcgc-page-shift+)
  ;; transient: r8 = descriptor_base ; test byte [r8+rdx], 4
  (emit-mov-reg-abs buf 'r8 +mcgc-cfg-descriptor-addr+)
  (emit-bytes buf #x41 #xF6 #x04 #x10 +mcgc-desc-pinned-bit+) ; test byte [r8+rdx], 4
  ;; restore temps BEFORE the jump so the target sees a clean stack
  (let ((pinned (make-label)) (after (make-label)))
    (emit-jcc buf :ne pinned)
    ;; persistent: r8 = pincount_base ; cmp dword [r8 + rdx*4], 0 ; ja pinned
    (emit-mov-reg-abs buf 'r8 +mcgc-cfg-pincount-addr+)
    (emit-bytes buf #x41 #x83 #x3C #x90 #x00)      ; cmp dword [r8+rdx*4], 0
    (emit-jcc buf :ne pinned)
    ;; not pinned
    (emit-pop buf 'r8)
    (emit-pop buf 'rdx)
    (emit-jmp buf after)
    (emit-label buf pinned)
    (emit-pop buf 'r8)
    (emit-pop buf 'rdx)
    (emit-jmp buf target-label)
    (emit-label buf after)))

(defun emit-mcgc-not-copyable-or-jump (buf raw-addr-reg target-label)
  "Whole-region from-space test for scan_word.  A heap data address is COPYABLE
   (a from-space object that should be forwarded) iff its page descriptor byte
   == 1 EXACTLY:
     0 = free        (not a live object)         -> keep addr (jump)
     1 = live        (from-space)                -> COPYABLE (fall through)
     3 = to-run      (copy destination)          -> keep addr (jump)
     5 = live+pinned (descriptor|=4 this GC)     -> keep addr (jump)
   So: if descriptor[page] != 1, JUMP to TARGET-LABEL (keep address, no copy).
   This single byte compare subsumes the from-range + pinned + to-run checks.
   Uses RDX/R8 as temps (saved/restored); RAW-ADDR-REG must not be RDX/R8."
  (when (member raw-addr-reg '(rdx r8))
    (error "emit-mcgc-not-copyable-or-jump: RAW-ADDR-REG must not be RDX/R8"))
  (emit-push buf 'rdx)
  (emit-push buf 'r8)
  ;; rdx = page index = (addr - page_base) >> 12
  (emit-mov-reg-reg buf 'rdx raw-addr-reg)
  (emit-bytes buf #x48 #x2B #x14 #x25)             ; sub rdx, [page_base]
  (emit-u32 buf +mcgc-cfg-page-base-addr+)
  (emit-shr-reg-imm buf 'rdx +mcgc-page-shift+)
  ;; r8 = descriptor_base ; cmp byte [r8+rdx], 1
  (emit-mov-reg-abs buf 'r8 +mcgc-cfg-descriptor-addr+)
  (emit-bytes buf #x41 #x80 #x3C #x10 #x01)        ; cmp byte [r8+rdx], 1
  (let ((copyable (make-label)) (after (make-label)))
    (emit-jcc buf :e copyable)                     ; ==1 -> copyable, fall through
    (emit-pop buf 'r8)
    (emit-pop buf 'rdx)
    (emit-jmp buf target-label)                    ; !=1 -> keep address
    (emit-label buf copyable)
    (emit-pop buf 'r8)
    (emit-pop buf 'rdx)
    (emit-label buf after)))

(defun emit-mcgc-count-state-dbg (buf val ch)
  "DEBUG: emit CH once per 8192 pages whose descriptor byte == VAL."
  (when *x64-gc-debug*
    (emit-push buf 'rax) (emit-push buf 'rdx) (emit-push buf 'rdi) (emit-push buf 'r8) (emit-push buf 'r9)
    (let ((kl (make-label)) (kd (make-label)) (ks (make-label)) (ke (make-label)))
      (emit-bytes buf #x48 #x31 #xFF)            ; xor rdi,rdi (page idx)
      (emit-bytes buf #x4D #x31 #xC9)            ; xor r9,r9 (match count)
      (emit-mov-reg-abs buf 'rdx +mcgc-cfg-page-count-addr+)
      (emit-mov-reg-abs buf 'r8 +mcgc-cfg-descriptor-addr+)
      (emit-label buf kl)
      (emit-cmp-reg-reg buf 'rdi 'rdx) (emit-jcc buf :ae kd)
      (emit-bytes buf #x41 #x8A #x04 #x38)       ; mov al, [r8+rdi]
      (emit-bytes buf #x3C (logand val #xFF))    ; cmp al, val
      (emit-jcc buf :ne ks)
      (emit-bytes buf #x49 #xFF #xC1)            ; inc r9
      (emit-bytes buf #x49 #x81 #xF9 #x00 #x20 #x00 #x00) ; cmp r9, 8192
      (emit-jcc buf :ne ks)
      (emit-bytes buf #x4D #x31 #xC9)            ; xor r9,r9
      (emit-gc-dbg-char buf ch)
      (emit-label buf ks)
      (emit-bytes buf #x48 #xFF #xC7)            ; inc rdi
      (emit-jmp buf kl)
      (emit-label buf kd))
    (emit-pop buf 'r9) (emit-pop buf 'r8) (emit-pop buf 'rdi) (emit-pop buf 'rdx) (emit-pop buf 'rax)))


(defun emit-mcgc-count-pinned-dbg (buf ch)
  "DEBUG (gated): emit byte CH once for each page whose descriptor bit2 (4) is
   set.  Clobbers RAX/RDX/RDI/R8 (saved/restored)."
  (when *x64-gc-debug*
    (emit-push buf 'rax) (emit-push buf 'rdx) (emit-push buf 'rdi) (emit-push buf 'r8)
    (let ((cnt-loop (make-label)) (cnt-done (make-label)) (cnt-skip (make-label)))
      (emit-bytes buf #x48 #x31 #xFF)            ; xor rdi, rdi (page idx)
      (emit-mov-reg-abs buf 'rdx +mcgc-cfg-page-count-addr+)
      (emit-mov-reg-abs buf 'r8 +mcgc-cfg-descriptor-addr+)
      (emit-label buf cnt-loop)
      (emit-cmp-reg-reg buf 'rdi 'rdx) (emit-jcc buf :ae cnt-done)
      (emit-bytes buf #x41 #xF6 #x04 #x38 #x04)  ; test byte [r8+rdi], 4
      (emit-jcc buf :e cnt-skip)
      (emit-gc-dbg-char buf ch)
      (emit-label buf cnt-skip)
      (emit-add-reg-imm buf 'rdi 1) (emit-jmp buf cnt-loop)
      (emit-label buf cnt-done))
    (emit-pop buf 'r8) (emit-pop buf 'rdi) (emit-pop buf 'rdx) (emit-pop buf 'rax)))


(defun emit-page-gc-trampoline (buf page-gc-label)
  "MCGC stage-4c/4d WHOLE-REGION page-based MOSTLY-COPYING collector WITH PINNING.

   NOT REGION-AWARE, and off by default (*MCGC-PINNING-ENABLED* is NIL).  Its
   two references to the metadata block — +GC-STACK-BASE-ADDR+ and
   +GC-COUNT-ADDR+ — resolve to REGION 0's fields, which is right for the only
   images that enable it.  The model is also a poorer fit than Cheney's: this
   collector owns a page pool over the WHOLE data region, so \"which region\" is
   a question its free-list would have to answer too, not just its metadata
   loads.  A pinning build must not create a second region.

   Bartlett page pool over the WHOLE data region (no two-run split for the
   collector — that was 4b).  Descriptor byte per 4 KiB page:
     0 = free
     1 = live  (from-space candidate — copyable)
     3 = to-run (this GC's copy destination — kept, not a copy source)
     bit2 (|4) = pinned-this-GC (live+pinned = 5)
   Persistent FFI pins live in the separate per-page u32 pin-count array
   (+mcgc-cfg-pincount-addr+), which survives the per-GC descriptor reset.

   Phases:
     P0   clear transient pinned bits region-wide (descriptor &= ~4).
     P1a  pin pages with persistent pin-count>0 (descriptor |= 4).
     P1b  conservative stack scan: every word hitting a recorded object START
          in a live page marks that page pinned.  (No forward, no rewrite —
          pinned objects keep their address.)  Stack-only-reachable non-pinned
          objects are thus RETAINED in place via their pinned page (the Bartlett
          guarantee), so the stack is NOT a copy root.
     P2   pop a to-run from the free-list (mark its pages descriptor=3).  Forward
          PRECISE roots (globals/symtab/keyword/pkg/MV) into the to-run.  Scan
          every PINNED page's objects in place (gray roots).  Cheney-drain the
          to-run.  scan_word forwards a target ONLY if descriptor[page]==1
          (live, not pinned/to-run/free); else it keeps the address.
     P3   descriptor pass: live-copyable pages (state 1, evacuated) -> free +
          clear bitmap; pinned pages (5) -> live (1), clear pinned bit, keep
          bitmap; to-run pages (3) -> live (1) (the survivors' home).  Rebuild
          the run-free-list (coalesce free pages).  The to-run becomes the new
          alloc run.  No semispace flip.

   Register convention mirrors emit-gc-trampoline:
     RBX = page_base, RCX = data_end (whole-region from-bounds), R13 = to-run
     bump ptr, RBP = saved RSP.  R12/R14 reset on exit."
  (let ((copy-label (make-label))
        (scan-word-label (make-label))
        (restore-label (make-label))
        (init-done-label (make-label))
        (establish-label (make-label))   ; pop/establish a to-run segment
        (refill-label (make-label)))     ; finalize current seg + establish next
    (emit-label buf page-gc-label)
    (emit-gc-dbg-char buf #x7B)          ; '{' — page-GC entry

    ;; ---- Save all caller registers (same set/order as Cheney) ----
    (emit-push buf 'rax) (emit-push buf 'rsi) (emit-push buf 'rdi)
    (emit-push buf 'r8)  (emit-push buf 'r9)  (emit-push buf 'rbx)
    (emit-push buf 'rcx) (emit-push buf 'rdx) (emit-push buf 'r10)
    (emit-push buf 'r11) (emit-push buf 'r13) (emit-push buf 'rbp)
    (emit-bytes buf #x48 #x89 #xE5)              ; mov rbp, rsp

    ;; ================= Lazy init (first collection) =================
    ;; Anchor the page grid; mark the whole alloc-so-far region [page_base,
    ;; run_end) live (state 1); seed the free-list with the REST of the region
    ;; [run_end, data_end).  (The boot stub bumped R12 to ~midpoint; run_end is
    ;; recorded as that midpoint so already-allocated objects are all live.)
    (emit-mov-reg-abs buf 'rax +mcgc-cfg-init-done-addr+)
    (emit-bytes buf #x48 #x85 #xC0)             ; test rax, rax
    (emit-jcc buf :ne init-done-label)
    ;; RBX = page_base ; record run_start = page_base
    (emit-mov-reg-abs buf 'rbx +mcgc-cfg-page-base-addr+)
    (emit-mov-abs-reg buf +mcgc-cfg-run-start-addr+ 'rbx)
    ;; run0_end = page_base + half_bytes (same split point as 4b: the boot R12 is
    ;; below it, so all pre-init allocations are inside [page_base, run0_end)).
    (emit-mov-reg-abs buf 'r9 +mcgc-cfg-data-end-addr+)
    (emit-sub-reg-reg buf 'r9 'rbx)
    (emit-shr-reg-imm buf 'r9 +mcgc-page-shift+)
    (emit-shr-reg-imm buf 'r9 1)                ; r9 = half pages
    (emit-mov-reg-reg buf 'r8 'r9)
    (emit-shl-reg-imm buf 'r8 +mcgc-page-shift+) ; r8 = half_bytes
    (emit-mov-reg-reg buf 'rcx 'rbx)
    (emit-add-reg-reg buf 'rcx 'r8)             ; rcx = run0_end
    (emit-mov-abs-reg buf +mcgc-cfg-run-end-addr+ 'rcx)
    ;; mark [page_base, run0_end) live (state 1)
    (emit-mcgc-fill-descriptor-range buf 'rbx 'rcx 1 'r8)
    ;; mark [run0_end, data_end) free (state 0) — explicit (MAP_ANON is already
    ;; 0, but be robust).  Then the free-list rebuild below will pick it up; but
    ;; we also seed it now so the FIRST to-run pop has a run.
    (emit-mov-reg-abs buf 'rdx +mcgc-cfg-data-end-addr+)
    ;; RELOAD rcx = run0_end: the FIRST fill-descriptor-range above CLOBBERS RCX
    ;; (it is the REP STOSB count, left at 0).  Without this reload the second
    ;; fill's start address is 0 -> start_page = (0-page_base)>>12 = a huge
    ;; unsigned -> rep stosb to a wild descriptor address -> SEGFAULT.  (This was
    ;; the 4c collector's form-2 crash, found via small-R14 forced collection.)
    (emit-mov-reg-abs buf 'rcx +mcgc-cfg-run-end-addr+)
    (emit-mcgc-fill-descriptor-range buf 'rcx 'rdx 0 'r8)
    ;; seed free-list: one run [half .. total) pages.
    ;;   start_page = half (r9) ; n_pages = total - half
    (emit-mov-reg-abs buf 'rax +mcgc-cfg-data-end-addr+)
    (emit-mov-reg-abs buf 'r11 +mcgc-cfg-page-base-addr+)
    (emit-sub-reg-reg buf 'rax 'r11)
    (emit-shr-reg-imm buf 'rax +mcgc-page-shift+) ; rax = total pages
    (emit-sub-reg-reg buf 'rax 'r9)              ; rax = total - half = n_pages
    (emit-mov-reg-abs buf 'rdi +mcgc-cfg-freelist-base-addr+)
    (emit-bytes buf #x44 #x89 #x0F)             ; mov [rdi], r9d   (start_page=half)
    (emit-bytes buf #x89 #x47 #x04)             ; mov [rdi+4], eax (n_pages)
    (emit-mov-abs-imm32 buf +mcgc-cfg-freelist-count-addr+ 1)
    (emit-mcgc-pincount-init buf)
    (emit-mov-abs-imm32 buf +mcgc-cfg-init-done-addr+ 1)
    (emit-label buf init-done-label)
    (emit-mcgc-pincount-init buf)   ; idempotent; covers %pin before first GC
    ;; seg[] pair-array base = pincount_base + page_count*4 (just past the
    ;; per-page pin-count array in the MAP_ANON metadata slack).  Idempotent —
    ;; both operands are constant config words.  Stored once; persists in BSS.
    (emit-mov-reg-abs buf 'rax +mcgc-cfg-pincount-addr+)
    (emit-mov-reg-abs buf 'rcx +mcgc-cfg-page-count-addr+)
    (emit-shl-reg-imm buf 'rcx 2)                ; page_count * 4 (u32 pin-counts)
    (emit-add-reg-reg buf 'rax 'rcx)
    (emit-mov-abs-reg buf +mcgc-cfg-seg-arr-addr+ 'rax)
    (emit-gc-dbg-char buf #x4C)          ; 'L' — lazy-init done [DEBUG]

    ;; ================= Whole-region from-bounds =================
    ;; RBX = page_base, RCX = data_end.  These are the bounds for scan_word's
    ;; cheap "is this a heap data address" range gate; the descriptor byte then
    ;; decides copyable / pinned / to-run.
    (emit-mov-reg-abs buf 'rbx +mcgc-cfg-page-base-addr+)
    (emit-mov-reg-abs buf 'rcx +mcgc-cfg-data-end-addr+)
    (emit-mov-abs-reg buf +mcgc-cfg-from-start-addr+ 'rbx)
    (emit-mov-abs-reg buf +mcgc-cfg-from-end-addr+   'rcx)

    ;; ================= P0: clear transient pinned bits region-wide =========
    ;; descriptor[p] &= ~4 for p in [0, page_count).  Inline byte loop.
    (let ((p0-loop (make-label)) (p0-done (make-label)))
      (emit-mov-reg-abs buf 'rdi +mcgc-cfg-descriptor-addr+)
      (emit-mov-reg-abs buf 'rdx +mcgc-cfg-page-count-addr+) ; rdx = count
      (emit-label buf p0-loop)
      (emit-bytes buf #x48 #x85 #xD2)                       ; test rdx, rdx
      (emit-jcc buf :e p0-done)
      (emit-bytes buf #x80 #x27 #xFB)                       ; and byte [rdi], ~4
      (emit-add-reg-imm buf 'rdi 1)
      (emit-sub-reg-imm buf 'rdx 1)
      (emit-jmp buf p0-loop)
      (emit-label buf p0-done))
    (emit-gc-dbg-char buf #x30)          ; '0' — P0 clear-pin loop done [DEBUG]

    ;; ================= P1a: pin pages with persistent pin-count > 0 =========
    (let ((p1-loop (make-label)) (p1-done (make-label)) (p1-skip (make-label)))
      (emit-bytes buf #x48 #x31 #xC0)            ; xor rax, rax  (page idx)
      (emit-mov-reg-abs buf 'rdx +mcgc-cfg-page-count-addr+)
      (emit-label buf p1-loop)
      (emit-cmp-reg-reg buf 'rax 'rdx)
      (emit-jcc buf :ae p1-done)
      (emit-mov-reg-abs buf 'rsi +mcgc-cfg-pincount-addr+)
      (emit-bytes buf #x83 #x3C #x86 #x00)       ; cmp dword [rsi+rax*4], 0
      (emit-jcc buf :e p1-skip)
      (emit-mov-reg-abs buf 'rdi +mcgc-cfg-descriptor-addr+)
      (emit-bytes buf #x80 #x0C #x07 #x04)       ; or byte [rdi+rax], 4
      (emit-label buf p1-skip)
      (emit-add-reg-imm buf 'rax 1)
      (emit-jmp buf p1-loop)
      (emit-label buf p1-done))
    (emit-gc-dbg-char buf #x31)          ; '1' — P1a persistent-pin loop done [DEBUG]

    ;; ================= P1b: PIN via conservative stack scan =================
    (emit-bytes buf #x48 #x89 #xEF)              ; mov rdi, rbp
    (let ((sp-loop (make-label)) (sp-done (make-label)) (sp-next (make-label))
          (sp-cand (make-label)))
      (emit-mov-reg-abs buf 'rdx modus.mvm::+gc-stack-base-addr+)     ; rdx = stack_base
      (emit-label buf sp-loop)
      (emit-cmp-reg-reg buf 'rdi 'rdx)
      (emit-jcc buf :ae sp-done)
      (emit-mov-reg-mem buf 'rsi 'rdi 0)
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-and-reg-imm buf 'rax #x0F)
      (emit-cmp-reg-imm buf 'rax 1)
      (emit-jcc buf :e sp-cand)
      (emit-cmp-reg-imm buf 'rax 9)
      (emit-jcc buf :ne sp-next)
      (emit-label buf sp-cand)
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-and-reg-imm buf 'rax -16)
      (emit-cmp-reg-reg buf 'rax 'rbx)           ; < page_base?
      (emit-jcc buf :b sp-next)
      (emit-cmp-reg-reg buf 'rax 'rcx)           ; >= data_end?
      (emit-jcc buf :ae sp-next)
      ;; only pin a page that is currently a LIVE copyable page (state 1):
      ;; pinning a free/to-run page is meaningless; a stack word into a free
      ;; page is a stale false positive.  Reuse the object-start gate, then
      ;; require descriptor==1 before pinning.
      (emit-mcgc-validate-or-jump buf 'rax sp-next)
      (emit-mcgc-not-copyable-or-jump buf 'rax sp-next) ; skip if not state==1
      (emit-mov-reg-reg buf 'rsi 'rax)
      (emit-mcgc-mark-page-pinned buf 'rsi)
      (emit-label buf sp-next)
      (emit-add-reg-imm buf 'rdi 8)
      (emit-jmp buf sp-loop)
      (emit-label buf sp-done))
    (emit-gc-dbg-char buf #x50)          ; 'P' — pin phase done
    (emit-mcgc-count-pinned-dbg buf #x61)   ; 'a' count pinned after P1b [DEBUG]

    ;; ================= Establish the FIRST to-run segment =================
    ;; Reset the per-GC segment chain, then pop a to-run via establish-segment
    ;; (find-largest-free-run + mark descriptor=3 + append seg[0] + set
    ;; to_start/to_end/R13).  Survivors that later exceed this segment trigger
    ;; copy_object's refill (pop another free run as seg[1], seg[2], ...), so a
    ;; fragmented free region can no longer overflow the destination.
    (emit-mov-abs-imm32 buf +mcgc-cfg-seg-count-addr+ 0)   ; segments this GC
    (emit-mov-abs-imm32 buf +mcgc-cfg-oom-addr+ 0)         ; OOM flag clear
    (emit-call buf establish-label)                        ; sets to_start/to_end/R13, seg[0]
    (emit-mcgc-count-pinned-dbg buf #x62)   ; 'b' count pinned after to-run pop [DEBUG]

    (emit-gc-dbg-char buf #x70)          ; 'p' — about to scan roots
    ;; Reload from bounds (RBX/RCX) for scan_word.
    (emit-mov-reg-abs buf 'rbx +mcgc-cfg-from-start-addr+)
    (emit-mov-reg-abs buf 'rcx +mcgc-cfg-from-end-addr+)

    ;; ================= P2a: forward PRECISE roots into the to-run ===========
    (emit-mov-reg-imm buf 'rax #x10000FA0) (emit-call buf scan-word-label)  ; global-cell cache
    (emit-mov-reg-imm buf 'rax #x10000FB0) (emit-call buf scan-word-label)  ; static-literal vector
    (emit-mov-reg-imm buf 'rax #x10000080) (emit-call buf scan-word-label)
    (emit-mov-reg-imm buf 'rax #x10000088) (emit-call buf scan-word-label)
    (emit-mov-reg-imm buf 'rax #x10000148) (emit-call buf scan-word-label)
    (emit-mov-reg-imm buf 'rax #x10000170) (emit-call buf scan-word-label)
    ;; WS5 #223 JIT constant-vector root — see emit-gc-trampoline.  Kept in
    ;; lock-step with the Cheney collector's root list so the MCGC page
    ;; collector (gated off by default) cannot silently drop it if enabled.
    (when *x64-jit-constvec-p*
      (emit-mov-reg-imm buf 'rax *x64-jit-constvec-root*) (emit-call buf scan-word-label))
    (let ((mv-loop (make-label)) (mv-done (make-label)))
      ;; PER-THREAD WINDOW — see the matching note in the copying trampoline.
      (if *x64-tls-window*
          (progn (emit-tls-base buf 'rax)
                 (emit-add-reg-imm buf 'rax #x10000090))
          (emit-mov-reg-imm buf 'rax #x10000090))
      (emit-mov-reg-mem buf 'r10 'rax 0)
      (emit-shr-reg-imm buf 'r10 1)
      (emit-sub-reg-imm buf 'r10 1)
      (emit-cmp-reg-imm buf 'r10 0)
      (emit-jcc buf :le mv-done)
      (emit-x64-mv-extras-clamp buf)
      (if *x64-tls-window*
          (progn (emit-tls-base buf 'rdi)
                 (emit-add-reg-imm buf 'rdi #x10000098))
          (emit-mov-reg-imm buf 'rdi #x10000098))
      (emit-label buf mv-loop)
      (emit-mov-reg-reg buf 'rax 'rdi)
      (emit-call buf scan-word-label)
      (emit-add-reg-imm buf 'rdi 8)
      (emit-sub-reg-imm buf 'r10 1)
      (emit-cmp-reg-imm buf 'r10 0)
      (emit-jcc buf :g mv-loop)
      (emit-label buf mv-done))
    ;; THIS THREAD'S DYNAMIC BINDINGS — see EMIT-DYNBIND-ROOT-SCAN.
    (emit-dynbind-root-scan buf scan-word-label)
    (emit-gc-dbg-char buf #x72)          ; 'r' — precise roots done

    ;; ================= P2b: scan PINNED pages' objects (gray roots) =========
    ;; For each page whose descriptor pinned bit (4) is set, scan all granules
    ;; of that page via scan_word (forwarding any non-pinned references).  RDI/R9
    ;; are loop vars (preserved by scan_word); RSI = page cursor.
    ;; Gray scan walks only RECORDED OBJECT STARTS (object-start bitmap), not
    ;; every word.  A pinned page can carry a stale UNALLOCATED tail (no start
    ;; bits): the page got pinned while partially filled and was then KEPT in
    ;; place, so on a later GC its tail still holds leftover bytes that can alias
    ;; from-space objects.  Word-scanning that tail forwarded garbage as a gray
    ;; root — the latent LAYOUT-SENSITIVE corruption (which partial page is
    ;; pinned + what stale bytes it holds shifts with image layout; the heisenbug
    ;; that made "adding a defun break an unrelated test" for the pinning path).
    ;; For each start, scan [start, next-start) = the object's full extent; the
    ;; last object on a page (no next start before page end) is capped to one
    ;; granule (correct for the common cons; KNOWN LIMITATION — a LARGE object as
    ;; the very last live object on a pinned page would under-scan its tail
    ;; fields.  Harden with per-object sizing if a workload ever needs it; the
    ;; asdf gauntlet is byte-identical with the cap).
    (let ((pg-loop (make-label)) (pg-done (make-label)) (pg-skip (make-label))
          (gobj-loop (make-label)) (gobj-skip (make-label)) (page-done (make-label))
          (gend-loop (make-label)) (gend-next (make-label)) (gend-have (make-label))
          (gend-cap (make-label)) (gword-loop (make-label)) (gword-done (make-label)))
      (emit-mov-reg-reg buf 'rsi 'rbx)           ; rsi = page_base
      (emit-mov-reg-abs buf 'r11 +mcgc-cfg-from-end-addr+)
      (emit-label buf pg-loop)
      (emit-cmp-reg-reg buf 'rsi 'r11)
      (emit-jcc buf :ae pg-done)
      (emit-push buf 'rsi) (emit-push buf 'r11)
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-bytes buf #x48 #x2B #x04 #x25) (emit-u32 buf +mcgc-cfg-page-base-addr+)
      (emit-shr-reg-imm buf 'rax +mcgc-page-shift+)        ; rax = page idx
      (emit-mov-reg-abs buf 'r8 +mcgc-cfg-descriptor-addr+)
      (emit-bytes buf #x41 #xF6 #x04 #x00 #x04)            ; test byte [r8+rax], 4
      (emit-pop buf 'r11) (emit-pop buf 'rsi)
      (emit-jcc buf :e pg-skip)
      (emit-gc-dbg-char buf #x67)          ; 'g' pinned page found in gray scan [DEBUG]
      (emit-mov-reg-reg buf 'rdi 'rsi)                     ; rdi = cursor = page start
      (emit-mov-reg-reg buf 'r9 'rsi)
      (emit-add-reg-imm buf 'r9 +mcgc-page-bytes+)         ; r9 = page end
      (emit-label buf gobj-loop)
      (emit-cmp-reg-reg buf 'rdi 'r9)
      (emit-jcc buf :ae page-done)
      (emit-mov-reg-reg buf 'rax 'rdi)                     ; rax = cursor (validate wants RAX)
      (emit-mcgc-validate-or-jump buf 'rax gobj-skip)      ; not a start -> skip granule
      ;; rdi is an object start.  Find object end r10 = next start (or page end).
      (emit-mov-reg-reg buf 'r10 'rdi)
      (emit-add-reg-imm buf 'r10 16)                       ; r10 = rdi + 1 granule
      (emit-label buf gend-loop)
      (emit-cmp-reg-reg buf 'r10 'r9)
      (emit-jcc buf :ae gend-cap)                          ; reached page end -> cap last object
      (emit-mov-reg-reg buf 'rax 'r10)
      (emit-mcgc-validate-or-jump buf 'rax gend-next)      ; r10 not a start -> keep looking
      (emit-jmp buf gend-have)                             ; r10 is a start -> object ends here
      (emit-label buf gend-next)
      (emit-add-reg-imm buf 'r10 16)
      (emit-jmp buf gend-loop)
      (emit-label buf gend-cap)
      (emit-mov-reg-reg buf 'r10 'rdi)                     ; last object: cap to one granule
      (emit-add-reg-imm buf 'r10 16)                       ;   (skip the stale unallocated tail)
      (emit-label buf gend-have)
      ;; scan words [rdi, r10), advancing rdi (preserved by scan_word)
      (emit-label buf gword-loop)
      (emit-cmp-reg-reg buf 'rdi 'r10)
      (emit-jcc buf :ae gword-done)
      (emit-mov-reg-reg buf 'rax 'rdi)
      (emit-call buf scan-word-label)
      (emit-add-reg-imm buf 'rdi 8)
      (emit-jmp buf gword-loop)
      (emit-label buf gword-done)
      (emit-jmp buf gobj-loop)                             ; rdi = r10 = next region
      (emit-label buf gobj-skip)
      (emit-add-reg-imm buf 'rdi 16)                       ; skip non-start granule
      (emit-jmp buf gobj-loop)
      (emit-label buf page-done)
      (emit-mov-reg-reg buf 'rsi 'rdi)                     ; rsi = page end (rdi reached r9)
      (emit-jmp buf pg-loop)
      (emit-label buf pg-skip)
      (emit-add-reg-imm buf 'rsi +mcgc-page-bytes+)
      (emit-jmp buf pg-loop)
      (emit-label buf pg-done))
    (emit-gc-dbg-char buf #x47)          ; 'G' — gray (pinned) scan done
    (emit-mcgc-count-state-dbg buf 3 #x54)   ; 'T' state-3 before reclaim [DEBUG]

    ;; ================= P2c: segmented Cheney-drain the to-run chain =========
    ;; R10 = scan_ptr, R11 = scan_seg (both preserved by scan_word).  Scan each
    ;; segment [seg[i].start, limit) where limit = seg[i].fill for a non-last
    ;; segment (finalized at the overflow that moved off it) or the live bump
    ;; ptr R13 for the last.  copy_object always appends to the LAST segment and
    ;; the chain grows (seg_count++) on refill, so the scan follows new segments
    ;; as they appear.  Done when scan_seg is the last segment and scan_ptr has
    ;; caught up to R13 with no further growth.
    (emit-bytes buf #x4D #x31 #xDB)             ; xor r11, r11   (scan_seg = 0)
    (emit-mov-reg-abs buf 'rax +mcgc-cfg-seg-arr-addr+)
    (emit-mov-reg-mem buf 'r10 'rax 0)          ; scan_ptr = seg[0].start
    (when *x64-gc-debug*                         ; [DEBUG] 'Z' if scan starts empty
      (emit-cmp-reg-reg buf 'r10 'r13)
      (let ((zok (make-label)))
        (emit-jcc buf :b zok) (emit-gc-dbg-char buf #x5A) (emit-label buf zok)))
    (let ((sc-loop (make-label)) (sc-done (make-label))
          (sc-last (make-label)) (sc-scan (make-label)))
      (emit-label buf sc-loop)
      ;; last_idx = seg_count - 1
      (emit-mov-reg-abs buf 'rax +mcgc-cfg-seg-count-addr+)
      (emit-sub-reg-imm buf 'rax 1)
      (emit-cmp-reg-reg buf 'r11 'rax)
      (emit-jcc buf :e sc-last)
      ;; NON-last segment: limit = seg[scan_seg].fill
      (emit-mov-reg-abs buf 'rdx +mcgc-cfg-seg-arr-addr+)
      (emit-mov-reg-reg buf 'rsi 'r11)
      (emit-shl-reg-imm buf 'rsi 4)             ; scan_seg * 16
      (emit-add-reg-reg buf 'rdx 'rsi)          ; rdx = &seg[scan_seg]
      (emit-mov-reg-mem buf 'rsi 'rdx 8)        ; rsi = seg[scan_seg].fill
      (emit-cmp-reg-reg buf 'r10 'rsi)
      (emit-jcc buf :b sc-scan)                 ; scan_ptr < fill -> scan a word
      ;; finished this segment -> advance scan to the next segment's start
      (emit-add-reg-imm buf 'r11 1)
      (emit-mov-reg-abs buf 'rdx +mcgc-cfg-seg-arr-addr+)
      (emit-mov-reg-reg buf 'rsi 'r11)
      (emit-shl-reg-imm buf 'rsi 4)
      (emit-add-reg-reg buf 'rdx 'rsi)
      (emit-mov-reg-mem buf 'r10 'rdx 0)        ; scan_ptr = seg[scan_seg].start
      (emit-jmp buf sc-loop)
      ;; LAST segment: limit = live bump ptr R13
      (emit-label buf sc-last)
      (emit-cmp-reg-reg buf 'r10 'r13)
      (emit-jcc buf :ae sc-done)                ; caught up -> drain complete
      (emit-label buf sc-scan)
      (emit-bytes buf #x4C #x89 #xD0)           ; mov rax, r10
      (emit-call buf scan-word-label)
      (emit-add-reg-imm buf 'r10 8)
      (emit-jmp buf sc-loop)
      (emit-label buf sc-done))
    (emit-gc-dbg-char buf #x63)          ; 'c' — cheney done

    ;; ============== Ensure the post-GC alloc run has guard headroom ==========
    ;; After the (possibly multi-segment) drain, R13 is the live bump ptr in the
    ;; LAST to-run segment, which becomes the new alloc run.  If a refill chain
    ;; left that segment nearly full (room <= 2*guard), allocation would cross
    ;; R14 = to_end-guard immediately and re-trigger GC forever.  Pop ONE more
    ;; (empty) segment via refill so the alloc run starts fresh with full room.
    ;; (No-op in the common single-segment case: a freshly popped to-run is far
    ;; larger than 2*guard, so have-room is taken.)  refill OOM (no free run)
    ;; leaves R13/to_end as-is — genuine heap exhaustion, nothing more to do.
    (let ((have-room (make-label)))
      (emit-mov-reg-abs buf 'rax +mcgc-cfg-to-end-addr+)
      (emit-sub-reg-reg buf 'rax 'r13)            ; room = to_end - R13
      (emit-cmp-reg-imm buf 'rax (* 2 +mcgc-guard-bytes+))
      (emit-jcc buf :a have-room)                 ; room > 2*guard -> fine
      (emit-mov-abs-imm32 buf +mcgc-cfg-uncap-addr+ 1) ; alloc run wants a LARGE (uncapped) run
      (emit-call buf refill-label)                ; finalize last seg + pop fresh one
      (emit-label buf have-room))

    ;; ================= P3: RECLAIM + rebuild free-list =================
    ;; Descriptor pass over [0, page_count): translate states for next GC.
    ;;   state 1 (live, evacuated) -> 0 (free) + clear page bitmap
    ;;   state 3 (to-run survivors) -> 1 (live)
    ;;   state 5 (live+pinned)      -> 1 (live), keep bitmap
    ;; Cursor RSI = page data addr, R11 = data_end; RAX = page idx.
    (let ((rc-loop (make-label)) (rc-done (make-label))
          (rc-torun (make-label)) (rc-free (make-label))
          (rc-advance (make-label)))
      (emit-mov-reg-abs buf 'rsi +mcgc-cfg-from-start-addr+) ; page_base
      (emit-mov-reg-abs buf 'r11 +mcgc-cfg-from-end-addr+)   ; data_end
      (emit-label buf rc-loop)
      (emit-cmp-reg-reg buf 'rsi 'r11)
      (emit-jcc buf :ae rc-done)
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-bytes buf #x48 #x2B #x04 #x25) (emit-u32 buf +mcgc-cfg-page-base-addr+)
      (emit-shr-reg-imm buf 'rax +mcgc-page-shift+)        ; rax = page idx
      (emit-mov-reg-abs buf 'r8 +mcgc-cfg-descriptor-addr+)
      (emit-bytes buf #x41 #x8A #x14 #x00)                 ; mov dl, [r8+rax]
      ;; pinned? (bit2 set) -> live(1)
      (emit-bytes buf #xF6 #xC2 #x04)                      ; test dl, 4
      (emit-jcc buf :ne rc-torun)                          ; pinned -> set live 1
      ;; to-run (==3)? -> live(1)
      (emit-bytes buf #x80 #xFA #x03)                      ; cmp dl, 3
      (emit-jcc buf :e rc-torun)
      ;; live copyable (==1)? -> free(0) + clear bitmap
      (emit-bytes buf #x80 #xFA #x01)                      ; cmp dl, 1
      (emit-jcc buf :e rc-free)
      ;; free (0) or other -> leave as-is (free)
      (emit-jmp buf rc-advance)
      (emit-label buf rc-free)
      (emit-bytes buf #x41 #xC6 #x04 #x00 #x00)            ; mov byte [r8+rax],0
      (emit-push buf 'rsi) (emit-push buf 'r11)
      (emit-mov-reg-reg buf 'rdx 'rsi)
      (emit-add-reg-imm buf 'rdx +mcgc-page-bytes+)
      (emit-mcgc-clear-bitmap-range buf 'rsi 'rdx)
      (emit-pop buf 'r11) (emit-pop buf 'rsi)
      (emit-jmp buf rc-advance)
      (emit-label buf rc-torun)
      (emit-bytes buf #x41 #xC6 #x04 #x00 #x01)            ; mov byte [r8+rax],1
      (emit-label buf rc-advance)
      (emit-add-reg-imm buf 'rsi +mcgc-page-bytes+)
      (emit-jmp buf rc-loop)
      (emit-label buf rc-done))
    ;; Rebuild the run-free-list from a full descriptor scan, coalescing
    ;; consecutive FREE pages (descriptor==0) into (start_page,n_pages) runs.
    (let ((fl-loop (make-label)) (fl-done (make-label))
          (fl-free (make-label)) (fl-advance (make-label))
          (fl-after-flush (make-label)) (fl-no-run (make-label)))
      (emit-bytes buf #x48 #x31 #xF6)            ; xor rsi, rsi  (page idx 0)
      (emit-mov-reg-abs buf 'r9 +mcgc-cfg-page-count-addr+)
      (emit-bytes buf #x4D #x31 #xD2)            ; xor r10, r10  (entry count 0)
      (emit-mov-reg-imm buf 'r11 #xFFFFFFFFFFFFFFFF) ; r11 = -1 (no current run)
      (emit-mov-reg-abs buf 'rdi +mcgc-cfg-freelist-base-addr+)
      (emit-mov-reg-abs buf 'r8  +mcgc-cfg-descriptor-addr+)
      (emit-label buf fl-loop)
      (emit-cmp-reg-reg buf 'rsi 'r9)
      (emit-jcc buf :ae fl-done)
      (emit-bytes buf #x41 #x8A #x04 #x30)       ; mov al, [r8+rsi]  FIXED (was #x42=REX.X -> wrongly [rax+r14])
      (emit-bytes buf #x84 #xC0)                 ; test al, al
      (emit-jcc buf :e fl-free)
      ;; NON-free page: flush an open run if any
      (emit-bytes buf #x49 #x83 #xFB #xFF)       ; cmp r11, -1
      (emit-jcc buf :e fl-after-flush)
      (emit-bytes buf #x4A #x8D #x04 #xD7)       ; lea rax, [rdi + r10*8]
      (emit-bytes buf #x44 #x89 #x18)            ; mov [rax], r11d
      (emit-mov-reg-reg buf 'rdx 'rsi)
      (emit-sub-reg-reg buf 'rdx 'r11)
      (emit-bytes buf #x89 #x50 #x04)            ; mov [rax+4], edx
      (emit-add-reg-imm buf 'r10 1)
      (emit-mov-reg-imm buf 'r11 #xFFFFFFFFFFFFFFFF)
      (emit-label buf fl-after-flush)
      (emit-jmp buf fl-advance)
      (emit-label buf fl-free)
      (emit-bytes buf #x49 #x83 #xFB #xFF)       ; cmp r11, -1
      (emit-jcc buf :ne fl-advance)
      (emit-mov-reg-reg buf 'r11 'rsi)           ; open run
      (emit-label buf fl-advance)
      (emit-add-reg-imm buf 'rsi 1)
      (emit-jmp buf fl-loop)
      (emit-label buf fl-done)
      (emit-bytes buf #x49 #x83 #xFB #xFF)       ; cmp r11, -1
      (emit-jcc buf :e fl-no-run)
      (emit-bytes buf #x4A #x8D #x04 #xD7)       ; lea rax, [rdi + r10*8]
      (emit-bytes buf #x44 #x89 #x18)            ; mov [rax], r11d
      (emit-mov-reg-reg buf 'rdx 'r9)
      (emit-sub-reg-reg buf 'rdx 'r11)
      (emit-bytes buf #x89 #x50 #x04)            ; mov [rax+4], edx
      (emit-add-reg-imm buf 'r10 1)
      (emit-label buf fl-no-run)
      (emit-mov-abs-reg buf +mcgc-cfg-freelist-count-addr+ 'r10))
    (emit-gc-dbg-char buf #x52)          ; 'R' — reclaim+rebuild done
    (emit-mcgc-count-state-dbg buf 1 #x4B)   ; 'K' state-1 after reclaim [DEBUG]

    ;; ================= New alloc run = the to-run =================
    (emit-mov-reg-abs buf 'rax +mcgc-cfg-to-start-addr+)
    (emit-mov-abs-reg buf +mcgc-cfg-run-start-addr+ 'rax)
    (emit-mov-reg-abs buf 'rdx +mcgc-cfg-to-end-addr+)
    (emit-mov-abs-reg buf +mcgc-cfg-run-end-addr+ 'rdx)
    (emit-bytes buf #x4D #x89 #xEC)             ; mov r12, r13
    (emit-mov-reg-reg buf 'r14 'rdx)            ; r14 = to_end
    (emit-sub-reg-imm buf 'r14 +mcgc-guard-bytes+)
    (when *x64-gc-debug*                         ; [DEBUG] '<' if no room post-GC (r12 >= r14)
      (emit-cmp-reg-reg buf 'r12 'r14)
      (let ((rok (make-label)))
        (emit-jcc buf :b rok) (emit-gc-dbg-char buf #x3C) (emit-label buf rok)))

    (emit-bytes buf #x48 #xFF #x04 #x25) (emit-u32 buf modus.mvm::+gc-count-addr+) ; gc_count++
    (emit-jmp buf restore-label)

    ;; ===========================================================
    ;; SUBROUTINE: scan_word (RAX = addr of word).  from-range RBX..RCX (whole
    ;; region); a target is FORWARDED iff its descriptor==1, else its address is
    ;; kept.  Preserves RBX/RCX/R13/RDI/R10/R11/RBP; clobbers RAX/RSI/RDX/R8.
    ;; ===========================================================
    (emit-label buf scan-word-label)
    (emit-push buf 'rdx)
    (emit-push buf 'rax)
    (let ((sw-not-ptr (make-label)) (sw-done (make-label))
          (sw-is-cons (make-label)) (sw-is-obj (make-label)))
      (emit-mov-reg-mem buf 'rsi 'rax 0)
      (emit-gc-watch-probe buf)
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-and-reg-imm buf 'rax #x0F)
      (emit-cmp-reg-imm buf 'rax 1)
      (emit-jcc buf :e sw-is-cons)
      (emit-cmp-reg-imm buf 'rax 9)
      (emit-jcc buf :e sw-is-obj)
      (emit-jmp buf sw-not-ptr)
      ;; cons
      (emit-label buf sw-is-cons)
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-and-reg-imm buf 'rax -16)
      (emit-cmp-reg-reg buf 'rax 'rbx)
      (emit-jcc buf :b sw-not-ptr)
      (emit-cmp-reg-reg buf 'rax 'rcx)
      (emit-jcc buf :ae sw-not-ptr)
      (emit-gc-dbg-char buf #x44)          ; 'D' cons examined [DEBUG]
      (emit-mcgc-validate-or-jump buf 'rax sw-not-ptr)
      (emit-gc-dbg-char buf #x45)          ; 'E' cons validate passed [DEBUG]
      (emit-mcgc-not-copyable-or-jump buf 'rax sw-not-ptr) ; keep addr if !=1
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-call buf copy-label)
      (emit-pop buf 'rsi)
      (emit-mov-mem-reg buf 'rsi 'rax 0)
      (emit-push buf 'rsi)
      (emit-jmp buf sw-done)
      ;; obj
      (emit-label buf sw-is-obj)
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-and-reg-imm buf 'rax -16)
      (emit-cmp-reg-reg buf 'rax 'rbx)
      (emit-jcc buf :b sw-not-ptr)
      (emit-cmp-reg-reg buf 'rax 'rcx)
      (emit-jcc buf :ae sw-not-ptr)
      (emit-gc-dbg-char buf #x65)          ; 'e' obj examined [DEBUG]
      (emit-mcgc-validate-or-jump buf 'rax sw-not-ptr)
      (emit-gc-dbg-char buf #x46)          ; 'F' obj validate passed [DEBUG]
      (emit-mcgc-not-copyable-or-jump buf 'rax sw-not-ptr)
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-call buf copy-label)
      (emit-pop buf 'rsi)
      (emit-mov-mem-reg buf 'rsi 'rax 0)
      (emit-push buf 'rsi)
      (emit-jmp buf sw-done)
      (emit-label buf sw-not-ptr)
      (emit-label buf sw-done)
      (emit-pop buf 'rax)
      (emit-pop buf 'rdx)
      (emit-ret buf))

    ;; ===========================================================
    ;; SUBROUTINE: copy_object (RAX = tagged from-ptr) -> RAX new tagged ptr.
    ;; The copy DEST is the to-run (R13).  copy_object only ever runs on a
    ;; descriptor==1 source (gated by scan_word).  The to_end bound check uses
    ;; +mcgc-cfg-to-end-addr+ (the to-run end), NOT RCX (which is data_end here),
    ;; so a runaway size is still caught.
    ;; ===========================================================
    (emit-label buf copy-label)
    (emit-gc-dbg-char buf #x43)          ; 'C' copy_object entry [DEBUG]
    (let ((copy-cons (make-label)) (copy-obj (make-label))
          (copy-fwd (make-label)) (copy-bogus (make-label))
          (copy-done (make-label))
          (cons-room (make-label)) (obj-room (make-label)))
      (emit-mov-reg-reg buf 'rdx 'rax)
      (emit-and-reg-imm buf 'rax #x0F)
      (emit-cmp-reg-imm buf 'rax 1)
      (emit-jcc buf :e copy-cons)
      (emit-jmp buf copy-obj)
      ;; cons
      (emit-label buf copy-cons)
      (emit-mov-reg-reg buf 'rsi 'rdx)
      (emit-and-reg-imm buf 'rsi -16)
      (emit-mov-reg-mem buf 'rax 'rsi 0)
      (emit-x64-page-fwd-test buf copy-fwd)
      ;; DEST overflow?  r13+16 > to_end -> refill (pop next to-run segment).
      ;; rsi(source)/rdx(orig tagged source) survive refill; OOM -> bogus.
      (emit-mov-reg-reg buf 'rax 'r13)
      (emit-add-reg-imm buf 'rax 16)
      (emit-mov-reg-abs buf 'r8 +mcgc-cfg-to-end-addr+)
      (emit-cmp-reg-reg buf 'rax 'r8)
      (emit-jcc buf :be cons-room)
      (emit-call buf refill-label)
      (emit-mov-reg-reg buf 'rax 'r13)
      (emit-add-reg-imm buf 'rax 16)
      (emit-mov-reg-abs buf 'r8 +mcgc-cfg-to-end-addr+)
      (emit-cmp-reg-reg buf 'rax 'r8)
      (emit-jcc buf :a copy-bogus)               ; still over after refill = OOM
      (emit-label buf cons-room)
      (emit-mov-reg-mem buf 'rax 'rsi 0)
      (emit-bytes buf #x49 #x89 #x45 #x00)        ; mov [r13], rax
      (emit-mov-reg-mem buf 'rax 'rsi 8)
      (emit-bytes buf #x49 #x89 #x45 #x08)        ; mov [r13+8], rax
      (emit-bytes buf #x4C #x89 #xE8)             ; mov rax, r13
      (emit-or-reg-imm buf 'rax 1)
      (emit-bytes buf #x4C #x89 #xEA)             ; mov rdx, r13
      (emit-or-reg-imm buf 'rdx #x0F)
      (emit-mov-mem-reg buf 'rsi 'rdx 0)
      (emit-mcgc-set-copy-bit buf 'r13)
      (emit-add-reg-imm buf 'r13 16)
      (emit-jmp buf copy-done)
      ;; forwarded
      (emit-label buf copy-fwd)
      (emit-and-reg-imm buf 'rax -16)
      (emit-mov-reg-reg buf 'r8 'rdx)
      (emit-and-reg-imm buf 'r8 #x0F)
      (emit-or-reg-reg buf 'rax 'r8)
      (emit-jmp buf copy-done)
      ;; object
      (emit-label buf copy-obj)
      (emit-mov-reg-reg buf 'rsi 'rdx)
      (emit-and-reg-imm buf 'rsi -16)
      (emit-mov-reg-mem buf 'rax 'rsi 0)
      (emit-x64-page-fwd-test buf copy-fwd)
      (emit-mov-reg-reg buf 'r8 'rax)
      (emit-shr-reg-imm buf 'r8 8)               ; r8 = element count
      ;; Byte-packed u8 vector (subtag #x11): size = align16(16 + N).  RAX
      ;; still holds the header; R9 is free in this (pinning) copy variant
      ;; too.  Purely additive — non-#x11 objects use the word formula.
      (let ((u8-size (make-label))
            (f32-size (make-label))
            (size-done (make-label)))
        (emit-mov-reg-reg buf 'r9 'rax)
        (emit-and-reg-imm buf 'r9 #xFF)
        (emit-cmp-reg-imm buf 'r9 #x11)
        (emit-jcc buf :e u8-size)
        (emit-cmp-reg-imm buf 'r9 #x13)
        (emit-jcc buf :e u8-size)
        (emit-cmp-reg-imm buf 'r9 #x12)
        (emit-jcc buf :e f32-size)
        (emit-cmp-reg-imm buf 'r9 #x15)
        (emit-jcc buf :e f32-size)
        (emit-cmp-reg-imm buf 'r9 #x17)          ; u32 vector: 4 bytes/element
        (emit-jcc buf :e f32-size)
        (emit-add-reg-imm buf 'r8 2)
        (emit-shl-reg-imm buf 'r8 3)
        (emit-add-reg-imm buf 'r8 15)
        (emit-and-reg-imm buf 'r8 -16)
        (emit-jmp buf size-done)
        (emit-label buf f32-size)
        (emit-shl-reg-imm buf 'r8 2)
        (emit-label buf u8-size)
        (emit-add-reg-imm buf 'r8 16)
        (emit-add-reg-imm buf 'r8 15)
        (emit-and-reg-imm buf 'r8 -16)
        (emit-label buf size-done))
      ;; sanity: SOURCE raw + size <= data_end else bogus (corrupt source guard)
      (emit-mov-reg-reg buf 'rax 'rsi)
      (emit-add-reg-reg buf 'rax 'r8)
      (emit-push buf 'rdx)
      (emit-mov-reg-abs buf 'rdx +mcgc-cfg-data-end-addr+)
      (emit-cmp-reg-reg buf 'rax 'rdx)
      (emit-pop buf 'rdx)
      (emit-jcc buf :a copy-bogus)
      ;; PAGE-PAD the destination so a COPIED object never STRADDLES a page
      ;; boundary.  This keeps per-page pinning EXACT: a pinned (kept-in-place)
      ;; object then lives wholly within its own page(s) and cannot "infect" the
      ;; next page.  Without it, bump-allocated survivors cross page boundaries
      ;; constantly, so pinning one object's page transitively keeps the whole
      ;; contiguous run (each boundary-crossing object pins the next page) ->
      ;; over-retention -> to-run exhaustion -> copy_object OOM returns stale
      ;; pointers -> corruption.  That straddle "infection" is the root of the
      ;; layout-sensitive pinning corruption (root-caused 2026-06-18: a 7-slot
      ;; array straddling pages 0x4b/0x4c, head pinned for a page-mate, tail
      ;; reclaimed+reused).  If page(R13) != page(R13+size-1), bump R13 to the next
      ;; page boundary; the gap left behind is harmless — P2c scans the to-run
      ;; word-by-word and scan_word filters non-pointers, and reclaim keeps the
      ;; to-run page.  An object > page_bytes still spans pages, but contiguously
      ;; from a page-aligned start (bounded to that one object, non-infectious).
      ;; Conses (16B / 16-aligned, page bounds 16-aligned) never straddle, so only
      ;; this obj path pads.  RAX scratch; RDI saved/restored.  Done BEFORE the
      ;; to_end check so refill (which resets R13 to a page-aligned segment start)
      ;; composes correctly.
      (emit-push buf 'rdi)
      (emit-mov-reg-reg buf 'rax 'r13)
      (emit-bytes buf #x48 #x2B #x04 #x25) (emit-u32 buf +mcgc-cfg-page-base-addr+) ; sub rax,[page_base]
      (emit-shr-reg-imm buf 'rax +mcgc-page-shift+)        ; rax = page(R13)
      (emit-mov-reg-reg buf 'rdi 'r13)
      (emit-add-reg-reg buf 'rdi 'r8)
      (emit-sub-reg-imm buf 'rdi 1)
      (emit-bytes buf #x48 #x2B #x3C #x25) (emit-u32 buf +mcgc-cfg-page-base-addr+) ; sub rdi,[page_base]
      (emit-shr-reg-imm buf 'rdi +mcgc-page-shift+)        ; rdi = page(R13+size-1)
      (emit-cmp-reg-reg buf 'rax 'rdi)
      (let ((no-pad (make-label)))
        (emit-jcc buf :e no-pad)                           ; same page -> no padding
        (emit-add-reg-imm buf 'rax 1)
        (emit-shl-reg-imm buf 'rax +mcgc-page-shift+)
        (emit-bytes buf #x48 #x03 #x04 #x25) (emit-u32 buf +mcgc-cfg-page-base-addr+) ; add rax,[page_base]
        (emit-mov-reg-reg buf 'r13 'rax)                   ; R13 = next page boundary
        (emit-label buf no-pad))
      (emit-pop buf 'rdi)
      ;; DEST overflow?  r13+size > to_end  <=>  r13 > to_end-size  -> refill.
      ;; ONLY RAX is free here: rsi(source)/r8(size)/rdx(orig tagged source) are
      ;; live, and RCX must stay = from_end (scan_word's range bound, which
      ;; copy_object is contracted to preserve — do NOT clobber it).
      (emit-mov-reg-abs buf 'rax +mcgc-cfg-to-end-addr+)
      (emit-sub-reg-reg buf 'rax 'r8)            ; rax = to_end - size
      (emit-cmp-reg-reg buf 'r13 'rax)
      (emit-jcc buf :be obj-room)                ; r13 <= to_end-size -> room
      (emit-call buf refill-label)
      (emit-mov-reg-abs buf 'rax +mcgc-cfg-to-end-addr+)
      (emit-sub-reg-reg buf 'rax 'r8)
      (emit-cmp-reg-reg buf 'r13 'rax)
      (emit-jcc buf :a copy-bogus)               ; still over after refill = OOM
      (emit-label buf obj-room)
      (emit-push buf 'rdi)
      (emit-push buf 'rcx)
      (emit-push buf 'r13)
      (emit-mcgc-set-copy-bit buf 'r13)
      (emit-bytes buf #x4C #x89 #xEF)             ; mov rdi, r13
      (emit-mov-reg-reg buf 'rcx 'r8)
      (emit-shr-reg-imm buf 'rcx 3)
      (emit-bytes buf #xF3 #x48 #xA5)             ; rep movsq
      (emit-bytes buf #x49 #x89 #xFD)             ; mov r13, rdi
      (emit-pop buf 'rax)                          ; rax = old r13 (dest start)
      (emit-or-reg-imm buf 'rax 9)
      (emit-mov-reg-reg buf 'rsi 'rdx)
      (emit-and-reg-imm buf 'rsi -16)
      (emit-mov-reg-reg buf 'rdx 'rax)
      (emit-and-reg-imm buf 'rdx -16)
      (emit-or-reg-imm buf 'rdx #x0F)
      (emit-mov-mem-reg buf 'rsi 'rdx 0)
      (emit-pop buf 'rcx)
      (emit-pop buf 'rdi)
      (emit-jmp buf copy-done)
      ;; bogus
      (emit-label buf copy-bogus)
      (emit-mov-reg-reg buf 'rax 'rdx)
      (emit-label buf copy-done)
      (emit-ret buf))

    ;; ===========================================================
    ;; SUBROUTINE: refill — the current (last) to-run segment is full.  Finalize
    ;; its fill point (= R13) and establish the NEXT segment (pop another free
    ;; run).  Called from copy_object; preserves all regs except R13 (which
    ;; establish-segment resets to the new segment's bump start).  On true OOM
    ;; (no free run) establish sets the OOM flag and leaves R13/to_end unchanged,
    ;; so copy_object's post-refill recheck routes the object to copy-bogus.
    ;; ===========================================================
    (emit-label buf refill-label)
    (emit-gc-dbg-char buf #x21)          ; '!' — refill entry [DEBUG]
    (emit-push buf 'rax) (emit-push buf 'rcx) (emit-push buf 'rdx)
    ;; seg[seg_count-1].fill = R13
    (emit-mov-reg-abs buf 'rax +mcgc-cfg-seg-arr-addr+)
    (emit-mov-reg-abs buf 'rcx +mcgc-cfg-seg-count-addr+)
    (emit-sub-reg-imm buf 'rcx 1)
    (emit-shl-reg-imm buf 'rcx 4)               ; (seg_count-1)*16
    (emit-add-reg-reg buf 'rax 'rcx)            ; rax = &seg[seg_count-1]
    (emit-bytes buf #x4C #x89 #x68 #x08)        ; mov [rax+8], r13   (.fill = R13)
    (emit-pop buf 'rdx) (emit-pop buf 'rcx) (emit-pop buf 'rax)
    (emit-call buf establish-label)
    (emit-ret buf)

    ;; ===========================================================
    ;; SUBROUTINE: establish-segment — pop the LARGEST free run, mark its pages
    ;; descriptor=3, append it as the next to-run segment (seg[seg_count].start),
    ;; and set to_start/to_end/R13 to it.  Preserves all regs except R13.  When
    ;; *mcgc-torun-cap-pages* > 0 (test knob) each segment is capped to that many
    ;; pages with the remainder put back on the free-list, so the refill path is
    ;; exercised on ordinary workloads.  No free run (or seg[] full) -> OOM flag.
    ;; ===========================================================
    (emit-label buf establish-label)
    (emit-push buf 'rax) (emit-push buf 'rcx) (emit-push buf 'rdx)
    (emit-push buf 'rsi) (emit-push buf 'rdi) (emit-push buf 'r8)
    (emit-push buf 'r9)  (emit-push buf 'r10) (emit-push buf 'r11)
    (let ((es-oom (make-label)) (es-done (make-label))
          (es-mxloop (make-label)) (es-mxnext (make-label)) (es-mxdone (make-label))
          (es-takeall (make-label)) (es-havetake (make-label))
          (cap *mcgc-torun-cap-pages*))
      ;; seg[] full?  seg_count >= MAX_SEG -> OOM
      (emit-mov-reg-abs buf 'rax +mcgc-cfg-seg-count-addr+)
      (emit-cmp-reg-imm buf 'rax +mcgc-max-segments+)
      (emit-jcc buf :ae es-oom)
      ;; find largest free run: r10=count, rdi=base, rsi=best_idx, r11=best_n, rcx=i
      (emit-mov-reg-abs buf 'r10 +mcgc-cfg-freelist-count-addr+)
      (emit-bytes buf #x4D #x85 #xD2)            ; test r10, r10
      (emit-jcc buf :e es-oom)
      (emit-mov-reg-abs buf 'rdi +mcgc-cfg-freelist-base-addr+)
      (emit-bytes buf #x48 #x31 #xF6)            ; xor rsi, rsi   (best_idx)
      (emit-bytes buf #x4D #x31 #xDB)            ; xor r11, r11   (best_n)
      (emit-bytes buf #x48 #x31 #xC9)            ; xor rcx, rcx   (i)
      (emit-label buf es-mxloop)
      (emit-cmp-reg-reg buf 'rcx 'r10) (emit-jcc buf :ae es-mxdone)
      (emit-bytes buf #x44 #x8B #x44 #xCF #x04)  ; mov r8d, [rdi+rcx*8+4]  (n_pages[i])
      (emit-bytes buf #x45 #x39 #xD8)            ; cmp r8d, r11d
      (emit-jcc buf :be es-mxnext)
      (emit-bytes buf #x45 #x89 #xC3)            ; mov r11d, r8d   (best_n)
      (emit-mov-reg-reg buf 'rsi 'rcx)           ; best_idx = i
      (emit-label buf es-mxnext)
      (emit-add-reg-imm buf 'rcx 1) (emit-jmp buf es-mxloop)
      (emit-label buf es-mxdone)
      ;; rdx = &entry = base + best_idx*8 ; eax = start_page ; r11 = best_n ; r9 = take
      (emit-bytes buf #x48 #x8D #x14 #xF7)       ; lea rdx, [rdi + rsi*8]
      (emit-bytes buf #x8B #x02)                 ; mov eax, [rdx]   (start_page)
      (when (> cap 0)
        ;; one-shot uncap (ensure-room alloc segment wants a LARGE run): if the
        ;; uncap flag is set, clear it and full-take regardless of cap.
        (emit-mov-reg-abs buf 'r9 +mcgc-cfg-uncap-addr+)
        (emit-bytes buf #x4D #x85 #xC9)                      ; test r9, r9
        (let ((do-cap (make-label)))
          (emit-jcc buf :e do-cap)
          (emit-mov-abs-imm32 buf +mcgc-cfg-uncap-addr+ 0)   ; clear one-shot
          (emit-jmp buf es-takeall)
          (emit-label buf do-cap))
        ;; best_n <= cap -> full take ; else take=cap and shrink entry in place
        (emit-bytes buf #x41 #x81 #xFB) (emit-u32 buf cap)   ; cmp r11d, cap
        (emit-jcc buf :be es-takeall)
        (emit-mov-reg-imm buf 'r9 cap)                       ; take = cap
        (emit-bytes buf #x81 #x02) (emit-u32 buf cap)        ; add dword [rdx], cap   (start_page += cap)
        (emit-bytes buf #x81 #x6A #x04) (emit-u32 buf cap)   ; sub dword [rdx+4], cap (n_pages -= cap)
        (emit-jmp buf es-havetake))
      ;; full-take: take = best_n ; swap-remove entry with the last
      (emit-label buf es-takeall)
      (emit-bytes buf #x45 #x89 #xD9)            ; mov r9d, r11d   (take = best_n)
      (emit-sub-reg-imm buf 'r10 1)              ; r10 = last_idx
      (emit-bytes buf #x4E #x8B #x04 #xD7)       ; mov r8, [rdi + r10*8]  (last entry)
      (emit-bytes buf #x4C #x89 #x02)            ; mov [rdx], r8          (overwrite best)
      (emit-mov-abs-reg buf +mcgc-cfg-freelist-count-addr+ 'r10)
      (emit-label buf es-havetake)
      ;; start_addr = page_base + start_page<<12   (eax = start_page)
      (emit-shl-reg-imm buf 'rax +mcgc-page-shift+)
      (emit-bytes buf #x48 #x03 #x04 #x25) (emit-u32 buf +mcgc-cfg-page-base-addr+) ; add rax,[page_base]
      (emit-mov-abs-reg buf +mcgc-cfg-to-start-addr+ 'rax)
      ;; end_addr = start_addr + take<<12   (r9 = take)
      (emit-mov-reg-reg buf 'rdx 'r9)
      (emit-shl-reg-imm buf 'rdx +mcgc-page-shift+)
      (emit-add-reg-reg buf 'rdx 'rax)           ; rdx = end_addr
      (emit-mov-abs-reg buf +mcgc-cfg-to-end-addr+ 'rdx)
      ;; mark descriptor [start,end)=3  (fill clobbers rax/rcx/rdi; args rsi=start, rdx=end)
      (emit-mov-reg-reg buf 'rsi 'rax)           ; rsi = start
      (emit-mcgc-fill-descriptor-range buf 'rsi 'rdx 3 'r8)
      ;; append segment: idx = seg_count ; seg[idx].start = to_start ; seg_count = idx+1
      (emit-mov-reg-abs buf 'rax +mcgc-cfg-seg-arr-addr+)
      (emit-mov-reg-abs buf 'rcx +mcgc-cfg-seg-count-addr+)
      (emit-mov-reg-reg buf 'rdx 'rcx)
      (emit-shl-reg-imm buf 'rdx 4)              ; idx*16
      (emit-add-reg-reg buf 'rax 'rdx)           ; rax = &seg[idx]
      (emit-mov-reg-abs buf 'rdx +mcgc-cfg-to-start-addr+)
      (emit-mov-mem-reg buf 'rax 'rdx 0)         ; seg[idx].start = to_start
      (emit-add-reg-imm buf 'rcx 1)
      (emit-mov-abs-reg buf +mcgc-cfg-seg-count-addr+ 'rcx)
      ;; R13 = to_start  (bump ptr for the new segment)
      (emit-mov-reg-abs buf 'r13 +mcgc-cfg-to-start-addr+)
      (emit-jmp buf es-done)
      (emit-label buf es-oom)
      (emit-mov-abs-imm32 buf +mcgc-cfg-oom-addr+ 1)
      (emit-gc-dbg-char buf #x58)          ; 'X' — refill OOM (no free run / seg[] full)
      (emit-label buf es-done))
    (emit-pop buf 'r11) (emit-pop buf 'r10) (emit-pop buf 'r9)
    (emit-pop buf 'r8)  (emit-pop buf 'rdi) (emit-pop buf 'rsi)
    (emit-pop buf 'rdx) (emit-pop buf 'rcx) (emit-pop buf 'rax)
    (emit-ret buf)

    ;; ---- Restore ----
    (emit-label buf restore-label)
    (emit-mov-reg-reg buf 'rsp 'rbp)
    (emit-pop buf 'rbp) (emit-pop buf 'r13) (emit-pop buf 'r11)
    (emit-pop buf 'r10) (emit-pop buf 'rdx) (emit-pop buf 'rcx)
    (emit-pop buf 'rbx) (emit-pop buf 'r9)  (emit-pop buf 'r8)
    (emit-pop buf 'rdi) (emit-pop buf 'rsi) (emit-pop buf 'rax)
    (emit-gc-dbg-char buf #x7D)          ; '}' — page-GC exit
    (emit-ret buf)))
(defun translate-mvm-to-x64 (bytecode function-table)
  "Translate MVM bytecode to x86-64 native code.
   BYTECODE is a vector of (unsigned-byte 8) containing MVM instructions.
   FUNCTION-TABLE is a list of (name offset length) entries describing
   the functions within the bytecode.
   Returns a code-buffer with the native code.

   Side effect: populates *x64-li-const-patches* with a list of
   (native-byte-offset . pool-index) pairs that the image-assembly
   stage uses to patch placeholder MOVABS immediates with real
   tagged constant-pool addresses."
  ;; Reset the patch list for this translation.
  (setf *x64-li-const-patches* nil)
  ;; WS5 #223: reset the constant-vector high-water index (the JIT path records
  ;; here instead of pushing a byte patch site).
  (setf *x64-li-constvec-max* -1)
  ;; #278: reset the current-function name so a translation whose function
  ;; table lacks a thunk cannot inherit a stale "in the thunk" answer.
  (setf *x64-cur-fn-name* nil)
  ;; WS4 STAGE 3: reset the out-of-module CALL relocation list.
  (setf *x64-call-relocs* nil)
  (setf *x64-call-reloc-nargs* nil)
  (setf *x64-last-set-nargs* nil)
  ;; WS4 (Class 2): reset the out-of-module FN-ADDR relocation list.
  (setf *x64-fn-addr-relocs* nil)
  (let* ((buf (let ((b (if *x64-jit-mode*
                           ;; a page of the run-time JIT's: most are a few hundred bytes, and
                           ;; the default buffer is 64 KB to clear for each
                           (make-code-buffer
                            :bytes (make-array (+ 2048 (* 4 (length bytecode)))
                                               :element-type '(unsigned-byte 8)))
                           (make-code-buffer)))
                    ;; Pre-size to ~3x the bytecode (native is a few x the
                    ;; bytecode) so the main output buffer never grow-copies —
                    ;; keeps large images (ANSI gate, self-compile) alloc-neutral
                    ;; despite the small 1MB code-buffer default.
                    ;; (3x: the CLI's 14 MB of bytecode is 30 MB native; 6x
                    ;; held 85 MB for it through the whole translation)
                    (est (* 3 (length bytecode))))
                (when (> est (length (code-buffer-bytes b)))
                  (setf (code-buffer-bytes b)
                        (make-array est :element-type '(unsigned-byte 8))))
                b))
         (n-functions (length function-table))
         ;; Create native labels for each function
         (fn-labels (make-array n-functions))
         (fn-map (make-hash-table :test 'equal))
         ;; Map bytecode-offset → native label for CALL resolution
         (fn-offset-to-label (make-hash-table :test 'eql))
         ;; ... and → the function OBJECT's label, past the call pad
         (call-pad (and (not *x64-no-call-pad*) (not *x64-jit-mode*)))
         (fn-offset-to-entry (when call-pad (make-hash-table :test 'eql)))
         (fn-entry-labels (when call-pad (make-array n-functions)))
         ;; GC trampoline label (pre-allocated so all translate-states can use it)
         (gc-trampoline-label (when *x64-gc-enabled* (make-label)))
         ;; the sized checks' heap-exhausted routine: hosted, a message on stderr and exit; bare
         ;; metal, a call to the image's %HEAP-EXHAUSTED (an ERROR the caller can handle), when
         ;; the image has one -- without it, as before, no routine and no re-test
         (bare-exhausted (and *x64-gc-enabled* (not *x64-linux-mode*)
                              (%x64-bare-exhausted-target function-table)))
         (exhausted-label (when (and *x64-gc-enabled* (or *x64-linux-mode* bare-exhausted))
                            (make-label)))
         ;; MCGC stage-4 page-collector trampoline label (only when pinning on).
         ;; Stashed in *mcgc-page-gc-label* so gc-check / ensure-room sites can
         ;; reach it during instruction translation below.
         (page-gc-label (when (mcgc-pinning-on-p) (make-label)))
         ;; Shared cons-kind-bit setter label (only when the kind bitmap is
         ;; emitted).  Created here so cons alloc sites can forward-CALL it;
         ;; body emitted after the functions.
         (cons-bit-label (when (mcgc-kind-bitmap-on-p) (make-label)))
         ;; Handler-stack helpers (push/pop the per-fork stack at #x10000400)
         (handler-push-lbl (make-label))
         (handler-pop-lbl  (make-label))
         ;; BARE-METAL safepoint-deadline stub (YIELD sites call it; the
         ;; PIT ISR only sets the pending flag).  NIL on Linux → YIELD
         ;; stays a NOP and the Linux image is byte-identical.
         (yield-longjmp-lbl (unless *x64-linux-mode* (make-label)))
         (park-lbl (when (x64-stw-p) (make-label)))
         (safepoint-lbl (when (and *x64-stw*
                                   (or page-gc-label gc-trampoline-label))
                          (make-label)))
         (ssg-lbl (when (x64-ssg-p) (make-label)))
         (card-lbl (when (x64-gen-gc-p) (make-label)))
         (card-range-lbl (when (x64-gen-gc-p) (make-label)))
         ;; Find %GC-COLLECT function in the table (if present)
         (gc-collect-entry (when *x64-gc-enabled*
                             (find "%GC-COLLECT" function-table
                                   :key #'first :test #'string-equal))))
    ;; Publish the page-GC label so gc-check / ensure-room emit calls to it.
    (setf *mcgc-page-gc-label* page-gc-label)
    ;; Publish the cons-kind-bit setter label so cons alloc sites CALL it.
    (setf *mcgc-cons-bit-label* cons-bit-label)
    ;; Allocate a label for each function
    (loop for i from 0 below n-functions
          for entry in function-table
          for name = (first entry)
          for offset = (second entry)
          do (let ((label (make-label))
                   (entry (if call-pad (make-label) nil)))
               (setf (aref fn-labels i) label)
               (setf (gethash name fn-map) (or entry label))
               (setf (gethash offset fn-offset-to-label) label)
               (when call-pad
                 (setf (aref fn-entry-labels i) entry)
                 (setf (gethash offset fn-offset-to-entry) entry))))
    (setf *x64-genmul-label*
          (loop for entry in function-table
                when (string-equal (first entry) "GENERIC-MULTIPLY")
                  return (gethash (second entry) fn-offset-to-label)))
    (setf *x64-genadd-label*
          (loop for entry in function-table
                when (string-equal (first entry) "GENERIC-ADD")
                  return (gethash (second entry) fn-offset-to-label)))
    (setf *x64-gensub-label*
          (loop for entry in function-table
                when (string-equal (first entry) "GENERIC-SUBTRACT")
                  return (gethash (second entry) fn-offset-to-label)))
    ;; Find the label for %gc-collect
    (let ((gc-collect-label (when gc-collect-entry
                              (gethash (second gc-collect-entry)
                                       fn-offset-to-label))))
      ;; Translate each function
      (loop for i from 0 below n-functions
            for entry in function-table
            for name = (first entry)
            for offset = (second entry)
            for length = (third entry)
            do
               ;; #278: publish the current function's name for the
               ;; +op-li-const+ thunk-only constant-vector scope check.
               (setf *x64-cur-fn-name* name)
               (let* ((fn-label (aref fn-labels i))
                      (state (make-translate-state
                              :buf buf
                              :mvm-bytes bytecode
                              :mvm-length length
                              :mvm-offset offset
                              :function-table fn-offset-to-label
                              :entry-table fn-offset-to-entry
                              :gc-label gc-trampoline-label
                              :exhausted-label exhausted-label
                              :handler-push-label handler-push-lbl
                              :handler-pop-label handler-pop-lbl
                              :yield-longjmp-label yield-longjmp-lbl
                              :park-label park-lbl
                              :safepoint-label safepoint-lbl
                              :ssg-label ssg-lbl
                              :card-label (and card-lbl (not (x64-barrier-exempt-fn-p name))
                                               card-lbl)
                              :card-range-label (and card-lbl (not (x64-barrier-exempt-fn-p name))
                                                     card-range-lbl))))
                 ;; Align THIS function's entry.  The tail alignment below only
                 ;; aligns SUBSEQUENT functions; without a head alignment the
                 ;; FIRST emitted function starts at whatever code-position the
                 ;; buffer holds (code-pos 0) → runtime low-nibble != 0 → the
                 ;; OR-3 closure-pointer tag breaks for any closure that happens
                 ;; to be emitted first (the modus3 self-reproduction blocker: a
                 ;; nested lambda/labels closure lands first and its local
                 ;; funcall jumps mid-instruction → SEGV).  Idempotent: emits 0
                 ;; NOPs when the position is already aligned, so it is
                 ;; byte-neutral for every function the tail alignment already
                 ;; positioned — including the entire host/ANSI build.
                 (loop
                   (let* ((p (code-buffer-position buf))
                          (n (logand (+ *x64-native-code-offset* p) #xF)))
                     (if (zerop n) (return) (emit-nop buf))))
                 ;; Emit function label
                 (handler-case (emit-label buf fn-label)
                   (error (c) (error "SETUP-emit-label fn ~D '~A' pos ~D: ~A" i name (code-buffer-position buf) c)))
                 ;; THE CALL PAD.  CALL/JMP land on FN-LABEL; the function
                 ;; OBJECT (fn-map, LI-FUNC) is the entry label 16 bytes on,
                 ;; past two inert 8-byte NOPs.  Redefining an image function
                 ;; at run time rewrites only these 16 bytes, into a jump to
                 ;; NAME's late-binding stub (%KERNEL-REDIRECT, mvm-eval), so
                 ;; every direct caller sees the new definition while a caller
                 ;; holding the OLD object still runs the old code.  The NOPs'
                 ;; disp32 spells KPAD so the patcher can tell a pad from
                 ;; alignment padding (single-byte 90s).
                 ;; The second NOP's disp32 is "KR<n>D" instead when callers
                 ;; may pre-pack this function's &rest list after N required
                 ;; arguments (modus.mvm::*fn-prepack-req*).
                 (when call-pad
                   (let ((pre (and modus.mvm::*fn-prepack-req*
                                   (gethash offset modus.mvm::*fn-prepack-req*))))
                     (dolist (b '(#x0F #x1F #x84 #x00 #x4B #x50 #x41 #x44))
                       (emit-byte buf b))
                     (dolist (b (if (and pre (< pre 256))
                                    (list #x0F #x1F #x84 #x00 #x4B #x52 pre #x44)
                                    '(#x0F #x1F #x84 #x00 #x4B #x50 #x41 #x44)))
                       (emit-byte buf b)))
                   (emit-label buf (aref fn-entry-labels i)))
                 ;; Emit prologue (zeroing its frame under *X64-ZERO-FRAMES* only
                 ;; when the function can be live across a collection)
                 (when *x64-zero-frames*
                   (setq *x64-frame-may-gc* (x64-fn-may-gc-p bytecode offset length)))
                 (handler-case (emit-function-prologue
                                buf (if (zerop length)
                                        +frame-legacy-slots+
                                        (function-frame-slots bytecode offset)))
                   (error (c) (error "SETUP-prologue fn ~D '~A' pos ~D: ~A" i name (code-buffer-position buf) c)))
                 ;; If length=0 (orphaned stub with no bytecode), emit an immediate
                 ;; epilogue+ret so we don't fall through into the next function.
                 (when (zerop length)
                   (emit-function-epilogue buf))
                 ;; Pre-scan branch targets
                 (handler-case (scan-branch-targets state)
                   (error (c)
                     (setq *jit-xlate-err-info*
                           (list :phase :scan-branch :fn i :name name
                                 :pos (code-buffer-position buf)))
                     (error "SETUP-scan fn ~D '~A' pos ~D: ~A" i name (code-buffer-position buf) c)))
                 ;; Translate instructions
                 ;; (one handler for the function, not one for each instruction)
                 (let ((pos offset)
                       (limit (+ offset length))
                       (opcode nil) (operands nil) (new-pos nil))
                   (handler-case
                   (loop while (< pos limit)
                         do (progn
                              ;; Emit label if branch target
                              (let ((label (%label-at state pos)))
                                (when label
                                  (%x64-forget-facts state)
                                  (emit-label buf label)))
                              ;; Decode and translate
                              (multiple-value-setq (opcode operands new-pos)
                                (decode-instruction-mv bytecode pos))
                              (translate-instruction state opcode operands new-pos)
                              (%x64-note-fact state opcode operands)
                              (setf pos new-pos)))
                     (error (c)
                       (setq *jit-xlate-err-info*
                             (list :name name :mvm-pos pos
                                   :opcode opcode :operands operands))
                       (error "~A (fn ~D '~A' mvm-pos ~D opcode ~D operands ~S)"
                              c i name pos opcode operands))))
                 ;; Function entry alignment.  Functions are tagged
                 ;; with +tag-function+ (= 3) at LI-FUNC time
                 ;; (mvm-fn-addr emits LEA + OR-3).  For the OR-3 to
                 ;; produce a clean tag we need the raw function
                 ;; address's low nibble to be 0 — otherwise the OR
                 ;; merges with stray low bits and the CALL-IND
                 ;; tag-strip (sub 3) lands inside the function body
                 ;; instead of at its entry.
                 (loop
                   (let* ((p (code-buffer-position buf))
                          (n (logand (+ *x64-native-code-offset* p) #xF)))
                     (if (zerop n)
                         (return)
                         (emit-nop buf))))))

      (setq *x64-stubs-offset* (code-buffer-position buf))
      ;; Emit GC trampoline (after all functions, before fixup)
      ;; WS5 JIT FIX: a runtime-JIT'd single-form module has NO %GC-COLLECT
      ;; function in its function-table, so gc-collect-label is NIL and the
      ;; trampoline was SKIPPED — yet every allocating form still emits a
      ;; `call gc-trampoline-label` in its gc-check (op-gc-check uses
      ;; state's :gc-label = gc-trampoline-label whenever *x64-gc-enabled*).
      ;; Those calls then had an UNRESOLVED target (label-position NIL), which
      ;; fixup-labels SILENTLY SKIPS, leaving a placeholder rel32 — so any
      ;; JIT'd alloc form whose gc-check fires (R12>=R14) CALLs into garbage
      ;; → SIGSEGV (masked by the mvm-eval seam's handler-case as a fallback,
      ;; hence native%≈0 under heap pressure).  emit-gc-trampoline is fully
      ;; self-contained (it IGNORES gc-collect-label — see its lambda list;
      ;; it reads the global Cheney metadata at fixed heap-base offsets), so
      ;; in JIT mode we emit it whenever gc-trampoline-label exists, even with
      ;; no gc-collect-label.  Gated on *x64-jit-mode* so the ANSI/generic/
      ;; bare-metal image builds (jit-mode NIL) stay byte-identical.
      (setq *x64-last-gc-tramp-label* nil)
      (cond
        ((and *x64-jit-mode* gc-trampoline-label (integerp *x64-jit-shared-gc-tramp*))
         ;; The collector is position-independent (absolute metadata
         ;; addresses, its own labels only); reach the shared copy.
         (emit-label buf gc-trampoline-label)
         (emit-bytes buf #xFF #x25 0 0 0 0)          ; jmp qword [rip+0]
         (emit-u64 buf *x64-jit-shared-gc-tramp*))
        ((or (and gc-trampoline-label gc-collect-label)
             (and *x64-jit-mode* gc-trampoline-label))
         (emit-gc-trampoline buf gc-trampoline-label gc-collect-label)
         (setq *x64-last-gc-tramp-label* gc-trampoline-label)
         (unless *x64-jit-mode*
           (format *error-output* "~&  GC trampoline emitted, %GC-COLLECT wired~%"))))
      ;; HEAP EXHAUSTED: the sized checks' routine (translate-state-exhausted-label).
      (when exhausted-label
        (emit-label buf exhausted-label)
        (emit-x64-raise-limit buf)
        (if *x64-linux-mode*
            (emit-fatal-message buf (format nil "~%Modus: heap exhausted -- an allocation does not fit after a full collection (raise --dynamic-space-size)~%")
                                137)
            ;; BARE METAL: signal it.  The routine never returns (the handler that takes the
            ;; error unwinds by longjmp), so the stack is only aligned, not kept.
            (let ((target (if (eq (car bare-exhausted) :offset)
                              (gethash (cdr bare-exhausted) fn-offset-to-label)
                              nil)))
              (emit-bytes buf #x48 #x83 #xE4 #xF0)              ; and rsp, -16
              (emit-tls-prefix buf)                              ; nargs is per-thread
              (emit-bytes buf #xC7 #x04 #x25 #x50 #x01 #x00 #x10 #x00 #x00 #x00 #x00) ; [nargs]=0
              (if target
                  (emit-call buf target)
                  (progn (emit-mov-reg-imm buf 'rax (cdr bare-exhausted))
                         (emit-call-reg buf 'rax)))
              (emit-bytes buf #x0F #x0B))))                      ; ud2: it did return
      ;; Emit the shared cons-kind-bit setter (CALLed from cons alloc sites).
      (when cons-bit-label
        (emit-mcgc-cons-bit-subroutine buf cons-bit-label))
      ;; Emit the MCGC stage-4 page collector (only when pinning is enabled;
      ;; flag-off layout is byte-identical since this is skipped entirely).
      (when page-gc-label
        (emit-page-gc-trampoline buf page-gc-label)
        (format *error-output* "~&  MCGC page-GC trampoline emitted (pinning build)~%"))
      ;; Emit handler-stack helpers (push/pop) used by SETJMP/CLEAR-HANDLER
      ;; traps to support nested handler-cases without clobbering the
      ;; parent's setjmp frame.
      (emit-handler-helpers buf handler-push-lbl handler-pop-lbl)
      ;; BARE-METAL: safepoint-deadline stub (see emit-yield-longjmp-stub).
      (when yield-longjmp-lbl
        (emit-yield-longjmp-stub buf yield-longjmp-lbl handler-pop-lbl))
      ;; HOSTED THREADED: the stop-the-world park stub (see emit-park-stub).
      (when park-lbl
        (emit-park-stub buf park-lbl))
      (when safepoint-lbl
        (emit-x64-stw-safepoint-sub buf safepoint-lbl
                                    (or page-gc-label gc-trampoline-label)))
      (when ssg-lbl
        (emit-shared-store-guard-sub buf ssg-lbl))
      (when card-lbl
        (emit-x64-card-range-sub buf card-range-lbl)))

    ;; Resolve all label fixups
    (fixup-labels buf)
    ;; Return result
    (values buf fn-map)))

;;; ============================================================
;;; Target Descriptor Installation
;;; ============================================================

(defun install-x64-translator ()
  "Install the x86-64 translator into the target descriptor.
   Sets translate-fn, emit-prologue, and emit-epilogue on *target-x86-64*."
  (setf (target-translate-fn modus.mvm:*target-x86-64*)
        #'translate-mvm-to-x64)
  (setf (target-emit-prologue modus.mvm:*target-x86-64*)
        #'emit-function-prologue)
  (setf (target-emit-epilogue modus.mvm:*target-x86-64*)
        #'emit-function-epilogue)
  modus.mvm:*target-x86-64*)

(defun translate-single-instruction (opcode operands target buf)
  "Translate one MVM instruction to native code.
   Conforms to the target translate-fn signature:
   (opcode operands target buf) → native code in buf."
  (declare (ignore target))
  (let ((state (make-translate-state :buf buf)))
    ;; mvm-next-pos is not meaningful for a single instruction
    ;; (branches will need fixup at a higher level)
    (translate-instruction state opcode operands 0)))

;;; ============================================================
;;; Utilities
;;; ============================================================

(defun translated-code-bytes (buf)
  "Return the native code bytes from a code-buffer as a simple vector."
  (let* ((bytes (code-buffer-bytes buf))
         (len (code-buffer-position buf))
         (result (make-array len)))
    (dotimes (i len result)
      (setf (aref result i) (aref bytes i)))))

(defun disassemble-native (buf &key (start 0) (end nil))
  "Print a hex dump of the native code in BUF for debugging."
  (let* ((bytes (code-buffer-bytes buf))
         (limit (or end (code-buffer-position buf))))
    (loop for pos from start below limit
          do (when (zerop (mod (- pos start) 16))
               (when (> pos start) (terpri))
               (format t "  ~4,'0X: " pos))
             (format t "~2,'0X " (aref bytes pos)))
    (terpri)))

(defun translation-statistics (bytecode-length native-buf)
  "Return statistics about the translation.
   Values: native-length, expansion-ratio."
  (let ((native-length (code-buffer-position native-buf)))
    (values native-length
            (if (zerop bytecode-length)
                0.0
                (float (/ native-length bytecode-length))))))
