;;;; build-generic-cli.lisp — the canonical HOSTED Modus image (`./modus').
;;;;
;;;; A native ELF you run as an ordinary Linux process; it drops into Modus's
;;;; own self-hosted CL REPL on stdin (eval = mvm-eval = compile -> MVM bytecode ->
;;;; interpret) and parses SBCL-style toplevel flags.
;;;;
;;;;   sbcl --dynamic-space-size 4096 --script mvm/build-generic-cli.lisp # → ./modus
;;;;   ./modus
;;;;   > (load "modus-quicklisp/setup.lisp")   ; the "install quicklisp" step
;;;;   > (ql:quickload :sha1)                  ; loads systems/sha1.tar (offline)
;;;;   > (sha1:sha1-hex "abc")                 ; => "A9993E36...9CD0D89D"
;;;;
;;;; NO quicklisp is baked in — exactly like stock SBCL.  See QUICKLOAD.md.
;;;;
;;;; STRUCTURE.  This wrapper is a THIN ARCH TAIL.  Every byte of baked source
;;;; — the CL runtime bridge, the in-image MVM compiler, rtest, tar/asdf/genera,
;;;; cli-toplevel, kernel-main and the three auto-generated scanners — is
;;;; assembled by mvm/build-cli-common.lisp, which build-aarch64-cli.lisp loads
;;;; too.  What is left here is x86-64 hardware fact: the boot preamble, the
;;;; native-code offset, the x64 translator install and the x64 GC knobs.
;;;;
;;;; Adding a capability to the hosted CLI means editing build-cli-common.lisp,
;;;; which gives it to BOTH arches at once.  That is the point: the two lineages
;;;; used to be hand-maintained parallel copies, and every drift between them
;;;; was a bug found in production (task #245's missing (init-all-globals) left
;;;; 150 aarch64 globals unbound for months; RTEST was x64-only, so no library's
;;;; own test suite could run on arm at all).
;;;;
;;;; Output binary name is `modus' (override with MODUS_CLI_OUT).


;;; ============================================================
;;; ARCH SLOTS — x86-64
;;;
;;; Everything below is x86-64 hardware fact.  The shared source assembly lives
;;; in mvm/build-cli-common.lisp, which mvm/build-aarch64-cli.lisp loads too:
;;; add a CAPABILITY there (both arches get it), add a HARDWARE FACT here.
;;; ============================================================

;;; On a modus host (no SBCL), the SB-EXT entry points this script and the build call.
#+modus (load (merge-pathnames "../lib/host-modus.lisp" (directory-namestring (truename *load-truename*))))
;; The build's helpers and the knob recorder (lib/image-config.lisp) BEFORE the first
;; MODUS_* read below: a knob read earlier is missing from the image's record, and was
;; on SBCL and CCL while ABCL's driver (which loads this first) recorded it.
(unless (fboundp (find-symbol "MVM-TEXT" "COMMON-LISP-USER"))
  (load (merge-pathnames "../lib/load-mvm.lisp" (directory-namestring (truename *load-truename*)))))

(defvar *cli-arch* :x64)
(defvar *cli-win64* nil)   ; T from mvm/build-win64-cli.lisp

;; ABI FACT, and it was WRONG here until the image grew threads: on x86-64
;; syscall 60 is `exit', which ends ONLY THE CALLING THREAD; `exit_group', the
;; one that ends the process, is 231.  (93 vs 94 on the AArch64 generic ABI,
;; 1 vs 252 on i386.)  In a single-threaded image the two are indistinguishable,
;; which is why this stood for so long.
;;
;; With a second thread alive the difference is a HANG.  The main thread exits
;; through `exit', the kernel leaves the group leader as an unreapable ZOMBIE
;; because the thread group is not empty, the second thread stays parked in
;; futex_wait with nobody left to wake it, and any parent reading this process's
;; output through a pipe never sees EOF.  That is the whole of the
;; test/hosted-thread-lisp.lisp "flake": a fault on the main thread turned into
;; a silent infinite hang instead of a report.  See test/run-thread-exit.sh.
(defvar *cli-arch-syscall-source*
"
(defun sys-exit (code)
  (let ((c code))
    (syscall3 231 c 0 0)))
(defun halt ()
  (syscall3 231 1 0 0))
")

;; argv/argc off the fixed BSS slots the x64 boot preamble publishes, plus
;; native probes for the handler-frame chain.  These must be NATIVE fns: an
;; INTERPRETED mem-ref only sees the interpreter's simulated per-state memory
;; hash, so only compiled code can observe the real RAM at #x10000400 (handler
;; stack depth) and #x10000180 (current armed frame RSP).
(defvar *cli-arch-probe-source*
"
(defun %argv-string-at (addr)
  (let ((len 0))
    (let ((i 0))
      (loop
        (let ((b (mem-ref (+ addr i) :u8)))
          (when (= b 0) (return nil))
          (setq i (+ i 1)))
        (setq len i)))
    (if (zerop len) nil
        (let ((s (%make-string-array len)) (i 0))
          (loop
            (when (>= i len) (return s))
            (aset s i (mem-ref (+ addr i) :u8))
            (setq i (+ i 1)))))))
(defun %argv1 () (%argv-string-at #x10000208))
(defun %argv2 () (%argv-string-at #x10000248))
(defun %argc  () (mem-ref #x10000200 :u32))
;; Native diagnostic probes for the handler-frame chain (real RAM — an
;; interpreted mem-ref only sees the interp's per-state simulated memory
;; hash, so scripts must call these NATIVE fns to observe [#x10000400]
;; (handler-stack depth) and [#x10000180] (current armed frame RSP)).
(defun %hc-depth () (mem-ref #x10000400 :u32))
(defun %hc-armed-p () (if (eql (mem-ref #x10000180 :u32) 0) nil t))
;; Saved resume-IP (low 32 bits) of stacked frame N / the current frame —
;; code addrs are < 4GB so :u32 (tagged load) is exact.
(defun %hc-frame-ip (n) (mem-ref (+ #x10000408 (* 32 n) 16) :u32))
(defun %hc-cur-ip () (mem-ref #x10000190 :u32))
;; BALANCED-CAP counters (all values < 2^32, so tagged :u32 loads are
;; exact).
(defun %hc-overflow () (mem-ref #x10000D20 :u32))
(defun %hc-capcount () (mem-ref #x10000D00 :u32))
;; Fault-stub scratch (RIP/RSP/[RSP]/RAX at 0x10000C30/C38/C40/C48) as
;; tagged u32 halves — values can exceed 32 bits, and interpreted :u64
;; reads are untrustworthy.  i = slot 0..3, j = 0 (lo) / 1 (hi).
(defun %hc-fault-w (i j) (mem-ref (+ #x10000C30 (* 8 i) (* 4 j)) :u32))
")

;; x86-64 needs no pre-init hardware setup: boot/boot-linux-x64.lisp has already
;; zeroed the runtime-metadata BSS slots by the time kernel-main runs, and the
;; MCGC object-start bitmap is reserved host-side.
(defvar *cli-arch-kernel-prologue* "")
;; How much is allocated between collections (translate-x64 *X64-GC-BUDGET*), in MB here; 0: a
;; semispace is filled first, as before.  KERNEL-MAIN sets the first one's limit.
(let ((mb (sb-ext:posix-getenv "MODUS_X64_GC_BUDGET")))
  (when mb (setf modus.mvm.x64::*x64-gc-budget* (* (parse-integer mb) 1048576))))
(defvar *cli-gc-budget-source*
  (if (> modus.mvm.x64::*x64-gc-budget* 0)
      (format nil "  (%gc-budget-limit ~d)~%" modus.mvm.x64::*x64-gc-budget*)
      ""))

;; File-I/O scratch.  Both 64-bit ports park these just BELOW the heap base
;; (0x10000000), inside the ELF's own mapped BSS tail.  i386 cannot: its heap
;; is at 0x30000000 and 0x0FE00000 is unmapped there.
(defvar *cli-arch-io-scratch-source* "")

;; x86-64 toplevel entry.  No baked probe program — this is a shipping CLI.
(defvar *cli-arch-kernel-epilogue*
"  ;; --- entry: the SHARED SBCL-faithful CLI toplevel ------------------------
  ;; cli-toplevel reads the FULL argv off the initial stack, parses SBCL-style
  ;; flags left-to-right (--eval/--load/--script/--quit/--version/--help/rc/
  ;; --end-toplevel-options), loads ~/.modusrc before an interactive REPL, and
  ;; either runs the REPL or exits.  It never returns (exits via sys-exit); the
  ;; outer handler-case is belt-and-suspenders in case of a parse-path crash.
  (handler-case (cli-toplevel) (t (c) (sys-exit 1))))
")

;; Late arch overrides.  cl-fileio.lisp's syscall numbers and
;; lib/cli-toplevel.lisp's %cli-argv-base are already the x86-64 forms; what is
;; left is SAVE-AND-DIE's geometry (lib/save-image.lisp).  boot-linux-x64's stub
;; stores the GC control block and the MCGC config words RAW, so the shared
;; mem-ref :u64 reads halve them: read exact words instead.  The heap sits at
;; the fixed +linux-x64-fixed-heap-base+ and JIT pages come from the fixed
;; arena, so a core restores at the addresses it was saved from.
(defvar *cli-arch-override-source*
"(defun %core-from-start () (%gc-read64 #x10000040))
(defun %core-to-start () (%gc-read64 #x10000048))
(defun %core-space-size () (%gc-read64 #x10000050))
(defun %core-page-base () (%gc-read64 #x10000E00))
(defun %core-bitmap-base () (%gc-read64 #x10000E18))
;; %CORE-CONS-BITMAP-BASE is lib/save-image-x64.lisp's: it uses the HOST's
;; *mcgc-kindbitmap-delta* (baked as %CORE-KINDBITMAP-DELTA), which follows the
;; MODUS_X64_MIDPOINT layout knob; a hard-coded #xFE4000 here would win by
;; last-defun-wins (this source is baked after it) and be wrong on a moved layout.
;; +linux-x64-heap-alloc-start+.
(defun %core-heap-base (from) (- from #x400))
;; The shared sequence, with x64's JIT constant-vector root (0x10000F00,
;; translate-x64 *x64-jit-constvec-root*) restored IN PLACE: JIT code in the
;; arena loads its constants through it, and they live in the heap slice.
(defun %core-restore-window (fd stage)
  (%core-slice fd stage #x60)
  (%core-slice fd #x10000060 8)
  (%core-slice fd stage #x18)
  (%core-slice fd #x10000080 16)
  (%core-slice fd stage #xB8)
  (%core-slice fd #x10000148 8)
  (%core-slice fd stage #x20)
  (%core-slice fd #x10000170 8)
  (%core-slice fd stage #xD88)        ; 0x178..0xF00
  (%core-slice fd #x10000F00 8)       ; JIT constant-vector root
  (%core-slice fd stage #x98)         ; 0xF08..0xFA0: per-CPU region cells, GC stats, arena bump
  (%core-slice fd #x10000FA0 16)
  (%core-slice fd #x10000FB0 8)
  (%core-slice fd stage #x18)
  (%core-slice fd #x10000FD0 8)
  (%core-slice fd stage #x28))
")

;; PACKED (UNSIGNED-BYTE 32) VECTORS (prelude.lisp %U32-VECTORS-P, #x17): x64's collectors
;; size #x17 as 4-byte lanes.  On unless MODUS_U32_VECTORS=0.
(defvar *cli-u32-vectors*
  (let ((v (sb-ext:posix-getenv "MODUS_U32_VECTORS"))) (not (and v (string= v "0")))))
(when *cli-u32-vectors*
  (setq *cli-arch-override-source*
        (concatenate 'string *cli-arch-override-source*
                     (string #\Newline) "(defun %u32-vectors-p () t)" (string #\Newline))))

;; PACKED DOUBLE-FLOAT VECTORS (prelude.lisp %F64-VECTORS-P, #x18): x64's collectors take
;; #x18 as a leaf and its translator has :FPD-LANE-LOAD / -STORE.  On unless
;; MODUS_F64_VECTORS=0.
(defvar *cli-f64-vectors*
  (let ((v (sb-ext:posix-getenv "MODUS_F64_VECTORS"))) (not (and v (string= v "0")))))
(when *cli-f64-vectors*
  (setq *cli-arch-override-source*
        (concatenate 'string *cli-arch-override-source*
                     (string #\Newline) "(defun %f64-vectors-p () t)" (string #\Newline))))

;; THE IN-IMAGE COMPILER'S x64 SHAPE whether or not the JIT starts (prelude.lisp
;; %IMAGE-TLS-WIDTH-P, %IMAGE-HC-FAULT-FIXUP-P): the JIT's co-init sets the same flags.
(setq *cli-arch-override-source*
      (concatenate 'string *cli-arch-override-source*
                   (string #\Newline) "(defun %image-tls-width-p () t)"
                   (string #\Newline) "(defun %image-hc-fault-fixup-p () t)" (string #\Newline)))

;; NARROW STRINGS (prelude.lisp %NARROW-STRINGS-P): x64's collector sizes #x13
;; as bytes; the reader makes them, and mutable strings are 32-bit (#x15,
;; %STRING32-STRINGS-P).  ON by default since 2026-12-22, as the bare x64 desk has
;; them, so one x64 pea layer is for both (the class's :VECTORS); MODUS_NARROW_STRINGS=0
;; off (wide #x31 strings, a word a character).
(defvar *cli-narrow-strings*
  (not (equal (sb-ext:posix-getenv "MODUS_NARROW_STRINGS") "0")))
(when *cli-narrow-strings*
  (setq *cli-arch-override-source*
        (concatenate 'string *cli-arch-override-source*
                     (string #\Newline) "(defun %narrow-strings-p () t)" (string #\Newline))))

;; Windows: the platform files are appended to the image by WIN64-CONFIGURE-BUILD (they
;; need boot-win64's constants); their names go to the scanners here.  The same list as
;; boot-win64's *WIN64-PLATFORM-FILES*.
(defvar *cli-scan-extra-source* "")
(when cl-user::*cli-win64*
  (dolist (f '("net/win32-window.lisp" "net/win32-api.lisp" "net/win32-audio.lisp"
               "net/win32-winrt-ids.lisp"
               "net/win32-winrt.lisp" "net/win32-ble.lisp"
               "net/win32-entropy.lisp" "net/win32-time.lisp" "net/win32-self.lisp"))
    (setq *cli-scan-extra-source*
          (concatenate 'string *cli-scan-extra-source*
                       (with-open-file (s (merge-pathnames (concatenate 'string "../" f)
                                                           (directory-namestring (truename *load-truename*))))
                         (let ((b (make-string (file-length s))))
                           (subseq b 0 (read-sequence b s))))
                       (string #\Newline)))))
(defvar *cli-release-source-pieces* t)
(load (merge-pathnames "build-cli-common.lisp"
                       (directory-namestring (truename *load-truename*))))

;; THE PIECES ARE DONE WITH: build-cli-common releases the *...-SOURCE* pieces
;; around the blob's assembly (*CLI-RELEASE-SOURCE-PIECES*, set before the load
;; above), before its read check and before WIN64-CONFIGURE-BUILD, which copies
;; *FULL-SOURCE* once more.  Nothing here reads them.


;;; ============================================================
;;; 6. Build the image
;;; ============================================================

(mvm-load "boot/boot-linux-x64.lisp")   ; a modus host adopts its constants (MVM-LOAD)
;; WINDOWS (mvm/build-win64-cli.lisp sets *CLI-WIN64*): the same image as a
;; PE32+ EXE.  Each difference below is guarded by the flag; see boot/boot-win64.lisp.
(when cl-user::*cli-win64* (mvm-load "boot/boot-win64.lisp"))

(in-package :modus.mvm)

;; ... and the compiler emits their arms (compiler.lisp *U32-VECTORS-P*).
(when cl-user::*cli-u32-vectors* (setq *u32-vectors-p* t))
;; ... and the packed double-float arms (compiler.lisp *F64-VECTORS-P*).
(when cl-user::*cli-f64-vectors* (setq *f64-vectors-p* t))

;; ... and its AOT string literals narrow too (compiler.lisp *NARROW-LITERALS-P*).
(when cl-user::*cli-narrow-strings*
  (setq *narrow-literals-p* t))

;; a modus host registered its targets at boot (mvm/builder.lisp %BUILDER-BOOT-INIT)
#-modus (funcall (intern "INSTALL-X64-TRANSLATOR" "MODUS.MVM.X64"))
(setf modus.mvm.x64::*x64-linux-mode* t)
;; Boot preamble for linux-x64 ends 541 bytes into the file (397 before the
;; save-and-die fixed-mapping block, which is padded to 144 = 9*16) (ELF header
;; + entry stub).  Native code starts there, so the fn-entry alignment
;; loop must account for this offset — otherwise `:li-func` + OR-3 +
;; CALL-IND's sub-3 lands one byte before the prologue.  When the
;; preceding function's last byte happens to be RET (0xC3), the
;; misaligned call returns immediately, leaving the caller's RAX
;; intact (silently looks like the fn returned T or whatever else
;; was in RAX).  See reference_append_funcall_bug.md.
(if cl-user::*cli-win64*
    (modus.mvm::win64-configure-build)   ; native offset, shim, Windows runtime source
    (progn
      (setf modus.mvm.x64::*x64-native-code-offset* (modus.mvm::linux-x64-native-code-offset))  ; computed from the stub, see boot-linux-x64.lisp
      ;; set, not left to the default: a Windows-hosted builder's runtime JIT
      ;; has its own shim address in this variable
      (setf modus.mvm.x64::*x64-win-shim-va* nil)))

;; NATIVE THREADS, STEP 1: the hosted actor scheduler gets a REAL spinlock.
;; net/actors.lisp hands the lock's RELEASE to RESTORE-CONTEXT; with this set,
;; translate-x64's +OP-RESTORE-CTX+ honours that contract the way aarch64's
;; always has (store 0 AFTER the stack switch, before the jump).  Without it a
;; real SPIN-LOCK would be held across every context switch and deadlock.
;; RATCHET: net/hosted-actors.lisp's SCHED-LOCK-ADDR must hand out THIS address
;; or the mutator and the switch release different words.
(setf modus.mvm.x64::*x64-sched-lock-addr* modus.mvm::+hosted-sched-lock-addr+)

;; NATIVE THREADS, STEP 3: the ACTIVE REGION becomes PER-THREAD.
;; :RUNTIME, deliberately, and not T.  This one binary serves ordinary
;; single-threaded runs — GS base 0, where an unguarded `GS:[16]' SIGSEGVs on
;; the first collection — AND threaded runs, where every thread has installed a
;; per-CPU block and the collector must read THIS thread's cell.  :RUNTIME emits
;; both forms and branches on the SAME gate word mvm/gc.lisp's %GC-REGION-CELL
;; branches on (+GC-REGION-PERCPU-ADDR+), so the Lisp side and the native
;; collector flip together and cannot read different cells.  The gate is 0 in
;; the BSS, so a ./modus that never starts a thread behaves exactly as before.
;; The branch is paid three times per COLLECTION (the only callers are inside
;; the GC trampoline), never in an allocation fast path.
(setf modus.mvm.x64::*x64-gc-region-percpu* :runtime)

;; NATIVE THREADS, STEP 6: THE MULTIPLE-VALUE BUFFER AND THE HANDLER-FRAME
;; STACK BECOME PER-THREAD.  Both sides of the seam are set here because they
;; describe ONE decision: the compiler marks a LOAD/STORE whose address is a
;; per-thread-window slot (mvm/compiler.lisp, THE PER-THREAD WINDOW), and the
;; back-end turns that mark into an FS segment override (mvm/translate-x64.lisp,
;; *X64-TLS-WINDOW*).  Set one without the other and the mark is emitted and
;; then ignored — which is exactly today's behaviour, so it fails silently
;; rather than loudly, hence both here in one place.
;;
;; This is safe for ordinary single-threaded runs WITHOUT any initialisation:
;; a fresh Linux process has FS base 0, so every one of these accesses names
;; the same word at the same address it always did.  A worker thread installs
;; its own FS base as its first act.
;; Windows: on too, with the FS (and GS) prefixes turned into TEB TLS-slot
;; accesses (*X64-WIN-TLS*, mvm/translate-x64.lisp): FS is not the runtime's
;; there, and GS is the TEB.
(setf modus.mvm::*tls-window* t)
(setf modus.mvm.x64::*x64-tls-window* t)
(setf modus.mvm.x64::*x64-win-tls* cl-user::*cli-win64*)
;; STOP-THE-WORLD FOR REGION 0 (translate-x64): the trampoline's handshake,
;; the back-edge poll and the safe-region traps; and layout key :STW, which
;; turns on the runtime half (net/hosted-sync.lisp %GC-STW-ARM, the safe
;; regions).  x86-64 has no other hosted layout keys, so this is the list.
(setf modus.mvm.x64::*x64-stw* t)
(setf modus.mvm::*hosted-layout* (list* :stw 1 modus.mvm::*hosted-layout*))
(let ((txt (with-open-file (s (merge-pathnames "net/hosted-actors.lisp"
                                               cl-user::*modus-base*))
             (let ((b (make-string (file-length s))))
               (subseq b 0 (read-sequence b s)))))
      ;; (%conv-addr K): the runtime names the lock by its VIRTUAL address and
      ;; the compiler rebases it (docs/macos-hosting.md); the translator's
      ;; RESTORE-CTX must name the same virtual word.
      (want (format nil "(defun sched-lock-addr ()    (%conv-addr #x~8,'0X))"
                    modus.mvm::+hosted-sched-lock-addr+)))
  (unless (search want txt)
    (error "build-generic-cli: net/hosted-actors.lisp's SCHED-LOCK-ADDR does ~
            not hand out +HOSTED-SCHED-LOCK-ADDR+ (~8,'0X).  Expected the line~% ~
            ~A~%The scheduler lock the mutator takes and the word RESTORE-CTX ~
            releases MUST be the same address, or the first context switch ~
            deadlocks." modus.mvm::+hosted-sched-lock-addr+ want)))

;; Enable the GC trampoline: without this, every :alloc-obj advances R12
;; unchecked and the heap walks past the mapped region in long-running
;; sessions.  build-x64-linux / build-x64 set this; we
;; need it too so the generic image survives ANSI sweeps.
(setf modus.mvm.x64::*x64-gc-enabled* t)
;; GENERATIONAL GC (docs/generational-gc.md): the card barrier at every heap
;; store, and the tenure / promotion / major arms of the collector.  Inert
;; until something calls (GC-TENURE).  MODUS_X64_GEN=0 builds without it (the
;; control).  The JIT co-init (build-cli-common) must agree, or a JIT page's
;; stores would hide from the card scan.
(setf modus.mvm.x64::*x64-gen-gc*
      (not (equal (sb-ext:posix-getenv "MODUS_X64_GEN") "0")))
;; WS5 #223 / #278: this IMAGE's collector must scan the JIT constant-vector
;; root (BSS 0x10000F00), or a const the JIT mirrored into the vector dangles
;; after the first collection.  Gated on *jit-on* so a MODUS_NO_JIT build's
;; emitted collector is byte-identical to pre-#223.  The in-image translator
;; gets the matching setq from the %init-x64-translator co-init source
;; (build-cli-common.lisp), which only runs when JIT is on.
(when cl-user::*jit-on*
  (setf modus.mvm.x64::*x64-jit-constvec-p* t))
;; Linux-x64 layout: enable the CONS-KIND bitmap (GC correctness fix for the
;; cons-tagged-scratch symbol-truncation bug).  The kind-bitmap base delta is
;; a boot-linux-x64 layout constant, so the master flag is Linux-only for now.
(setf modus.mvm.x64::*mcgc-kind-bitmap-enabled* t)
;; Bring R14 to the heap midpoint so GC actually fires before the
;; from-space is exhausted.  Default leaves R14 at full heap end which
;; means the gc-check `cmp r12, r14; jl skip` only triggers after
;; allocation walked all the way to the end — too late for a Cheney
;; copy that needs the other half free.
(setf modus.mvm::*linux-x64-r14-offset* modus.mvm::+linux-x64-gc-midpoint+)
;; The native code offset was measured from the stub above; the stub must still
;; be that long, or every function entry moves (and loses its tag-3 alignment).
(unless (or cl-user::*cli-win64*
            (not (boundp 'modus.mvm.x64::*x64-native-code-offset*))
            (null modus.mvm.x64::*x64-native-code-offset*)
            (= modus.mvm.x64::*x64-native-code-offset* (modus.mvm::linux-x64-native-code-offset)))
  (error "x64 boot stub length changed after *X64-NATIVE-CODE-OFFSET* was measured (~D, now ~D)"
         modus.mvm.x64::*x64-native-code-offset* (modus.mvm::linux-x64-native-code-offset)))
;; MCGC page-pinning test knob (stage 4).  OFF by default.  MODUS_MCGC_PINNING=1
;; enables the page-pool allocator + page collector for a pinning test build.
(when (let ((v (sb-ext:posix-getenv "MODUS_MCGC_PINNING")))
        (and v (plusp (length v)) (not (string= v "0"))))
  (setf modus.mvm.x64::*mcgc-pinning-enabled* t)
  (format t "~&;; MCGC PAGE-PINNING ENABLED (test build)~%"))
;; Test knob: MODUS_MCGC_TORUN_CAP=<pages> caps each to-run segment so the
;; copy_object refill / to-run-chain path is exercised on ordinary workloads.
(let ((cap (sb-ext:posix-getenv "MODUS_MCGC_TORUN_CAP")))
  (when (and cap (> (length cap) 0))
    (setf modus.mvm.x64::*mcgc-torun-cap-pages* (parse-integer cap))
    (format t "~&;; MCGC TO-RUN SEGMENT CAP = ~D pages (refill stress)~%"
            modus.mvm.x64::*mcgc-torun-cap-pages*)))
;; Debug knob: MODUS_GC_R14=<hex-or-dec bytes> forces R14 to a small offset
;; so GC fires early (fast repro of GC-from-runtime-EVAL faults).  Leaves
;; the from/to semispaces 448MB apart (unchanged), only moves the trigger.
(let ((dbg (sb-ext:posix-getenv "MODUS_GC_R14")))
  (when (and dbg (> (length dbg) 0))
    (let ((v (parse-integer dbg :radix (if (and (> (length dbg) 1)
                                                (char= (char dbg 0) #\#))
                                           16 10)
                            :start (if (char= (char dbg 0) #\#) 1 0))))
      (setf modus.mvm::*linux-x64-r14-offset* v)
      (format t "~%[DEBUG] R14 offset forced to ~X (GC fires early)~%" v))))
(when (let ((d (sb-ext:posix-getenv "MODUS_GC_WATCH"))) (and d (> (length d) 0)))
  (setf modus.mvm.x64::*x64-gc-watch* t)
  (format t "~%[DEBUG] GC watch log at #x1DE00000 enabled~%"))
(when (let ((d (sb-ext:posix-getenv "MODUS_GC_DEBUG"))) (and d (> (length d) 0)))
  (setf modus.mvm.x64::*x64-gc-debug* t)
  (format t "~%[DEBUG] GC trampoline debug bytes enabled~%"))
;; A/B knob: MODUS_MCGC_KINDCHECK=0 keeps the cons-kind bitmap SET side
;; (image layout ~unchanged) but DISABLES the scan_word reject, to prove the
;; CHECK — not incidental layout shift — restores correctness.  Default on.
(let ((kc (sb-ext:posix-getenv "MODUS_MCGC_KINDCHECK")))
  (when (and kc (string= kc "0"))
    (setf modus.mvm.x64::*mcgc-kind-check-enabled* nil)
    (format t "~%[DEBUG] MCGC cons-kind CHECK disabled (set side still on)~%")))

(let ((sm (sb-ext:posix-getenv "MODUS_SYMMAP")))
  (when (and sm (> (length sm) 0))
    (setf modus.mvm::*write-symmap-path* sm)))

;; MODUS_SAFETY=N — compile-time safety level (SBCL's (optimize (safety N))).
;; Checks wrapped in (SAFETY-CHECK N ...) are emitted only at level >= N, so
;; 0 removes them from the image rather than skipping them at runtime.
;; Source-level `(declaim (optimize (safety N)))' overrides this from its
;; point on; see *compile-safety* in compiler.lisp.
(let ((sv (sb-ext:posix-getenv "MODUS_SAFETY")))
  (when (and sv (> (length sv) 0))
    (let ((n (parse-integer sv :junk-allowed t)))
      (when n
        (setf modus.mvm::*compile-safety* n)
        (format t ";; MODUS_SAFETY=~D (checks below this level are not emitted)~%" n)))))

;; MODUS_IMAGE_ARITY_CHECK=all|cl|none -- which image functions check their
;; argument count at entry (*image-arity-check* in compiler.lisp; default all).
(format t ";; image arity check: ~(~A~)~%" (or modus.mvm::*image-arity-check* "none"))

(format t "~%Compiling generic image (~D chars)...~%"
        (length cl-user::*full-source*))

(let ((image (cl-user::host-build-image :target (if cl-user::*cli-win64* :win64 :linux-x64)
                                         ;; handed over: nothing reads it after
                                         :source-cell (cl-user::take-source-cell
                                                       'cl-user::*full-source*))))
  (let ((path (if cl-user::*cli-win64*
                  (or (sb-ext:posix-getenv "MODUS_WIN64_OUT") "modus.exe")
                  (or (sb-ext:posix-getenv "MODUS_CLI_OUT") "modus"))))
    (with-open-file (out path :direction :output
                              :element-type '(unsigned-byte 8)
                              :if-exists :supersede)
      (write-sequence (kernel-image-image-bytes image) out))
    ;; WS5 GATE AID: also dump the NATIVE CODE section on its own.  The full
    ;; image embeds a source blob and an auto-generated symbol-name table,
    ;; both of which track the source TEXT, so a pure refactor that renames a
    ;; literal to a constant changes the image without changing a single
    ;; emitted instruction.  Hashing the native code separates "the compiler
    ;; emitted the same code" from "the file happens to be the same size".
    (when (sb-ext:posix-getenv "MODUS_DUMP_NATIVE")
      (with-open-file (o (concatenate 'string path ".native")
                         :direction :output :element-type '(unsigned-byte 8)
                         :if-exists :supersede)
        (write-sequence (kernel-image-native-code image) o))
      (format t "  native code: ~D bytes -> ~A.native~%"
              (length (kernel-image-native-code image)) path))
    #-modus (sb-ext:run-program "/bin/chmod" (list "+x" path) :wait t)
    ;; a Windows host has no mode bits (chmod is ENOSYS there); nothing to do
    #+modus (ignore-errors (funcall (find-symbol "CHMOD" "SB-POSIX") path #o755))
    (format t "~%Wrote ~D bytes to ~A~%"
            (length (kernel-image-image-bytes image)) path)
    (format t "Usage: ~A <script.lisp>~%" path)))
