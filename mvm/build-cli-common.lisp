;;;; build-cli-common.lisp — shared source assembly for the hosted Modus CLI.
;;;;
;;;; Loaded by BOTH clean-image CLI wrappers, after each sets *CLI-ARCH* and
;;;; DEFVARs its arch slots:
;;;;   mvm/build-generic-cli.lisp   (:x64)      -> ./modus
;;;;   mvm/build-aarch64-cli.lisp   (:aarch64)  -> modus-aa64-cli
;;;;
;;;; It assembles *FULL-SOURCE*: the CL runtime bridge, RTEST, the in-image MVM
;;;; ISA/interpreter/compiler/mvm-eval, the arch's native JIT translator, tar +
;;;; install-tarball, the hosted socket/storage/HTTP layer, the :GENERA and ASDF
;;;; surfaces, lib/cli-toplevel.lisp, the driver (sys-exit + kernel-main) and the
;;;; three auto-generated scanners (sft-auto, sym-name-auto, runtime-macros).
;;;; Each wrapper supplies only its arch tail: boot preamble, translator install,
;;;; GC knobs, build-image.
;;;;
;;;; WHY THIS FILE EXISTS.  The two wrappers were parallel hand-maintained
;;;; lineages whose parity was asserted by COMMENT ("matching build-generic-cli's
;;;; knob set exactly") and enforced by nothing.  Every drift between them was
;;;; found as a production bug, never by review:
;;;;   * task #245 — (init-all-globals) was x64-only for months, leaving ~150
;;;;     aarch64 globals UNBOUND, each one a latent UNBOUND-VARIABLE.
;;;;   * RTEST was x64-only, so no library's own test suite could RUN on
;;;;     aarch64 at all — the ladder was x64-measurable and arm-unmeasurable.
;;;;   * net/hosted-sockets, -storage and -http were x64-only, so networked
;;;;     ql:quickload could not exist on arm.
;;;;   * the aarch64 wrapper based a SHIPPING image on build-ansi-common.lisp,
;;;;     the ANSI GATE-RUNNER harness — the wrong taxonomy class (CLAUDE.md
;;;;     "Build taxonomy"), which also made its symbol-name table depend on an
;;;;     ANSI corpus checked out at a hardcoded absolute path.
;;;; Sharing the assembly makes the DEFAULT "both arches get it", and makes every
;;;; remaining difference an explicit, named, greppable slot.
;;;;
;;;; THE ARCH SLOTS ARE THE WHOLE CONTRACT.  A divergence is legitimate only if
;;;; it is a hardware/target fact.  Each wrapper must DEFVAR all of these before
;;;; loading this file:
;;;;
;;;;   *CLI-ARCH*                    :x64 | :aarch64 | :i386
;;;;   *CLI-ARCH-SYSCALL-SOURCE*     sys-exit / halt.  exit_group is syscall 231
;;;;                                 on x86-64, 94 on the AArch64 generic ABI
;;;;                                 and 252 on the i386 int-0x80 ABI.  NOT
;;;;                                 60/93/1 — those are `exit', which ends only
;;;;                                 the calling thread and hangs a threaded
;;;;                                 image forever.
;;;;   *CLI-ARCH-PROBE-SOURCE*       arch-address diagnostic probes, baked ahead
;;;;                                 of kernel-main.
;;;;   *CLI-ARCH-KERNEL-PROLOGUE*    hardware setup that must precede the FIRST
;;;;                                 allocation (aarch64: BSS zeroing + GC
;;;;                                 object-start bitmap reservation).
;;;;   *CLI-ARCH-IO-SCRATCH-SOURCE*  the *cstr-scratch* / *io-buf-addr* setqs.
;;;;                                 A memory-map fact: i386's heap is at
;;;;                                 0x30000000, so the 64-bit ports' 0x0FE00000
;;;;                                 is unmapped there, and an i386 syscall
;;;;                                 argument travels as a TAGGED fixnum so the
;;;;                                 address must also be below 2^30.
;;;;   *CLI-ARCH-KERNEL-EPILOGUE*    the toplevel entry / probe program.
;;;;   *CLI-ARCH-OVERRIDE-SOURCE*    late last-defun-wins overrides spliced right
;;;;                                 after the bridge (aarch64: the `*at'-syscall
;;;;                                 file I/O, and %cli-argv-base).
;;;;
;;;; The one arch branch that lives HERE rather than in a wrapper is the JIT
;;;; translator block, because reading it needs MVM-TEXT, which this file
;;;; defines.  Anything that differs between the two images and is NOT one of
;;;; the slots above is a BUG, not a divergence.
;;;;
;;;; GATE: MODUS_DUMP_FULL_SOURCE=<path> writes the assembled blob and exits
;;;; without building.  The blob is the only thing a wrapper contributes to the
;;;; binary, so byte-identity of the blob proves a wrapper refactor changed
;;;; nothing — in ~20s instead of a 10-20 minute image build.

(declaim (special *cli-arch*
                  *cli-arch-syscall-source* *cli-arch-probe-source*
                  *cli-arch-kernel-prologue* *cli-arch-io-scratch-source*
                  *cli-arch-kernel-epilogue* *cli-arch-override-source*
                  *cli-bare-metal* *cli-bare-metal-tarball*
                  *cli-bare-metal-net-source* *cli-omit-ansi-test-aux*
                  *cli-arch-core-resume*))

;;; BARE-METAL SEAM.  DEFVAR, so a wrapper that binds these BEFORE loading this
;;; file keeps its value and everything else defaults to the hosted behaviour —
;;; i.e. every existing build stays byte-identical by construction.
;;;
;;;   *CLI-BARE-METAL*          T => omit the hosted payload (Linux syscalls,
;;;                             fds, argv, cli-toplevel) from *BRIDGE-SOURCE*.
;;;   *CLI-BARE-METAL-TARBALL*  T => bare metal, but still bake lib/tar.lisp +
;;;                             lib/install-tarball.lisp so the image can
;;;                             install a library it fetched itself.
;;;   *CLI-BARE-METAL-NET-SOURCE*  the target's OWN network stack + installer,
;;;                             spliced right after *STAGE2-TEST-SOURCE*.  A
;;;                             bare-metal image has no host kernel, so it bakes
;;;                             a real driver/IP/HTTP stack where a hosted image
;;;                             uses *CLI-HOSTED-PAYLOAD-SOURCE*'s syscalls.
;;;                             POSITION IS LOAD-BEARING: after the CL runtime,
;;;                             the compiler and mvm-eval so the arch adapter's
;;;                             own definitions win under last-defun-wins (it
;;;                             deliberately overrides WRITE-BYTE), and BEFORE
;;;                             *DRIVER-SOURCE*, whose kernel-main calls
;;;                             run-net-pipeline.  "" on hosted builds.
;;;
;;; This exists so the bare-metal CL images are THIN TAILS over this shared
;;; assembly rather than private forks of it.  The forks are exactly how the
;;; 2026-08-15 console (PL011 vs mini UART) and USB-DMA-past-end-of-RAM bugs
;;; survived: each was fixed in one assembly and not the other.  The 2026-08-20
;;; entry in that list: build-rpi-cl-repl carried a private copy of the x64 JIT
;;; block (%init-x64-translator + x64-asm.lisp) on an AARCH64 image, dead only
;;; because its *jit-on* was nil — see #266.
(defvar *cli-bare-metal* nil)
;; The first collection's allocation budget, a form of KERNEL-MAIN (hosted x64: build-generic-cli)
(defvar *cli-gc-budget-source* "")
;; T for the Windows hosted image (mvm/build-win64-cli.lisp), which builds with
;; the per-thread FS window, the per-CPU GS block and stop-the-world OFF (on
;; Windows GS is the TEB, and FS is not ours to set).  The runtime JIT must emit
;; the same shape, so its co-init (%INIT-X64-TRANSLATOR) turns them off too.
(defvar *cli-win64* nil)
(defvar *cli-bare-metal-tarball* nil)
(defvar *cli-bare-metal-net-source* "")
;;; SAVE-AND-DIE on bare metal: what a restored process runs INSTEAD of boot
;;; init (its toplevel: serial REPL + halt).  "" = no bare-metal core support.
(defvar *cli-arch-core-resume* "")

;; The build's helpers and the knob recorder (lib/image-config.lisp) before the first
;; MODUS_* read: a knob read earlier is missing from the image's record.  A wrapper that
;; loaded them already is not loaded twice.
(unless (fboundp (find-symbol "MVM-TEXT" "COMMON-LISP-USER"))
  (load (merge-pathnames "../lib/load-mvm.lisp"
                         (directory-namestring (truename *load-truename*)))))
(when (and (boundp '*cli-arch*) (eq *cli-arch* :riscv64))
  (load (merge-pathnames "riscv64-syscalls.lisp"
                         (directory-namestring (truename *load-truename*)))))

;;; THE RUNTIME NATIVE TIERS on the CLIs that have one: i386 (mvm/jit-i386-native.lisp)
;;; and 68k (hosted: mvm/jit-68k-hosted.lisp; the bare Mac: jit-68k.lisp, jit-68k-native.lisp).
;;; The hosted 68k CLI's is on by default (*CLI-68K-JIT-DEFAULT*, build-68k-cli.lisp;
;;; MODUS_68K_JIT=0 off) except in a small or threaded image (MODUS_SMALL_IMAGE,
;;; MODUS_68K_THREADED), which asks (=1);
;;; i386's is on by default (below; MODUS_I386_JIT=0 off), and the bare i386 images, which
;;; build through this file with *CLI-ARCH* :I386, decide theirs in build-cl-repl-common.
;;; The bare Mac keeps its own rule.
(defun %cli-tier-knob (name)
  (let ((v (sb-ext:posix-getenv name)))
    (and v (string= v "1"))))
(defvar *cli-68k-jit*
  (and (boundp '*cli-arch*) (eq *cli-arch* :68k)
       (let ((knob (sb-ext:posix-getenv "MODUS_68K_JIT"))
             (small (sb-ext:posix-getenv "MODUS_SMALL_IMAGE"))
             (threaded (sb-ext:posix-getenv "MODUS_68K_THREADED")))
         (if (and (boundp '*cli-68k-jit-default*)
                  (member small '(nil "" "0") :test #'equal)
                  (member threaded '(nil "" "0") :test #'equal))
             (not (equal knob "0"))
             (equal knob "1")))))
;; The hosted CLI's own tier (mvm/jit-68k-hosted.lisp).  Not for the bare Mac, nor for a
;; THREADED hosted image (MODUS_68K_THREADED), where the Mac's JIT is tested.
(defvar *cli-68k-hosted-tier*
  (and *cli-68k-jit* (boundp '*cli-68k-jit-default*)
       (member (sb-ext:posix-getenv "MODUS_68K_THREADED") '(nil "" "0") :test #'equal)
       t))
;; The i386 CLI's native tier is ON by default (2026-11-24: its ANSI sweep with the tier on was
;; 21681/21681); MODUS_I386_JIT=0 builds it off.  The bare i386 images decide theirs in
;; build-cl-repl-common (*CL-REPL-I386-JIT*: on by default too since 2026-12-22).
(defvar *cli-i386-jit*
  (and (boundp '*cli-arch*) (eq *cli-arch* :i386)
       (not (equal (sb-ext:posix-getenv "MODUS_I386_JIT") "0"))))
;; translate-68k.lisp decided *68K-JIT-SHAPES* from MODUS_68K_JIT when it loaded
;; (it serves the bare Mac too); the CLI's default is decided here.
(when *cli-68k-jit*
  (setf (symbol-value (cl-user::host-symbol "*68K-JIT-SHAPES*" "MODUS.MVM"))
        ;; the hosted tier's export table is written under the same switch
        (or *cli-68k-hosted-tier*
            (not (equal (sb-ext:posix-getenv "MODUS_68K_JIT_SHAPES") "0")))))

;;; BRING-UP CULL, not part of the bare-metal seam: T drops mvm/ansi-test-aux.lisp
;;; (the ANSI-test helpers; the CL runtime it once shared a file with is in
;;; mvm/cl-*.lisp) from *BRIDGE-SOURCE*.  It exists for the Pi chain-load path,
;;; where every megabyte is minutes of UART time.  NOT measured since the split:
;;; the bare-metal boot calls %INIT-STANDARD-CHARS, which lives there.  Default
;;; NIL => every existing build is byte-identical.
;;; MODUS_SMALL_IMAGE=1: the smallest image that keeps the whole language and
;;; runtime, for small-RAM targets (the 68LC040).  It builds the boot tables
;;; (function table, symbol names) from packed text instead of per-entry code
;;; and drops ansi-test-aux.  The source blob is MODUS_NO_SOURCE_BLOB's call.
;;; Off by default => every existing build is byte-identical.
(defvar *small-image*
  (let ((v (sb-ext:posix-getenv "MODUS_SMALL_IMAGE")))
    (and v (plusp (length v)) (not (string= v "0")))))
(when *small-image*
  (format t "~&;; MODUS_SMALL_IMAGE: boot tables from packed text, no ansi-test-aux~%"))
(defvar *cli-omit-ansi-test-aux* *small-image*)
;;; MODUS_PACKED_TABLES=1/0 (default: on): the small image's boot TABLES on any image --
;;; the symbol names, the function table and the opcode table from packed text (DATA in
;;; the constant pool, as static literals are), and the DEFVAR init thunks run in
;;; batches -- with none of its other trade-offs.  Same tables, same order; measured on
;;; the x64 CLI, the per-entry code was 57% of the native image (the symbol names alone
;;; 26 MB, ~1.6 KB of code a name).
(defvar *packed-boot-tables*
  (let ((v (sb-ext:posix-getenv "MODUS_PACKED_TABLES")))
    (if (and v (plusp (length v)))
        (string/= v "0")
        ;; DEFAULT ON for the x64 CLI and bare x64 (2026-11-22): 65.5 MB -> 32.0 MB, boot
        ;; time unchanged (~1.46 s both), upstream ANSI 21681/21681 on both with identical
        ;; pass sets.  EVERY target since 2026-12-02: the per-entry fillers
        ;; (%INIT-SYM-NAME-AUTO-N, %INIT-SFT-AUTO-N) were ~110 MB of a builder's live IR
        ;; compiling the AArch64 CLI, the heap floor of an attested build of the macOS
        ;; CLI.
        t)))
;;; MODUS_NO_SURFACES=1: the Genera, SBCL (SB-THREAD, SB-BSD-SOCKETS, gray
;;; streams, SB-MOP) and ASDF surfaces are left out at BUILD time -- their
;;; baked source text (~440 KB of literals) and the cooperative atomics with
;;; them -- and %SURFACE-OFF-P answers T, as MODUS_NO_GENERA / _SB / _ASDF all
;;; set at once would at run time.  For an image with no environment to set
;;; them in and no room for the text (the Mac Classic; a 1 MB machine cannot
;;; hold the source of a socket shim it has no network for).  Off by default
;;; => every existing build is byte-identical.
(defvar *no-surfaces*
  (let ((v (sb-ext:posix-getenv "MODUS_NO_SURFACES")))
    (and v (plusp (length v)) (not (string= v "0")))))
(when *no-surfaces*
  (format t "~&;; MODUS_NO_SURFACES: no Genera / SB-* / gray-streams / ASDF surface source~%"))

;;; MODUS_NO_COMPILER=1: no compiler in the image -- no ISA, bytecode
;;; interpreter, compiler, mvm-eval, FASL cache, opcode table or stage
;;; self-tests.  Such an image cannot EVAL, COMPILE or LOAD source; it runs
;;; only what the BUILD-TIME compiler baked in.  CLI-TOPLEVEL becomes a call to
;;; %IMAGE-MAIN, which MODUS_EXTRA_SOURCE=FILE supplies (see
;;; *NO-COMPILER-SOURCE*).  For the smallest targets (the 68LC040).  Off by
;;; default => every existing build is byte-identical.
(defvar *no-compiler*
  (let ((v (sb-ext:posix-getenv "MODUS_NO_COMPILER")))
    (and v (plusp (length v)) (not (string= v "0")))))
(when *no-compiler*
  (format t "~&;; MODUS_NO_COMPILER: no compiler; the image runs a baked %IMAGE-MAIN~%"))

;;; ============================================================
;;; 1. Load MVM infrastructure (SBCL-side)
;;; ============================================================

;;; GUARDED: a wrapper that must READ SOURCE FILES to build one of its arch
;;; slots (the RPi bare-metal image reads its USB/net stack into
;;; *CLI-BARE-METAL-NET-SOURCE*) has to load the MVM system itself, because a
;;; slot must be bound BEFORE this file is loaded.  Loading the whole system a
;;; second time is ~20s of pure waste and doubles every build warning.  Hosted
;;; wrappers do not pre-load, so the package does not exist and this loads
;;; exactly as it always did.
;; Asked as "are the build's helpers loaded", not "does MODUS.MVM exist": in a modus
;; image MODUS.MVM is always there (the kernel's own package's nickname), and a build on
;; a modus host still needs load-mvm.lisp's helpers (MVM-TEXT ...), if not its compiler.
;; (load-mvm.lisp is loaded at the top of this file: the knob recorder must see every read)

(format t "~%=== Building generic Modus image ===~%")

;;; ============================================================
;;; 2. Read source files as text (SBCL-side)
;;; ============================================================

;; Strip `chipz::' / `chipz:' package qualifiers from a source string so the
;; flat-namespace image reader doesn't error `Package CHIPZ does not exist'
;; (which would silently drop the whole enclosing form).  Longer prefix first.
;; Mirrors build-aarch64-ansi.lisp's strip-package-prefixes.  Used ONLY for baking
;; lib/install-tarball.lisp — see the *bridge-source* note.
(defun %cli-strip-one-prefix (text pfx)
  (let ((result text))
    (loop
      (let ((pos (search pfx result)))
        (unless pos (return result))
        (setf result (concatenate 'string
                                  (subseq result 0 pos)
                                  (subseq result (+ pos (length pfx)))))))))

(defun %cli-strip-chipz (text)
  (%cli-strip-one-prefix (%cli-strip-one-prefix text "chipz::") "chipz:"))

(format t "Reading source files...~%")

;; NO FPU (a wrapper sets *CLI-SOFT-FLOAT*, e.g. build-68k-cli from
;; MODUS_68K_SOFT_FLOAT=1): every float intrinsic lowers to a call into
;; mvm/softfloat.lisp (+TARGET-SOFT-FLOAT+, compiler.lisp), which is then baked
;; in.  Off -- every other image -- the source is not read and nothing changes.
(when (and (boundp 'cl-user::*cli-soft-float*) (symbol-value 'cl-user::*cli-soft-float*))
  (setf modus.mvm::+target-soft-float+ 1)
  (format t "~&;; SOFT-FLOAT: no FPU instructions; floats via mvm/softfloat.lisp~%"))
(defvar *softfloat-source*
  (if (eql modus.mvm::+target-soft-float+ 1) (mvm-text "mvm/softfloat.lisp") ""))

(defvar *prelude-source*  (mvm-text "mvm/prelude.lisp"))
;;; MODUS_SMALL_IMAGE resizes a few fixed allocations by rewriting their
;;; literals in the source text: (%SMALL-RESIZE TEXT PATTERN OLD NEW) replaces
;;; OLD with NEW inside every occurrence of PATTERN, and fails the build when
;;; there is none (the source moved; the resize must not silently lapse).
(defun %small-resize (text pat old new)
  (let ((n 0) (k (search old pat)) (repl nil))
    (unless k (error "%SMALL-RESIZE: ~S is not in ~S" old pat))
    (setq repl (concatenate 'string (subseq pat 0 k) new (subseq pat (+ k (length old)))))
    (loop for at = (search pat text) while at
          do (setq text (concatenate 'string (subseq text 0 at) repl
                                     (subseq text (+ at (length pat)))))
             (incf n))
    (when (zerop n) (error "MODUS_SMALL_IMAGE: ~S is no longer in the source it resizes" pat))
    text))

;;; INIT-ONLY TEXT (the bare Mac's saved core, cross.lisp *POOL-INIT-ONLY*): a
;;; boot table's packed text is read once, by boot.  (%INIT-ONLY TEXT) returns
;;; TEXT, entering it in CL-USER::*MAC-INIT-ONLY* when that table exists, so its
;;; literal is laid out where the core's disk can leave it off.
(defun %init-only (text)
  (when (and (boundp 'cl-user::*mac-init-only*) (symbol-value 'cl-user::*mac-init-only*))
    (setf (gethash text (symbol-value 'cl-user::*mac-init-only*)) t))
  text)

;; MODUS_SMALL_IMAGE: a global-cell cache of 1024 slots, not 16384 (compiler.lisp
;; *GV-CACHE-SLOTS*, set below): the Mac Classic build assigns 595, and the
;; vector was 64 KB of its static heap.  Names past the last slot keep the
;; uncached read.
(defvar *small-gv-cache-slots* 1024)
(when *small-image*
  (dolist (pat '("(make-array 16384)" "(>= %gv-i 16384)"))
    (setq *prelude-source*
          (%small-resize *prelude-source* pat "16384" (princ-to-string *small-gv-cache-slots*)))))
(defvar *gc-source*       (mvm-text "mvm/gc.lisp"))
;;; NATIVE BULK MEMORY (mvm/native-bulk.lisp): REPLACE / FILL's four inner loops
;;; as BULK-MOVE / BULK-FILL instructions -- only where the translator has them,
;;; aarch64, x64, i386, arm32 and ppc32 (kinds 0 and 1: REP MOVS / STOS, an LDR/STR
;;; loop, translate-ppc PPC-EMIT-MEMMOVE; the i386 bare REPL reuses *CLI-ARCH*
;;; :AARCH64, and gets them as i386; ppc32 is the hosted CLI and the bare PowerPC
;;; Mac).  Spliced after the overrides, last-defun-wins.
(defvar *cli-native-bulk-source*
  (if (member *cli-arch* '(:x64 :aarch64 :i386 :arm32 :ppc32))
      (concatenate 'string (mvm-text "mvm/native-bulk.lisp")
                   (if (member *cli-arch* '(:x64 :aarch64))
                       (if (and (boundp 'cl-user::*cl-repl-i386-p*)
                                (symbol-value 'cl-user::*cl-repl-i386-p*))
                           ""                         ; bare i386 says :AARCH64
                           (mvm-text "mvm/native-bulk-u32.lisp"))
                       (if (eq *cli-arch* :ppc32)
                           (mvm-text "mvm/native-bulk-u32-ppc32.lisp")
                           ""))
                   ;; HOSTED x86-64 only: the socket and RFB loops on BULK-MOVE kinds 2-4
                   ;; and KERNEL.  Not bare metal: the UEFI image's source is what the
                   ;; aarch64 DDC compiles, and the aarch64 translator has no arm for them.
                   (if (and (eq *cli-arch* :x64) (not *cli-bare-metal*))
                       (concatenate 'string (mvm-text "mvm/native-pixels-x64.lisp")
                                    (mvm-text "mvm/native-bignum-x64.lisp"))
                       ""))
      ""))
;; MODUS_SOURCE_BLOB=1: keep the image's copy of its own source (the MVMS blob).  Off by
;; default (mvm/cross.lisp *EMBED-SOURCE-BLOB*): nothing reads it -- the self-hosting
;; compiler reads its source from files -- and it is the biggest thing in an image after
;; its code.  MODUS_NO_SOURCE_BLOB is accepted and does what the default does.
(when (let ((v (sb-ext:posix-getenv "MODUS_SOURCE_BLOB")))
        (and v (plusp (length v)) (not (string= v "0"))))
  (setf modus.mvm::*embed-source-blob* t)
  (format t "~&;; MODUS_SOURCE_BLOB: embedded source blob kept~%"))
;; MCGC stage-4d pin API + pin-stress probe.  Included ONLY when
;; MODUS_MCGC_PINNING=1; flag-off omits it (byte-identical to canonical).
(defvar *mcgc-pin-source*
  (let ((v (sb-ext:posix-getenv "MODUS_MCGC_PINNING")))
    (if (and v (plusp (length v)) (not (string= v "0")))
        (concatenate 'string (string #\Newline)
                     (mvm-text "mvm/mcgc-pin.lisp") (string #\Newline))
        "")))
(defvar *rt-source*       (mvm-text "mvm/rt.lisp"))
;; RTEST — the RT (Paul Dietz) regression tester as a real CL package, so a
;; library's OWN test suite (`(:use :cl :foo #+sbcl :sb-rt #-sbcl :rtest)' —
;; alexandria and everything shaped like it) can be loaded and RUN on Modus
;; instead of being measured by a handful of hand-written smoke probes.
;; This is providing a DEPENDENCY, like ASDF, not shimming a test framework:
;; the semantics are RT's, validated test-for-test against SB-RT.  MUST come
;; after *rt-source* — its DO-TESTS deliberately shadows rt.lisp's
;; counter-printing one via last-defun-wins (see mvm/rtest.lisp header).
(defvar *rtest-pkg-source* (mvm-text "mvm/rtest.lisp"))
;; STAGE 1 of retiring the tree-walker: ship the MVM ISA + bytecode
;; interpreter into the image so `eval` can eventually = compile→interpret
;; (one semantics, shared with the compiler) rather than the divergent
;; tree-walker.  mvm.lisp = opcode/vreg constants + structs; interp.lisp =
;; the bytecode executor (mvm-interpret).  interp.lisp uses #.+op-nop+
;; read-time eval, resolved by the readers binding *package* to :modus.mvm
;; (cross.lisp check-parses / read-all-forms-with-locations).
(defvar *isa-source*      (mvm-text "mvm/mvm.lisp"))
;; Static keyword literals (docs/static-literals.md, phase 1): every keyword
;; literal in the image is a static constant-pool object, and boot seeds the
;; keyword table with them right after INIT-KEYWORD-TABLE (above).
(setf modus.mvm::*static-keywords-p* t)
(setf modus.mvm::*static-symbols-p* t)
(defvar *interp-source*   (mvm-text "mvm/interp.lisp"))
;; STAGE 2: the MVM compiler itself, so (mvm-compile-all forms) runs in-image.
(defvar *compiler-source* (mvm-text "mvm/compiler.lisp"))
;; In-image override of ieee-float-bits: the build-time version uses
;; sb-kernel:double-float-* (host-only).  In-image a float is a 2-slot boxed
;; object (hi32/lo32); read them directly.  Appended AFTER the compiler source
;; so it wins (last-defun).  Only matters for compiling FLOAT literals.
(defvar *stage2-float-override*
  ;; #201: ONE definition, in mvm/float-slot-overrides.lisp.  These accessors
  ;; encode the float object's SLOT LAYOUT; they used to be duplicated verbatim
  ;; in six build scripts, where a layout change that missed one copy would be
  ;; silent numeric corruption rather than a build error.  Read as raw text (no
  ;; MVM-TEXT package wrapper) so the blob is byte-identical to the old inline
  ;; string.
  (let ((p (merge-pathnames "mvm/float-slot-overrides.lisp" *modus-base*)))
    (modus.mvm::check-parses p)
    (concatenate 'string (string #\Newline)
                 (modus.mvm::%source-file-marker "mvm/float-slot-overrides.lisp")
                 (read-file-text p) (string #\Newline)
                 (modus.mvm::%source-file-trailer "mvm/float-slot-overrides.lisp"))))
;; STAGE 2 probe: mvm-eval = compile form to MVM bytecode + interpret it.
;; Closed-world (calls only resolve within the compiled module) — fine for
;; pure-arithmetic forms whose ops inline to MVM opcodes.
;; UNIFIED (post-flip): mvm-eval-forms/mvm-eval now come from the CANONICAL
;; mvm/mvm-eval.lisp — the same source the ANSI image compiles — instead of the
;; stale inline copy this string used to carry.  Unification was blocked by
;; mvm-eval.lisp's `\"` extraction damage until the flip wave-3 fidelity fix
;; (77cea7c) repaired it; the file is now clean, directly mvm-text-readable.
(defvar *mvm-eval-canonical-source* (mvm-text "mvm/mvm-eval.lisp"))
;; MODUS_SMALL_IMAGE: mvm-eval's bytecode buffers start at 4 KB, not 64 KB
;; (MVM-EMIT-BYTE grows them): two of them were 128 KB of the Mac's static heap.
(when *small-image*
  (setq *mvm-eval-canonical-source*
        (%small-resize *mvm-eval-canonical-source*
                       "(make-mvm-buffer :bytes (make-array 65536 :element-type '(unsigned-byte 8)))"
                       "65536" "4096"))
  ;; ... and it keeps no compiled form to run again (%MVM-EVAL-CACHE-LIMIT)
  (setq *mvm-eval-canonical-source*
        (%small-resize *mvm-eval-canonical-source*
                       "   40 KB).\"
  4096)"
                       "4096" "0")))

;; MODUS_CALL_ARGS_DIRECT_TAIL=0: every argument of a call with a non-leaf one through the stack
;; again (compiler.lisp *CALL-ARGS-DIRECT-TAIL*), for bisecting.
(when (equal (sb-ext:posix-getenv "MODUS_CALL_ARGS_DIRECT_TAIL") "0")
  (setq modus.mvm::*call-args-direct-tail* nil))

;; MODUS_CONS_LEAF_CHAINS=0: CONS keeps its car on the stack always, NIL and T not leaves.
(when (equal (sb-ext:posix-getenv "MODUS_CONS_LEAF_CHAINS") "0")
  (setq modus.mvm::*cons-leaf-chains* nil))

;; NO RUNTIME JIT (bare arm32: compiler.lisp *FOLD-JIT-GATES*): mvm-eval's JIT DEFUNs left out --
;; every one whose name says JIT, but for the gates themselves.  Their calls in the evaluator sit
;; behind %JIT-ENABLED-P / %JIT-ACTIVE-P, which fold to false there; one that does not would be an
;; unresolved call, which CHECK-COMPILER-WARNS counts.  The globals stay (other code reads them).
;; MODUS_FOLD_JIT_GATES=0 keeps everything.
(defun %drop-jit-defuns (text)
  (let ((out (make-string-output-stream)) (pos 0) (n (length text)) (dropped 0)
        (keep '("%JIT-ENABLED-P" "%JIT-ACTIVE-P")))
    (loop
      (let ((i (search (format nil "~%(defun ") text :start2 pos)))
        (unless i (write-string text out :start pos) (return))
        (let* ((at (1+ i))
               (name-start (+ at 7))
               (name-end (position-if (lambda (c) (member c '(#\Space #\Newline #\Tab #\())) text
                                      :start name-start))
               (name (string-upcase (subseq text name-start name-end))))
          (write-string text out :start pos :end at)
          (if (and (search "JIT" name) (not (member name keep :test #'string=)))
              (let ((end (let ((*read-suppress* t) (*package* (find-package "CL-USER")))
                           (multiple-value-bind (form e) (read-from-string text t nil :start at)
                             (declare (ignore form)) e))))
                (incf dropped)
                (setq pos end))
              (setq pos at)))))
    (format t "~&;; no runtime JIT: ~D JIT DEFUNs left out of mvm-eval~%" dropped)
    (get-output-stream-string out)))
(when (and (boundp 'modus.mvm::*fold-jit-gates*) modus.mvm::*fold-jit-gates*)
  (setq *mvm-eval-canonical-source* (%drop-jit-defuns *mvm-eval-canonical-source*)))

;;; The FASL cache (mvm/fasl.lisp), and its COMPILER FINGERPRINT: a hash of the
;;; sources that decide what bytecode a form compiles to -- the ISA, the
;;; compiler, mvm-eval, the interpreter and every file that bakes macros or the
;;; runtime the compiler consults -- plus the cache's format version.  Two images
;;; whose fingerprints agree may share cached modules (host, QEMU, board); an
;;; edit to any of these files invalidates every cache entry.  Deliberately NOT
;;; the whole image: the board image bakes drivers the hosted CLI does not, and
;;; they do not change what a library compiles to.
;; ... and SHA-256's compression beside it, which is not in the fingerprint: no module's code
;; depends on it (a pea's hashes: lib/pea.lisp)
(defvar *fasl-source* (concatenate 'string (mvm-text "mvm/fasl.lisp") (string #\Newline)
                                      ;; after fasl.lisp, one of whose seams it overrides
                                      (if *cli-bare-metal* "" (mvm-text "mvm/fasl-hosted.lisp"))
                                      (string #\Newline) (mvm-text "mvm/sha256.lisp")
                                      ;; whole 32-bit words, where a fixnum has 62 bits
                                      (string #\Newline)
                                      (if (member *cli-arch* '(:x64 :aarch64 :riscv64))
                                          (mvm-text "mvm/sha256-64.lisp")
                                          "")))
(defvar *fasl-fingerprint-files*
  '("mvm/mvm.lisp" "mvm/compiler.lisp" "mvm/mvm-eval.lisp" "mvm/fasl.lisp"
    "mvm/interp.lisp" "mvm/prelude.lisp" "mvm/runtime-cl-macros.lisp"
    "mvm/cl-sequences.lisp" "mvm/cl-streams.lisp" "mvm/cl-fileio.lisp"
    "mvm/cl-printer.lisp" "mvm/cl-reader.lisp" "mvm/cl-eval.lisp" "mvm/cl-clos.lisp"
    "mvm/cl-types.lisp" "mvm/cl-packages.lisp" "mvm/cl-conditions.lisp"
    "mvm/ansi-test-aux.lisp"
    ;; The baked net/ files that define MACROS (or SETF expanders): a cached
    ;; module holds their EXPANSION.  Without these, SB-SYS-SHIM's WITH-ALIEN was
    ;; fixed and cl-transport's SOCKET-UNSENT-BYTES kept replaying the old
    ;; expansion -- a pointer for a byte count -- from every cache built before.
    "net/asdf-interface.lisp" "net/cooperative-atomics.lisp" "net/genera-compat.lisp"
    "net/hosted-sync.lisp" "net/sb-gray-shim.lisp" "net/sb-sys-shim.lisp"
    "net/sb-thread-shim.lisp"))
(defvar *fasl-fingerprint-source*
  (let ((a 2166136261) (b 3735928559))
    (dolist (f *fasl-fingerprint-files*)
      (let ((text (read-file-text (merge-pathnames f *modus-base*))))
        (loop for c across text
              for k = (char-code c)
              do (setf a (logand (* (logxor a k) 16777619) #xFFFFFFFF))
                 (setf b (logand (* (logxor b (logand (+ k 41) #xFFFF)) 16777619) #xFFFFFFFF)))))
    ;; AND THE TARGET: a module's bytecode is compiled for this image's architecture
    ;; (fixnum width, packed-vector and typed-array paths, byte order), and nothing else
    ;; in the key named it -- *FEATURES* carries no architecture -- so an aarch64 CLI
    ;; replayed modules an x64 CLI had cached for the same file from the shared
    ;; ~/.cache/modus and ran wrong code (cram's inflate read past its input).  Builds of
    ;; ONE architecture still share (host, QEMU, board), as above.
    (format nil "(defun %fasl-compiler-fingerprint () \"mfasl1-~8,'0x~8,'0x-~(~a~)\")~%"
            a b (if (boundp '*cli-arch*) (symbol-value '*cli-arch*) "unknown"))))
(format t "  FASL fingerprint: ~a" *fasl-fingerprint-source*)

;;; ============================================================
;;; WS5 rung 2: OPTIONAL runtime JIT (MODUS_USE_JIT=1)
;;; ============================================================
;;; The default CLI image is pure interpret (mvm-eval = compile→MVM→mvm-interpret).
;;; With MODUS_USE_JIT=1 we ALSO bake the x64 native translator into the image so
;;; mvm-eval's JIT seam (%jit-translate-page / %jit-call in mvm-eval.lisp) can execute
;;; forms as NATIVE code.  This mirrors what the ANSI gate (build-x64-linux.lisp)
;;; does via build-ansi-common.lisp: bake x64-asm.lisp + translate-x64.lisp +
;;; a %init-x64-translator co-init, run %init-x64-translator at boot, and bake
;;; %jit-enabled-p to return T.  When JIT is OFF none of this source is added, so
;;; the default image stays byte-identical to before.
;; FLIP (2026-07, WS4 #197): the runtime JIT is now the DEFAULT for the shipping
;; CLI.  It is flip-clean — the full ANSI gate (64-shard NET) is reg=0 / gain=+2 /
;; CHUNK-CRASH=0 JIT-on vs JIT-off, and the JIT-vs-interpret differential harness
;; (422 boundary forms) shows zero JIT wrong-values.  Any form the translator
;; can't handle falls back cleanly to mvm-interpret (the %jit-translate-page
;; guard), so correctness is preserved by construction.  Rollback: MODUS_NO_JIT=1
;; (or an explicit MODUS_USE_JIT=0) rebuilds the pure-interpret image.
(defvar *jit-on*
  (let ((no (sb-ext:posix-getenv "MODUS_NO_JIT"))
        (v  (sb-ext:posix-getenv "MODUS_USE_JIT")))
    (cond ;; NAMED DIVERGENCE — i386 is pure-interpret.  mvm/translate-i386.lisp
          ;; exists and is what BUILDS this image, but there is no in-image JIT
          ;; arm for it: no shrink needle for its code buffer, no co-init to
          ;; populate the vreg/register tables limitation #7 leaves empty, and
          ;; no runtime PROT_EXEC page primitive on the i386 trap table.  Baking
          ;; the translator without those would leave %jit-translate-page
          ;; failing every form — i.e. the same interpret path, plus ~1 MB of
          ;; dead code.  mvm-eval's JIT seam falls back cleanly, so the image is
          ;; correct, just slower.  Removing this line is the WHOLE change when
          ;; an i386 JIT arm lands; it is tracked as an open item, not a fact
          ;; about the hardware.
          ((eq *cli-arch* :i386) nil)
          ;; RISC-V: not this JIT, for the same reason as i386 (no runtime
          ;; PROT_EXEC page primitive: traps #x0530/#x0531).  As there, native
          ;; code is the native tier's: %RV64-NATIVE-TIER-P.
          ((member *cli-arch* '(:riscv64 :riscv32 :arm32 :68k :ppc32)) nil)
          ((and no (> (length no) 0)) nil)           ; MODUS_NO_JIT → rollback to interpret
          (v (or (string= v "1") (string-equal v "t") (string-equal v "yes")))  ; explicit
          ;; WS5 #206: DEFAULT is ON again.  It was turned OFF in 2d95d3e
          ;; because a JIT'd form that called a RUNTIME-DEFINED function
          ;; re-executed every side effect preceding the call (measured:
          ;; pre=2 post=1 for a 3-setq progn; `(setq *use-jit* nil)` alone
          ;; flipped it).  The root cause is fixed, not worked around:
          ;;
          ;;   (symbol-function 'car)       -> 15165315         nibble 3, in-image
          ;;   a runtime (defun kk (x) ...) -> 129844928268201  nibble 9, ON HEAP
          ;;
          ;; A runtime-defined function is a HEAP CLOSURE, and %jit-reloc-calls
          ;; patched `word - 3` into `movabs rax, imm64; call rax` regardless —
          ;; a jump into PROT_READ|WRITE memory with no PROT_EXEC.  SEGV_ACCERR
          ;; mid-execution, then the fallback re-ran the whole form.  aec8341
          ;; requires the FN tag on the callee, so a non-tag-3 callee fails the
          ;; reloc, fails the page build, and the form is INTERPRETED ONCE.
          ;;
          ;; The re-flip gate 2d95d3e recorded is MET, and by the metric it
          ;; named rather than by value-only evidence:
          ;;   tests/runtime-metric.lisp, MODUS_USE_JIT=1, x64 vs SBCL
          ;;     -> EMPTY DIFF, all 16 checks, form-ran-once=1.
          ;; (Note the gate's own premise was incomplete — see d139c73; a
          ;; handler-level "infrastructure vs user condition" test cannot fix
          ;; this, because the failure is an infrastructure fault that happens
          ;; DURING native execution.  Preventing it was the only fix.)
          ;;
          ;; ANSI-gated: 64-shard NET over 10001..27800, fresh detached
          ;; worktrees both sides, same 17625-test corpus —
          ;;   BASE 17476 / NET 17475, CHUNK-CRASH 0=0, FILE-WEDGE 30=30.
          ;; The lone -1 (P:13445) passes 3/3 on BOTH binaries in isolation, so
          ;; it is 600s shard-truncation noise.  See docs/gate-results/GATE-RESULT-206-207.md.
          ;;
          ;; Perf cost of the fix measured ~zero (3.991s -> 4.033s on the same
          ;; workload): only the TOP-LEVEL form degrades to interpret, and
          ;; top-level forms run once — the hot code is in function bodies,
          ;; which are separate modules that still JIT.
          ;;
          ;; Rollback: MODUS_NO_JIT=1 (or MODUS_USE_JIT=0).
          (t t))))                                    ; DEFAULT: JIT ON

;;; ARCH SLOT — the MVM->native translator baked into the image.  This is the one
;;; arch branch that lives in the shared file rather than in a wrapper, because
;;; reading these files needs MVM-TEXT (defined above).
;;;
;;; A genuine hardware divergence: x86-64 needs its variable-length instruction
;;; encoder (x64-asm.lisp) plus translate-x64.lisp; AArch64 needs only
;;; translate-aarch64.lisp, which carries its own fixed-width encoder.  Both are
;;; read, size-shrunk (their code-buffer defaults are sized for a whole-image
;;; translation, not a single JIT page) and trimmed of the host-only
;;; install-*-translator tail, then followed by a co-init defun that populates
;;; the lookup tables the files' own defvar init-thunks would have filled —
;;; CLAUDE.md limitation #7 means those thunks never run at boot.
;;;
;;; COND, not CASE: SBCL's CASE family expands with a gensym, which advances the
;;; host *GENSYM-COUNTER* and can rename a gensym in an auto-generated table —
;;; enough to break the byte-identity proof this refactor is gated on.  Same
;;; reason build-ansi-common.lisp's *arch-translator-block* uses COND.
(defvar *x64-asm-source*
  (when (and *jit-on* (eq *cli-arch* :x64)) (mvm-text "mvm/x64-asm.lisp")))
;; Shrink the code-buffer default from 96MB to 64KB (grows on demand) so a JIT
;; page translation doesn't try to alloc ~768MB tagged per make-code-buffer.
(when (and *jit-on* (eq *cli-arch* :x64))
  (let ((needle "(bytes (make-array 100663296 :element-type '(unsigned-byte 8)))")
        (repl   "(bytes (make-array 65536 :element-type '(unsigned-byte 8)))"))
    (let ((p (search needle *x64-asm-source*)))
      (unless p (error "WS5-JIT: could not find code-buffer 96MB default to shrink"))
      (setf *x64-asm-source*
            (concatenate 'string
                         (subseq *x64-asm-source* 0 p) repl
                         (subseq *x64-asm-source* (+ p (length needle))))))))
;; translate-x64.lisp minus the host-only install-x64-translator tail (it refs
;; *target-x86-64* / disassemble-native &key — not compilable in-image).
(defvar *translate-x64-source*
  (when (and *jit-on* (eq *cli-arch* :x64))
    (let ((src (mvm-text "mvm/translate-x64.lisp"))
          (marker "(defun install-x64-translator"))
      (let ((pos (search marker src)))
        (unless pos (error "WS5-JIT: could not find install-x64-translator strip marker"))
        ;; #211: the trim drops mvm-text's trailing package reset with the
        ;; tail, so re-append it — the next chunk concatenated after this one
        ;; (*jit-coinit-source*) must not read in MODUS.MVM.X64.
        (concatenate 'string (subseq src 0 pos)
                     modus.mvm::*build-package-reset-text*
                     (modus.mvm::%source-file-trailer "mvm/translate-x64.lisp"))))))
;; Co-init that populates the translator's defvar lookup tables at boot AND sets
;; the runtime JIT globals.  Byte-for-byte the same table data the ANSI gate
;; installs (build-ansi-common.lisp *x64-translator-coinit-source*), plus a
;; RUNTIME (setq *x64-gc-enabled* …) mirroring the value the host baked into the
;; image's fixed code — limitation #7 means the file-tail (setf …) does NOT reach
;; the image runtime, so %jit-translate-page would otherwise read the defvar
;; default (NIL) and emit gc-checks/trampoline inconsistently with the baked code.
(defvar *jit-coinit-source*
  (when (and *jit-on* (eq *cli-arch* :x64))
   (concatenate 'string "
;; #211: read this replica in :MODUS.ASM, the package x64-asm.lisp itself
;; declares.  The image interns symbols PER PACKAGE (CLHS 11.1.2), so a
;; register name quoted here must be the SAME symbol reg-info's ASSOC sees in
;; x64-asm.lisp's own *REGISTERS* — MODUS.ASM::RBP, not MODUS.MVM::RBP.  Read
;; in MODUS.MVM this table silently mismatched and the JIT died with
;; Unknown-register RBP, falling back to interpret for EVERY form.
(in-package :modus.asm)
(defun %init-x64-translator ()
  (setq *registers*
        (list (list (quote rax)  0 64 nil) (list (quote rcx)  1 64 nil)
              (list (quote rdx)  2 64 nil) (list (quote rbx)  3 64 nil)
              (list (quote rsp)  4 64 nil) (list (quote rbp)  5 64 nil)
              (list (quote rsi)  6 64 nil) (list (quote rdi)  7 64 nil)
              (list (quote r8)   8 64 t)   (list (quote r9)   9 64 t)
              (list (quote r10) 10 64 t)   (list (quote r11) 11 64 t)
              (list (quote r12) 12 64 t)   (list (quote r13) 13 64 t)
              (list (quote r14) 14 64 t)   (list (quote r15) 15 64 t)
              (list (quote eax)  0 32 nil) (list (quote ecx)  1 32 nil)
              (list (quote edx)  2 32 nil) (list (quote ebx)  3 32 nil)
              (list (quote esp)  4 32 nil) (list (quote ebp)  5 32 nil)
              (list (quote esi)  6 32 nil) (list (quote edi)  7 32 nil)
              (list (quote r8d)  8 32 t)   (list (quote r9d)  9 32 t)
              (list (quote r10d) 10 32 t)  (list (quote r11d) 11 32 t)
              (list (quote r12d) 12 32 t)  (list (quote r13d) 13 32 t)
              (list (quote r14d) 14 32 t)  (list (quote r15d) 15 32 t)
              (list (quote al)   0 8 nil)  (list (quote cl)   1 8 nil)
              (list (quote dl)   2 8 nil)  (list (quote bl)   3 8 nil)
              (list (quote spl)  4 8 t)    (list (quote bpl)  5 8 t)
              (list (quote sil)  6 8 t)    (list (quote dil)  7 8 t)
              (list (quote r8b)  8 8 t)    (list (quote r9b)  9 8 t)
              (list (quote r10b) 10 8 t)   (list (quote r11b) 11 8 t)
              (list (quote r12b) 12 8 t)   (list (quote r13b) 13 8 t)
              (list (quote r14b) 14 8 t)   (list (quote r15b) 15 8 t)))
  (setq *condition-codes*
        (list (cons :o 0)  (cons :no 1)  (cons :b 2)   (cons :ae 3)
              (cons :e 4)   (cons :ne 5)  (cons :be 6)  (cons :a 7)
              (cons :s 8)   (cons :ns 9)  (cons :p 10)  (cons :np 11)
              (cons :l 12)  (cons :ge 13) (cons :le 14) (cons :g 15)
              (cons :z 4)   (cons :nz 5)  (cons :c 2)   (cons :nc 3)
              (cons :nae 2) (cons :nb 3)  (cons :nbe 7) (cons :na 6)
              (cons :nge 12)(cons :nl 13) (cons :ng 14) (cons :nle 15)))
  (let ((v (make-array 23)))
    (aset v 0 (quote rsi))  (aset v 1 (quote rdi))
    (aset v 2 (quote r8))   (aset v 3 (quote r9))
    (aset v 4 (quote rbx))  (aset v 5 (quote rcx))
    (aset v 6 (quote rdx))  (aset v 7 (quote r10))
    (aset v 8 (quote r11))
    ;; V9..V15 SPILL to the stack and V22 (VPC) is unmapped, so VREG-PHYS must
    ;; return NIL for them.  They MUST be written explicitly: make-array
    ;; zero-inits unwritten slots to FIXNUM 0 (GC safety), NOT to NIL, and 0 is
    ;; TRUE in CL -- so (vreg-phys 9) yielded 0, DEST-PHYS-OR-SCRATCH's
    ;; `(or (vreg-phys v) +scratch-reg+)` picked 0 over the scratch register,
    ;; and reg-info then signalled `Unknown register: 0`.  The JIT's flip-safety
    ;; guard turned that signal into an interpret fallback, so the whole class
    ;; of forms that spills past V8 -- CLOS defclass/defmethod dispatch and
    ;; nested LOOP -- silently NEVER ran native.  (build-modus-selfhost.lisp has
    ;; carried this exact fix and its explanation since the self-host work; the
    ;; JIT co-inits were never brought to parity.)
    (aset v 9 nil)  (aset v 10 nil) (aset v 11 nil) (aset v 12 nil)
    (aset v 13 nil) (aset v 14 nil) (aset v 15 nil) (aset v 22 nil)
    (aset v 16 (quote rax)) (aset v 17 (quote r12))
    (aset v 18 (quote r14)) (aset v 19 (quote r15))
    (aset v 20 (quote rsp)) (aset v 21 (quote rbp))
    (setq *vreg-to-x64* v))
  ;; Fn-entry alignment offset.  The JIT page is a STANDALONE mmap (not the ELF
  ;; image), so the translator only uses this to NOP-align emitted fn entries
  ;; RELATIVE to the buffer base — 0 gives clean 16-byte-relative alignment.
  ;; This matches the ANSI gate's co-init (build-ansi-common.lisp), whose
  ;; JIT battery runs native with offset 0.
  (setq *x64-native-code-offset* 0)
  (setq *x64-linux-mode* t)
  ;; RUNTIME JIT globals (limitation #7: file-tail host setf doesn't reach here).
  ;; Match the values the host baked into the image's fixed code so the JIT emits
  ;; consistent gc-check/trampoline code.
  (setq *x64-gc-enabled* t)
  ;; GENERATIONAL GC: the card barrier and the collector arms, as the host
  ;; baked them (build-generic-cli, MODUS_X64_GEN).  A JIT page without the
  ;; barrier would hide its heap stores from the card scan.
  (setq modus.mvm.x64::*x64-gen-gc* " (if (equal (sb-ext:posix-getenv "MODUS_X64_GEN") "0") "nil" "t") ")
  (setq *linux-x64-r14-offset* #x38000000)
  ;; THE PER-THREAD WINDOW must match what the host baked into the image's
  ;; fixed code, for the same reason *x64-gc-enabled* must: a JIT page that
  ;; emitted absolute handler-frame accesses while the surrounding AOT code
  ;; emits FS-relative ones would disagree on any thread whose FS base is not
  ;; zero.  On the MAIN thread the two are the same address either way, which
  ;; is why getting this wrong would be silent.
  ;;
  ;; BOTH HALVES, AND ONLY ONE WAS HERE.  *X64-TLS-WINDOW* is the TRANSLATOR
  ;; half — it emits the FS prefix when the width carries the thread-local bit.
  ;; *TLS-WINDOW* is the COMPILER half — it is what SETS that bit, at
  ;; %TLS-WIDTH / %MV-WIDTH, for an address it can prove lands in the window.
  ;; With only the translator half on, the bit was never set and every
  ;; JIT-compiled MULTIPLE-VALUE-BIND, HANDLER-CASE and UNWIND-PROTECT reached
  ;; the MAIN THREAD's window from whatever thread it ran on.  CLAUDE.md
  ;; recorded that as a stated boundary -- runtime EVAL on a second thread was
  ;; never attempted anyway -- and it is attempted now, because glass is loaded at
  ;; runtime and its RFB server is HANDLER-CASE on a worker thread.
  ;;
  ;; MEASURED BEFORE THE FIX, hosted x64: a JIT-compiled thread body whose
  ;; whole content was (handler-case 222 (t (c) -1)) died reporting an
  ;; MVM CALL-IND with a non-callable target -- an indirect call through a
  ;; handler frame that belonged to another thread-s window.  MULTIPLE-VALUE-
  ;; BIND and LOOP in the same position were fine, which is exactly the shape
  ;; of a shared HANDLER-FRAME STACK rather than a shared MV buffer.
  ;; (No quotation marks in this comment on purpose: it is INSIDE the co-init
  ;; SOURCE STRING, so a double quote here ends the string literal.)
  (setq *x64-tls-window* t)
  (setq *x64-stw* t)
  ;; THE ACTIVE REGION IS PER CPU, and a JIT page's own GC trampoline and
  ;; allocation paths must read it the way the image's do (build-generic-cli
  ;; sets :RUNTIME for the AOT half).  Left at the defvar's NIL they read the
  ;; single cell -- CPU 0's, region 0 -- so a worker's JIT'd collection
  ;; collected MAIN's heap from the worker, and its allocations went there:
  ;; measured as a worker's &rest lists and argument counts corrupting under
  ;; nested HANDLER-CASE (test/hosted-handler-depth.lisp), JIT only.
  (setq *x64-gc-region-percpu* :runtime)
  ;; RESTORE-CTX releases the hosted scheduler lock (+HOSTED-SCHED-LOCK-ADDR+),
  ;; as the image's does.
  (setq *x64-sched-lock-addr* 268439488)
  (setq *tls-window* t)
  ;; LOOP BACK-EDGES THAT CAN PARK (compiler.lisp *PARK-SAFEPOINTS*): a JIT'd
  ;; function holding no raw word stops for a region-0 collection at its loop
  ;; back-edges, not only at an allocation -- or a worker spinning in a loop
  ;; that never allocates holds every collection up (and the process hangs).
  ;; The image's own AOT code keeps the poll-only YIELD.
  (setq *park-safepoints* t)
  ;; THE ACTIVE REGION IS PER-THREAD (build-generic-cli.lisp, NATIVE THREADS
  ;; STEP 3), and a JIT page carries its own copy of the collector.  Left at
  ;; its NIL default here, that copy read the single region word -- region 0's
  ;; -- so a worker whose own region filled inside JIT-compiled code collected
  ;; REGION 0 with its registers: it took the stop-the-world flag, faulted
  ;; mid-collection and never gave it back, and the next poll parked every
  ;; thread.  Boxed-vector churn and TLS on a worker, measured.  Allocation
  ;; inside AOT functions (MAKE-LIST, conses) used the image's own collector
  ;; and was fine, which is why this hid.
  (setq *x64-gc-region-percpu* :runtime)
  ;; handler-case handler paths check for a freshly recovered hardware fault
  ;; (see compile-handler-case / %HC-FAULT-FIXUP).
  (setq *hc-fault-fixup* t)
  (setq *jit-xlate-err-info* nil)
  ;; WS5 #223 / #278: emit the THUNK's li-const as a load from the GC-updated
  ;; constant vector instead of a baked heap address, so a mid-flight
  ;; collection cannot stale a running top-level form's literals.  MUST match
  ;; the host-side (setf modus.mvm.x64::*x64-jit-constvec-p* t) that put the
  ;; vector's BSS word in this image's collector root list — the emitted load
  ;; is only sound because that root exists.
  (setq *x64-jit-constvec-p* t)
  ;; #226 FULL SCOPE is a BUILD-TIME OPT-IN (MODUS_CONSTVEC_FULL=1): every
  ;; JIT li-const goes through the vector, so const-bearing runtime defuns
  ;; (the interpreted-deflate class) install native — ql:quickload drops
  ;; from ~25min to ~45s and is verified end-to-end at that setting.  It is
  ;; NOT the default because the JIT-on ANSI gate exposes a residual
  ;; eval-result corruption under full scope (RUN-TYPEP-DEBUG-TESTS calls a
  ;; fixnum; deterministic repro `gate-bin 11080 11140`, task #226) that
  ;; thunk-only scope does not have.  The optional setq is spliced in by the
  ;; concatenation below when the env knob is set.
"
   ;; #226 is FIXED (the in-image root-address defvar read; see the
   ;; translate-x64 literal-fallback commit), so FULL scope is the DEFAULT —
   ;; it is what makes ql:quickload take ~45s instead of ~25min.  Set
   ;; MODUS_CONSTVEC_FULL=0 to fall back to thunk-only scope.
   (if (let ((v (sb-ext:posix-getenv "MODUS_CONSTVEC_FULL")))
         (and v (string= v "0")))
       ""
       "  (setq *x64-jit-constvec-full-p* t)
")
   ;; Bare-metal x64: the runtime JIT must mirror the BARE baked code, not the
   ;; hosted-Linux defaults set above.  linux-mode is nil (R14 holds the absolute
   ;; bare alloc limit, not an mmap-relative offset).
   ;;
   ;; THE CONS-KIND REJECT FOLLOWS THE IMAGE'S (build-cl-repl-common, MODUS_X64_KINDCHECK):
   ;; ON.  It used to be forced OFF here, because the kind bitmap's offset was then a
   ;; Linux layout constant that addressed the wrong region on bare.  The check now
   ;; reads the offset at run time from the word bare x64 stores
   ;; (EMIT-X64-ADD-KIND-DELTA, #x10000F98), so the reason is gone -- and the JIT
   ;; page's collector (the copy every collection a JIT page's gc-check starts runs)
   ;; went without the guard the image's has: a stack word holding an object's base
   ;; with a cons tag was copied AS A CONS, 16 bytes and a forwarding word over the
   ;; object's header.  Measured on the T420 desk installing loom's libraries: the
   ;; globals table wrecked mid-load, every run, always by a collection started from
   ;; a JIT page (a QEMU watchpoint on the table caught the JIT arena's copy writing
   ;; the forwarding word).
   (if *cli-bare-metal*
       ;; and generational GC as the bare image was built (build-cl-repl-common: on unless
       ;; MODUS_X64_GEN=0)
       (format nil "  (setq *x64-linux-mode* nil)
  (setq modus.mvm.x64::*x64-gen-gc* ~a)
" (if (equal (sb-ext:posix-getenv "MODUS_X64_GEN") "0") "nil" "t"))
       "")
   (if *cli-bare-metal*
       (format nil "  (setq *ws5-force-no-kindcheck* ~a)~%~a"
               (if (equal (sb-ext:posix-getenv "MODUS_X64_KINDCHECK") "0") "t" "nil")
               ;; and a poisoning build's JIT collector poisons too (translate-x64 *X64-GC-POISON*)
               (if (equal (sb-ext:posix-getenv "MODUS_X64_GC_POISON") "1")
                   "  (setq modus.mvm.x64::*x64-gc-poison* t)
"
                   ""))
       "")
   ;; MODUS_X64_THREADS=1 (docs/x64-bare-threads.md): the bare image keeps
   ;; stop-the-world (spinning) and parks at back-edges, and its JIT pages must too.
   (if *cli-bare-metal*
       (if (let ((v (sb-ext:posix-getenv "MODUS_X64_THREADS"))) (and v (string= v "1")))
           "  (setq *x64-gc-region-percpu* nil)
  (setq *x64-sched-lock-addr* nil)
  (setq *x64-stw* t)
  (setq *park-safepoints* t)
"
           "  (setq *x64-gc-region-percpu* nil)
  (setq *x64-sched-lock-addr* nil)
  (setq *x64-stw* nil)
  (setq *park-safepoints* nil)
")
       "")
   (if *cli-win64*
       ;; WIN64-SHIM-VA-PLACEHOLDER is replaced by build-win64-cli with the
       ;; shim's address (it needs boot-win64, which loads after this file).
       ;; Set here, not at top level: init-all-globals resets a top-level setq.
       ;; The window, per-CPU storage and stop-the-world are on, as on Linux;
       ;; *X64-WIN-TLS* turns their FS/GS prefixes into TEB TLS-slot accesses.
       "  (setq modus.mvm.x64::*x64-win-shim-va* WIN64-SHIM-VA-PLACEHOLDER)
  (setq modus.mvm.x64::*x64-win-tls* t)
"
       "")
   "  t)
(in-package :modus.mvm)
")))

;; Baked boot hook + JIT gate.  Appended LAST so its %jit-enabled-p wins over
;; mvm-eval.lisp's base version (last-defun).  When JIT is OFF both defuns are
;; no-ops (%jit-boot-init returns nil, %jit-enabled-p returns nil) so the seam
;; stays inert — and the whole string is "" only when JIT is off would change
;; layout, so we ALWAYS bake these two tiny defuns (JIT-off variant is inert
;; and keeps *use-jit* nil = interpret).
;;; --- AArch64: MVM->aarch64 translator (read + shrink + trim) + co-init ---
;;; Recipe, shrink needle, strip marker and co-init text are verbatim from
;;; mvm/build-ansi-common.lisp — the four ANSI gate runners' source of truth for
;;; this block; only the MODUS_NO_JIT guard is added, to match the x64 branch.
(defvar *translate-aarch64-source*
  (when (and *jit-on* (eq *cli-arch* :aarch64))
    (let ((src (mvm-text "mvm/translate-aarch64.lisp")))
      ;; Shrink the a64-buffer code array default (16M general slots ~ 128MB
      ;; tagged) to 64K — a64-emit grows it on demand, and a 128MB alloc per
      ;; make-a64-buffer would exhaust the image semispace on every JIT page.
      (let ((needle "(code (make-array 16777216 :element-type '(unsigned-byte 32)))")
            (repl   "(code (make-array 65536 :element-type '(unsigned-byte 32)))"))
        (let ((p (search needle src)))
          (unless p (error "CLI-JIT: could not find a64-buffer 16M code default to shrink"))
          (setq src (concatenate 'string (subseq src 0 p) repl
                                 (subseq src (+ p (length needle)))))))
      ;; Strip install-aarch64-translator and the host-only ELF/target-descriptor
      ;; tail after it (refs *target-aarch64*, &key disassemble — not compilable
      ;; in-image).  #211: re-append the package reset the trim cuts off.
      (let ((marker "(defun install-aarch64-translator"))
        (let ((pos (search marker src)))
          (unless pos (error "CLI-JIT: could not find install-aarch64-translator strip marker"))
          (concatenate 'string (subseq src 0 pos)
                       modus.mvm::*build-package-reset-text*
                     (modus.mvm::%source-file-trailer "mvm/translate-aarch64.lisp")))))))

;; AArch64 co-init.  Same role as %init-x64-translator: populate the tables the
;; translator's defvar init-thunks would have filled (limitation #7).  Verbatim
;; from build-ansi-common.lisp's *aarch64-translator-coinit-source*.
;; The hosted layout knobs (MODUS_CONV_DELTA / _CODE_BASE / _HEAP_BASE /
;; _JIT_ARENA_BASE / MODUS_NO_X18), shared with the ANSI gate.
(load (merge-pathnames "hosted-layout-env.lisp"
                       (directory-namestring (truename *load-truename*))))
;; Native threads on the hosted AArch64 and riscv64 CLIs (MODUS_NO_THREADS=1 opts out).
;; Before anything reads *LAYOUT-PLIST*: the co-init text below, the thread
;; group (*CLI-HOSTED-ACTORS-SOURCE*) and every %LAYOUT-IF :A64-THREADS.
(when (and (member *cli-arch* '(:aarch64 :riscv64)) (not *cli-bare-metal*))
  (cl-user::enable-layout-threads))

(defvar *aarch64-jit-coinit-source*
  (when (and *jit-on* (eq *cli-arch* :aarch64)) (concatenate 'string "
(declaim (overridable %init-aarch64-translator))
(defun %init-aarch64-translator ()
  (let ((map (make-array 23)))
    (aset map 0 0) (aset map 1 1) (aset map 2 2) (aset map 3 3)
    (aset map 4 19) (aset map 5 20) (aset map 6 21) (aset map 7 22) (aset map 8 23)
    (aset map 9 6) (aset map 10 7) (aset map 11 4) (aset map 12 5)
    (aset map 13 8) (aset map 14 nil) (aset map 15 nil)
    (aset map 16 0) (aset map 17 24) (aset map 18 25) (aset map 19 26)
    (aset map 20 31) (aset map 21 29) (aset map 22 nil)
    (setq *a64-vreg-to-phys* map)
  (setq *a64-x18-base* t))   ; x18 = convention base (translate-aarch64), a defvar whose init never runs in-image; the layout text below may turn it off
  ;; Hosted Linux preempts: YIELD (every loop back-edge) as SEV+WFE cost 18 cycles
  ;; per iteration on the A76 (2026-09-18), so the runtime JIT emits NOP for it.
  (setq *aarch64-yield-nop* t)
  ;; *mvm-label-counter* is a (defvar ... 0) whose init-thunk does NOT run at
  ;; boot (CLAUDE.md item 7) -> nil at runtime; translate-aarch64's (incf ...)
  ;; would crash.  The compiler does not use it, so nothing else initialises it.
  (when (null *mvm-label-counter*) (setq *mvm-label-counter* 0))
  ;; CRITICAL for the JIT: *aarch64-stack-align-16* gates :push/:pop codegen.
  ;; nil (its runtime default) emits the bare-metal str/ldr pre-index pair which
  ;; MISALIGNS SP to 8-mod-16 -> Linux EL0 SP-alignment fault (SIGBUS) on the
  ;; next SP access.  The host-side setf does not reach runtime (item 7), so set
  ;; it here for JIT-translated code.  *aarch64-linux-mode* likewise, so any
  ;; TRAP codegen emits Linux syscalls.
  (setq *aarch64-stack-align-16* t)
  (setq *aarch64-linux-mode* t)
  ;; The hosted layout (docs/macos-hosting.md) — the runtime twin of
  ;; APPLY-LAYOUT-HOST: code compiled at runtime must agree with the fixed code
  ;; on where the region is, which heap and arena, and whether x18 is the base.
" (layout-coinit-text)
   ;; LOOP BACK-EDGES THAT CAN PARK (compiler.lisp *PARK-SAFEPOINTS*), as the
   ;; x86-64 co-init does: a JIT'd function holding no raw word stops for a
   ;; region-0 collection at its loop back-edges, or a worker spinning in a
   ;; loop that never allocates holds every collection up (and the process
   ;; hangs, test/stw-spinning-worker.lisp).  Only with threads (the layout
   ;; text above set *A64-TLS-WINDOW*); the image's AOT code keeps YIELD, and
   ;; bare metal is untouched.
   (if *cli-bare-metal*
       ""
       "  (setq *park-safepoints* *a64-tls-window*)
")
   "  t)
")))

(defun %strip-global-inits (text)
  "TEXT with every top-level (DEFVAR name INIT ...) / (DEFPARAMETER name INIT
   ...) given NIL for INIT.  For host source baked into an image whose
   KERNEL-MAIN runs every initform at boot: the native 68k tier bakes
   translate-68k.lisp, whose initforms are the BUILD's (they read its
   environment, build its tables, hold its code vectors), and with them in the
   image the REPL's globals table was corrupt at the first prompt (bisected:
   the translator alone does it).  Its configuration comes from %N68-COINIT."
  (let ((out (make-string-output-stream)) (i 0) (n (length text)))
    (labels ((skip-ws (j)
               ;; past whitespace and ; comments
               (loop
                 (cond ((>= j n) (return j))
                       ((member (char text j) '(#\Space #\Tab #\Newline #\Return)) (incf j))
                       ((char= (char text j) #\;)
                        (loop while (and (< j n) (char/= (char text j) #\Newline)) do (incf j)))
                       (t (return j)))))
             (skip-form (j)
               ;; index just past the form starting at J (after whitespace and comments)
               (setq j (skip-ws j))
               (let ((depth 0))
                 (loop
                   (when (>= j n) (return j))
                   (let ((c (char text j)))
                     (cond
                       ((char= c #\") (incf j)
                        (loop while (and (< j n) (char/= (char text j) #\"))
                              do (incf j (if (char= (char text j) #\\) 2 1)))
                        (incf j))
                       ((char= c #\;) (loop while (and (< j n) (char/= (char text j) #\Newline)) do (incf j)))
                       ((and (char= c #\#) (< (1+ j) n) (char= (char text (1+ j)) #\\)) (incf j 3))
                       ((char= c #\() (incf depth) (incf j))
                       ;; a ) at depth 0 closes the DEFVAR, not this form
                       ((char= c #\)) (when (zerop depth) (return j))
                        (decf depth) (incf j) (when (zerop depth) (return j)))
                       ((and (zerop depth) (member c '(#\Space #\Tab #\Newline #\Return))) (return j))
                       (t (incf j))))))))
      (loop
        (let ((p (let ((a (search (format nil "~%(defvar ") text :start2 i))
                       (b (search (format nil "~%(defparameter ") text :start2 i)))
                   (if (and a b) (min a b) (or a b)))))
          (unless p (write-string text out :start i) (return))
          (let* ((head-end (+ p 1 (if (string= "(defvar " text :start2 (1+ p) :end2 (+ p 9)) 8 14)))
                 (name-end (skip-form head-end))
                 (k (skip-ws name-end)))
            (if (or (>= k n) (char= (char text k) #\)))
                ;; (defvar name) -- no initform
                (progn (write-string text out :start i :end name-end) (setq i name-end))
                (let ((init-end (skip-form name-end)))
                  (write-string text out :start i :end name-end)
                  (write-string " nil" out)
                  (setq i init-end)))))))
    (get-output-stream-string out)))

;;; THE NATIVE 68K TIER (mvm/jit-68k-native.lisp): a runtime DEFUN translated by
;;; the image's own emitter, translate-68k.lisp, baked here for every 68k image
;;; with the threaded JIT (MODUS_68K_JIT=1; jit-68k.lisp tries it first).  The hosted CLI
;;; (*CLI-68K-HOSTED-TIER*) bakes the translator alone here, its tier in the late slot.
;;; MODUS_68K_NATIVE=0 leaves it out.  The translator's DEFVARs carry the BUILD's
;;; values (its environment, its tables) and an image runs every initform at
;;; boot, so they are stripped and the calls to SB-EXT:POSIX-GETENV pointed at a
;;; stand-in; the emitter's settings are filled in when BUILD-IMAGE compiles,
;;; after the target is configured (cross.lisp LATE-SOURCE-FILL).
(defun %68k-native-tier-p ()
  (and *cli-68k-jit*
       (not (equal (sb-ext:posix-getenv "MODUS_68K_NATIVE") "0"))))

(defun %68k-native-tier-source ()
  (pushnew (cons "'(:n68-coinit :pending)" 'modus.mvm::m68k-native-coinit-text)
           modus.mvm::*late-source-fills* :test #'equal)
  (let ((tr (mvm-text "mvm/translate-68k.lisp")) (old "(sb-ext:posix-getenv "))
    (loop for p = (search old tr) while p
          do (setq tr (concatenate 'string (subseq tr 0 p) "(%n68-no-getenv "
                                   (subseq tr (+ p (length old))))))
    (concatenate 'string (%strip-global-inits tr) (string #\Newline)
                 (if *cli-68k-hosted-tier*
                     ;; the tier itself is in the late slot; what the translator calls is here
                     "(defun %n68-no-getenv (name) (declare (ignore name)) nil)"
                     (mvm-text "mvm/jit-68k-native.lisp"))
                 (string #\Newline))))

;;; THE NATIVE i386 TIER (mvm/jit-i386-native.lisp): the 68k native tier's design
;;; on i386.  MODUS_I386_JIT=1 bakes translate-i386.lisp (up to the host-only
;;; INSTALL-I386-TRANSLATOR tail, its DEFVAR initforms stripped as the 68k
;;; tier's are) into the translator slot, and jit-i386-native.lisp into the
;;; late slot (it overrides mvm-eval's %RUNTIME-DEFUN-HOOK and
;;; %JIT-EAGER-ALL).  The emitter's settings are filled in when BUILD-IMAGE
;;; compiles (I386-NATIVE-COINIT-TEXT).  build-i386-cli.lisp sets
;;; *I386-NATIVE-TIER* so the image carries the export table and the root.
(defun %i386-native-tier-p ()
  *cli-i386-jit*)

(defun %i386-native-tier-source ()
  (pushnew (cons "'(:n386-coinit :pending)" 'modus.mvm.i386::i386-native-coinit-text)
           modus.mvm::*late-source-fills* :test #'equal)
  (let* ((src (mvm-text "mvm/translate-i386.lisp"))
         (marker "(defun install-i386-translator")
         (pos (search marker src)))
    (unless pos (error "i386 native tier: no INSTALL-I386-TRANSLATOR strip marker"))
    (concatenate 'string
                 (%strip-global-inits (subseq src 0 pos))
                 modus.mvm::*build-package-reset-text*
                 (modus.mvm::%source-file-trailer "mvm/translate-i386.lisp")
                 (string #\Newline))))

;;; THE NATIVE PowerPC TIER (mvm/jit-ppc-native.lisp): the i386 tier's design on
;;; ppc32.  On by default in the hosted CLI (*CLI-PPC-JIT-DEFAULT*, build-ppc32-cli.lisp;
;;; MODUS_PPC_JIT=0 off), asked for by the bare Mac (=1).  It bakes translate-ppc.lisp (up to its host-only tail,
;;; at PPC-NATIVE-STATE-NAME-P, DEFVAR initforms stripped) into the translator
;;; slot, and jit-ppc-native.lisp into the late slot.  The emitter's settings
;;; are filled in when BUILD-IMAGE compiles (PPC-NATIVE-COINIT-TEXT).  The build
;;; sets *PPC-NATIVE-TIER* so the image carries the export table.
(defun %ppc-native-tier-p ()
  (and (eq *cli-arch* :ppc32)
       (let ((knob (sb-ext:posix-getenv "MODUS_PPC_JIT")))
         (if (boundp '*cli-ppc-jit-default*)
             (not (equal knob "0"))
             (equal knob "1")))))

(defun %ppc-native-tier-source ()
  (pushnew (cons "'(:nppc-coinit :pending)" 'modus.mvm::ppc-native-coinit-text)
           modus.mvm::*late-source-fills* :test #'equal)
  (let* ((src (mvm-text "mvm/translate-ppc.lisp"))
         (marker "(defun ppc-native-state-name-p")
         (pos (search marker src)))
    (unless pos (error "ppc native tier: no PPC-NATIVE-STATE-NAME-P strip marker"))
    (concatenate 'string
                 (%strip-global-inits (subseq src 0 pos))
                 modus.mvm::*build-package-reset-text*
                 (modus.mvm::%source-file-trailer "mvm/translate-ppc.lisp")
                 (string #\Newline))))

;;; THE NATIVE arm32 TIER (mvm/jit-arm32-native.lisp): the PowerPC tier's design on
;;; arm32.  On by default in the hosted CLI (*CLI-ARM32-JIT-DEFAULT*, build-arm32-cli.lisp;
;;; MODUS_ARM32_JIT=0 off), asked for by the bare images (=1).  It bakes
;;; translate-arm32.lisp (up to its installers, at INSTALL-ARM32-TRANSLATOR, DEFVAR initforms stripped) into the translator slot, and
;;; jit-arm32-native.lisp into the late slot.  The emitter's settings are filled in when
;;; BUILD-IMAGE compiles (ARM32-NATIVE-COINIT-TEXT); the build sets *ARM32-NATIVE-TIER*
;;; so the image carries the export table, and the bare boot stub keeps the code area.
(defun %arm32-native-tier-p ()
  (and (eq *cli-arch* :arm32)
       (let ((knob (sb-ext:posix-getenv "MODUS_ARM32_JIT")))
         (if (boundp '*cli-arm32-jit-default*)
             (not (equal knob "0"))
             (equal knob "1")))))

(defun %arm32-native-tier-source ()
  (pushnew (cons "'(:narm-coinit :pending)" 'modus.mvm::arm32-native-coinit-text)
           modus.mvm::*late-source-fills* :test #'equal)
  (let* ((src (mvm-text "mvm/translate-arm32.lisp"))
         (marker "(defun install-arm32-translator")
         (pos (search marker src)))
    (unless pos (error "arm32 native tier: no INSTALL-ARM32-TRANSLATOR strip marker"))
    (concatenate 'string
                 (%strip-global-inits (subseq src 0 pos))
                 modus.mvm::*build-package-reset-text*
                 (modus.mvm::%source-file-trailer "mvm/translate-arm32.lisp")
                 (string #\Newline))))

;;; THE NATIVE RISC-V TIER (mvm/jit-riscv-native.lisp): the same design on hosted RV64 and RV32.
;;; On by default (MODUS_RV64_JIT=0, MODUS_RV32_JIT=0 off).  translate-riscv.lisp (up to its host-only tail, at
;;; RISCV-NATIVE-STATE-NAME-P, DEFVAR initforms stripped) goes into the translator slot and
;;; jit-riscv-native.lisp into the late slot.  The emitter's settings are filled in when
;;; BUILD-IMAGE compiles (RISCV-NATIVE-COINIT-TEXT); the build sets *RISCV-NATIVE-TIER* so the
;;; image carries the export table.
(defun %rv-native-tier-p ()
  (let ((knob (case *cli-arch* (:riscv64 "MODUS_RV64_JIT") (:riscv32 "MODUS_RV32_JIT"))))
    (and knob (not (equal (sb-ext:posix-getenv knob) "0")))))

(defun %rv-native-tier-source ()
  (pushnew (cons "'(:nrv-coinit :pending)" 'modus.mvm::riscv-native-coinit-text)
           modus.mvm::*late-source-fills* :test #'equal)
  (let* ((src (mvm-text "mvm/translate-riscv.lisp"))
         (marker "(defun riscv-native-state-name-p")
         (pos (search marker src)))
    (unless pos (error "riscv native tier: no RISCV-NATIVE-STATE-NAME-P strip marker"))
    (concatenate 'string
                 (%strip-global-inits (subseq src 0 pos))
                 modus.mvm::*build-package-reset-text*
                 (modus.mvm::%source-file-trailer "mvm/translate-riscv.lisp")
                 (string #\Newline))))

;;; The assembled translator slot, spliced into *all-runtime-source* and
;;; *full-source* as ONE unit.  Both arches: <encoder?> <translator> <co-init>,
;;; each followed by a newline — byte-identical on x64 to the three separate
;;; (or *x64-...* "") + newline pairs this replaced.
(defvar *cli-arch-jit-translator-source*
  (cond
    ((eq *cli-arch* :x64)
     (concatenate 'string
       (or *x64-asm-source* "")       (string #\Newline)
       (or *translate-x64-source* "") (string #\Newline)
       (or *jit-coinit-source* "")    (string #\Newline)))
    ((eq *cli-arch* :aarch64)
     (concatenate 'string
       ""                                  (string #\Newline)
       (or *translate-aarch64-source* "")  (string #\Newline)
       (or *aarch64-jit-coinit-source* "") (string #\Newline)))
    ;; i386: no in-image JIT translator — see the *JIT-ON* comment above.
    ;; i386 / riscv64: no in-image JIT translator — see the *JIT-ON* comment.
    ((%68k-native-tier-p) (%68k-native-tier-source))
    ((%i386-native-tier-p) (%i386-native-tier-source))
    ((%ppc-native-tier-p) (%ppc-native-tier-source))
    ((%arm32-native-tier-p) (%arm32-native-tier-source))
    ((%rv-native-tier-p) (%rv-native-tier-source))
    ((member *cli-arch* '(:i386 :riscv64 :riscv32 :arm32 :68k :ppc32)) "")
    (t (error "build-cli-common: unknown *cli-arch* ~S ~
               (want :x64, :aarch64, :i386, :riscv64, :riscv32, :arm32, :68k or :ppc32)"
              *cli-arch*))))

;;; THE BUILDER CLI (MODUS_BUILDER=1, x64 with the JIT): the same CLI plus the
;;; cross tooling modus-sh carries -- targets, cross.lisp's BUILD-IMAGE, the boot
;;; descriptors, the AArch64 and RV32 translators (mvm/selfhost-tooling.lisp) --
;;; and mvm/builder.lisp's %BUILDER-BUILD-IMAGE, which a build script calls in
;;; place of BUILD-IMAGE on a modus host.  So this image runs the build scripts
;;; that SBCL runs, with a JIT for the scripts' own code, and builds modus.
;;; Spliced into the translator slot: after the x64 translator it needs, and
;;; inside the text the defun scanner registers.
(defvar *cli-builder-p*
  (and *jit-on* (eq *cli-arch* :x64)
       (equal (sb-ext:posix-getenv "MODUS_BUILDER") "1")))
;; ... and its own frames are zeroed on entry (translate-x64 *X64-ZERO-FRAMES*), so
;; a dead build phase's data is not kept alive by a stale frame slot: the builder
;; is what must fit a small heap.  Only the builder image's code: the image it
;; builds is translated with the flag at its default, as SBCL's is.
(when *cli-builder-p*
  (let ((s (find-symbol "*X64-ZERO-FRAMES*" "MODUS.MVM.X64")))
    (when s (setf (symbol-value s) t))))
(when *cli-builder-p*
  (load (merge-pathnames "selfhost-tooling.lisp" (merge-pathnames "mvm/" *modus-base*)))
  (setf *cli-arch-jit-translator-source*
        (concatenate 'string *cli-arch-jit-translator-source*
                     *selfhost-cross-tooling-source*
                     (mvm-text "mvm/builder.lisp") (string #\Newline))))

;; Hosted x64 only: fill the cons-kind delta word if this image's boot stub left it
;; zero, before the JIT can read it (%CORE-KINDBITMAP-DELTA, in the hosted text).
(defun x64-kind-delta-init-form ()
  (if *cli-bare-metal* "" "(%core-kindbitmap-delta) "))

;;; ARCH SLOT — boot hook + JIT gate.  Appended LAST so its %jit-enabled-p wins
;;; over mvm-eval.lisp's base version (last-defun-wins).  When JIT is OFF both
;;; defuns are inert; the two tiny defuns are ALWAYS baked (an empty string here
;;; would shift layout).
;;;
;;; The arch difference is real: aarch64 must additionally select the back-end
;;; (*jit-target-arch*) and enable *aarch64-jit-mode*, under which in-module
;;; +op-fn-addr+ emits a RELOCATABLE MOVZ/MOVK quad instead of the placeholder
;;; that apply-aarch64-fn-addr-patches fixes up at image-assembly time — which
;;; the runtime JIT never runs, so every JIT-built closure would get slot 0 =
;;; literal 0 and trap in +op-call-ind+ before its body (WS5 #207 / 21347e4).
;;; x64 is structurally immune: its in-module fn-addr is a PC-relative LEA+OR-3,
;;; with nothing to patch.
(defvar *jit-boot-source*
  (cond
    ;; JIT off still needs the HOSTED LAYOUT (docs/macos-hosting.md): the
    ;; in-image compiler serves the interpreter too, and bytecode it compiles
    ;; must name the region where it really is.  Without this a moved-layout
    ;; JIT-off image (the first native macOS build) faulted on the MV-count
    ;; slot's old address the first time it evaluated a form.
    ((and (not *jit-on*) (eq *cli-arch* :aarch64))
     (concatenate 'string "
(defun %jit-boot-init ()
" (layout-coinit-text) "  nil)
"))
    ;; riscv64's own tier is not this one (*JIT-ON* is off), but the in-image compiler still
    ;; needs the layout: which slots are per-thread, above all.
    ((and (eq *cli-arch* :riscv64) cl-user::*layout-threads*)
     (concatenate 'string "
(defun %jit-boot-init ()
" (rv64-layout-coinit-text) "  nil)
"))
    ((not *jit-on*)
     "
(defun %jit-boot-init () nil)
")
    ((and (eq *cli-arch* :x64) *cli-builder-p*)
     ;; the builder CLI also configures its foreign translators at boot, as
     ;; modus-sh does (their globals' DEFVAR inits never run in-image)
     (format nil "
(defun %jit-boot-init () ~A(%init-x64-translator) (%builder-boot-init) (setq *use-jit* t) t)
(defun %jit-enabled-p () (and (boundp (quote *use-jit*)) *use-jit*))
" (x64-kind-delta-init-form)))
    ((eq *cli-arch* :x64)
     (format nil "
(defun %jit-boot-init () ~A(%init-x64-translator) (setq *use-jit* t) t)
(defun %jit-enabled-p () (and (boundp (quote *use-jit*)) *use-jit*))
" (x64-kind-delta-init-form)))
    (t
     (concatenate 'string
      "
(defun %jit-boot-init ()
  (%init-aarch64-translator)
  (setq *aarch64-jit-mode* t)
  (setq *jit-target-arch* :aarch64)
  ;; #281: the set-bit emitters read *aarch64-gc-bitmap-enabled* AT EMIT TIME,
  ;; and the build script's (setf ... t) is HOST-side only — at runtime the
  ;; defvar reads NIL (Limitation 7), so every runtime-JIT'd alloc skipped its
  ;; object-start/cons-kind bit.  The validating collector then REFUSES to
  ;; forward any reference to those objects (scan_word bitmap gate), leaving
  ;; stale from-space pointers: a runtime DEFMETHOD's specializer list is
  ;; JIT-materialized, so every runtime-defined GF lost dispatch at the first
  ;; collection.  Enable it here, where the runtime JIT comes up — gated on
  ;; %gc-bitmap-init actually having published a bitmap base, so an image
  ;; without reserved bitmaps stays off instead of emitting wild stores.
  (when (> (mem-ref #x10000E18 :u64) 0)
    (setq *aarch64-gc-bitmap-enabled* t)
    ;; #282 root cause, the SIBLINGS of the #281 flag: the :gc-check emitter
    ;; (translate-aarch64.lisp op-gc-check) picks its arm from THREE more
    ;; host-side-only defvars.  At runtime all read NIL (Limitation 7), so
    ;; every runtime-JIT'd page's gc-check took the legacy fallback arm --
    ;; `b.cc +2; BRK #1` -- a check that TRAPS instead of calling the
    ;; collector.  Any JIT'd code whose own allocation crossed the heap
    ;; limit died (SIGTRAP raw, or SIGSEGV/garbage downstream when the
    ;; trap recovery left corrupt state): the whole heavy-load
    ;; shape-dependent fault family.  Setting these makes runtime-emitted
    ;; gc-checks use the same `b.lo skip; BLR x28` the baked code uses --
    ;; x28 (the trampoline VA) is loaded once at boot by the Linux entry.
    ;; Mirrors build-rpi-cl-repl.lisp:884-888, which does these setqs at
    ;; runtime for the board image.
"
      ;; *AARCH64-LINUX-MODE* IS NOT ONE OF THE UNIVERSAL FLAGS.  The other four
      ;; settings in this block are the same on every aarch64 target; this one
      ;; selects which TRAP ARM the runtime translator emits, and on bare metal
      ;; the Linux arm is a syscall instruction with no kernel to service it.
      ;;
      ;; Found 2026-08-31 on QEMU virt.  build-cl-repl-common's
      ;; *RPI-JIT-COINIT-OVERRIDE* correctly sets it NIL — and then THIS defun,
      ;; which CALLS %init-aarch64-translator as its first act and runs the
      ;; setqs after, put it straight back to T.  Net effect on both bare-metal
      ;; aarch64 images: every runtime-JIT'd (write-char-serial c) emitted
      ;; `svc #0` (write(2)) instead of a UART store, and %mmap-exec-page's
      ;; runtime arm emitted mmap.  The image's BAKED code is unaffected (the
      ;; host flag is NIL for these builds), so it only bites code the JIT
      ;; emits — which is why it stayed invisible while the JIT was translating
      ;; nothing.  Symptom once the constvec fix let the JIT engage: the probe
      ;; printed everything routed through baked DEFUNs and then died at the
      ;; first JIT-INLINED intrinsic, PROGRAM-ERROR from the SVC's exception.
      (if *cli-bare-metal*
          "    ;; BARE METAL: no OS to service an SVC — keep the bare-metal
    ;; trap arms (UART MMIO store, bump-allocated exec pages).
    (setq *aarch64-linux-mode* nil)
"
          "    (setq *aarch64-linux-mode* t)
")
      "    (setq *aarch64-gc-native-mcgc* t)
    (setq *aarch64-gc-trampoline-label* 1)
    ;; #282 layer 2: route JIT-mode li-const through the GC-updated constant
    ;; VECTOR instead of baking the pool object's heap address into the
    ;; instruction stream.  A baked address is only re-baked when the seam
    ;; re-enters the thunk, so a collection that fires WHILE the thunk runs
    ;; (any long loop) left the rest of that run reading stale from-space.
    ;; Gated on the same published-bitmap check as the flags above: the
    ;; indirection is only correct when the collector is actually forwarding
    ;; the root at #x10000FD0, which only the native trampoline does.
    ;; Zero the root before enabling: %jit-constvec treats 0 as
    ;; no-vector-installed, the safe state.  On Linux the BSS already reads 0;
    ;; this costs one store and keeps the hosted and bare-metal init identical.
    (setf (mem-ref #x10000FD0 :u64) 0)
    (setq *aarch64-jit-constvec-p* t))
  ;; #307: a runtime-JIT page may arm a REAL handler frame only if this image's
  ;; boot stub recorded the push/pop helpers' VAs.  Gate on the slot itself
  ;; rather than on a build-time flag -- a zero there means an image linked
  ;; before the boot stub learned to write it, and BLR-ing through a zero is a
  ;; wild branch.  Without this the JIT rejects every page containing an
  ;; unwind-protect / handler-case / dynamic binding: the pure loop is 1 ms per
  ;; 200k iterations and the unwind-protect loop was 7824 ms.
  (when (> (mem-ref #x10000F90 :u64) 0)
    (setq *aarch64-jit-handler-va-slots-p* t))
  (setq *use-jit* t)
  ;; LINKAGE CELLS (proper CL late binding for out-of-module native CALLs):
  ;; route each caller's call through a stable per-name cell so a callee
  ;; (re)definition is seen by all callers.  Set here to defeat Limitation 7
  ;; (the defvar initform does not run at boot).  Unconditional — independent of
  ;; the GC-bitmap guard above.
  (setq *jit-linkage-cells* t)
  t)
(defun %jit-enabled-p () (and (boundp (quote *use-jit*)) *use-jit*))
"))))

(defvar *stage2-test-source* "
;; Multiply overflow promotion regression probes (compiled native mul-checked).
(defun %nat-mul-20 () (* 10000000000 10000000000))    ; bignum 10^20
(defun %nat-mul-small () (* 12345 678))               ; fixnum 8369910
;; Runtime EVAL of a defun-with-param then call it; guards the intern
;; composite-key %fixnum-* fix.  Expect 6.
(defun %s2-defun-add () (mvm-eval-forms (list (list (quote defun) (quote g) (list (quote y)) (list (quote +) (quote y) 1)) (list (quote g) 5))))
;; Direct emit+fetch round-trip probe for a u64 immediate (isolates the
;; bytecode encoder/decoder from compile-integer).
(defun %ws1-u64rt (imm)
  (let ((buf (make-mvm-buffer :bytes (make-array 16))))
    (mvm-emit-u64 buf imm)
    (let ((bc (mvm-buffer-used-bytes buf)))
      (list (aref bc 0) (aref bc 1) (aref bc 2) (aref bc 3)
            (aref bc 4) (aref bc 5) (aref bc 6) (aref bc 7)
            (quote =>) (fetch-u64 bc 0)))))
(defun %ws1-rt-neg10 () (%ws1-u64rt -10))
(defun %ws1-rt-pos10 () (%ws1-u64rt 10))
(defun %ws1-ev (v) (mvm-eval-forms (list v)))
(defun %ws1-halves-of (v)
  (list (quote v=) v
        (quote lo) (* (logand v 2147483647) 2)
        (quote hi) (logand (ash v -31) 4294967295)))
(defun %ws1-v2w (v) (%val->word v))
(defun %ws1-w2v (w) (%word->val w))
(defun %ws1-roundtrip (v) (%word->val (%val->word v)))
(defun %s2-if-false () (mvm-eval (list (quote if) (list (quote >) 1 2) 100 200)))
(defun %s2-eq-false () (mvm-eval (list (quote if) (list (quote =) 1 2) 100 200)))
(defun %s2-nested () (mvm-eval (list (quote +) (list (quote *) 2 3) (list (quote -) 10 4))))
(defun %s2-add () (mvm-eval (list (quote +) 1 2)))
(defun %s2-mul () (mvm-eval (list (quote *) 3 4)))
(defun %s2-sub () (mvm-eval (list (quote -) 10 3)))
(defun %s2-if  () (mvm-eval (list (quote if) (list (quote <) 1 2) 100 200)))
;; STAGE 3 (drop-native model): mvm-eval calling other BYTECODE functions.
;; A helper defun + an expression that calls it — bytecode->bytecode CALL,
;; no marshalling, one value representation.
(defun %s2-call-helper ()
  ;; (defun sq (x) (* x x)) (sq 7) -> 49
  (mvm-eval-forms (list (list (quote defun) (quote sq) (list (quote x))
                           (list (quote *) (quote x) (quote x)))
                     (list (quote sq) 7))))
(defun %s2-call-two ()
  ;; (defun add3 (a b c) (+ a (+ b c))) (add3 10 20 30) -> 60
  (mvm-eval-forms (list (list (quote defun) (quote add3) (list (quote a) (quote b) (quote c))
                           (list (quote +) (quote a) (list (quote +) (quote b) (quote c))))
                     (list (quote add3) 10 20 30))))
(defun %s2-recursion ()
  ;; (defun fact (n) (if (< n 2) 1 (* n (fact (- n 1))))) (fact 5) -> 120
  (mvm-eval-forms (list (list (quote defun) (quote fact) (list (quote n))
                           (list (quote if) (list (quote <) (quote n) 2)
                                 1
                                 (list (quote *) (quote n)
                                       (list (quote fact) (list (quote -) (quote n) 1)))))
                     (list (quote fact) 5))))
;; WS1.0 spike: the value<->word reinterpret boundary (unified representation).
(defun %ws10-word-of-1 () (%val->word 1))            ; raw word of fixnum 1 = 2
(defun %ws10-fixnum-rt () (%word->val (%val->word 42))) ; round-trip fixnum -> 42
(defun %ws10-cons-rt ()
  ;; THE key test: reinterpret a real cons to its raw word and back; identity
  ;; (eq) must survive -> the boundary is non-copying = no marshalling.
  (let ((c (cons 11 22)))
    (eq c (%word->val (%val->word c)))))
(defun %ws10-cons-rt-car ()
  ;; after the round-trip, the reconstructed cons must still car/cdr correctly.
  (let* ((c (cons 11 22)) (c2 (%word->val (%val->word c))))
    (list (car c2) (cdr c2))))                       ; want (11 22)
(defun %ws10-mutate-through ()
  ;; mutate via the reconstructed pointer; the ORIGINAL must see it (shared,
  ;; not a copy) -> proves heap-sharing / identity end to end.
  (let* ((c (cons 11 22)) (c2 (%word->val (%val->word c))))
    (rplaca c2 99)
    (car c)))                                        ; want 99
;; A real NATIVE runtime function (compiled into the image, in the sft), NOT in
;; any mvm-eval module — the target for the WS1 runtime-call bridge.
(defun %rt-double (x) (* x 2))
(defun %rt-add3 (a b c) (+ a (+ b c)))
(defun %rt-carplus (c) (+ (car c) (cdr c)))   ; takes a CONS arg
(defun %rt-mkpair (a b) (cons a b))           ; returns a CONS
;; WS1 milestone: mvm-eval calling a real native runtime function (no marshalling).
(defun %ws1-call-native ()
  (mvm-eval-forms (list (list (quote %rt-double) 21))))      ; want 42
(defun %ws1-call-native3 ()
  (mvm-eval-forms (list (list (quote %rt-add3) 10 20 30))))  ; want 60
(defun %ws1-call-native-nested ()
  ;; native call whose arg is itself a native call -> proves value flow across
  ;; the bridge composes.
  (mvm-eval-forms (list (list (quote %rt-double)
                           (list (quote %rt-double) 5)))))  ; want 20
;; WS1 structure: aligned op-cons/op-car on the real heap.
(defun %ws1-cons-car ()
  ;; pure in-interpreter: op-cons then op-car (no native call) -> 11
  (mvm-eval-forms (list (list (quote car) (list (quote cons) 11 22)))))
(defun %ws1-cons-arg ()
  ;; mvm-eval builds a CONS and passes it to a NATIVE fn that cars/cdrs it ->
  ;; proves the interpreter's cons is a real native cons (no marshalling) -> 30
  (mvm-eval-forms (list (list (quote %rt-carplus) (list (quote cons) 10 20)))))
(defun %ws1-cons-return ()
  ;; native fn RETURNS a cons; mvm-eval should hand back a real (7 . 8)
  (mvm-eval-forms (list (list (quote %rt-mkpair) 7 8))))
;; Frontier batch: map what the aligned model handles vs what needs work.
;; Returns a list of results; labels/expected printed from the test script
;; (no string literals here — they would terminate the source-string).
(defun %ws1-try (form)
  (handler-case (mvm-eval-forms (list form))
    (error (e) (list :err e))))
;; WS1 strings/vectors (interpreter-internal, make-mvm-object basis).
(defun %ws1-vec-const ()  ; constant index -> obj-ref
  (mvm-eval-forms (list (list (quote aref) (vector 10 20 30) 1))))         ; 20
(defun %ws1-vec-var ()    ; variable index -> aref opcode
  (mvm-eval-forms (list (list (quote let) (list (list (quote i) 2))
                           (list (quote aref) (vector 10 20 30) (quote i)))))) ; 30
(defun %ws1-str-aref ()   ; string elt via obj-ref + code-char wrap
  (mvm-eval-forms (list (list (quote aref) \"abc\" 1))))                   ; #\b
(defun %ws1-vec-fn-var () ; variable index via function param (isolate let vs aref)
  (mvm-eval-forms (list (list (quote defun) (quote g) (list (quote n))
                           (list (quote aref) (vector 10 20 30) (quote n)))
                     (list (quote g) 2))))                              ; 30
(defun %ws1-aref-raw ()   ; direct aref-opcode test: build vec, var idx from arith
  (mvm-eval-forms (list (list (quote aref) (vector 10 20 30) (list (quote + ) 1 1))))) ; 30
;; WS1 #2: native strings cross the bridge to NATIVE string functions.
(defun %ws1-str-length () (mvm-eval-forms (list (list (quote length) \"hello\"))))  ; 5
(defun %ws1-str-char ()   (mvm-eval-forms (list (list (quote char) \"hello\" 1))))   ; #\e
(defun %ws1-str-upcase () (mvm-eval-forms (list (list (quote string-upcase) \"abc\")))) ; -> ABC
;; NATIVE objects cross the bridge: vector length + FLOAT arithmetic.
(defun %ws1-vec-len ()   (mvm-eval-forms (list (list (quote length) (vector 10 20 30))))) ; 3
(defun %ws1-float-add () (mvm-eval-forms (list (list (quote +) 1.5 2.5))))   ; 4.0
(defun %ws1-float-mul () (mvm-eval-forms (list (list (quote *) 2.0 3.0))))   ; 6.0
(defun %ws1-float-lit () (mvm-eval-forms (list 1.5)))                        ; 1.5 (literal round-trip)
(defun %ws1-float-1arg () (mvm-eval-forms (list (list (quote %rt-double) 1.5))))      ; 3.0 (1 float arg via bridge)
(defun %ws1-float-3arg () (mvm-eval-forms (list (list (quote %rt-add3) 1.0 2.0 3.0)))) ; 6.0 (3 float args)
(defun %ws1-float-2lit () (mvm-eval-forms (list (list (quote list) 1.5 2.5))))         ; (1.5 2.5) build 2 floats
(defun %ws1-2cons () (mvm-eval-forms (list (list (quote cons) 1.0 2.0))))              ; (1.0 . 2.0) 2 floats via cons
(defun %ws1-2cons-fix () (mvm-eval-forms (list (list (quote cons) 100 200))))          ; (100 . 200) 2 fixnums via cons (control)
;; Isolate build-vs-print: these don't PRINT the floats.
(defun %ws1-consp2f () (mvm-eval-forms (list (list (quote consp) (list (quote cons) 1.0 2.0))))) ; T if build ok
(defun %ws1-floatp1 () (mvm-eval-forms (list (list (quote floatp) (list (quote car) (list (quote cons) 1.0 2.0)))))) ; T
(defun %ws1-floatp2 () (mvm-eval-forms (list (list (quote floatp) (list (quote cdr) (list (quote cons) 1.0 2.0)))))) ; T if 2nd float valid
(defun %ws1-eqfloat () (mvm-eval-forms (list (list (quote eql) (list (quote car) (list (quote cons) 5.0 6.0)) 5.0)))) ; T if 1st = 5.0
(defun %ws1-eql-same () (mvm-eval-forms (list (list (quote eql) 5.0 5.0))))   ; T? (eql semantics on 2 float literals)
(defun %ws1-car-gt () (mvm-eval-forms (list (list (quote >) (list (quote car) (list (quote cons) 9.0 2.5)) 1.0)))) ; T (car 9.0 > 1.0)
(defun %ws1-cdr-gt () (mvm-eval-forms (list (list (quote >) (list (quote cdr) (list (quote cons) 9.0 2.5)) 1.0)))) ; T (cdr 2.5 > 1.0); NIL if cdr=0.0
(defun %ws1-gt-ff () (mvm-eval-forms (list (list (quote >) 9.0 1))))   ; T : ONE float (9.0) vs fixnum 1
(defun %ws1-lt-ff () (mvm-eval-forms (list (list (quote <) 1 9.0))))   ; T : fixnum 1 vs ONE float
(defun %ws1-fp9 () (mvm-eval-forms (list (list (quote floatp) 9.0))))  ; T : single float valid
(defun %ws1-int9 () (mvm-eval-forms (list (list (quote truncate) 9.0)))) ; 9 : single-float value check via truncate
(defun %ws1-lit9 () (mvm-eval-forms (list 9.0)))    ; 9.0 ? (hi bit31 set -> suspect 0.0)
(defun %ws1-lit2 () (mvm-eval-forms (list 2.0)))    ; 2.0 ? (hi=0x40000000, hi<<1 bit31 set)
(defun %ws1-lit05 () (mvm-eval-forms (list 0.5)))   ; 0.5 (hi<<1 bit31 NOT set -> expect ok)
(defun %ws1-lit-neg () (mvm-eval-forms (list -1.5))) ; -1.5
(defun %ws1-2to31 () (mvm-eval-forms (list 2147483648)))   ; 2^31 = 0x80000000 (bit31 set) -> round-trip?
(defun %ws1-2to31m () (mvm-eval-forms (list 2147483647)))  ; 2^31-1 (bit31 NOT set) control
(defun %ws1-bigfix () (mvm-eval-forms (list 2151677952)))  ; 0x80440000 (the 9.0 hi<<1)
(defun %ws1-hival () (mvm-eval-forms (list 1075843072)))   ; 0x40220000 = 9.0 hi VALUE; LI imm = 0x80440000 (bit31)
(defun %ws1-hi2 () (mvm-eval-forms (list 1073741824)))     ; 0x40000000 = 2.0 hi VALUE; LI imm = 0x80000000 (bit31)
;; Ratios (subtag #x33) and bignums (subtag #x30): same native-alloc + obj-set
;; path as floats — validate they round-trip and arithmetic builds them.
(defun %ws1-rat-lit () (mvm-eval-forms (list 1/2)))                         ; 1/2 literal round-trip
(defun %ws1-rat-lit2 () (mvm-eval-forms (list 3/4)))                        ; 3/4 literal
(defun %ws1-rat-div () (mvm-eval-forms (list (list (quote /) 4 3))))        ; 4/3 via division
(defun %ws1-rat-num () (mvm-eval-forms (list (list (quote numerator) 3/4)))) ; 3
(defun %ws1-rat-den () (mvm-eval-forms (list (list (quote denominator) 3/4)))) ; 4
(defun %ws1-big-lit () (mvm-eval-forms (list 4611686018427387904)))        ; 2^62 bignum literal
(defun %ws1-big-mul () (mvm-eval-forms (list (list (quote *) 1000000000000 1000000000000)))) ; 10^24 bignum
(defun %ws1-big-add () (mvm-eval-forms (list (list (quote +) 4611686018427387904 1)))) ; 2^62+1
(defun %ws1-big130 () (mvm-eval-forms (list 1361129467683753853853498429727072845824))) ; 2^130 big-bignum literal
(defun %ws1-big-neg () (mvm-eval-forms (list -4611686018427387904)))                     ; -2^62, most-negative-fixnum
(defun %ws1-big-neg130 () (mvm-eval-forms (list -1361129467683753853853498429727072845824))) ; -2^130 negative big-bignum
(defun %ws1-neg5 () (mvm-eval-forms (list -5)))                      ; negative FIXNUM literal round-trip
(defun %ws1-neg-sub () (mvm-eval-forms (list (list (quote -) 3 8)))) ; -5 via subtraction
(defun %ws1-neg-big () (mvm-eval-forms (list -1000000)))             ; -10^6 negative fixnum
;; GC-stress: build an N-element list via interpreter recursion (op-cons each
;; step), holding the growing list `a` in a register across every allocation.
;; With early GC forced (MODUS_GC_R14 small), collections fire MID-eval; if the
;; regs are GC-safe (slots hold real values the collector traces+updates), the
;; held list survives and length is exact.  A stale-pointer bug would corrupt or
;; crash.
(defun %ws1-gc-stress (n)
  (mvm-eval-forms (list (list (quote defun) (quote bld) (list (quote k) (quote a))
                           (list (quote if) (list (quote =) (quote k) 0)
                                 (quote a)
                                 (list (quote bld) (list (quote -) (quote k) 1)
                                       (list (quote cons) (quote k) (quote a)))))
                     (list (quote length) (list (quote bld) n (quote nil))))))
(defun %ws1-frontier ()
  (list
    (%ws1-try (list (quote quote) (list 1 2 3)))                                ; (1 2 3)
    (%ws1-try (list (quote car) (list (quote quote) (list 7 8 9))))             ; 7
    (%ws1-try (list (quote cons) 3 nil))                                        ; (3)
    (%ws1-try (list (quote let) (list (list (quote x) 5)) (list (quote *) (quote x) (quote x)))) ; 25
    (%ws1-try (list (quote let) (list (list (quote a) 3) (list (quote b) 4))
                    (list (quote +) (list (quote *) (quote a) (quote a)) (list (quote *) (quote b) (quote b))))) ; 25
    (%ws1-try (list (quote progn) 1 2 3))                                       ; 3
    (%ws1-try (list (quote list) 1 2 3))                                        ; (1 2 3)
    (%ws1-try (list (quote length) (list (quote quote) (list 1 2 3))))          ; 3
    (%ws1-try (list (quote reverse) (list (quote quote) (list 1 2 3))))         ; (3 2 1)
    (%ws1-try (list (quote append) (list (quote quote) (list 1 2)) (list (quote quote) (list 3 4)))))) ; (1 2 3 4)
;; Hand-built bytecode to isolate inline ADD/SUB/MUL opcodes in-image,
;; bypassing the compiler's fast-path branch structure.
;; (li v0 IMM)(li v1 IMM)(OP v16 v0 v1)(halt).  op-li=17, add=32 sub=33 mul=34,
;; halt=162, vr=16.  Values are TAGGED (n<<1).
(defun %s2-raw-add ()
  ;; (+ 10 3): tagged 20,6 -> add -> 26 -> untag 13
  (ash (mvm-interpret (make-array 25 :initial-contents
        (list 17 0 20 0 0 0 0 0 0 0  17 1 6 0 0 0 0 0 0 0  32 16 0 1  162))) -1))
(defun %s2-raw-sub ()
  ;; (- 10 3): tagged 20,6 -> sub -> 14 -> untag 7
  (ash (mvm-interpret (make-array 25 :initial-contents
        (list 17 0 20 0 0 0 0 0 0 0  17 1 6 0 0 0 0 0 0 0  33 16 0 1  162))) -1))
(defun %s2-raw-mul ()
  ;; (* 3 4): tagged 6,8 -> mul(untag*untag,retag) -> 24 -> untag 12
  (ash (mvm-interpret (make-array 25 :initial-contents
        (list 17 0 6 0 0 0 0 0 0 0  17 1 8 0 0 0 0 0 0 0  34 16 0 1  162))) -1))
")

;; STAGE 2: *opcode-table* is populated on the HOST by mvm.lisp's defopcode
;; toplevel setf forms, but in-image those bare toplevel setfs DON'T run at
;; boot (only def* init-thunks do).  encode-instruction reads the table for
;; each instruction's operand spec — an empty table means it emits opcodes
;; with NO operands (truncated bytecode).  Generate a populate-defun from the
;; host table and trigger it via a defparameter init-thunk (those DO run).
(defvar *opcode-table-init-source*
  (with-output-to-string (s)
   (if cl-user::*packed-boot-tables*
    ;; MODUS_SMALL_IMAGE: the table as one text literal (a pooled constant), a
    ;; line an opcode -- "CODE NAME OPERAND... <tab>", no description -- parsed at
    ;; boot, instead of a SETF and a MAKE-OPCODE-INFO with its description built
    ;; a character at a time for each.  Names and operands are keywords: INTERN
    ;; returns the static keyword objects, seeded before the globals' thunks run.
    (let ((lines nil))
      (dolist (e (cl-user::%opcode-entries))
        (destructuring-bind (code name operands description) e
          (declare (ignore description))
          ;; no description: nothing in an image reads one, and their
          ;; em dashes kept this whole literal wide (4 bytes a char)
          (push (format nil "~D ~A~{ ~A~}~C" code
                        (symbol-name name)
                        (mapcar #'symbol-name operands)
                        #\Tab)
                lines)))
      (format s "(defun %populate-opcode-table ()
  (let ((text ~S) (i 0))
    (let ((n (length text)))
      (loop
        (when (>= i n) (return t))
        (let* ((e (or (position #\\Newline text :start i) n))
               (tab (position #\\Tab text :start i :end e))
               (words nil) (k i))
          (loop
            (let ((sp (or (position #\\Space text :start k :end tab) tab)))
              (when (> sp k) (setq words (cons (subseq text k sp) words)))
              (when (>= sp tab) (return nil))
              (setq k (+ sp 1))))
          (setq words (nreverse words))
          (let ((code (parse-integer (car words))))
            (setf (gethash code *opcode-table*)
                  (make-opcode-info :code code
                                    :name (intern (car (cdr words)) \"KEYWORD\")
                                    :operands (mapcar (lambda (w) (intern w \"KEYWORD\"))
                                                      (cdr (cdr words)))
                                    :description nil)))
          (setq i (+ e 1)))))))~%" (format nil "~{~A~^~%~}" (nreverse lines)))
      (format s "(defparameter *%opcode-table-ready* (progn (%populate-opcode-table) t))~%"))
   (progn
    (format s "(defun %~A-opcode-table ()~%" "populate")
    ;; Not pretty-printed: SBCL's pretty printer breaks long lines at its right
    ;; margin and a modus host's does not, so the text would depend on the host.
    (let ((*print-pretty* nil))
      (dolist (e (cl-user::%opcode-entries))
        (destructuring-bind (code name operands description) e
          (format s "  (setf (gethash ~D *opcode-table*) (make-opcode-info :code ~D :name ~S :operands (quote ~S) :description ~S))~%"
                  code code name operands description))))
    (format s "  t)~%")
    ;; defparameter init-thunk runs %populate-opcode-table at boot, AFTER the
    ;; *opcode-table* defparameter (earlier in source order) creates the table.
    (format s "(defparameter *%opcode-table-ready* (progn (%populate-opcode-table) t))~%")))))
;; STAGE 1 diagnostics: real (defun ...) so scan-defuns registers them in the
;; sft, letting runtime EVAL exercise the defstruct + interpreter in isolation.
(defvar *stage1-test-source* "
(defstruct (baz (:conc-name baz-)) (q 77))
(defun %s1-baz () (baz-q (make-baz)))
(defstruct (bar (:conc-name bar-)) (x (make-array 3 :initial-element 0) :type simple-vector) (y 5))
(defun %s1-barx () (bar-x (make-bar)))
(defun %s1-bary () (bar-y (make-bar)))
(defun %s1-mms () (make-mvm-state) 7)
(defun %s1-regs () (mvm-regs (make-mvm-state)))
(defun %s1-flags () (mvm-flags (make-mvm-state)))
(defun %s1-explicit-regs ()
  (mvm-regs (make-mvm-state :regs (make-array 23 :initial-element 0))))
(defun %s1-slot2 () (aref (make-mvm-state) 2))
(defun %s1-mklen () (length (make-array 23 :initial-element 0)))
(defun %s1-interp ()
  (mvm-interpret (make-array 11 :initial-contents (list 17 16 42 0 0 0 0 0 0 0 162))))
")
(defvar *rt-macros-source*
  (if (equal (sb-ext:posix-getenv "MODUS_COMPILER") "module")
      (progn (load (merge-pathnames "build-aot-macros.lisp" *load-truename*))   ; boot has no compiler to evaluate them
             (values (aot-runtime-macros-text :as-defmacro t)))
      (mvm-text "mvm/runtime-cl-macros.lisp")))
;;; THE LIBRARY-LOADING LAYER — COMMON TO EVERY TARGET THAT LOADS LIBRARIES.
;;;
;;; This is the untar -> parse-.asd -> topo-sort -> eval pipeline, and there is
;;; nothing hosted about it: the same code serves `./modus' on Linux and the
;;; bare-metal Pi, which fetches a .tar over its own DWC2/CDC stack and installs
;;; it in RAM.  It used to live INSIDE the hosted arm of one big `cond', welded
;;; to the Linux syscall layers below, so a bare-metal target that could not
;;; take `hosted-sockets' also lost `install-tarball' — an accident of how the
;;; cond was written, never a requirement.  Split so the two can be selected
;;; independently: platform backing is per-target, library loading is not.
(defvar *cli-library-payload-source*
  (if (or (not *cli-bare-metal*) *cli-bare-metal-tarball*)
      (concatenate 'string
    ;; tar + install-tarball are baked as GENERAL library primitives (NOT ql).
    ;; They are the untar->parse-.asd->topo-sort->eval pipeline; nothing about
    ;; them is quicklisp-specific.  They are baked (not runtime-(load)ed by
    ;; setup) because a key line — %tar-slice's `(make-array LEN)` with a
    ;; VARIABLE size — hits a pre-existing mvm-eval bug: `(make-array n)` for a
    ;; variable n returns an array of length n/2, so a >512-byte tar entry gets
    ;; truncated in half and its source fails to READ.  make-array with a
    ;; variable arg compiles correctly through the build's native compiler, so
    ;; baking sidesteps the interpreter gap.  (A runtime-(load) of these files
    ;; was verified to truncate sha1.lisp 7311->3655 bytes; baking loads it
    ;; whole.)  The QL package + ql:quickload still come ONLY from a runtime
    ;; (load) of modus-quicklisp/setup.lisp — never baked here.
    ;;
    ;; install-tarball.lisp names `chipz:decompress'/`chipz:gzip' on the
    ;; never-taken .tar.gz path; the flat image has no CHIPZ package so the
    ;; build reader would error `Package CHIPZ does not exist' and SILENTLY DROP
    ;; the form.  Strip the `chipz:' prefixes so it collapses to a bare
    ;; `decompress'/`gzip'; v1 ships PLAIN .tar so decompress is never called
    ;; (install-tarball only calls it on the gzip magic 1f 8b).  Read via
    ;; read-file-text (NOT mvm-text) — mvm-text's host check-parses errors on
    ;; `chipz:' before we strip it.
    (mvm-text "lib/tar.lisp")
    (string #\Newline)
    (modus.mvm::%source-file-marker "lib/install-tarball.lisp")
    (%cli-strip-chipz (read-file-text (merge-pathnames "lib/install-tarball.lisp"
                                                       *modus-base*)))
    (string #\Newline)
    (modus.mvm::%source-file-trailer "lib/install-tarball.lisp")
    (string #\Newline)
    ;; SAVE-AND-DIE: heap snapshot (save-and-die PATH) and the restore that
    ;; kernel-main runs before boot init.  Lives here, not in the hosted layer,
    ;; because the bare-metal Pi image is its whole point (docs/save-and-die.md);
    ;; the arch slots supply the I/O seams (a file on Linux, a RAM range there).
    (mvm-text "lib/save-image.lisp")
    ;; Hosted i386, ppc32 and riscv64 exited with an empty file.  (Their bare boards may
    ;; have a core of their own: ppcmac does.)
    (if (and (member *cli-arch* '(:i386 :ppc32 :riscv64)) (not *cli-bare-metal*))
        (format nil "~%(defun %core-supported-p () nil)~%")
        "")
    ;; A core holds raw addresses into THIS binary's text (function entries,
    ;; JIT call targets), so it may only restore under the binary that wrote
    ;; it.  A fresh id per build, checked by %RESTORE-IMAGE.
    ;; MODUS_BUILD_ID=N (1 .. 2^28-1) makes the id a value the caller chose, so
    ;; the same inputs give the same bytes: a launch digest can then be computed
    ;; ahead of time (kiln does this from the modus commit and its settings).
    ;; Unset, every build draws a fresh id, as before.
    (format nil "~%(defun %core-build-id () ~D)~%"
            ;; 28 bits: a fixnum on every target, the 32-bit ones included,
            ;; because the restore compares it before anything may allocate.
            (let ((v (sb-ext:posix-getenv "MODUS_BUILD_ID")))
              (or (and v (plusp (length v)) (every #'digit-char-p v)
                       (let ((n (parse-integer v)))
                         (and (<= 1 n (- (expt 2 28) 1)) n)))
                  (+ 1 (random (- (expt 2 28) 1) (make-random-state t)))))))
      ""))

;;; THE HOSTED PLATFORM LAYER — Linux syscalls, hosted targets only.
;;;
;;; Sockets / block storage / HTTP / the SBCL-faithful toplevel.  These are
;;; IMPLEMENTATIONS of contracts, not the contracts themselves: bare metal
;;; satisfies the same ones through ip.lisp + a device driver (and, for the
;;; filesystem, pagetree/cabinet).  This is the ONLY part that is genuinely
;;; per-target.
(defvar *cli-hosted-platform-source*
  (if (not *cli-bare-metal*)
      (concatenate 'string
    (string #\Newline)
    ;; Hosted TCP+UDP sockets (Linux syscalls): connected-socket primitives +
    ;; DNS-over-UDP/TCP resolver.  The gateway to networked ql:quickload.
    (mvm-text "net/hosted-sockets.lisp")
    (string #\Newline)
    ;; i386: the same primitives and the SB-BSD-SOCKETS floor in i386's syscall numbers,
    ;; through socketcall(2).  After hosted-sockets.lisp, whose x86-64 DEFUNs it replaces.
    (if (eq *cli-arch* :i386) (mvm-text "net/hosted-sockets-i386.lisp") "")
    (string #\Newline)
    ;; Hosted block storage + durability: raw-fd positioned block I/O + fsync/
    ;; ftruncate.  The persistence layer for pagetree/cabinet/cl-consensus.
    (mvm-text "net/hosted-storage.lisp")
    (string #\Newline)
    ;; Hosted HTTP/1.0 client on the socket layer: URL -> DNS -> TCP -> GET.
    ;; The gateway to networked ql:quickload (fetch dist + tarballs).
    (mvm-text "net/hosted-http.lisp")
    (string #\Newline)
    ;; The SHARED SBCL-faithful CLI toplevel: full argv (via the initial-stack
    ;; walk), SBCL-style flag parsing, ~/.modusrc, and the REPL.  It references
    ;; %gc-read64/%gc-stack-base (from gc.lisp, already in *all-runtime-source*).
    ;; Other hosted builds adopt this toplevel by baking this file and calling
    ;; (cli-toplevel) from kernel-main.
    (mvm-text "lib/cli-toplevel.lisp"))
      ""))

;;; What the image actually bakes: libraries first, then platform.  Hosted
;;; builds get exactly the text they always did, in the same order, so their
;;; blobs stay byte-identical across this split; a bare-metal-tarball build
;;; gets the library layer and an empty platform layer.
(defvar *cli-hosted-payload-source*
  (concatenate 'string *cli-library-payload-source* *cli-hosted-platform-source*))

;;; %SET-SIGNAL-DISPOSITION's source, per port (and %IGNORE-SIGPIPE on top of it): the
;;; rt_sigaction number is the ARCH's (x86-64 13, AArch64/RISC-V 134, i386/ARM EABI 174), and
;;; the struct is the same shape everywhere this needs it -- the handler is the first word of
;;; every Linux ABI's struct, SIG_DFL is 0, SIG_IGN is 1, the rest zero.  x86-64/AArch64 take a
;;; fresh zero page (4 KB that stays mapped: a call is boot, core restore, or a program's
;;; SB-SYS:ENABLE-INTERRUPT, which is rare); the 30-bit ports and RISC-V write the struct into
;;; the C-string scratch page instead, since a 32-bit guest's mmap can land above the fixnum
;;; range.  Returns the syscall's result: 0, or a negative errno.
(defun %ignore-sigpipe-source ()
  ;; BARE METAL HAS NO SIGNALS AND NO mmap: %MMAP-SHARED-PAGE is trap #x0504,
  ;; which on a bare AArch64 image is an SVC with nothing behind it -- the Pi
  ;; kernel8.img built from e7ef4e9 died at boot with
  ;; `!!FAULT E0000000056000504' (EC 0x15 SVC, ISS = the trap number) before
  ;; its banner, under QEMU raspi3b and the same on the board.  Nothing to
  ;; ignore there; the shim install still runs.  A disposition set there has
  ;; nothing to act on, since nothing ever delivers a signal: 0, success.
  (when (and (boundp '*cli-bare-metal*) *cli-bare-metal*)
    (return-from %ignore-sigpipe-source
      "(defun %set-signal-disposition (signum disposition) signum disposition 0)
(defun %ignore-sigpipe () 0)"))
  (let ((nr (ecase *cli-arch*
              (:x64 13) ((:aarch64 :riscv64 :riscv32) 134) ((:i386 :arm32 :68k) 174) (:ppc32 173))))
    (concatenate 'string
      (if (member *cli-arch* '(:x64 :aarch64))
          (format nil "(defun %set-signal-disposition (signum disposition)
  (let ((sa (%mmap-shared-page 4096)))
    (if (< sa 4096)
        -12
        (progn (%gc-write64 sa disposition)
               (syscall6 ~D signum sa 0 8 0 0)))))" nr)
          (format nil "(defun %set-signal-disposition (signum disposition)
  (let ((sa *cstr-scratch*))
    (dotimes (i 8) (setf (mem-ref (+ sa (* 4 i)) :u32) 0))
    (setf (mem-ref sa :u32) disposition)
    (syscall6 ~D signum sa 0 8 0 0)))" nr))
      "
(defun %ignore-sigpipe () (%set-signal-disposition 13 1))")))

;;; THE UNICODE CHARACTER-NAME TABLE (mvm/cl-unicode-names.lisp + data generated here, from
;;; this SBCL's CHAR-NAME, by lib/unicode-names-gen.lisp): CHAR-NAME / NAME-CHAR / #\name for
;;; every name SBCL knows.  ~210 KB of narrow string literals.  MODUS_UNICODE_NAMES=1/0
;;; decides; unset, hosted images carry it and bare-metal images (the small Pi cores) do not,
;;; and get mvm/cl-unicode-names-absent.lisp: control names, U+XXXX, a few Unicode names, and
;;; a reader error that names anything else.  (modus:image-configuration) does not list it;
;;; (modus.runtime::%ucn-present-p) answers.
(load (merge-pathnames "lib/unicode-names-gen.lisp" *modus-base*))
;;; The data is checked in (a modus host cannot generate it); SBCL regenerates it and
;;; compares, so a different SBCL or a generator change is reported, not silently baked.
#+sbcl
(defun %check-unicode-names-data ()
  (let* ((path (modus-source "mvm/cl-unicode-names-data.lisp"))
         (fresh (modus.unicode-names-gen::unicode-names-source :stream *standard-output*))
         (have (and (probe-file path) (read-file-text path))))
    (cond ((equal fresh have))
          ((equal (sb-ext:posix-getenv "MODUS_UNICODE_NAMES_REGEN") "1")
           (with-open-file (o path :direction :output :if-exists :supersede :external-format :utf-8)
             (write-string fresh o))
           (format t "~&;; unicode names: rewrote ~A~%" path))
          (t (format t "~&;; WARNING unicode names: this SBCL's CHAR-NAME table differs from ~
                        mvm/cl-unicode-names-data.lisp; the image bakes the checked-in one ~
                        (MODUS_UNICODE_NAMES_REGEN=1 rewrites it)~%")))))
(defvar *cli-unicode-names*
  (modus.unicode-names-gen::unicode-names-wanted-p (not *cli-bare-metal*)))
(defvar *unicode-names-source*
  (if *cli-unicode-names*
      (concatenate 'string
                   (mvm-text "mvm/cl-unicode-names.lisp")
                   (string #\Newline)
                   (progn #+sbcl (%check-unicode-names-data)
                          (mvm-text "mvm/cl-unicode-names-data.lisp")))
      (progn
        (format t "~&;; unicode names: no table (MODUS_UNICODE_NAMES / bare metal)~%")
        (mvm-text "mvm/cl-unicode-names-absent.lisp"))))

(defvar *bridge-source*
  (concatenate 'string
    (mvm-text "mvm/cl-sequences.lisp")
    (string #\Newline)
    (mvm-text "mvm/cl-streams.lisp")
    (string #\Newline)
    (mvm-text "mvm/cl-fileio.lisp")
    (string #\Newline)
    (mvm-text "mvm/cl-printer.lisp")
    (string #\Newline)
    (mvm-text "mvm/cl-reader.lisp")
    (string #\Newline)
    (mvm-text "mvm/cl-eval.lisp")
    (string #\Newline)
    (baked-source-defun "%mit-loop-source" "vendor/mit-loop/loop.lisp")
    (string #\Newline)
    (mvm-text "mvm/cl-clos.lisp")
    (string #\Newline)
    (mvm-text "mvm/cl-types.lisp")
    (string #\Newline)
    (mvm-text "mvm/cl-packages.lisp")
    (string #\Newline)
    (mvm-text "mvm/kernel-packages.lisp")
    (string #\Newline)
    (mvm-text "mvm/cl-conditions.lisp")
    (string #\Newline)
    *unicode-names-source*
    (string #\Newline)
    ;; rt_sigaction for SIGPIPE at boot and SB-SYS:ENABLE-INTERRUPT (in the bridge so runtime
    ;; EVAL -- the SB-SYS shim -- can call it by name)
    (%ignore-sigpipe-source)
    (string #\Newline)
    (if *cli-omit-ansi-test-aux* "" (mvm-text "mvm/ansi-test-aux.lisp"))
    (string #\Newline)
    ;; ---- BARE METAL STOPS HERE -------------------------------------------
    ;; Everything below is the HOSTED payload: Linux syscalls, fds, argv.  A
    ;; bare-metal target (no OS, no filesystem, no argv) sets *CLI-BARE-METAL*
    ;; and gets "" here, optionally keeping just the tar/install-tarball
    ;; library pipeline via *CLI-BARE-METAL-TARBALL* (the RPi net build fetches
    ;; a .tar over its own USB/CDC stack and installs it in RAM).
    ;;
    ;; Splitting this out is what lets the bare-metal CL images (RPi, x64) be
    ;; THIN TAILS over this file instead of private copies of it.  Those copies
    ;; are how the console and DMA-region bugs of 2026-08-15 survived: a fix
    ;; landed in one assembly and not the other.
    *cli-hosted-payload-source*))

;; WS3 STEP 4b (2026-07-09): mvm/tree-walker.lisp is NO LONGER part of this
;; image — production eval is mvm-eval only.  The full-corpus + gauntlet census
;; measured ZERO %e2ic walker-fallback hits (the earlier "-142 fallback
;; inventory" was the :li-func offset-0 phantom, fixed in a07fe7d), and the
;; walker-free image gates clean (16335-16336 / CHUNK-CRASH=0 / FILE-WEDGE=30,
;; gauntlet 243/243 x2 at 11 FAILFORMs).  tree-walker.lisp remains the eval
;; engine of the four legacy fork builds ONLY.  If %e2ic-compile ever fails on
;; a new shape it signals honestly (UNDEFINED-FUNCTION via the NIL fn sentinel).

;;; ============================================================
;;; HOSTED ACTORS (x86-64) — net/actors.lisp's arch adapter
;;; ============================================================
;;;
;;; net/actors.lisp is architecture-independent but has only ever been linked
;;; into BARE-METAL images, because its twelve address hooks were only ever
;;; supplied by a board file handing out fixed physical addresses.  A hosted
;;; process has no such RAM, so net/hosted-actors.lisp derives the same
;;; addresses by SHRINKING REGION 0 and using the top of the semispaces that
;;; frees — the same carve mvm/gc.lisp's stage-1/2/3 selftests already use.
;;;
;;; HOSTED ONLY, x64 and AArch64.  Bare-metal targets already have a board file
;;; and do not want this one.  AArch64 has no GS base for the per-CPU block and
;;; EL0 cannot write TPIDR_EL1, so its per-CPU pointer lives in the per-thread
;;; window instead (translate-aarch64.lisp, THE PER-THREAD WINDOW, AARCH64;
;;; net/hosted-actors.lisp %ARCH-SET-PERCPU-BASE), and it gets the four core
;;; files, plus its own socket readiness, process and SB-POSIX floors
;;; (hosted-fd-ready-a64, hosted-process(-a64, -darwin), hosted-posix-a64) in
;;; place of hosted-sockets-post, which is the x86-64 server layer.  So that
;;; image keeps the single-buffer socket layer.  MODUS_NO_THREADS=1 gives the old "".
;;; THE ORDER IS LOAD-BEARING.  net/hosted-actors.lisp supplies the twelve
;;; address hooks and must precede net/actors.lisp (a forward reference across
;;; the blob does not resolve).  net/hosted-actors-post.lisp must FOLLOW it,
;;; because its SPIN-LOCK / SPIN-UNLOCK / AP-SCHEDULER are last-defun-wins
;;; overrides of definitions net/actors.lisp itself makes.
;; THE HOSTED ACTOR RUNTIME (net/hosted-actor-runtime.lisp) is linked only into the x64
;; hosted CLI, and it is the only file that defines ACTORS-START and its siblings.  The
;; public runtime API (%PUBLISH-RUNTIME-API-HOSTED) names them, so it may publish them
;; only where this is true.  The source clause below uses this same variable.
(defvar *cli-hosted-actor-runtime-p*
  (and (eq *cli-arch* :x64) (not *cli-bare-metal*)))

(defvar *cli-main-dynb-p*
  (or *cli-hosted-actor-runtime-p*
      (and (member *cli-arch* '(:aarch64 :riscv64)) (not *cli-bare-metal*)
           cl-user::*layout-threads*
           (getf cl-user::*layout-plist* :main-dynb) t))
  "The main thread gets a binding stack of its own at boot (net/hosted-sync.lisp
   %DYNB-MAIN-INIT; prelude THE MAIN THREAD'S BINDING STACK): hosted x86-64,
   and hosted AArch64 and riscv64 with threads where the layout gives it a block
   (hosted-layout-env.lisp :MAIN-DYNB).  Both collectors scan it.")

(defvar *cli-early-layout-source*
  (if (and (member *cli-arch* '(:aarch64 :riscv64)) *cli-main-dynb-p*)
      (format nil "  ;; THE MAIN THREAD'S BINDING STACK's block, for the in-image compiler,
  ;; before anything is compiled at runtime: a LET compiled now inlines main's
  ;; log push at that address (compiler.lisp %MAIN-DYNB-BASE), and the JIT
  ;; co-init that sets the whole layout runs later.  (It sets the same value.)
  (setq *hosted-layout* (list :main-dynb ~D))
" (getf cl-user::*layout-plist* :main-dynb))
      ""))

(defvar *cli-hosted-actors-source*
  (cond
   ;; hosted riscv64 is AArch64's shape throughout -- the same window, thread page and
   ;; Linux ABI -- so the -a64 files are its files too
   ((and (member *cli-arch* '(:aarch64 :riscv64)) (not *cli-bare-metal*) cl-user::*layout-threads*)
    (concatenate 'string (string #\Newline)
                 (mvm-text "net/hosted-actors.lisp") (string #\Newline)
                 (mvm-text "net/term.lisp") (string #\Newline)
                 (mvm-text "net/actors.lisp") (string #\Newline)
                 (mvm-text "net/hosted-actors-post.lisp") (string #\Newline)
                 (mvm-text "net/hosted-sync.lisp") (string #\Newline)
                 ;; LISTEN asks ppoll (after hosted-sync: it uses its socket scratch)
                 (mvm-text "net/hosted-fd-ready-a64.lisp") (string #\Newline)
                 ;; RUNNING PROGRAMS (UIOP:RUN-PROGRAM, SB-EXT:RUN-PROGRAM): the x86-64
                 ;; file under the syscall remap, then its AArch64 shapes (openat,
                 ;; faccessat, ppoll), then -- on macOS -- the process calls in Darwin's
                 ;; own numbers.  Last-defun-wins, so the order is load-bearing.  After
                 ;; hosted-sync: they use %GC-SAFE-SYSCALL6 and its per-CPU scratch.
                 (mvm-text "net/hosted-process.lisp") (string #\Newline)
                 (mvm-text "net/hosted-process-a64.lisp") (string #\Newline)
                 (if cl-user::*layout-darwin* (mvm-text "net/hosted-process-darwin.lisp") "")
                 (string #\Newline)
                 ;; The SB-POSIX / UIOP floor (%SBS-STAT-FIELD, %SBS-GETCWD ...).
                 (mvm-text "net/hosted-posix-a64.lisp") (string #\Newline)))
   (*cli-hosted-actor-runtime-p*
      (concatenate 'string (string #\Newline)
                   (mvm-text "net/hosted-actors.lisp")
                   (string #\Newline)
                   (mvm-text "net/term.lisp")
                   (string #\Newline)
                   (mvm-text "net/actors.lisp")
                   (string #\Newline)
                   (mvm-text "net/hosted-actors-post.lisp")
                   (string #\Newline)
                   ;; REAL TIME AND REAL BLOCKING.  Last in the group, because
                   ;; its SLEEP is a last-defun-wins override of the CL
                   ;; bridge's no-op stub and its %THR-PAGE calls SPIN-LOCK
                   ;; (net/actors.lisp) and %HA-ZERO (net/hosted-actors.lisp).
                   (mvm-text "net/hosted-sync.lisp")
                   (string #\Newline)
                   ;; THE SOCKET LAYER ON TWO CPUs.  Last in the group, and
                   ;; that is load-bearing three times over: its %SOCK-IO-BUF /
                   ;; %SOCK-ADDR-BUF / %SOCK-IO-CAP are last-defun-wins
                   ;; overrides of the seam net/hosted-sockets.lisp defines
                   ;; (which is baked inside *BRIDGE-SOURCE*, well above this);
                   ;; it calls SPIN-LOCK (net/actors.lisp) and %THR-CPU /
                   ;; %SLEEP-MS / %MONOTONIC-NS (net/hosted-sync.lisp), neither
                   ;; of which resolves as a forward reference; and it spawns
                   ;; thread 2 through %HA-SPAWN-T2 (net/hosted-actors-post).
                   ;; "" on aarch64 and on bare metal with the rest of the
                   ;; group, so those images keep the single-buffer socket
                   ;; layer and their blobs are unaffected.
                   (mvm-text "net/hosted-sockets-post.lisp")
                   (string #\Newline)
                   ;; fork/execve for UIOP:RUN-PROGRAM (x86-64 syscall numbers).
                   (mvm-text "net/hosted-process.lisp")
                   (string #\Newline)
                   ;; BACKTRACES: the frame chain, named (needs %FRAME-POINTER).
                   (mvm-text "net/hosted-backtrace.lisp")
                   (string #\Newline)
                   ;; PERFORMANCE COUNTERS and a sampling profiler over raw
                   ;; perf_event_open (net/hosted-pmu.lisp): PMU-MEASURE,
                   ;; PMU-PROFILE, PMU-ANNOTATE.  Names samples with the
                   ;; backtrace tables above, so it follows them.
                   (mvm-text "net/hosted-pmu.lisp")
                   (string #\Newline)
                   ;; AWS Nitro Enclaves: CBOR + the /dev/nsm attestation request
                   ;; (lib/cbor.lisp, net/nsm-attest.lisp).  Hosted x64 only: the
                   ;; NSM is a Linux device.  Inert without one (:NO-NSM).
                   (mvm-text "lib/cbor.lisp")
                   (mvm-text "net/nsm-attest.lisp")
                   (string #\Newline)
                   ;; SAVE-AND-DIE on hosted x64: the arena bump word's address
                   ;; (lib/save-image-x64.lisp; the stub and the trap arm agree).
                   ;; The cons-kind bitmap's offset follows the heap chosen at
                   ;; startup (--dynamic-space-size): the word the stub wrote.
                   ;; ZERO there means a stub that predates the word: the boot
                   ;; stub is the BUILDING host's (MVM-LOAD adopts boot/ on a
                   ;; modus host), so a builder made by an older release builder
                   ;; has a stub that never writes it, and its JIT, which adds
                   ;; [0x10000F98], set cons-kind bits in the START bitmap --
                   ;; a corrupt heap within seconds (Windows' two-stage self
                   ;; build).  That stub laid out the host's default layout, so
                   ;; the host's delta is the right value; %JIT-BOOT-INIT calls
                   ;; this first on x64, before anything can be JIT-built.
                   (format nil "(defun %core-kindbitmap-delta ()
  (let ((d (%gc-read64 (%conv-addr #x10000F98))))
    (if (zerop d)
        (progn (%gc-write64 (%conv-addr #x10000F98) ~D) ~D)
        d)))~%" modus.mvm.x64::*mcgc-kindbitmap-delta* modus.mvm.x64::*mcgc-kindbitmap-delta*)
                   (mvm-text "lib/save-image-x64.lisp")
                   (string #\Newline)
                   ;; THE SSH-2 SERVER OVER A LINUX STREAM (docs/nitro-enclaves.md,
                   ;; "SSH").  net/ssh.lisp + the crypto it needs, exactly the
                   ;; files the bare x64 CL image bakes, then net/hosted-ssh.lisp
                   ;; as their arch adapter (address map in one mmap, the two
                   ;; transport touch points on a socket fd, getrandom entropy,
                   ;; the CL shell, TCP and vsock listeners, the NSM binding).
                   ;; Nothing listens unless a program calls SSH-SERVE-TCP /
                   ;; -TCP-ON / -VSOCK.  Checked: of their 180 defuns only
                   ;; RECEIVE collides (ssh.lisp, which hosted-ssh.lisp follows);
                   ;; ssh.lisp's own wait is the SSH-WAIT-DATA seam.
                   (mvm-text "net/crypto.lisp")
                   (string #\Newline)
                   (mvm-text "net/crypto-fast.lisp")
                   (string #\Newline)
                   (mvm-text "net/ssh.lisp")
                   (string #\Newline)
                   (mvm-text "net/hosted-ssh.lisp")
                   (string #\Newline)
                   ;; THE ACTOR RUNTIME (docs/hosted-actor-runtime.md).  After
                   ;; hosted-sync (its scheduler, %MAKE-NATIVE-THREAD, the
                   ;; %WITH-COMPUTATION-STATE macro) and net/actors.lisp,
                   ;; neither of which resolves as a forward reference.
                   (mvm-text "net/hosted-actor-runtime.lisp")
                   (string #\Newline)
                   ;; COROUTINES (docs/coroutines.md): the actor runtime's
                   ;; window, stack and parked-scan machinery in region 0 on
                   ;; the main thread.  After it: it calls %WITH-COMPUTATION-
                   ;; STATE, %HA-CARVE and %RT-THREADS-ON, none forward.
                   (mvm-text "net/hosted-coroutines.lisp")
                   (string #\Newline)
                   ;; THE AOT HALF OF AN A/B.  test/hosted-intern-layers.lisp's
                   ;; `low' arm — a worker interning fresh symbols through
                   ;; %INTERN-SYMBOL-PKG — dies about half the time while its
                   ;; cross-region audit reads ZERO, and the green test that
                   ;; interns through the SAME function differs from it in
                   ;; exactly one unmeasured way: the green one's loop is
                   ;; compiled INTO THE IMAGE.  This file is that loop, in the
                   ;; image, so the difference can be measured instead of
                   ;; argued.  Last in the group: it calls %INTERN-SYMBOL-PKG
                   ;; (prelude), %GC-* (mvm/gc.lisp) and CL:INTERN /
                   ;; CONCATENATE (the CL bridge), none of which resolve as
                   ;; forward references across the blob.  "" on aarch64 and on
                   ;; bare metal with the rest of the group.
                   (mvm-text "net/hosted-intern-probe.lisp")
                   (string #\Newline)))
   (t "")))

(format t "  prelude: ~D chars~%" (length *prelude-source*))
(format t "  gc:      ~D chars~%" (length *gc-source*))
(format t "  hosted-actors: ~D chars~%" (length *cli-hosted-actors-source*))
(format t "  rt:      ~D chars~%" (length *rt-source*))
(format t "  rtest:   ~D chars~%" (length *rtest-pkg-source*))
(format t "  bridge:  ~D chars~%" (length *bridge-source*))

;;; ============================================================
;;; 3. Build-time scanners (same as build-x64-linux) so runtime LOAD
;;; can find every defun's source — without these the symbol-function
;;; table only knows the ~229 hand-curated entries from
;;; cl-eval.lisp's %init-sft-list and runtime-EVAL of any other name
;;; resolves to %%unresolved-fn.
;;; ============================================================

(format t "Generating sft-auto / sym-name-auto / runtime-macros init...~%")

;; sft-auto: collect every (defun NAME ...) form's NAME across all
;; runtime source and emit (puthash "NAME" *symbol-function-table*
;; #'NAME) calls so the runtime can resolve any defun by name.

(defun %scan-in-packages (text)
  "Positions of the (in-package X) forms that start a line in TEXT, as
   (position . PACKAGE-NAME), in order.  Every MVM-TEXT file is wrapped in the
   MODUS.MVM reset, so this sees each file's own package and the reset after it."
  (let ((out nil) (pos 0))
    (loop
      (let ((p (search "(in-package " text :start2 pos)))
        (unless p (return (nreverse out)))
        (when (or (= p 0) (char= (char text (1- p)) #\Newline)
                  (char= (char text (1- p)) #\)))
          (let* ((s (+ p 12))
                 (e (or (position #\) text :start s) (length text)))
                 (tok (string-trim " \"" (subseq text s e))))
            (when (and (> (length tok) 1) (char= (char tok 0) #\#)) (setq tok (subseq tok 1)))
            (when (and (> (length tok) 0) (char= (char tok 0) #\:)) (setq tok (subseq tok 1)))
            (push (cons p (string-upcase tok)) out)))
        (setq pos (+ p 12))))))

(defvar *scan-defuns-qualified* (make-hash-table :test 'equal)
  "The \"PKG::NAME\" strings SCAN-DEFUNS produced itself.  EMIT-SFT-AUTO keys
   those by the bare NAME, as before; a name written qualified in the source
   (MODUS::SHARE) keeps its qualified key.")

;;; Which characters of TEXT are CODE: not inside a ; comment, a #|...|# block or a
;;; string literal (#\X character literals are code and skipped as a pair).  The scanners
;;; below search the TEXT, and a "(defun NAME" in a comment or a docstring is not a
;;; definition -- harvesting one emitted #'NAME for a function the image never had (the
;;; li-func "unresolved function" warnings: F, FIB, SQ, ADD3, MAKE-LEXER ...).
(defun %code-mask (text)
  (let* ((n (length text))
         (mask (make-array n :element-type 'bit :initial-element 0))
         (i 0))
    (loop while (< i n) do
      (let ((c (char text i)))
        (cond
          ((char= c #\;)
           (loop while (and (< i n) (char/= (char text i) #\Newline)) do (incf i)))
          ((and (char= c #\#) (< (1+ i) n) (char= (char text (1+ i)) #\|))
           (let ((depth 1)) (incf i 2)
             (loop while (and (< i n) (> depth 0)) do
               (cond ((and (char= (char text i) #\|) (< (1+ i) n) (char= (char text (1+ i)) #\#))
                      (decf depth) (incf i 2))
                     ((and (char= (char text i) #\#) (< (1+ i) n) (char= (char text (1+ i)) #\|))
                      (incf depth) (incf i 2))
                     (t (incf i))))))
          ((char= c #\")
           (incf i)
           (loop while (and (< i n) (char/= (char text i) #\")) do
             (when (char= (char text i) #\\) (incf i))
             (incf i))
           (incf i))
          ((and (char= c #\#) (< (1+ i) n) (char= (char text (1+ i)) #\\))
           (setf (sbit mask i) 1) (incf i)
           (when (< i n) (setf (sbit mask i) 1) (incf i))
           (when (< i n) (setf (sbit mask i) 1) (incf i)))
          (t (setf (sbit mask i) 1) (incf i)))))
    mask))

(defun scan-defuns (text)
  "Return list of defun names (strings) found in TEXT.  A defun read in a
   package other than MODUS.MVM comes back as \"PKG::NAME\", so the generated
   #'NAME in EMIT-SFT-AUTO names the symbol the defun defined (builder packages
   step 2: no call may rely on the bare-name fallback)."
  (let ((names nil)
        (pos 0)
        (pkgs (%scan-in-packages text))
        (pkg "MODUS.MVM")
        (code (%code-mask text)))
    (loop
      (let ((p (loop (let ((q (search "(defun " text :start2 pos)))
                       (when (or (null q) (= 1 (sbit code q))) (return q))
                       (setq pos (1+ q))))))
        (unless p (return (nreverse names)))
        (loop while (and pkgs (< (car (first pkgs)) p))
              do (setq pkg (cdr (pop pkgs))))
        (let* ((start (+ p 7))
               (end (or (position-if (lambda (c)
                                       (or (char= c #\Space)
                                           (char= c #\Newline)
                                           (char= c #\()
                                           (char= c #\)))) text
                                     :start start)
                        (length text)))
               (name (string-upcase (subseq text start end))))
          ;; A package the HOST lacks means the (in-package ...) was text
          ;; inside a string (embedded test source), not the reader's state.
          (push (if (or (string= pkg "MODUS.MVM") (find #\: name)
                        ;; (defun (setf X) ...): no name here; the filter in
                        ;; *ALL-DEFUN-NAMES* drops "" but not "PKG::"
                        (zerop (length name))
                        (not (find-package pkg)))
                    name
                    (let ((q (concatenate 'string pkg "::" name)))
                      (setf (gethash q *scan-defuns-qualified*) name)
                      q))
                names)
          (setq pos end))))))

;; Driver source is concatenated into the image AND scanned for
;; defun / symbol names, so defuns added in the driver (sys-exit,
;; %argv1, runtime-bq-expand, etc.) land in *symbol-function-table*
;; just like the CL runtime ones.  Forward-declared here; the actual
;; content lives below (section 4).  See the trailing setf-via-symbol-
;; value-set trick to overwrite this without re-reading the file.
;; WS5 #203: the runtime backquote expander was extracted to
;; lib/runtime-backquote.lisp so the aarch64 hosted CLI can share it instead of
;; the text living only inside this wrapper.  It is spliced back INTO
;; *driver-source* here, at exactly the position it used to occupy, so every
;; existing driver scanner (defun names -> SFT, symbol names -> *SYM-NAME-TABLE*)
;; still sees these defuns unchanged.
;;; MACHINE-INSTANCE / MACHINE-TYPE / MACHINE-VERSION: the machine the image is running on.
;;; mvm/cl-fileio.lisp's are constants every image shares ("modus", "x86_64"), so the aarch64 image
;;; on an Android phone answered "x86_64" and every image's name was "modus".  Spliced into
;;; *DRIVER-SOURCE*, after the CL runtime, so these win.
;;;   HOSTED, on Linux (/proc/sys/kernel/ostype says so): MACHINE-INSTANCE the host name
;;;     (/proc/sys/kernel/hostname), MACHINE-TYPE uname(2)'s machine (armv7l, aarch64, x86_64...: the
;;;     kernel's, so an i386 image on an x86_64 kernel says x86_64), MACHINE-VERSION the processor
;;;     from /proc/cpuinfo -- an ARM's part decoded (\"ARM Cortex-A9 r2p10\") with the SoC's Hardware
;;;     line, else its model name.  Elsewhere (the macOS and Windows hosts: no /proc, and their
;;;     shims would report uname as unimplemented) the build's answers, as before.
;;;   BARE: MACHINE-INSTANCE the board (MODUS_ARM32_BOARD, or the platform), MACHINE-TYPE the
;;;     architecture, MACHINE-VERSION the core: bare arm32 decodes the MIDR its boot stub saved
;;;     (boot/boot-arm32-cl.lisp, the stub's variable +160), bare AArch64 reads MIDR_EL1, the x86s
;;;     ask CPUID for the brand string -- (%KERNEL 0 I VAL 0 6) on all three (translate-x64,
;;;     -aarch64, -i386: mvm/x64-kernels/cpuid-reg.s, mvm/i386-kernels/cpuid-reg.s).
;;;   The x86 hosts that have no /proc (macOS, Windows) ask CPUID too: it runs in user mode.
(defun %arm-part-source ()
  "(%ARM-CPU-NAME IMPLEMENTER PART VARIANT REVISION), shared by the hosted and bare texts."
  "
(defun %arm-cpu-name (impl part variant revision)
  (let ((name (if (eql impl #x41)
                  (cdr (assoc part '((#x710 . \"ARM710T\") (#x720 . \"ARM720T\") (#x920 . \"ARM920T\")
                                     (#x926 . \"ARM926EJ-S\") (#xB76 . \"ARM1176\") (#xC05 . \"Cortex-A5\")
                                     (#xC07 . \"Cortex-A7\") (#xC08 . \"Cortex-A8\") (#xC09 . \"Cortex-A9\")
                                     (#xC0D . \"Cortex-A12\") (#xC0E . \"Cortex-A17\") (#xC0F . \"Cortex-A15\")
                                     (#xD03 . \"Cortex-A53\") (#xD04 . \"Cortex-A35\") (#xD05 . \"Cortex-A55\")
                                     (#xD07 . \"Cortex-A57\") (#xD08 . \"Cortex-A72\") (#xD09 . \"Cortex-A73\")
                                     (#xD0A . \"Cortex-A75\") (#xD0B . \"Cortex-A76\") (#xD0C . \"Neoverse-N1\")
                                     (#xD0D . \"Cortex-A77\") (#xD41 . \"Cortex-A78\"))))
                  ;; Intel's XScale (the PXAs: Palm, Zaurus); its part field is generation,
                  ;; core revision and product
                  (if (eql impl #x69)
                      (let ((p (cdr (assoc part '((#x2D0 . \"PXA255\") (#x411 . \"PXA27x\"))))))
                        (if p (format nil \"Intel XScale ~A\" p) \"Intel XScale\"))
                      nil))))
    (if name
        ;; \"ARM Cortex-A9 r2p10\"; the ARM7/9/11 names say ARM already (\"ARM1176 r0p7\"), and
        ;; Intel's say Intel (\"Intel XScale PXA255 r0p6\")
        (format nil \"~:[ARM ~;~]~A r~Dp~D\" (or (eql 0 (search \"ARM\" name)) (eql 0 (search \"Intel\" name)))
                name variant revision)
        (format nil \"implementer #x~2,'0X part #x~3,'0X r~Dp~D\" impl part variant revision))))
")

(defun %x86-cpuid-source ()
  "%CPUID-WORD (one 32-bit register of a CPUID leaf: K #x10000 + N for leaf #x80000000 + N) and
   %X86-CPU-NAME, for the x86s: x64's kernel answers 32 bits, i386's 16 at a time."
  (concatenate 'string
    (cond
      ;; the attested builder: CPUID is a #VC and the host's answer there, so it looks in the
      ;; launch's CPUID page, whose entries the PSP checked (lib/bare-build-host.lisp)
      ((and (boundp 'cl-user::*x64-builder-image-p*) (symbol-value 'cl-user::*x64-builder-image-p*)) "")
      ((eq *cli-arch* :i386)
        "
(defun %cpuid-word (leaf reg)
  (+ (%kernel 0 leaf reg 0 6) (* 65536 (%kernel 0 leaf (+ reg 4) 0 6))))")
      (t "
(defun %cpuid-word (leaf reg) (%kernel 0 leaf reg 0 6))"))
    "
(defun %cpuid-chars (leaf regs)
  (let ((out (make-string-output-stream)))
    (dolist (r regs (get-output-stream-string out))
      (let ((w (%cpuid-word leaf r)))
        (dotimes (i 4)
          (let ((b (ldb (byte 8 (* 8 i)) w)))
            (unless (zerop b) (write-char (code-char b) out))))))))
(defun %x86-cpu-name ()
  \"The processor's brand string (CPUID #x80000002-4), else its vendor, family, model and
   stepping; NIL without CPUID (a 386).\"
  (let ((top (%cpuid-word 0 0)))
    (unless (zerop top)
      (if (>= (%cpuid-word #x10000 0) #x80000004)
          (string-trim '(#\\Space) (concatenate 'string (%cpuid-chars #x10002 '(0 1 2 3))
                                                (%cpuid-chars #x10003 '(0 1 2 3))
                                                (%cpuid-chars #x10004 '(0 1 2 3))))
          (let ((sig (%cpuid-word 1 0)))
            (format nil \"~A family ~D model ~D stepping ~D\" (%cpuid-chars 0 '(1 3 2))
                    (+ (ldb (byte 4 8) sig) (ldb (byte 8 20) sig))
                    (+ (ldb (byte 4 4) sig) (* 16 (ldb (byte 4 16) sig)))
                    (ldb (byte 4 0) sig)))))))
"))

(defun %machine-type-source ()
  (let* ((m (ecase *cli-arch*
              (:x64 "x86_64") (:aarch64 "aarch64") (:i386 "i386")
              (:riscv64 "riscv64") (:riscv32 "riscv32") (:arm32 "armv7l") (:68k "m68k") (:ppc32 "ppc")))
         (bare (boundp 'cl-user::*cl-repl-platform*))
         (board (and bare
                     (let ((b (sb-ext:posix-getenv "MODUS_ARM32_BOARD")))
                       (if (and (eq *cli-arch* :arm32) b (plusp (length b)))
                           (string-downcase b)
                           (if (eq *cli-arch* :arm32) "virt"
                               (string-downcase (symbol-name (symbol-value 'cl-user::*cl-repl-platform*)))))))))
    (cond
      ;; THE WEB IMAGE (mvm/build-web.lisp, *CLI-ARCH* :X64 for its layout) runs on a JavaScript MVM:
      ;; no /proc to read, no CPUID or KERNEL op to run (its relocator stops on opcode #x96) -- the
      ;; build's constants, as before
      ((boundp 'cl-user::*web-narrow*)
       (format nil "~%(defun machine-type () ~S)~%(defun machine-version () ~S)~%" m m))
      (bare
        (concatenate 'string (%arm-part-source)
          (format nil "~%(defun machine-instance () ~S)~%" board)
          (if (eq *cli-arch* :arm32)
              ;; the core's architecture from the MIDR the stub saved, by uname -m's names: an
              ;; ARMv5 board is not an armv7l
              (format nil "(defun machine-type ()
  \"The core's architecture, uname -m's name for it, from the MIDR (the stub's variable +160).\"
  (let ((midr (mem-ref (+ #x1000 160) :u32)))
    (if (or (not (integerp midr)) (zerop midr))
        ~S
        (let ((arch (ldb (byte 4 16) midr)) (part (ldb (byte 12 4) midr)))
          (cond ((= (ldb (byte 4 12) midr) 7) \"armv4tl\")     ; an ARM7 (pre-scheme ID)
                ((= arch #xF) (if (= (ldb (byte 4 8) part) #xB) \"armv6l\" \"armv7l\"))
                (t (case arch (1 \"armv4l\") (2 \"armv4tl\") (3 \"armv5l\") (4 \"armv5tl\")
                         (5 \"armv5tel\") (6 \"armv5tejl\") (7 \"armv6l\") (t ~S))))))))~%" m m)
              (format nil "(defun machine-type () ~S)~%" m))
          (case *cli-arch*
            (:arm32
             (format nil "(defun machine-version ()
  \"The core, from the MIDR the boot stub saved (its variable +160), else ~A.\"
  (let ((midr (mem-ref (+ #x1000 160) :u32)))
    (if (or (not (integerp midr)) (zerop midr))
        ~S
        (%arm-cpu-name (ldb (byte 8 24) midr) (ldb (byte 12 4) midr)
                       (ldb (byte 4 20) midr) (ldb (byte 4 0) midr)))))~%" m m))
            (:aarch64
             (format nil "(defun machine-version ()
  \"The core, from MIDR_EL1.\"
  (let ((midr (%kernel 0 0 0 0 6)))
    (if (zerop midr)
        ~S
        (%arm-cpu-name (ldb (byte 8 24) midr) (ldb (byte 12 4) midr)
                       (ldb (byte 4 20) midr) (ldb (byte 4 0) midr)))))~%" m))
            ((:x64 :i386)
             (concatenate 'string (%x86-cpuid-source)
               (format nil "~%(defun machine-version () (or (%x86-cpu-name) ~S))~%" m)))
            (t (format nil "(defun machine-version () ~S)~%" m)))))
      (t
        (concatenate 'string (%arm-part-source)
          (if (member *cli-arch* '(:x64 :i386))
              (concatenate 'string (%x86-cpuid-source) "
(defun %host-cpu-name () (%x86-cpu-name))")
              "
(defun %host-cpu-name () nil)")
          (format nil "
(defun %machine-build-type () ~S)
(defun %uname-nr () ~D)
" m (ecase *cli-arch* (:x64 63) ((:aarch64 :riscv64 :riscv32) 160) ((:i386 :arm32 :ppc32 :68k) 122)))
          "
(defun %proc-line (path)
  \"The first line of a small /proc file, trimmed, or NIL (no such file: not Linux).\"
  (handler-case
      (with-open-file (s path :direction :input :if-does-not-exist nil)
        (when s
          (let ((l (read-line s nil nil)))
            (and l (let ((v (string-trim '(#\\Space #\\Tab) l))) (and (plusp (length v)) v))))))
    (error () nil)))

(defun %on-linux-p () (equal (%proc-line \"/proc/sys/kernel/ostype\") \"Linux\"))

(defun %uname-field (offset)
  \"The NUL-terminated field at OFFSET of uname(2)'s struct utsname (65-byte fields: nodename +65,
   machine +260), in the I/O scratch page, or NIL.  Only on Linux.\"
  (when (%on-linux-p)
    (let ((buf *io-buf-addr*))
      (when (eql 0 (syscall3 (%uname-nr) buf 0 0))
        (let ((n 0))
          (loop while (and (< n 64) (/= 0 (mem-ref (+ buf offset n) :u8))) do (setq n (+ n 1)))
          (when (plusp n)
            (let ((str (make-string n)))
              (dotimes (i n str) (setf (char str i) (code-char (mem-ref (+ buf offset i) :u8)))))))))))

(defun %cpuinfo-fields (keys)
  \"From /proc/cpuinfo (its first processor's block), the value of each of KEYS, as an alist.\"
  (handler-case
      (with-open-file (s \"/proc/cpuinfo\" :direction :input :if-does-not-exist nil)
        (when s
          (let ((found '()) (seen-blank nil))
            (loop for line = (read-line s nil nil) for k from 0 while (and line (< k 400))
                  do (let ((c (position #\\: line)))
                       (if (null c)
                           (when (and found (zerop (length (string-trim '(#\\Space #\\Tab) line))))
                             (setq seen-blank t))
                           (let ((key (string-trim '(#\\Space #\\Tab) (subseq line 0 c)))
                                 (val (string-trim '(#\\Space #\\Tab) (subseq line (1+ c)))))
                             (when (and (member key keys :test #'string=) (plusp (length val))
                                        (not (assoc key found :test #'string=))
                                        ;; Hardware comes after the blocks: take it wherever it is
                                        (or (not seen-blank) (string= key \"Hardware\")))
                               (push (cons key val) found))))))
            found)))
    (error () nil)))

(defun machine-instance ()
  (or (%proc-line \"/proc/sys/kernel/hostname\") \"modus\"))

(defun machine-type ()
  \"uname's machine -- unless this is a 32-bit image on a 64-bit kernel, whose uname names the
   kernel's: an i386 image on a PC was an x86_64, with :X86-64 in *FEATURES*.\"
  (let ((m (%uname-field 260)) (b (%machine-build-type)))
    (if (or (null m)
            (member (cons b m) '((\"i386\" . \"x86_64\") (\"armv7l\" . \"aarch64\") (\"ppc\" . \"ppc64\")
                                 (\"ppc\" . \"ppc64le\") (\"riscv32\" . \"riscv64\"))
                    :test #'equal))
        b
        m)))

(defun machine-version ()
  \"The processor: an ARM's part decoded, with the SoC's Hardware line; else /proc/cpuinfo's model
   name; else MACHINE-TYPE.\"
  (let* ((f (%cpuinfo-fields '(\"model name\" \"cpu model\" \"cpu\" \"uarch\" \"Hardware\"
                               \"CPU implementer\" \"CPU part\" \"CPU variant\" \"CPU revision\")))
         (get (lambda (k) (cdr (assoc k f :test #'string=))))
         (num (lambda (k) (let ((v (funcall get k)))
                            (and v (handler-case
                                       (if (and (> (length v) 2) (string-equal (subseq v 0 2) \"0x\"))
                                           (parse-integer v :start 2 :radix 16)
                                           (parse-integer v))
                                     (error () nil))))))
         (impl (funcall num \"CPU implementer\")) (part (funcall num \"CPU part\"))
         (core (if (and impl part)
                   (%arm-cpu-name impl part (or (funcall num \"CPU variant\") 0) (or (funcall num \"CPU revision\") 0))
                   (or (funcall get \"model name\") (funcall get \"cpu model\") (funcall get \"uarch\")
                       (funcall get \"cpu\"))))
         (hw (funcall get \"Hardware\")))
    (cond ((and core hw) (concatenate 'string core \", \" hw))
          (core core)
          (hw hw)
          ;; no /proc (the macOS and Windows hosts): an x86 asks CPUID, in user mode
          (t (or (%host-cpu-name) (machine-type))))))
")))))

;; MODUS_LISP_SPIN_AT spin points inside kernel-main (see %LISP-SPIN-FORM in
;; build-cl-repl-common.lisp, which defines the knob).  Other images that build
;; through this file have no such helper, and get "".
(defun %cli-spin (name)
  (if (fboundp '%lisp-spin-form) (funcall '%lisp-spin-form name) ""))

;;; HOSTED i386, arm32, ppc32, 68k, RISC-V: THE SB-THREAD SHIM'S PRIMITIVES, single-threaded.  The
;;; shim is boot-evaluated in every image (*SB-SHIM-TEXT*), but its primitives --
;;; %SYNC-CELL, %MUTEX-LOCK and the rest -- come from net/hosted-sync.lisp, which only the
;;; threaded x64 and AArch64 CLIs carry, or net/bare-sync.lisp, which only the bare images
;;; carry.  These had neither, so the first SB-THREAD:MAKE-MUTEX (natrium's *POOL-LOCK*,
;;; glass/fb's framebuffer locks, loom's page lock) died UNDEFINED-FUNCTION NIL.  They
;;; have one thread, so bare-sync's answers are the honest ones; what differs is the arena
;;; (zeroed memory nothing else uses, mvm/fixed-addresses.lisp) and the clock, which here
;;; is a real one: the process's clock and nanosleep(2), not a busy loop.
;;; Cells go round-robin, as on the bare PCs (build-cl-repl-common): one thread never
;;; blocks on a lock, so two mutexes sharing a cell cannot wait on each other, and a long
;;; session that keeps making framebuffers does not run the arena out.
(defun %hosted-sync-arena ()
  "The cell arena's (START END SLEEP) on a hosted single-threaded CLI that has one, or NIL.
   SLEEP: :NANOSLEEP-32 (nanosleep(2), syscall 162, 32-bit timespec) or the clock_nanosleep
   syscall number with a 64-bit timespec (RISC-V: RV32 has no nanosleep)."
  (and (not *cli-bare-metal*)
       (case *cli-arch*
         (:i386 '(#x10020000 #x10030000 :nanosleep-32))   ; BSS, boot/boot-linux-i386.lisp
         ;; between the handler frames and the heap, in the stub's own mapping
         ((:arm32 :ppc32) '(#x10022000 #x10028000 :nanosleep-32))
         ;; past the static cards' marks, below the staged argv
         (:68k '(#x10008000 #x10009000 :nanosleep-32))
         ;; past the handler-frame extension's two words, up to the heap
         (:riscv32 '(#x10026040 #x10028000 407))           ; clock_nanosleep_time64
         ;; with threads, net/hosted-sync.lisp has the real ones
         (:riscv64 (and (not cl-user::*layout-threads*)
                        '(#x10026040 #x10028000 115))))))   ; clock_nanosleep

;;; A hosted CLI's console is standard output: a string goes there in one write(2)
;;; (cl-fileio %CONSOLE-WRITE-RUN).  Not the web image, whose console is the page's.
(when (and (not *cli-bare-metal*)
           (not (boundp 'cl-user::*web-narrow*))
           (member *cli-arch* '(:x64 :aarch64 :arm32 :i386 :ppc32 :riscv32 :riscv64 :68k)))
  (setf *cli-arch-probe-source*
        (concatenate 'string *cli-arch-probe-source* (string #\Newline)
                     "(defun modus.runtime::%console-fd () 1)" (string #\Newline))))

(when (%hosted-sync-arena)
  (destructuring-bind (start end sleep) (%hosted-sync-arena)
    (let ((cells (1- (floor (- end start) 64))))
      (setf *cli-arch-probe-source*
            (concatenate 'string *cli-arch-probe-source* (string #\Newline)
                         (mvm-text "net/bare-sync.lisp")
                         (format nil "
(defun %bare-sync-arena () (values ~D ~D))
(defun %sync-cell ()
  (let* ((n (mem-ref ~D :u32))
         (a (+ ~D (* (mod n ~D) 64))))
    (when (< n ~D) (dotimes (i 8) (%gc-write64 (+ a (* i 8)) 0)))
    (setf (mem-ref ~D :u32) (+ n 1))
    a))
(defun %monotonic-ns ()
  (* (get-internal-real-time) (floor 1000000000 internal-time-units-per-second)))
"
                                 start end start (+ start 64) cells cells start)
                         ;; the timespec is the arena's header words from +16
                         (if (eq sleep :nanosleep-32)
                             (format nil "
(defun %sleep-ms (ms)
  (let ((ms (max ms 0)))
    (setf (mem-ref ~D :u32) (floor ms 1000))
    (setf (mem-ref ~D :u32) (* (mod ms 1000) 1000000))
    (syscall3 162 ~D 0 0))
  nil)
" (+ start 16) (+ start 20) (+ start 16))
                             (format nil "
(defun %sleep-ms (ms)
  (let ((ms (max ms 0)))
    (setf (mem-ref ~D :u32) (floor ms 1000))
    (setf (mem-ref ~D :u32) 0)
    (setf (mem-ref ~D :u32) (* (mod ms 1000) 1000000))
    (setf (mem-ref ~D :u32) 0)
    (syscall6 ~D 1 0 ~D 0 0 0))
  nil)
" (+ start 16) (+ start 20) (+ start 24) (+ start 28) sleep (+ start 16))))))))

(defvar *driver-source*
 (concatenate 'string
  ;; ARCH SLOT: sys-exit / halt.  exit_group — the one that ends the PROCESS
  ;; and not merely the calling thread — is syscall 231 on x86-64, 94 on the
  ;; AArch64 generic ABI and 252 on i386.  Using plain `exit' (60/93/1) is a
  ;; hang the moment a second thread is alive; see the arch files.
  *cli-arch-syscall-source*
  (%machine-type-source)
  (mvm-text "lib/runtime-backquote.lisp")
  ;; ARCH SLOT: arch-address diagnostic probes, baked ahead of kernel-main.
  *cli-arch-probe-source*
  "(defun kernel-main ()
"
  (%cli-spin "km-entry")
  ;; ARCH SLOT: hardware setup that must precede the FIRST allocation
  ;; (aarch64 zeroes the runtime-metadata BSS slots and reserves the GC
  ;; object-start bitmap here; on x64 the boot preamble already did it).
  *cli-arch-kernel-prologue*
  (%cli-spin "km-after-prologue")
  ;; SAVE-AND-DIE restore (lib/save-image.lisp).  `modus --core FILE ...' reads
  ;; a heap snapshot IN PLACE OF the boot init below: the snapshot carries every
  ;; table init-symbol-table onward would build, so it must land first, and the
  ;; arch prologue above has already mapped this process's bitmaps.  Hosted only.
  ;; %KERNEL-REDIRECTS-REAPPLY is called HERE and not from %CORE-POST-RESTORE,
  ;; which several images redefine (last-defun-wins: net/hosted-ssh.lisp's
  ;; replaces lib/save-image.lisp's outright): image functions redefined before
  ;; the save come back unpatched with the binary (mvm-eval.lisp, REDEFINING A
  ;; KERNEL FUNCTION), and a restored process must call the definitions it saved.
  (cond ((not *cli-bare-metal*)
         (concatenate 'string "  (when (%core-requested-p)
    (%restore-image)
    (%core-post-restore)
    (%kernel-redirects-reapply)
    (%core-run-restore-hooks)
" *cli-gc-budget-source* (if *cli-main-dynb-p* "    (%dynb-main-init)
" "") "    (handler-case (cli-toplevel) (t (c) (%cli-exit 1)))
    (%cli-exit 0))
"))
        ;; Bare metal: the core is a RAM range the boot loader placed; the
        ;; arch says what a restored process runs instead of boot init.
        ((string= *cli-arch-core-resume* "") "")
        (t (concatenate 'string "  (when (and (%core-requested-p) (%core-pre-restore))
    (%restore-image)
    (%core-post-restore)
    (%kernel-redirects-reapply)
    (%core-run-restore-hooks)
" *cli-arch-core-resume* "    )
")))
  *cli-gc-budget-source*
  ;; ---- SHARED boot init.  Identical on every arch, and the whole reason this
  ;; ---- file exists: task #245 (the missing (init-all-globals)) lived here.
  "  (init-symbol-table)
"
  (%cli-spin "km-symtab")
  "  (init-keyword-table)
"
  (%cli-spin "km-kwtab")
  "  (%seed-static-keywords)
"
  (%cli-spin "km-seedkw")
  "  (%init-packages)
"
  (%cli-spin "km-packages")
  "  (%init-streams)
"
  (%cli-spin "km-after-tables")
  ;; BARE-METAL SEAM.  %init-streams ends with
  ;;   (setq *error-output* (%make-file-stream-full 2 1))
  ;; — a Linux fd-2 stream.  Writing one char to it runs %fs-write-char ->
  ;; %sys-write-raw -> (syscall3 1 …) -> TRAP #x0502, a literal SVC/SYSCALL with
  ;; no OS behind it.  That made reading ANY global by name fail at COMPILE time
  ;; (task #212): compile-variable-ref's implicit-global arm FORMATs to
  ;; *error-output* before it emits the read, so `*n*' faulted, and HANDLER-CASE
  ;; could not even be compiled to catch it.  There is exactly one console on a
  ;; bare board, so stderr is the serial port.
  (if *cli-bare-metal*
      "  (setq *error-output* *standard-output*)
"
      "")
  "  (%init-reader)
  (%init-condition-types)
  (%init-method-combinations)
  (%init-symbol-function-table)
  (%init-sft-auto)
  (setq *sym-name-table* (make-hash-table))
  (%init-sym-name-auto)
  (setq *macro-table* (make-hash-table))
  (%init-runtime-macros)
  (setq *cstr-scratch* (%conv-addr #x0FE00000))  ; moved below heap base
  (setq *io-buf-addr*  (%conv-addr #x0FF00000))  ; moved out of heap semispace 0; see memory note
"
  ;; BARE-METAL SEAM.  %init-signal-handling -> %install-signal-handlers ->
  ;; TRAP #x0520, which BOTH translators emit as unconditional rt_sigaction
  ;; syscalls (translate-aarch64.lisp ~2523 is NOT gated on
  ;; *aarch64-linux-mode*).  On bare metal that is an SVC with no OS to service
  ;; it — a synchronous exception, and on a Pi every vector is `b .', so it
  ;; wedges the machine silently.  Hardware-fault recovery on bare metal is the
  ;; boot's own vector table (x64: boot-x64.lisp IDT 13/14), not sigaction.
  (if *cli-bare-metal* "" "  (%init-signal-handling)
")
  "  (%init-signal-symbols)
  (%init-make-load-form)
  (%install-runtime-backquote)
  (%seat-backquote-markers)
  ;; Init RT counters + registry (defvar init thunks don't run on bare metal)
  (setq *rt-test-count* 0)
  (setq *rt-pass-count* 0)
  (setq *rt-fail-count* 0)
  (setq *rt-registered-tests* nil)
  (%install-deftest-macro)
  ;; Run all built-in defvar init thunks.  Each is wrapped in
  ;; handler-case at compile time so a thunk that references a not-yet-
  ;; bound symbol can't kill the chain — see CLAUDE.md known limitation
  ;; #7 history.  Most thunks succeed and we get init values for free.
"
  ;; BARE-METAL SEAM: an outer wrap as well.  A thunk that ESCAPES the
  ;; compile-time handler-case is a recoverable Lisp error on a hosted image and
  ;; an unrecoverable spin on a board whose exception vectors are `b .'.
  (if *cli-bare-metal*
      "  (handler-case (init-all-globals) (t (c) nil))
"
      "  (init-all-globals)
")
  *cli-early-layout-source*
  (%cli-spin "km-after-globals")
  ;; The standard GFs with system-supplied methods (PRINT-OBJECT,
  ;; DESCRIBE-OBJECT, INITIALIZE-INSTANCE, ...): the CL REPL images always ran
  ;; this, the CLI never did, so none of them was a GENERIC-FUNCTION here
  ;; (upstream ALL-STANDARD-GENERIC-FUNCTIONS-ARE-INSTANCES-OF-THAT-CLASS).
  ;; After the defvar thunks, which would reset its registries.
  "  (%init-clos-protocol)
"
  ;; ARCH SLOT: file-I/O scratch addresses, spliced HERE — after
  ;; (init-all-globals), deliberately.
  ;;
  ;; FINDING (2026-08, i386 convergence): the two `(setq *cstr-scratch* ...)' /
  ;; `(setq *io-buf-addr* ...)' lines ~20 lines above are DEAD CODE on both
  ;; 64-bit ports.  init-all-globals re-runs cl-fileio.lisp's defvar init
  ;; thunks, which restore #x1DF00000 / #x1DE00000; a running ./modus reports
  ;; exactly those, not the 0x0FE00000 pair the setqs name.  It is harmless
  ;; there only because the 64-bit BSS happens to cover both addresses.  It is
  ;; NOT harmless on a port with a smaller BSS: i386 reserves through
  ;; +linux-i386-bss-end+ = 0x10020000, so 0x1DF00000 is unmapped and every
  ;; %string-to-cstr would fault.  Hence a slot that lands AFTER the thunks.
  ;; The dead lines above are left byte-for-byte alone so the two shipping
  ;; 64-bit images stay identical; fixing them is a separate, gated change.
  ;;
  ;; x64/aarch64 pass "" here, so this splice adds nothing to their blobs.
  *cli-arch-io-scratch-source*
  "  ;; ANSI numeric/array constants whose DEFCONSTANT init thunks don't run
  ;; at boot (limitation #7).  The x64-linux gate image sets these in its
  ;; own kernel-main; build-generic relied only on init-all-globals, so
  ;; array-dimension-limit et al. were UNBOUND — third-party code that
  ;; reads them at read-time (chipz types-and-tables.lisp:
  ;; (deftype index () '(mod #.array-dimension-limit))) got UNBOUND-VARIABLE
  ;; during READ, silently dropping the whole file.
  ;; The real limit, which MAKE-ARRAY checks (prelude.lisp %ARRAY-SIZE-LIMIT): 2^56
  ;; on a 64-bit word, 2^24 on a 32-bit one.  2^24 everywhere understated the 64-bit
  ;; one by 2^32 -- a 128 MB byte buffer is an ordinary build object.
  (setq array-total-size-limit  (%array-size-limit))
  (setq array-dimension-limit   (%array-size-limit))
  (setq array-rank-limit        256)
  ;; No fixed bound: past 120 a call passes the list of the rest (APPLY,
  ;; +REST-TAIL-NARGS+ in compiler.lisp), as SBCL does
  (setq call-arguments-limit    most-positive-fixnum)
  (setq lambda-parameters-limit 120)
  ;; CHAR-CODE-LIMIT.  Modus characters are a 21-bit code field in the
  ;; character immediate (runtime/tags.lisp), and CODE-CHAR/CHAR-CODE
  ;; round-trip exactly across the whole Unicode range (65, 255, 256,
  ;; 1000, 65535, 65536, 100000, 1114111 all verified), so the CLHS-
  ;; conformant value is the full Unicode codespace: #x110000.  It was
  ;; UNBOUND in the shipping image (limitation #7 — DEFCONSTANT init
  ;; thunks don't run at boot), which broke babel src/strings.lisp:42:
  ;; a CASE over (eval char-code-limit) that accepts EXACTLY #x100 /
  ;; #x10000 / #x110000 and errors otherwise.  #x110000 selects babel's
  ;; full-unicode string path.
  ;; NOTE: this whole kernel-main is inside a Lisp STRING literal — never
  ;; put a double-quote character in these comments.
  (setq char-code-limit         #x110000)
  ;; lambda-list-keywords: a standard CL constant.  alexandria's macros.lisp
  ;; reads `#.(set-difference lambda-list-keywords '(...))' at READ time — if
  ;; unbound the whole form is silently dropped, cascading to undefined
  ;; parse-ordinary-lambda-list and downstream defuns.  (Same read-time class
  ;; as array-dimension-limit above; the aarch64 builds already set this.)
  (setq lambda-list-keywords    '(&allow-other-keys &aux &body &environment &key
                                   &optional &rest &whole))
  (setq multiple-values-limit   20)
  (setq pi 3.141592653589793d0)
  ;; AFTER init-all-globals — overrides defvar's init.  *write-object-
  ;; budget* defvars to 0 which immediately exhausts; we want a huge
  ;; budget so test names print fully.
  (setq *write-object-budget* 1000000)
  ;; Runtime CL macros (when/unless/setf/incf/case/dolist/etc.) — must
  ;; come AFTER init-all-globals so *modus-runtime-macros* has its
  ;; defvar value before we walk it.  Outer handler-case in case a
  ;; macro source string fails to parse (the install fn itself doesn't
  ;; wrap — see %install-runtime-cl-macros docstring).
  (handler-case (%install-runtime-cl-macros) (t (c) nil))
  ;; Compiler-macro NAME SET.  *%compiler-macro-hashes* is a DEFVAR whose
  ;; init form does not run at boot (MVM Active Limitation 7) — in this
  ;; image the variable read back UNBOUND, so %COMPILER-MACRO-P was
  ;; always NIL and MACRO-FUNCTION reported the compiler-implemented CL
  ;; macros that have NO runtime expander entry (LOOP DEFUN DEFMACRO
  ;; DEFVAR DEFSTRUCT MULTIPLE-VALUE-BIND HANDLER-CASE HANDLER-BIND
  ;; RESTART-CASE WITH-OPEN-FILE WITH-OUTPUT-TO-STRING
  ;; WITH-INPUT-FROM-STRING LAMBDA) as ORDINARY FUNCTIONS.  A library
  ;; code walker that dispatches on MACRO-FUNCTION then treats
  ;; (handler-case …) as a call.  The x64-linux / x64 / aarch64* / i386
  ;; images have called this in their own kernel-main all along; the
  ;; generic images never did.  Same class as the char-code-limit and
  ;; *gensym-counter* fixes above: an explicit call, not an init form.
  ;; MUST come after init-all-globals (which would re-NIL the defvar).
  (init-compiler-macro-set)
  ;; tar.lisp's *tar-block-size* defvar init-thunk doesn't run at boot (MVM
  ;; Active Limitation 7); set it so the baked tar reader works.  This is a
  ;; general library primitive, NOT ql wiring — the QL package + ql:quickload
  ;; come only from a runtime (load) of modus-quicklisp/setup.lisp.
  (setq *tar-block-size* 512)
  ;; Bind the MODUS package's generic runtime functions (jit-eager…).  After
  ;; init-all-globals and function install, so the symbol-function table has them.
  (handler-case (%init-modus-package) (t (c) nil))
"
  ;; the SSH interface (net/ssh.lisp): its defaults, then hosted-ssh.lisp's
  ;; transport, entropy and keys.  Only the hosted x64 CLI bakes SSH.
  (if (and (eq *cli-arch* :x64) (not *cli-bare-metal*))
      "  (modus.ssh::%bind-ssh-seams)
  (%bind-hosted-ssh-seams)
"
      "")
  ;; The main thread's binding stack (net/hosted-sync.lisp %DYNB-MAIN-INIT;
  ;; prelude THE MAIN THREAD'S BINDING STACK): before the toplevel binds
  ;; anything, so a thread started later sees global values, not main's.
  ;; Hosted x86-64 and threaded AArch64: their collectors scan the stack
  ;; (EMIT-DYNBIND-ROOT-SCAN, EMIT-AARCH64-DYNBIND-ROOT-SCAN).
  (if *cli-main-dynb-p*
      "  (%dynb-main-init)
"
      "")
  "  ;; WS5 rung 2: initialize the native JIT if it was baked (MODUS_USE_JIT=1).
  ;; %jit-boot-init is baked to a no-op when JIT is off, or to the translator
  ;; table co-init + (setq *use-jit* t) when JIT is on.  Wrapped so a JIT-init
  ;; crash can never take down a normal boot.
  (handler-case (%jit-boot-init) (t (c) nil))
  ;; :GENERA — install the Genera compatibility surface and push the feature.
  ;; MUST come after %install-runtime-cl-macros (the compat source uses
  ;; DOLIST / WHEN / UNLESS / SETF) and before cli-toplevel, so that
  ;; ~/.modusrc, --load and --eval all already see :genera on *features*.
  ;; Wrapped: a failure here must never take down a normal boot — it just
  ;; leaves Modus unrecognised, which is the pre-#237 status quo.
  ;; MODUS_NO_GENERA=1 skips it (see %install-genera-compat).
  ;; ON DEMAND since 2026-10: see *DEFERRED-SURFACES-SOURCE*.  Features now,
  ;; packages at first lookup.
  (handler-case (%defer-boot-surfaces) (t (c) nil))
  ;; THE SBCL COMPATIBILITY SURFACE — SB-THREAD, SB-BSD-SOCKETS, SB-POSIX,
  ;; SB-SYS, SB-ALIEN.  MUST come after %install-runtime-cl-macros (the source
  ;; uses DEFCLASS / DOLIST / WHEN / UNLESS / LOOP) and BEFORE cli-toplevel, so
  ;; that ~/.modusrc, --load, --script and --eval all see the packages BEFORE
  ;; any form mentioning them is READ.  That ordering is not a nicety: a package
  ;; that does not exist at read time is a READER-ERROR on the whole form, so a
  ;; script saying `sb-thread:make-thread' does not fail at the call, it fails
  ;; at the read.  Wrapped: a failure here must never take down a normal boot.
  ;; MODUS_NO_SB=1 skips it.
  ;; (%install-sb-shims: deferred, see %DEFER-BOOT-SURFACES above.)
  ;; RTEST — the RT regression tester package (mvm/rtest.lisp).  MUST be
  ;; created HERE, at boot, from image code: a package born at runtime is
  ;; marked runtime-born and its symbols get package-folded function-table
  ;; keys, so a runtime-born RTEST would give RTEST:DO-TESTS a different key
  ;; than the DO-TESTS compiled into this image and every library suite that
  ;; inherits it through (:use :rtest) would hit UNDEFINED-FUNCTION.  Also
  ;; overrides the deftest macro installed by %install-deftest-macro above
  ;; with the RT-faithful one (lazy form, literal expected values).  Wrapped:
  ;; a failure here must never take down a normal boot.
  (handler-case (%init-rtest) (t (c) nil))
  ;; ASDF INTERFACE — the ASDF / UIOP / ASDF-USER packages and entry points
  ;; over Modus's OWN loader (net/asdf-interface.lisp).  MUST come after
  ;; %install-runtime-cl-macros (the source uses DOLIST/WHEN/UNLESS/DEFCLASS)
  ;; and before cli-toplevel, so ~/.modusrc, --load and --eval all see the
  ;; :asdf* features and can (install-tarball) a system whose .asd opens with
  ;; a read-time `#.(version<= \"3.1\" (asdf-version))' guard.  Wrapped: a
  ;; failure here must never take down a normal boot.  MODUS_NO_ASDF=1 skips.
  ;; (%install-asdf-interface: deferred, see %DEFER-BOOT-SURFACES above.)
"
  (%cli-spin "km-pre-epilogue")
  ;; ARCH SLOT: the toplevel entry / probe program.
  *cli-arch-kernel-epilogue*))

;; MODUS_LISP_SPIN_AFTER="(form)" -- a `(loop)' right after that exact line of
;; kernel-main: single-form resolution for the spin-point bisect, without a
;; named point per line.  The line must exist (else the build stops); unset,
;; *DRIVER-SOURCE* is untouched.
(let ((v (sb-ext:posix-getenv "MODUS_LISP_SPIN_AFTER")))
  (when (and v (plusp (length v)))
    (let* ((needle (format nil "  ~A~%" v))
           (km (search "(defun kernel-main ()" *driver-source*))
           (pos (and km (search needle *driver-source* :start2 km))))
      (unless pos (error "MODUS_LISP_SPIN_AFTER: no line ~S in kernel-main" v))
      (setf *driver-source*
            (concatenate 'string (subseq *driver-source* 0 (+ pos (length needle)))
                         "  (loop)
" (subseq *driver-source* (+ pos (length needle)))))
      (format t "~&;; Lisp boot: SPIN AFTER ~A~%" v))))

;;; ============================================================
;;; :GENERA compatibility surface (task #237)
;;;
;;; Modus advertises :GENERA.  The rationale, the honest-degeneracy list and
;;; the ladder measurement live in net/genera-compat.lisp's header.
;;;
;;; WHY THIS IS BAKED AS A SOURCE **STRING** EVALUATED AT BOOT, rather than
;;; compiled into the image like every other file above:
;;;
;;;   The Genera surface is definitions of symbols in packages that do not
;;;   exist outside a running Modus — `scl::locf', `sys::store-conditional',
;;;   `process::atomic-incf'.  Every first-party build source is read by
;;;   CHECK-PARSES with SBCL's reader, which rejects those with "Package SCL
;;;   does not exist"; and the build blob itself is read host-side, so the
;;;   same wall stands one layer down.  Making the MVM compiler able to
;;;   compile non-CL package-qualified definitions from build source is real
;;;   work and is NOT this change.  So the text is carried as a literal and
;;;   handed to %IT-EVAL-SOURCE — the SAME code path a `--load' of the file
;;;   takes, which is exactly how the ladder result was measured.
;;;
;;;   MEASURED COST: +386 ms on a 1143 ms boot (+34%), of which ~305 ms is
;;;   genera-compat.lisp and ~81 ms is cooperative-atomics.lisp.  That is the
;;;   honest current price of a runtime-evaluated prelude; the way to remove
;;;   it is to teach the compiler the packages, not to trim the shim.
;;;
;;;   ESCAPE HATCH: MODUS_NO_GENERA=1 in the environment skips the install
;;;   entirely — no :genera, no packages, boot cost back to baseline.  Same
;;;   reversible-flip pattern as MODUS_NO_EVAL2.
;;; ============================================================

(defun %strip-lisp-comments (text)
  "TEXT with its ; and #| |# comments removed, for source evaluated at boot
   from a baked string (MODUS_SMALL_IMAGE: comments cost image bytes and, when
   they hold a character above 255, keep the whole literal wide).  Strings,
   |quoted symbols| and #\\x characters are copied untouched; a removed line
   comment keeps its newline, and a run of whitespace becomes one."
  (with-output-to-string (out)
    (let ((n (length text)) (i 0))
      (loop while (< i n)
            do (let ((c (char text i)))
                 (cond
                   ((char= c #\")                    ; string
                    (write-char c out) (incf i)
                    (loop while (< i n)
                          do (let ((d (char text i)))
                               (write-char d out) (incf i)
                               (cond ((char= d #\\) (when (< i n) (write-char (char text i) out) (incf i)))
                                     ((char= d #\") (return))))))
                   ((char= c #\|)                    ; |quoted symbol|
                    (write-char c out) (incf i)
                    (loop while (< i n)
                          do (let ((d (char text i)))
                               (write-char d out) (incf i)
                               (cond ((char= d #\\) (when (< i n) (write-char (char text i) out) (incf i)))
                                     ((char= d #\|) (return))))))
                   ((and (char= c #\#) (< (1+ i) n) (char= (char text (1+ i)) #\\))
                    ;; #\x: copy the backslash and the character after it
                    (write-char c out) (write-char #\\ out) (incf i 2)
                    (when (< i n) (write-char (char text i) out) (incf i)))
                   ((and (char= c #\#) (< (1+ i) n) (char= (char text (1+ i)) #\|))
                    (let ((depth 1)) (incf i 2)          ; #| ... |#, nested
                      (loop while (and (< i n) (> depth 0))
                            do (cond ((and (char= (char text i) #\|) (< (1+ i) n)
                                           (char= (char text (1+ i)) #\#))
                                      (decf depth) (incf i 2))
                                     ((and (char= (char text i) #\#) (< (1+ i) n)
                                           (char= (char text (1+ i)) #\|))
                                      (incf depth) (incf i 2))
                                     (t (incf i)))))
                    (write-char #\Space out))
                   ((char= c #\;)                    ; ; to end of line
                    (loop while (and (< i n) (char/= (char text i) #\Newline)) do (incf i)))
                   ((member c '(#\Space #\Tab #\Newline #\Return #\Page))
                    ;; a run of whitespace is one separator
                    (let ((nl nil))
                      (loop while (and (< i n) (member (char text i)
                                                       '(#\Space #\Tab #\Newline #\Return #\Page)))
                            do (when (char= (char text i) #\Newline) (setq nl t))
                               (incf i))
                      (write-char (if nl #\Newline #\Space) out)))
                   (t (write-char c out) (incf i))))))))

(defun %small-boot-text (text)
  "TEXT as baked for boot-time evaluation.  In a small image: no comments, and
   the em dash and ellipsis in its docstrings spelled -- and ..., so the
   literal pools at a byte a character (one character above 255 keeps a
   whole literal wide)."
  (if cl-user::*small-image*
      (with-output-to-string (out)
        (loop for c across (%strip-lisp-comments text)
              do (case (char-code c)
                   (#x2014 (write-string "--" out))
                   (#x2026 (write-string "..." out))
                   (t (write-char c out)))))
      text))

(defun %escape-lisp-string (text)
  "Escape TEXT so it can be emitted as a Lisp string literal."
  (with-output-to-string (out)
    (loop for c across text
          do (cond ((char= c #\\) (write-string "\\\\" out))
                   ((char= c #\") (write-string "\\\"" out))
                   (t (write-char c out))))))

(defvar *genera-compat-text*
  (if cl-user::*no-surfaces* "" (read-file-text (merge-pathnames "net/genera-compat.lisp" *modus-base*))))

;;; The cooperative atomics are installed EAGERLY even though the Genera layer
;;; is installed on demand (*DEFERRED-SURFACES-SOURCE*): %ATOMIC-INCF and
;;; friends are unqualified CL-USER MACROS, so code reaches them without
;;; looking up any package, and a function compiled before they exist compiles
;;; them as calls to undefined functions -- test/hosted-atomics.lisp's workers
;;; did exactly that (9 of 31).  They were always evaluated first, ahead of
;;; genera-compat.lisp; they still are, just at boot and on their own.
(defvar *cooperative-atomics-text*
  (if cl-user::*no-surfaces* "" (read-file-text (merge-pathnames "net/cooperative-atomics.lisp" *modus-base*))))

(defvar *genera-source*
  (concatenate 'string "
(defun %cooperative-atomics-source ()
  \"" (%escape-lisp-string (%small-boot-text *cooperative-atomics-text*)) "\")

(defun %genera-compat-source ()
  \"" (%escape-lisp-string (%small-boot-text *genera-compat-text*)) "\")

(defun %install-genera-compat ()
  ;; MODUS_NO_GENERA=1 => do not advertise :genera and do not create the
  ;; Genera packages.  Everything downstream keys off the feature, so this
  ;; one check is the whole rollback.
  (let ((off (%cli-getenv \"MODUS_NO_GENERA\")))
    (if (and off (> (length off) 0) (not (string= off \"0\")))
        nil
        (progn (%it-eval-kernel-source (%genera-compat-source) \"genera-compat\") t))))
"))

(format t "  genera:  ~D chars (compat source baked for boot-time eval)~%"
        (length *genera-compat-text*))

;;; ============================================================
;;; THE SBCL COMPATIBILITY SURFACE (SB-THREAD, SB-BSD-SOCKETS, SB-POSIX,
;;; SB-SYS, SB-ALIEN)
;;;
;;; net/sb-thread-shim.lisp and net/sb-sys-shim.lisp have the rationale and
;;; the PARTIAL list.  Baked as boot-evaluated SOURCE STRINGS for the same
;;; reason the Genera surface is, and for one more: these packages EXIST on
;;; the host.  `(defpackage "SB-THREAD" …)' read and evaluated host-side
;;; would collide with SBCL's own, and `(defun sb-thread:make-thread …)'
;;; would be a package-lock violation.  Carried as a literal, nothing
;;; host-side ever reads a form in them.
;;;
;;; ORDER: THREAD BEFORE SYS.  The socket shim's SOCKET-MAKE-STREAM and the
;;; thread shim are independent, but %SB-THREADS-UP is the thing that turns
;;; per-CPU regions on, and anything that wants a thread wants that first.
;;;
;;; WHY IT IS INSTALLED AT ALL, given that modus advertises :GENERA and not
;;; :SBCL.  Because `#+sb-thread' in portable code — glass/fb's framebuffer
;;; and clipboard locks are exactly this — is a question about a SURFACE, not
;;; about a vendor.  With the surface present, that code takes the same arm
;;; SBCL takes, which is the arm it is tested on.  The features pushed are
;;; :SB-THREAD and :SB-BSD-SOCKETS and NOT :SBCL: modus is not SBCL and code
;;; that asks whether it is still gets the right answer.
;;;
;;; NOTHING HERE LISTENS, CONNECTS OR STARTS A THREAD.  Installing the shim
;;; creates packages and defines functions.  A socket is opened when a caller
;;; makes one; a thread starts when a caller asks for one.
;;;
;;; ESCAPE HATCH: MODUS_NO_SB=1 skips both entirely — no packages, no
;;; features, boot cost back to baseline.  Same reversible-flip pattern as
;;; MODUS_NO_GENERA.
;;; ============================================================

(defvar *sb-shim-text*
  (if cl-user::*no-surfaces* ""
  (concatenate 'string
               (read-file-text (merge-pathnames "net/sb-thread-shim.lisp"
                                                *modus-base*))
               (string #\Newline)
               ;; MODUS:MAKE-CHANNEL, the message channel between threads: on
               ;; the thread surface's mutexes, wait queues and MODUS:SHARE.
               (read-file-text (merge-pathnames "net/modus-channel.lisp"
                                                *modus-base*))
               (string #\Newline)
               (read-file-text (merge-pathnames "net/sb-sys-shim.lisp"
                                                *modus-base*))
               (string #\Newline)
               ;; the AArch64 socket floor (its syscall numbers; x86-64 has hosted-sockets-post)
               (if (or (eq *cli-arch* :aarch64)
                       (and (eq *cli-arch* :riscv64) cl-user::*layout-threads*))
                   (read-file-text (merge-pathnames "net/hosted-sockets-a64.lisp" *modus-base*))
                   "")
               (string #\Newline)
               (read-file-text (merge-pathnames "net/sb-bsd-sockets-shim.lisp"
                                                *modus-base*))
               (string #\Newline)
               ;; SB-MOP LAST: it IMPORTs into its own package and touches nothing the two above
               ;; define, but it does read modus's CLOS internals (%FIND-CLOS-CLASS, %GF-METHODS),
               ;; so it wants the image fully up.  Rides MODUS_NO_SB with the others.
               (read-file-text (merge-pathnames "net/sb-mop-shim.lisp"
                                                *modus-base*)))))

(defvar *sb-shim-source*
  (concatenate 'string "
(defun %sb-shim-source ()
  \"" (%escape-lisp-string (%small-boot-text *sb-shim-text*)) "\")

(defun %install-sb-shims ()
  (let ((off (%cli-getenv \"MODUS_NO_SB\")))
    (if (and off (> (length off) 0) (not (string= off \"0\")))
        nil
        (progn (%it-eval-kernel-source (%sb-shim-source) \"sb-shims\")
               (%publish-ensure-gray-streams)
               (%publish-runtime-api)
               (%ignore-sigpipe)
               t))))
"))

(format t "  sb-shim: ~D chars (sb-thread/sb-bsd-sockets source baked for boot-time eval)~%"
        (length *sb-shim-text*))

;;; GRAY STREAMS: baked like the shims above but evaluated ON DEMAND, not at
;;; boot (net/sb-gray-shim.lisp's header has the measurement).
(defvar *sb-gray-text*
  (if cl-user::*no-surfaces* "" (read-file-text (merge-pathnames "net/sb-gray-shim.lisp" *modus-base*))))

(defvar *sb-gray-source*
  (concatenate 'string "
(defun %sb-gray-source ()
  \"" (%escape-lisp-string (%small-boot-text *sb-gray-text*)) "\")

(defun %ensure-gray-streams-aot ()
  (let ((p (find-package \"GRAY-STREAMS\")))
    (if (or (modus.runtime::%compiler-loading-p)
            (and p (find-class (intern \"FUNDAMENTAL-STREAM\" p) nil)))
        t
        (let ((off (%cli-getenv \"MODUS_NO_SB\")))
          (if (and off (> (length off) 0) (not (string= off \"0\")))
              nil
              ;; IN A FIXED PACKAGE.  This runs at the first ASDF load,
              ;; which is usually inside quicklisp's setup.lisp, with
              ;; *PACKAGE* = QL-SETUP -- so the shim's helpers became
              ;; QL-SETUP::%GRAY-P etc., which JIT-EAGER skips (the QL-
              ;; prefix keeps the loader interpreted).  Every WRITE-CHAR /
              ;; WRITE-STRING / FORMAT asks %GRAY-P, so each one paid an
              ;; interpreter entry: ~25 us a character to a string stream.
              ;; SETQ + restore, not a LET of the special (unreliable in
              ;; image code).
              (let ((%pkg *package*))
                (setq *package* (find-package \"MODUS-INT\"))
                (unwind-protect (%it-eval-source (%sb-gray-source) \"sb-gray\")
                  (setq *package* %pkg))
                t))))))

;; THE PUBLIC RUNTIME API (net/hosted-actor-runtime.lisp, net/hosted-sync.lisp).
;; Runtime-compiled code reaches these by direct calls resolved at compile
;; time, but they are not in the symbol-function table, so FBOUNDP, FUNCALL
;; and APPLY of the SYMBOL did not see them -- a library probing
;; (fboundp 'register-per-computation-special) before calling it found NIL.
;; SIGPIPE IS IGNORED, as SBCL does: a write to a socket or pipe the other
;; end closed must come back as EPIPE, not end the process (an actor's TLS
;; write to a server that had hung up killed everything with exit 141).
;; rt_sigaction(SIGPIPE=13, {SIG_IGN, 0, 0, 0}, NULL, 8) = syscall 13.
;; (%IGNORE-SIGPIPE is in the CL bridge, from %IGNORE-SIGPIPE-SOURCE, so runtime EVAL reaches
;; %SET-SIGNAL-DISPOSITION too: SB-SYS:ENABLE-INTERRUPT calls it.)
" (cond (*cli-hosted-actor-runtime-p*
         "(defun %publish-runtime-api () (%publish-runtime-api-hosted))")
        ;; THE HOSTED aarch64 IMAGE WITH THREADS (macOS, iOS) links net/hosted-sync.lisp --
        ;; *CLI-HOSTED-ACTORS-SOURCE*'s first clause -- so it has the per-computation registry
        ;; and its threads bind what is registered (%WITH-COMPUTATION-STATE), but not the actor
        ;; runtime.  Publish the registry alone.  Unpublished, a library's (fboundp
        ;; 'register-per-computation-special) found NIL and its global stayed shared: natrium's
        ;; DRBG, filled by the first worker to want a random byte -- every TLS handshake on a
        ;; worker -- was a refused shared store on the phone.
        ;; (hosted riscv64 is the same)
        ((and (member *cli-arch* '(:aarch64 :riscv64)) (not *cli-bare-metal*)
              cl-user::*layout-threads*)
         "(defun %publish-runtime-api ()
  (let ((f (function register-per-computation-special)))
    (set-symbol-function (intern \"REGISTER-PER-COMPUTATION-SPECIAL\" (find-package \"COMMON-LISP-USER\")) f)
    (when (boundp (quote *symbol-function-table*))
      (puthash \"REGISTER-PER-COMPUTATION-SPECIAL\" *symbol-function-table* f))
    t))")
        ;; THE BARE POWERPC MAC WITH THREADS (a net build: net/ppcmac-threads.lisp and
        ;; net/ppcmac-actors.lisp): the actor runtime and the registry, published as the hosted
        ;; image's are, and the shim told its threads are these
        ((and (boundp 'cl-user::*cl-repl-ppcmac-p*) (symbol-value 'cl-user::*cl-repl-ppcmac-p*)
              (boundp 'cl-user::*net-build-p*) (symbol-value 'cl-user::*net-build-p*))
         "(defun %publish-runtime-api ()
  (let ((pk (find-package \"COMMON-LISP-USER\")))
    (dolist (e (list (cons \"REGISTER-PER-COMPUTATION-SPECIAL\" (function register-per-computation-special))
                     (cons \"ACTORS-START\" (function actors-start))
                     (cons \"ACTORS-STOP\" (function actors-stop))
                     (cons \"ACTORS-SPAWN\" (function actors-spawn))
                     (cons \"ACTORS-SEND\" (function actors-send))
                     (cons \"ACTORS-RECEIVE\" (function actors-receive))
                     (cons \"ACTORS-RECEIVE-IF\" (function actors-receive-if))
                     (cons \"ACTORS-YIELD\" (function actors-yield))
                     (cons \"ACTORS-SELF\" (function actors-self))))
      (set-symbol-function (intern (car e) pk) (cdr e))
      (when (boundp (quote *symbol-function-table*))
        (puthash (car e) *symbol-function-table* (cdr e)))))
  (pushnew :modus-actor-send-timeout *features*)
  (%co-sb-shim-installed)
  t)")
        ;; bare metal, or an image without threads: nothing to publish
        (t "(defun %publish-runtime-api () nil)")) "

(defun %publish-runtime-api-hosted ()
  (let ((pk (find-package \"COMMON-LISP-USER\")))
    (dolist (e (list (cons \"REGISTER-PER-COMPUTATION-SPECIAL\" (function register-per-computation-special))
                     (cons \"ACTORS-START\" (function actors-start))
                     (cons \"ACTORS-STOP\" (function actors-stop))
                     (cons \"ACTORS-SPAWN\" (function actors-spawn))
                     (cons \"ACTORS-SEND\" (function actors-send))
                     (cons \"ACTORS-RECEIVE\" (function actors-receive))
                     (cons \"ACTORS-RECEIVE-IF\" (function actors-receive-if))
                     (cons \"ACTORS-YIELD\" (function actors-yield))
                     (cons \"ACTORS-SELF\" (function actors-self))
                     (cons \"ACTORS-LINK\" (function actors-link))
                     (cons \"COROUTINES-START\" (function coroutines-start))
                     (cons \"COROUTINE-CREATE\" (function coroutine-create))
                     (cons \"COROUTINE-TRANSFER\" (function coroutine-transfer))
                     (cons \"COROUTINE-CURRENT\" (function coroutine-current))
                     (cons \"COROUTINE-DONE-P\" (function coroutine-done-p))
                     (cons \"COROUTINE-STACK-BYTES\" (function coroutine-stack-bytes))
                     (cons \"SET-COROUTINE-STACK-BYTES\" (function set-coroutine-stack-bytes))))
      ;; 0: not linked into this image (the aarch64 CLI has no hosted actors)
      (unless (eql (cdr e) 0)
        (set-symbol-function (intern (car e) pk) (cdr e))
        (when (boundp (quote *symbol-function-table*))
          (puthash (car e) *symbol-function-table* (cdr e)))))
    t))

;; Baked functions are not in runtime EVAL's function table (this blob is kept
;; out of *all-runtime-source* on purpose), so publish the installer under
;; CL-USER::%ENSURE-GRAY-STREAMS the way %INIT-MODUS-PACKAGE publishes
;; JIT-EAGER: the symbol's cell and the SFT key both.
(defun %publish-ensure-gray-streams ()
  (let ((f (function %ensure-gray-streams-aot))
        (dst (intern \"%ENSURE-GRAY-STREAMS\" (find-package \"COMMON-LISP-USER\"))))
    (set-symbol-function dst f)
    (when (boundp (quote *symbol-function-table*))
      (puthash \"%ENSURE-GRAY-STREAMS\" *symbol-function-table* f))
    t))
"))

;;; ============================================================
;;; ASDF INTERFACE over Modus's own loader
;;;
;;; net/asdf-interface.lisp's header has the rationale and the honest
;;; degeneracy list.  Baked as a boot-evaluated SOURCE STRING for the SAME
;;; reason the Genera surface above is: it defines `asdf::load-system' and
;;; `uiop::version<=', and CHECK-PARSES reads first-party build source with
;;; SBCL's reader, which has no ASDF package to resolve those against.  The
;;; compiled half — version arithmetic, .asd reading, component ordering —
;;; already lives in lib/install-tarball.lisp under `%it-' names, so what is
;;; evaluated here is only the naming layer.
;;;
;;; ESCAPE HATCH: MODUS_NO_ASDF=1 skips the install entirely (no ASDF /
;;; UIOP / ASDF-USER packages, no :asdf* features) — same reversible-flip
;;; pattern as MODUS_NO_GENERA.
;;; ============================================================

(defvar *asdf-interface-text*
  (if cl-user::*no-surfaces* "" (read-file-text (merge-pathnames "net/asdf-interface.lisp" *modus-base*))))

(defvar *asdf-source*
  (concatenate 'string "
(defun %asdf-interface-source ()
  \"" (%escape-lisp-string (%small-boot-text *asdf-interface-text*)) "\")

(defun %install-asdf-interface ()
  (let ((off (%cli-getenv \"MODUS_NO_ASDF\")))
    (if (and off (> (length off) 0) (not (string= off \"0\")))
        nil
        (progn (%it-eval-kernel-source (%asdf-interface-source) \"asdf-interface\") t))))
"))

(format t "  asdf:    ~D chars (interface source baked for boot-time eval)~%"
        (length *asdf-interface-text*))


;;; ============================================================
;;; THE BOOT-TIME SURFACES ARE INSTALLED ON DEMAND
;;;
;;; The Genera compat layer, the SBCL compatibility shims and the ASDF
;;; interface are ~210 KB of SOURCE evaluated by runtime EVAL.  At every boot
;;; that was most of the cost: measured on the arm32 CLI under qemu, 16.5 s and
;;; 5 collections with them, 5.1 s and none without, and the smallest heap that
;;; boots went from 11 MB to 8 MB -- and most programs touch none of them.
;;;
;;; So boot now does what is cheap and observable -- pushes each surface's
;;; FEATURES, exports MODUS's shim-provided names behind autoload stubs, and
;;; runs the compiled side effects (%PUBLISH-*, %IGNORE-SIGPIPE) -- and the
;;; source is evaluated the first time anything looks up one of the surface's
;;; PACKAGES: the reader on `sb-thread:make-thread', a FIND-PACKAGE,
;;; INSTALL-TARBALL reading an .asd (it asks for ASDF-USER), or
;;; LIST-ALL-PACKAGES (which installs everything, so it stays complete).
;;;
;;; THE ESCAPE HATCHES ARE UNCHANGED: MODUS_NO_GENERA / MODUS_NO_SB /
;;; MODUS_NO_ASDF skip a surface entirely -- features, packages and all.
;;; An installer runs at most once, in CL-USER with the standard readtable (the
;;; context boot gave it), and its entries are removed BEFORE it runs, so its
;;; own FIND-PACKAGE calls cannot re-enter it.
;;; ============================================================
(defvar *deferred-surfaces-source* "
(defvar *%deferred-packages* nil)
(defvar *%deferred-order* nil)
(defvar *%deferred-installing* nil)

(defun %surface-off-p (var)
  (let ((off (%cli-getenv var)))
    (and off (> (length off) 0) (not (string= off \"0\")))))

(defun %push-feature (f)
  (unless (member f *features*) (setq *features* (cons f *features*))))

(defun %defer-packages (installer names)
  (setq *%deferred-order* (append *%deferred-order* (list installer)))
  (dolist (n names)
    (setq *%deferred-packages* (cons (cons n installer) *%deferred-packages*))))

(defun %run-deferred-installs (&optional only)
  \"Install the pending surface whose installer is ONLY, or with no argument
   EVERY pending one, in boot order.  Nothing nested: while it runs the hook
   answers NIL, so a surface that asks whether another exists gets the answer
   boot gave it.  ONLY because a lookup needs one surface, not all: ASDF alone
   is 0.6 s of an x64 start, ASDF with the SB and Genera surfaces 1.8 s.  What
   a surface installed alone could miss is one it followed at boot; ASDF's
   install counts a pending one as there (net/asdf-interface.lisp).\"
  (unless (or *%deferred-installing*
              (and only (not (member only *%deferred-order*))))
    (let ((order (if only (list only) *%deferred-order*)))
      (if only
          (progn
            (setq *%deferred-order* (remove only *%deferred-order*))
            (setq *%deferred-packages*
                  (remove only *%deferred-packages* :key (function cdr))))
          (progn
            (setq *%deferred-order* nil)
            (setq *%deferred-packages* nil)))
      (setq *%deferred-installing* t)
      ;; Boot's context, whatever the trigger's was: CL-USER, the standard
      ;; readtable, and strict package lookup (INSTALL-TARBALL reads .asd
      ;; files with the lenient missing-package mode on).
      ;;
      ;; AND NO FASL CACHE.  A trigger inside LOAD runs while that load may be
      ;; RECORDING the current toplevel form, and the shim's own
      ;; %IT-EVAL-SOURCE would record or replay through the same per-form
      ;; state: its compiles took the outer form's slot, its definitions became
      ;; that form's effects, and a %FASL-REJECT escaped as %THROW-IN-FLIGHT.
      ;; Saving the slot and effects was not enough (cl-ppcre, fresh cache, 3
      ;; of 3); resetting the depth counters too broke every shim.  So the
      ;; install is RECORDED only when no such form's compile set it off (*FASL-SURFACE-CACHE*);
      ;; it may replay a record, a pea's or the cache's, at any time.  Either way it runs with the
      ;; outer form's slot and effects parked, and the triggering form is TAINTED so it is kept
      ;; as source rather than cached as if the install were its own.
      (let ((pk *package*) (rt *readtable*) (lenient *reader-missing-package-lenient*)
            (fslot *fasl-slot*) (feff *fasl-effects*) (fco *fasl-compile-only*)
            (fsusp *fasl-suspended*) (fsurf *fasl-surface-cache*)
            (undef *%deferred-undefined*) (udef *%unit-defined*))
        (setq *fasl-taint* (if (integerp *fasl-taint*) (+ *fasl-taint* 1) 1))
        (unwind-protect
             (progn
               (setq *fasl-suspended* :supplied)
               ;; Into the cache, but not from the COMPILE of a form being recorded (a macro
               ;; that asks for the package): its slot or its effects are there until its record
               ;; is made, before it runs.
               (setq *fasl-surface-cache* (if (or fslot feff fco) :replay :record))
               ;; a surface names functions this platform may not have (threads,
               ;; subprocesses): collected as WITH-COMPILATION-UNIT does, and
               ;; dropped -- the user did not write those calls
               (setq *%deferred-undefined* nil)
               (setq *%unit-defined* nil)
               (setq *fasl-slot* nil)
               (setq *fasl-effects* nil)
               (setq *fasl-compile-only* nil)
               (dolist (installer order)
                 (setq *package* (find-package \"COMMON-LISP-USER\"))
                 (when *standard-readtable* (setq *readtable* *standard-readtable*))
                 (setq *reader-missing-package-lenient* nil)
                 (handler-case (funcall installer) (t (c) nil))))
          (setq *%deferred-installing* nil)
          (setq *fasl-suspended* fsusp)
          (setq *fasl-surface-cache* fsurf)
          (setq *%deferred-undefined* undef)
          (setq *%unit-defined* udef)
          (setq *fasl-slot* fslot)
          (setq *fasl-effects* feff)
          (setq *fasl-compile-only* fco)
          (setq *package* pk)
          (setq *readtable* rt)
          (setq *reader-missing-package-lenient* lenient)))
      t)))

(defun %deferred-package-hook (name-str)
  (unless (handler-case *%deferred-installing* (t (c) t))
    (let ((al (handler-case *%deferred-packages* (t (c) nil)))
          (hit nil))
      (loop
        (unless (consp al) (return))
        (when (string-equal (car (car al)) name-str)
          (setq hit (cdr (car al)))
          (return))
        (setq al (cdr al)))
      (when hit (%run-deferred-installs hit)))))

(defun %force-deferred-installs ()
  (when (consp (handler-case *%deferred-order* (t (c) nil)))
    (%run-deferred-installs)))

;; Asked by the FASL cache (mvm/fasl.lisp %FASL-READ): a READ that installs
;; the surfaces is recorded, so its replay -- which reads nothing -- installs
;; them too before running code that calls into them.
(defun %deferred-pending-p ()
  (consp (handler-case *%deferred-order* (t (c) nil))))

;; The image's own boot-evaluated source (shims, compat layers, the ASDF
;; interface) is KERNEL code: read it in MODUS-INT, where the internals it
;; calls unqualified live, not in CL-USER (builder packages step 4).  Its
;; public names are package-qualified (sb-thread:..., asdf:..., modus::...).
(defun %it-eval-kernel-source (text name)
  (let ((%kpkg *package*))
    (setq *package* (or (find-package \"MODUS-INT\") *package*))
    (unwind-protect (%it-eval-source text name)
      (setq *package* %kpkg))))

(defun %install-sb-shims-source ()
  (%it-eval-kernel-source (%sb-shim-source) \"sb-shims\")
  t)

(defun %sb-autoload (sym args)
  (if (and (null *%deferred-order*) (not *%deferred-installing*))
      ;; Everything is installed and SYM is still this stub.
      (error \"modus: ~A was not defined when the SB shims were installed\" sym)
      (progn (%run-deferred-installs)
             (apply sym args))))

;; Baked functions are not in runtime EVAL's function table, and the MODUS
;; stubs are EVALUATED, so publish %SB-AUTOLOAD the way
;; %PUBLISH-ENSURE-GRAY-STREAMS publishes its installer.
(defun %publish-sb-autoload ()
  (let ((f (function %sb-autoload))
        (dst (intern \"%SB-AUTOLOAD\" (find-package \"COMMON-LISP-USER\"))))
    (set-symbol-function dst f)
    (when (boundp (quote *symbol-function-table*))
      (puthash \"%SB-AUTOLOAD\" *symbol-function-table* f))
    t))

(defun %defer-boot-surfaces ()
  (setq *%deferred-packages* nil)
  (setq *%deferred-order* nil)
  (setq *%deferred-installing* nil)
  ;; Genera: the word-size feature and :GENERA, as %GENERA-INSTALL-FEATURES.
  (unless (%surface-off-p \"MODUS_NO_GENERA\")
    (unless (or (member :64-bit *features*) (member :32-bit *features*))
      ;; Interned from a string: a :32-BIT literal compiled AOT came out as
      ;; :|| (the name starts with a digit), measured.
      (%push-feature (intern (if (> most-positive-fixnum #xFFFFFFFF) \"64-BIT\" \"32-BIT\")
                             \"KEYWORD\")))
    (%push-feature :genera)
    (modus.runtime::%when-compiler-ready (lambda () (%it-eval-kernel-source (%cooperative-atomics-source) \"cooperative-atomics\")))
    (%defer-packages (function %install-genera-compat)
                     ;; every name a lookup may use, nicknames too: SB-GRAY is
                     ;; GRAY-STREAMS's (glass's listener reads sb-gray:...)
                     (list \"SCL\" \"SYS\" \"SI\" \"PROCESS\" \"CLI\"
                           \"FUTURE-COMMON-LISP\" \"GRAY-STREAMS\" \"SB-GRAY\")))
  ;; SBCL surface.  The compiled side effects run now, as they did.
  (unless (%surface-off-p \"MODUS_NO_SB\")
    (%push-feature :sb-thread)
    (%push-feature :modus-channel)
    ;; the actor runtime's ACTORS-SEND takes :TIMEOUT (bobbin asks for this)
    (when (fboundp 'actors-start) (%push-feature :modus-actor-send-timeout))
    (%push-feature :sb-bsd-sockets)
    ;; :SB-MOP only if every MOP function the shim re-exports exists -- the
    ;; shim's own condition, checked here so the feature is not a promise the
    ;; deferred install would then refuse to keep.
    (when (every (function fboundp)
                 (list 'class-slots 'class-direct-slots 'class-precedence-list
                       'class-direct-superclasses 'class-finalized-p 'finalize-inheritance
                       'validate-superclass 'class-default-initargs
                       'slot-definition-name 'slot-definition-allocation
                       'slot-definition-initargs 'slot-definition-initform
                       'slot-definition-initfunction 'slot-definition-type
                       'slot-definition-readers 'slot-definition-writers
                       'slot-definition-location
                       'generic-function-name 'generic-function-methods
                       'generic-function-lambda-list
                       'method-qualifiers 'method-specializers 'method-function
                       'method-generic-function
                       'compute-applicable-methods 'compute-applicable-methods-using-classes
                       'compute-class-precedence-list 'standard-instance-access))
      (%push-feature :sb-mop))
    (%defer-packages (function %install-sb-shims-source)
                     (list \"SB-THREAD\" \"SB-POSIX\" \"SB-SYS\" \"SB-ALIEN\" \"SB-EXT\"
                           \"SB-KERNEL\" \"SB-INT\" \"SB-DEBUG\" \"SB-BSD-SOCKETS\" \"SB-MOP\"
                           \"SB-UNIX\" \"SB-UNICODE\"))
    ;; MODUS's shim-provided names live in a package that already exists, so
    ;; no package lookup can trigger them: export them now, as stubs that
    ;; install the shims and call the real definition.
    (%publish-sb-autoload)
    (modus.runtime::%when-compiler-ready (lambda () (%it-eval-kernel-source (%modus-autoload-source) \"modus-autoload\")))
    (%publish-ensure-gray-streams)
    (%publish-runtime-api)
    (%ignore-sigpipe))
  ;; ASDF interface: the features are load-bearing on their own (the
  ;; #+asdf3.1 guards in split-sequence.asd and bordeaux-threads.asd).
  (unless (%surface-off-p \"MODUS_NO_ASDF\")
    (dolist (f (list :asdf :asdf2 :asdf3 :asdf3.1 :asdf3.2 :asdf3.3))
      (%push-feature f))
    (%defer-packages (function %install-asdf-interface)
                     (list \"UIOP\" \"ASDF\" \"ASDF-USER\")))
  t)

(defun %modus-autoload-source ()
  \"(dolist (n (list \\\"SHARE\\\" \\\"MAKE-SHARED-ARRAY\\\" \\\"CHANNEL\\\" \\\"CHANNEL-P\\\"
                \\\"MAKE-CHANNEL\\\" \\\"CHANNEL-SEND\\\" \\\"CHANNEL-RECEIVE\\\"
                \\\"CHANNEL-TRY-RECEIVE\\\" \\\"BACKTRACE\\\" \\\"CONDITION-BACKTRACE\\\"
                \\\"CONDITION-BACKTRACE-LIST\\\"))
  (export (intern n \\\"MODUS\\\") \\\"MODUS\\\"))
(when (find-symbol \\\"*CAPTURE-BACKTRACES*\\\" (symbol-package '%backtrace-list))
  (import (find-symbol \\\"*CAPTURE-BACKTRACES*\\\" (symbol-package '%backtrace-list)) \\\"MODUS\\\")
  (export (find-symbol \\\"*CAPTURE-BACKTRACES*\\\" (symbol-package '%backtrace-list)) \\\"MODUS\\\"))
(defun modus::share (&rest a) (%sb-autoload 'modus::share a))
(defun modus::make-shared-array (&rest a) (%sb-autoload 'modus::make-shared-array a))
(defun modus::channel-p (&rest a) (%sb-autoload 'modus::channel-p a))
(defun modus::make-channel (&rest a) (%sb-autoload 'modus::make-channel a))
(defun modus::channel-send (&rest a) (%sb-autoload 'modus::channel-send a))
(defun modus::channel-receive (&rest a) (%sb-autoload 'modus::channel-receive a))
(defun modus::channel-try-receive (&rest a) (%sb-autoload 'modus::channel-try-receive a))
(defun modus::backtrace (&rest a) (%sb-autoload 'modus::backtrace a))
(defun modus::condition-backtrace (&rest a) (%sb-autoload 'modus::condition-backtrace a))
(defun modus::condition-backtrace-list (&rest a) (%sb-autoload 'modus::condition-backtrace-list a))
\")
")

;; MODUS_NO_SURFACES: every surface is off whatever the environment says.
(when cl-user::*no-surfaces*
  (let* ((old "(defun %surface-off-p (var)
  (let ((off (%cli-getenv var)))
    (and off (> (length off) 0) (not (string= off \"0\")))))")
         (at (search old *deferred-surfaces-source*)))
    (unless at (error "MODUS_NO_SURFACES: %SURFACE-OFF-P moved in *DEFERRED-SURFACES-SOURCE*"))
    (setq *deferred-surfaces-source*
          (concatenate 'string (subseq *deferred-surfaces-source* 0 at)
                       "(defun %surface-off-p (var) var t)"
                       (subseq *deferred-surfaces-source* (+ at (length old)))))))

(defun %extra-source-text ()
  "MODUS_EXTRA_SOURCE=FILE: a file compiled INTO the image by the BUILD-TIME
   compiler (not runtime EVAL), for probing what only baked code does -- e.g.
   test/limitations.lisp.  Unset: \"\"."
  (let ((f (sb-ext:posix-getenv "MODUS_EXTRA_SOURCE")))
    (if (and f (plusp (length f)))
        (concatenate 'string (string #\Newline) (modus.mvm::%source-file-marker f)
                     (read-file-text f) (string #\Newline)
                     (modus.mvm::%source-file-trailer f) (string #\Newline))
        "")))

;;; (modus:image-configuration): lib/configuration.lisp.  In *ALL-RUNTIME-SOURCE*
;;; so runtime EVAL can call it, and in *FULL-SOURCE* (with the build's record).
(defvar *configuration-source* (mvm-text "lib/configuration.lisp"))

;; What a no-compiler image runs instead of the SBCL-faithful toplevel (whose
;; --eval / --load / REPL all need EVAL): %IMAGE-MAIN, normally baked in with
;; MODUS_EXTRA_SOURCE=FILE.  This default says so and exits 1.
(defvar *no-compiler-source*
  (if cl-user::*no-compiler*
      "
;; RT (mvm/rt.lisp, mvm/rtest.lisp) is left out: its tests are defined by EVAL.
;; KERNEL-MAIN still resets its counters and installs DEFTEST at boot.
(defvar *rt-test-count* 0)
(defvar *rt-pass-count* 0)
(defvar *rt-fail-count* 0)
(defvar *rt-registered-tests* nil)
(defun %install-deftest-macro () nil)
(defun %init-rtest () nil)
;; Nor CL's macros as runtime source (mvm/runtime-cl-macros.lisp): they serve
;; EVAL and MACROEXPAND; baked code was expanded by the build.
(defun %install-runtime-cl-macros () nil)
;; Every boot surface (Genera, the SBCL shims, ASDF) installs by EVALuating
;; its source, so in this image they are all off.
(declaim (overridable %surface-off-p))
(defun %surface-off-p (var) var t)
(declaim (overridable %image-main cli-toplevel))
(defun %image-main ()
  (write-line \"modus: built without a compiler (MODUS_NO_COMPILER=1); bake a %IMAGE-MAIN in with MODUS_EXTRA_SOURCE\")
  (%cli-exit 1))
(defun cli-toplevel ()
  (%image-main)
  (%cli-exit 0))
"
      ""))

;; MODUS_NO_COMPILER (above): the compiler's sources, filtered to the part the
;; rest of the image reaches, plus stubs for the entry points it still names --
;; before the scanners and the blob see them (mvm/build-no-compiler.lisp).
(when cl-user::*no-compiler*
  (load (merge-pathnames "build-no-compiler.lisp" *load-truename*))
  (setq *rt-source* "" *rtest-pkg-source* "" *rt-macros-source* "")
  (multiple-value-bind (f stubs kept total stubbed)
      (%nc-filter (list *isa-source* *interp-source* *stage1-test-source*
                        *compiler-source* *stage2-float-override*
                        *opcode-table-init-source* *fasl-source*
                        *fasl-fingerprint-source* *mvm-eval-canonical-source*
                        *stage2-test-source*)
                  (list *prelude-source* *configuration-source* *softfloat-source*
                        *gc-source* *mcgc-pin-source* *rt-source* *rtest-pkg-source*
                        *rt-macros-source* *bridge-source* *cli-arch-override-source*
                        *cli-native-bulk-source* *cli-hosted-actors-source*
                        *cli-bare-metal-net-source* *driver-source* *genera-source*
                        *sb-shim-source* *sb-gray-source* *asdf-source*
                        *deferred-surfaces-source* *no-compiler-source*
                        (%extra-source-text)))
    (destructuring-bind (isa interp s1 comp float op fasl fp mvm-eval s2) f
      (setq *isa-source* isa *interp-source* interp *stage1-test-source* s1
            *compiler-source* comp *stage2-float-override* float
            *opcode-table-init-source* op *fasl-source* fasl
            *fasl-fingerprint-source* fp
            ;; the stubs where most of what they replace was defined
            *mvm-eval-canonical-source* (concatenate 'string mvm-eval stubs)
            *stage2-test-source* s2))
    (format t "~&;; MODUS_NO_COMPILER: kept ~D of ~D compiler-side forms; ~D stubbed: ~{~A~^ ~}~%"
            kept total (length stubbed) stubbed))
  ;; MODUS_LEAN_BOOT=1 (with MODUS_NO_COMPILER): KERNEL-MAIN skips the steps in
  ;; *NC-LEAN-BOOT-SKIP*, and the image keeps only what KERNEL-MAIN and the
  ;; baked program reach (%NC-SHAKE).  The boot tables' generators get nothing
  ;; to emit.
  (when (let ((v (sb-ext:posix-getenv "MODUS_LEAN_BOOT")))
          (and v (plusp (length v)) (not (string= v "0"))))
    (multiple-value-bind (text removed) (%nc-lean-kernel-main *driver-source* *nc-lean-boot-skip*)
      (setq *driver-source* text)
      (format t "~&;; MODUS_LEAN_BOOT: KERNEL-MAIN skips ~{~A~^ ~}~%" removed))
    ;; and the compiler drops what KERNEL-MAIN does not reach, exactly (%IR-DCE)
    (setq modus.mvm::*ir-dce-roots* (list "KERNEL-MAIN" "%%UNRESOLVED-FN"))
    ;; and initialises globals without a HANDLER-CASE around each
    (setq modus.mvm::*init-globals-unguarded* t)
    ;; and a quoted symbol is a static object in the constant pool
    (setq modus.mvm::*static-symbols-full* t)
    ;; MODUS_HOT_ORDER=FILE: one function name a line, laid out first in that
    ;; order -- a profile of what boot runs (qemu -d in_asm + MODUS_SYMMAP)
    (let ((f (sb-ext:posix-getenv "MODUS_HOT_ORDER")))
      (when (and f (plusp (length f)))
        (setq modus.mvm::*ir-hot-order*
              (with-open-file (in f)
                (loop for l = (read-line in nil) while l
                      when (plusp (length (string-trim " " l)))
                        collect (string-upcase (string-trim " " l)))))))
    (defvar *sft-auto-source* "")
    (defvar *sym-name-auto-source* "")
    (defvar *runtime-macros-source* "")
    (let* ((vars '(*prelude-source* *softfloat-source* *gc-source* *mcgc-pin-source*
                   *rt-source* *rtest-pkg-source* *rt-macros-source* *bridge-source*
                   *cli-arch-override-source* *cli-native-bulk-source*
                   *cli-hosted-actors-source* *isa-source* *interp-source*
                   *stage1-test-source* *compiler-source* *stage2-float-override*
                   *opcode-table-init-source* *fasl-source* *fasl-fingerprint-source*
                   *mvm-eval-canonical-source* *cli-arch-jit-translator-source*
                   *stage2-test-source* *cli-bare-metal-net-source* *genera-source*
                   *sb-gray-source* *sb-shim-source* *asdf-source*
                   *deferred-surfaces-source* *no-compiler-source* *driver-source*
                   *jit-boot-source* *configuration-source*))
           (before (reduce #'+ vars :key (lambda (v) (length (symbol-value v)))))
           (roots (let ((h (make-hash-table :test #'equal)))
                    (%nc-add-symbols (%extra-source-text) h)
                    (let ((r (append (list "KERNEL-MAIN")
                                     ;; what compiled code calls without naming
                                     (%nc-emitted-callee-roots
                                      (remove-if-not #'probe-file
                                                     (mapcar (lambda (f) (merge-pathnames f *modus-base*))
                                                             (list "mvm/compiler.lisp" "mvm/cross.lisp"
                                                                   ;; this architecture's translator
                                                                   (format nil "mvm/translate-~(~A~).lisp" (if (eq *cli-arch* :ppc32) :ppc *cli-arch*)))))))))
                      (maphash (lambda (k v) (declare (ignore v)) (push k r)) h)
                      r))))
      ;; a boot step lean boot skips is never a root, whoever names it
      (mapc #'set vars (%nc-shake (mapcar #'symbol-value vars) roots :exclude *nc-lean-boot-skip*))
      (format t "~&;; MODUS_LEAN_BOOT: image source ~D -> ~D chars~%"
              before (reduce #'+ vars :key (lambda (v) (length (symbol-value v))))))))

(defun %native-tier-text (path)
  "A native tier's source, the call pads' (mvm/jit-pads.lisp) in front."
  (concatenate 'string (mvm-text "mvm/jit-pads.lisp") (string #\Newline) (mvm-text path)))

(defvar *cli-arch-late-source*
  (if (and *cli-68k-jit*
           (not (equal (sb-ext:posix-getenv "MODUS_T68_NOBAKE") "1")))
      (if *cli-68k-hosted-tier*
          (%native-tier-text "mvm/jit-68k-hosted.lisp")
          (mvm-text "mvm/jit-68k.lisp"))
      (cond ((%i386-native-tier-p) (%native-tier-text "mvm/jit-i386-native.lisp"))
            ((%ppc-native-tier-p) (%native-tier-text "mvm/jit-ppc-native.lisp"))
            ((%arm32-native-tier-p) (%native-tier-text "mvm/jit-arm32-native.lisp"))
            ((%rv-native-tier-p) (%native-tier-text "mvm/jit-riscv-native.lisp"))
            (t "")))
  "Arch source placed after the CL runtime, the compiler and mvm-eval (see the
   slot in *FULL-SOURCE*).  A build may bind it first to add its own.")

;;; MODUS_COMPILER=module (mvm/build-compiler-module.lisp): mvm/compiler.lisp is
;;; divided.  The image keeps what the rest of it reaches and a stand-in for each
;;; entry point; the other definitions go to MODUS_COMPILER_MODULE_OUT, source for
;;; a hosted image to compile into the pea this one loads when it first compiles.
;;; Before the scanners, which would register every name left out.
(defvar *compiler-source-whole* nil "mvm/compiler.lisp's text as it was, when the image has part of it.")
(when (equal (sb-ext:posix-getenv "MODUS_COMPILER") "module")
  (unless (fboundp '%nc-form-spans)
    (load (merge-pathnames "build-no-compiler.lisp" *load-truename*)))
  (load (merge-pathnames "build-compiler-module.lisp" *load-truename*))
  (flet ((texts (vars) (mapcar #'symbol-value (remove-if-not #'boundp vars))))
    (setq *compiler-source-whole* *compiler-source*)
    (let ((before (texts '(*prelude-source* *softfloat-source* *gc-source* *mcgc-pin-source*
                           *rt-source* *rtest-pkg-source* *rt-macros-source* *bridge-source*
                           *cli-arch-override-source* *cli-native-bulk-source*
                           *cli-hosted-actors-source* *isa-source* *interp-source*
                           *stage1-test-source*)))
          (after (append (texts '(*stage2-float-override* *opcode-table-init-source* *fasl-source*
                                  *fasl-fingerprint-source* *mvm-eval-canonical-source*
                                  *cli-arch-jit-translator-source* *stage2-test-source*
                                  *cli-bare-metal-net-source* *genera-source* *sb-gray-source*
                                  *sb-shim-source* *asdf-source* *deferred-surfaces-source*
                                  *driver-source* *jit-boot-source* *configuration-source*
                                  *cli-arch-late-source*))
                         (list (%extra-source-text)))))
      (multiple-value-bind (base module nb nm)
          (%cm-split *compiler-source* before after
                     (mapcan (lambda (f) (%cm-emitted (read-file-text (merge-pathnames f *modus-base*))))
                             (list "mvm/compiler.lisp" "mvm/cross.lisp"
                                   (format nil "mvm/translate-~(~A~).lisp" (if (eq *cli-arch* :ppc32) :ppc *cli-arch*)))))
        (setq *compiler-source*
              (concatenate 'string base
                           (modus.mvm::%build-package-scoped-source (%cm-stand-ins *cm-entries*))
                           (mvm-text "mvm/toplevel-walk.lisp")
                           ;; what installs a pea, the compiler's first
                           (modus.mvm::%build-package-scoped-source
                            (concatenate 'string (format nil "(in-package :modus.runtime)~%")
                                         (read-file-text (merge-pathnames "lib/pea.lisp" *modus-base*)))
                            "lib/pea.lisp"))
              *mvm-eval-canonical-source* (%cm-ensure *mvm-eval-canonical-source*))
        (format t "~&;; MODUS_COMPILER=module: ~D definitions of the compiler in the image, ~D in the module~%" nb nm)
        (let ((f (sb-ext:posix-getenv "MODUS_COMPILER_MODULE_OUT")))
          (unless (and f (plusp (length f)))
            (error "MODUS_COMPILER=module: MODUS_COMPILER_MODULE_OUT names no file for the module"))
          (with-open-file (o f :direction :output :if-exists :supersede :external-format :utf-8)
            (write-string (%cm-header module *compiler-source-whole* before after) o)
            (write-string (%cm-module-text module) o)
            (format o "(setq *compiler-here* t)~%")))))))

;;; MODUS_SHAKE=1 (mvm/build-shake.lisp): the DEFUNs nothing reaches are left
;;; out, before the scanners register every DEFUN by name and so make each one
;;; reachable.  Off by default: every other build is byte-identical.
(when (let ((v (sb-ext:posix-getenv "MODUS_SHAKE"))) (and v (string= v "1")))
  (unless (fboundp '%nc-form-spans)
    (load (merge-pathnames "build-no-compiler.lisp" *load-truename*)))
  (load (merge-pathnames "build-shake.lisp" *load-truename*))
  (let* ((vars (remove-if-not
                #'boundp
                '(*prelude-source* *softfloat-source* *gc-source* *mcgc-pin-source*
                  *rt-source* *rtest-pkg-source* *rt-macros-source* *bridge-source*
                  *cli-arch-override-source* *cli-native-bulk-source*
                  *cli-hosted-actors-source* *isa-source* *interp-source*
                  *stage1-test-source* *compiler-source* *stage2-float-override*
                  *opcode-table-init-source* *fasl-source* *fasl-fingerprint-source*
                  *mvm-eval-canonical-source* *cli-arch-jit-translator-source*
                  *stage2-test-source* *cli-bare-metal-net-source* *genera-source*
                  *sb-gray-source* *sb-shim-source* *asdf-source*
                  *deferred-surfaces-source* *no-compiler-source* *driver-source*
                  *jit-boot-source* *configuration-source* *cli-arch-late-source*)))
         (before (reduce #'+ vars :key (lambda (v) (length (symbol-value v)))))
         (emitted (%nc-emitted-callee-roots
                   (remove-if-not #'probe-file
                                  (mapcar (lambda (f) (merge-pathnames f *modus-base*))
                                          (list "mvm/compiler.lisp" "mvm/cross.lisp"
                                                (format nil "mvm/translate-~(~A~).lisp" (if (eq *cli-arch* :ppc32) :ppc *cli-arch*)))))))
         (roots (let ((r (list "KERNEL-MAIN")) (h (make-hash-table :test #'equal)))
                  (do-external-symbols (s "COMMON-LISP") (push (symbol-name s) r))
                  ;; and the de-facto APIs portable code calls: the MOP
                  ;; (ENSURE-CLASS, CLASS-DIRECT-SUBCLASSES ...) and SBCL's
                  ;; extensions (ADD-PACKAGE-LOCAL-NICKNAME ...), by the host's lists
                  (dolist (p '("SB-MOP" "SB-EXT"))
                    (do-external-symbols (s p) (push (symbol-name s) r)))
                  (dolist (e emitted)
                    (if (consp e)
                        (pushnew (second e) *shake-kept-prefixes* :test #'string=)
                        (push e r)))
                  ;; the image-configuration text (generated, not a component)
                  (%shake-add-tokens (modus.image-config:image-configuration-text) h)
                  ;; and every name in the build scripts and boot descriptors:
                  ;; the source they GENERATE after this point (the function
                  ;; table's seeding calls %SNAPSHOT-KERNEL-FN-NAMES, boot
                  ;; calls %GC-INIT, %INIT-BOOLE-CONSTANTS ...) is written
                  ;; from their strings.  Missing those measured as an x64
                  ;; image whose kernel name tables stayed empty: the ANSI
                  ;; suite's own REGRESSION-TEST collided with the image's.
                  ;; MODUS_SHAKE_KEEP=FILE: names (one a line) kept whatever reaches them
                  (let ((f (sb-ext:posix-getenv "MODUS_SHAKE_KEEP")))
                    (when (and f (plusp (length f)))
                      (with-open-file (in f)
                        (loop for l = (read-line in nil) while l
                              do (let ((n (string-upcase (string-trim " " l))))
                                   (when (plusp (length n)) (push n r)))))))
                  (dolist (f (append (directory (merge-pathnames "mvm/build-*.lisp" *modus-base*))
                                     (directory (merge-pathnames "boot/*.lisp" *modus-base*))))
                    (%shake-add-tokens (read-file-text f) h))
                  (%shake-add-tokens (%extra-source-text) h)
                  (maphash (lambda (k v) (declare (ignore v)) (push k r)) h)
                  r)))
    (multiple-value-bind (texts removed) (%shake-defuns (mapcar #'symbol-value vars) roots)
      (mapc #'set vars texts)
      (format t "~&;; MODUS_SHAKE: ~D DEFUNs left out; image source ~D -> ~D chars~%"
              (length removed) before (reduce #'+ vars :key (lambda (v) (length (symbol-value v)))))
      (let ((f (sb-ext:posix-getenv "MODUS_SHAKE_LIST")))
        (when (and f (plusp (length f)))
          (with-open-file (o f :direction :output :if-exists :supersede)
            (dolist (n removed) (write-line n o))))))))

;;; Text a build adds to *ALL-RUNTIME-SOURCE* for its NAMES only (that variable is
;;; scanned, never compiled), because the build appends the code itself to
;;; *FULL-SOURCE* later -- the Windows image's net/win32-window.lisp, whose functions
;;; must be callable by name (glass's native presenter finds them with FIND-SYMBOL).
;;; "" everywhere else, so every other build's scanner input is unchanged.
(defvar *cli-scan-extra-source* "")

(defvar *all-runtime-source*
  (concatenate 'string *prelude-source*  (string #\Newline)
                       *configuration-source* (string #\Newline)
                       *softfloat-source* (string #\Newline)
                       *gc-source*       (string #\Newline)
                       *mcgc-pin-source*
                       *rt-source*       (string #\Newline)
                       *rtest-pkg-source* (string #\Newline)
                       ;; STAGE 1: so the sft-auto scanner registers the
                       ;; interpreter's defuns (mvm-interpret, make-mvm-state,
                       ;; …) in *symbol-function-table* — without this they
                       ;; compile into the image but are unreachable from
                       ;; runtime EVAL.
                       *isa-source*      (string #\Newline)
                       *interp-source*   (string #\Newline)
                       *stage1-test-source* (string #\Newline)
                       *compiler-source* (string #\Newline)
                       *stage2-float-override* (string #\Newline)
                       *opcode-table-init-source* (string #\Newline)
                       ;; the FASL cache: callable by name (FASL-STATS, FASL-MEM-PUT)
                       *fasl-source* (string #\Newline)
                       *fasl-fingerprint-source* (string #\Newline)
                       *mvm-eval-canonical-source* (string #\Newline)
                       ;; WS5 rung 2: register the JIT translator's defuns +
                       ;; quoted symbols in the SFT / sym-name tables so
                       ;; %init-x64-translator / translate-mvm-to-x64 are
                       ;; runtime-reachable and their quoted reg symbols
                       ;; (rax, :e, …) have recoverable names.  "" when JIT off.
                       *cli-arch-jit-translator-source*
                       ;; the late arch slot's defuns too (T68-ENABLE and co.)
                       *cli-arch-late-source* (string #\Newline)
                       *jit-boot-source* (string #\Newline)
                       *stage2-test-source* (string #\Newline)
                       *rt-macros-source* (string #\Newline)
                       *bridge-source*   (string #\Newline)
                       *cli-arch-override-source*
                       *cli-native-bulk-source*
                       ;; HOSTED ACTORS: "" on aarch64 and on bare metal, so
                       ;; their scanner input — hence SFT-AUTO and
                       ;; SYM-NAME-AUTO — is byte-identical to before.
                       *cli-hosted-actors-source*
                       ;; BARE-METAL NET SEAM, second use site.  The scanners
                       ;; below are what put a defun in *SYMBOL-FUNCTION-TABLE*
                       ;; and a token in *SYM-NAME-TABLE*; a bare-metal target's
                       ;; OWN driver/IP/HTTP/installer stack is real image source
                       ;; and must be scanned like any other, or every one of its
                       ;; functions is unreachable from runtime EVAL / the REPL
                       ;; and its symbols print as :||.  "" on hosted builds, so
                       ;; their scanner input — and therefore SFT-AUTO and
                       ;; SYM-NAME-AUTO — is byte-identical.
                       *cli-bare-metal-net-source*
                       (%extra-source-text)
                       *cli-scan-extra-source*
                       *driver-source*))

;;; NOTE: *genera-source* is deliberately NOT part of *all-runtime-source*.
;;; That variable exists only to feed the SCANNERS (scan-defuns -> the
;;; runtime symbol-function table, scan-symbol-names -> *sym-name-table*),
;;; and %genera-compat-source's body is a 22 KB STRING LITERAL containing
;;; the compat source — including its `(defun sys::store-conditional …)'
;;; text.  scan-defuns is a textual scanner: it happily harvested those
;;; names out of the string literal and emit-sft-auto then emitted
;;; `#'sys::store-conditional', which does not exist, so the whole
;;; 200-function sft-auto chunk failed to compile and the build reported
;;; "1 × %INIT-SFT-AUTO-15" unresolved — silently dropping 200 functions
;;; from runtime EVAL's reach.  The two genera defuns are only ever called
;;; directly from kernel-main, so they need no SFT entry.



(defvar *all-defun-names*
  ;; Filter to names that look like valid CL identifiers.
  (remove-if-not (lambda (s)
                   (and (stringp s)
                        (> (length s) 0)
                        (every (lambda (c)
                                 (or (alphanumericp c)
                                     (find c "+-*/<=>?!@$%^&_:|.~")))
                               s)))
                 (scan-defuns *all-runtime-source*)))

;;; THE BUILDER'S STRUCT FUNCTIONS.  The symbol-function table is how evaluated
;;; code reaches a kernel function, and it is generated from the source's DEFUN
;;; TEXT, so a DEFSTRUCT's accessors, predicate and copier -- real
;;; functions in the image, but written nowhere as "(defun" -- are not in it:
;;; (modus-int::make-mvm-buffer) from a script is UNDEFINED-FUNCTION.  The
;;; builder CLI runs build scripts that call the cross tooling's structs
;;; (KERNEL-IMAGE-IMAGE-BYTES, MAKE-MVM-BUFFER ...), so in builder mode every
;;; DEFSTRUCT in the ISA and the cross tooling is READ and its functions named by
;;; the CLHS rules.  On a host that loaded these files (any CL but modus), every
;;; name must be FBOUNDP, so a wrong rule fails the build here.
(defun %scan-defstruct-fn-names (text)
  (let ((names nil) (slots-of (make-hash-table :test 'equal))
        (pos 0) (pkgs (%scan-in-packages text)) (pkg "MODUS.MVM")
        (code (%code-mask text)))
    (labels ((nm (x) (if (stringp x) x (symbol-name x)))
             (opt (options key)
               (remove-if-not (lambda (o) (or (eq o key) (and (consp o) (eq (car o) key))))
                              options))
             (qualify (s)
               (if (or (string= pkg "MODUS.MVM") (not (find-package pkg)))
                   s
                   (let ((q (concatenate 'string pkg "::" s)))
                     (setf (gethash q *scan-defuns-qualified*) s)
                     q))))
      (loop
        (let ((p (loop (let ((q (search "(defstruct " text :start2 pos)))
                         (when (or (null q) (= 1 (sbit code q))) (return q))
                         (setq pos (1+ q))))))
          (unless p (return))
          (loop while (and pkgs (< (car (first pkgs)) p))
                do (setq pkg (cdr (pop pkgs))))
          (setq pos (1+ p))
          (let ((form (ignore-errors
                       (let ((*package* (or (find-package pkg) (find-package "MODUS.MVM")))
                             (*read-eval* nil))
                         (read-from-string text t nil :start p)))))
            (when (and (consp form) (consp (cdr form)))
              (let* ((head (cadr form))
                     (sname (nm (if (consp head) (car head) head)))
                     (options (if (consp head) (cdr head) nil))
                     (body (if (stringp (caddr form)) (cdddr form) (cddr form)))
                     (own (mapcar (lambda (s) (nm (if (consp s) (car s) s))) body))
                     (inc (car (opt options :include)))
                     (all (append (and (consp inc) (gethash (nm (cadr inc)) slots-of)) own))
                     (cn (car (opt options :conc-name)))
                     (conc (cond ((null cn) (concatenate 'string sname "-"))
                                 ((or (keywordp cn) (null (cadr cn))) "")
                                 (t (nm (cadr cn)))))
                     (typed (opt options :type))
                     (named (opt options :named))
                     (out nil))
                (setf (gethash sname slots-of) all)
                ;; NOT the constructors: in an image (MAKE-X ...) is expanded by the
                ;; compiler into a call of the internal %%STRUCT-CTOR-X, and no
                ;; function is named MAKE-X -- registering #'MAKE-X baked a NIL
                ;; sentinel for each (check-compiler-warns: unresolved-function)
                (let ((pr (car (opt options :predicate))))
                  (cond ((and typed (not named)))
                        ((or (null pr) (keywordp pr) (null (cdr pr)))
                         (push (concatenate 'string sname "-P") out))
                        ((cadr pr) (push (nm (cadr pr)) out))))
                (let ((cp (car (opt options :copier))))
                  (cond ((or (null cp) (keywordp cp) (null (cdr cp)))
                         (push (concatenate 'string "COPY-" sname) out))
                        ((cadr cp) (push (nm (cadr cp)) out))))
                (dolist (s all) (push (concatenate 'string conc s) out))
                (dolist (n (nreverse out))
                  #-modus
                  (let ((sym (find-symbol n (or (find-package pkg) "MODUS.MVM"))))
                    (unless (and sym (fboundp sym))
                      (error "builder struct scan: ~A::~A is not a function -- the ~
                              DEFSTRUCT rules here are wrong for ~A" pkg n sname)))
                  (push (qualify n) names)))))))
      (nreverse names))))

(when *cli-builder-p*
  (let* ((have (make-hash-table :test 'equal))
         (new (remove-if (lambda (n) (gethash n have))
                         (remove-duplicates
                          (%scan-defstruct-fn-names
                           (concatenate 'string *isa-source* (string #\Newline)
                                        *selfhost-cross-tooling-source*))
                          :test #'equal :from-end t))))
    (dolist (n *all-defun-names*) (setf (gethash n have) t))
    (setq new (remove-if (lambda (n) (gethash n have)) new))
    (format t "  builder: ~D struct functions registered~%" (length new))
    (setq *all-defun-names* (append *all-defun-names* new))))

(format t "  defuns found: ~D~%" (length *all-defun-names*))

(defun scan-global-names (text)
  "Names (upcased strings, sorted, unique) that TEXT defines with DEFVAR,
   DEFPARAMETER or DEFCONSTANT: the kernel's globals.  A runtime symbol in a
   non-kernel package with one of these names gets its own global cell
   (builder packages, globals by package).  Textual, like SCAN-DEFUNS: a name
   inside a string literal is collected too, which only gives CL-USER's
   same-named variable its own cell as well."
  (let ((names (make-hash-table :test (function equal)))
        (code (%code-mask text)))
    (dolist (head (list "(defvar " "(defparameter " "(defconstant "))
      (let ((pos 0))
        (loop
          (let ((p (loop (let ((q (search head text :start2 pos)))
                           (when (or (null q) (= 1 (sbit code q))) (return q))
                           (setq pos (1+ q))))))
            (unless p (return))
            (let* ((start (+ p (length head)))
                   (end (or (position-if (lambda (c) (find c '(#\Space #\Newline #\Tab #\( #\))))
                                         text :start start)
                            (length text)))
                   (name (string-upcase (subseq text start end))))
              (when (and (> (length name) 0)
                         (every (lambda (c) (or (alphanumericp c) (find c "+-*/<=>?!@$%^&_.~")))
                                name))
                (setf (gethash name names) t))
              (setq pos end))))))
    (sort (loop for k being the hash-keys of names collect k) (function string<))))

(defvar *all-global-names* (scan-global-names *all-runtime-source*))
(format t "  kernel globals found: ~D~%" (length *all-global-names*))

;; Emit %init-sft-auto in chunks of ~200 to avoid the compiler's
;; function-size limits.

(defun emit-sft-auto (names chunk-size)
  (with-output-to-string (out)
    (let ((n-chunks (ceiling (length names) chunk-size)))
      (dotimes (c n-chunks)
        (format out "(defun %init-sft-auto-~D ()~%" c)
        (let ((start (* c chunk-size))
              (end (min (* (1+ c) chunk-size) (length names))))
          (loop for i from start below end
                do (let* ((n (nth i names))
                          (bare (gethash n *scan-defuns-qualified*)))
                     ;; The table key stays BARE (runtime lookup is by bare
                     ;; name until builder-packages step 4); the #' names the
                     ;; defun's own symbol.
                     (format out "  (puthash ~S *symbol-function-table* #'~A)~%"
                             (or bare n) n))))
        (format out ")~%"))
      (format out "(defun %init-sft-auto ()~%")
      (dotimes (c n-chunks)
        (format out "  (%init-sft-auto-~D)~%" c))
      ;; the kernel's own function names, for %KERNEL-SHADOW-KEY (phase B)
      (format out "  (%snapshot-kernel-fn-names)~%")
      ;; and its global names, for %KERNEL-GLOBAL-SHADOW-P
      (format out "  (%snapshot-kernel-global-names (%kernel-global-names-text)))~%")
      (format out "(defun %kernel-global-names-text () ~S)~%"
              (%init-only (format nil "~{~A~^ ~}" *all-global-names*))))))

;; MODUS_SMALL_IMAGE: the globals' init thunks run in batches through one
;; guarded loop, not a HANDLER-CASE's code each (compiler.lisp *INIT-GLOBALS-BATCHED*).
(when cl-user::*packed-boot-tables* (setq modus.mvm::*init-globals-batched* t))

;; MODUS_W32_UNSAFE_LIVE=1: the collector rung's NEGATIVE CONTROL -- raw W32
;; variables are not split around GC points (compiler.lisp *W32-UNSAFE-LIVE*,
;; test/w32-gc-live.lisp).  Never for a real image.
(setq modus.mvm::*w32-unsafe-live* (equal (sb-ext:posix-getenv "MODUS_W32_UNSAFE_LIVE") "1"))
;; MODUS_SMALL_ACCESS (default: MODUS_SMALL_IMAGE): a quoted symbol's site is
;; one call (compiler.lisp *STATIC-SYMBOL-ONE-CALL*) and a global read or write
;; is one call (*GV-CACHE-MODE* :CALL), not the inline loads.  Measured on the
;; all-native Quadra image (MAME, 68040), compiling a DEFMACRO: the two callees
;; were the top of the profile, %STATIC-SYMBOL-REF 9.6% and %GV-REF-FILL 7.6%
;; of the time, self.  MODUS_SMALL_ACCESS=0 keeps the rest of a small image.
(defvar cl-user::*small-access*
  (let ((v (sb-ext:posix-getenv "MODUS_SMALL_ACCESS")))
    (if (and v (plusp (length v))) (string/= v "0") cl-user::*small-image*)))
(when cl-user::*small-access* (setq modus.mvm::*static-symbol-one-call* t))
(when cl-user::*small-access* (setq modus.mvm::*gv-cache-mode* :call))
;; ... and its global-cell cache has *SMALL-GV-CACHE-SLOTS* slots (above).
(when cl-user::*small-image* (setq modus.mvm::*gv-cache-slots* cl-user::*small-gv-cache-slots*))
;; ... and a 30-bit tower's arithmetic range guard is a shift pair
;; (compiler.lisp *ARITH-RANGE-BY-SHIFT*).
(when cl-user::*small-image* (setq modus.mvm::*arith-range-by-shift* t))
;; MODUS_HOT_ORDER=FILE (any build; MODUS_LEAN_BOOT reads it too): one function
;; name a line, laid out first in that order -- what boot and a first REPL
;; command run (scripts/hot-order.py), so the pages they touch hold code that
;; runs.
(let ((f (sb-ext:posix-getenv "MODUS_HOT_ORDER")))
  (when (and f (plusp (length f)) (null modus.mvm::*ir-hot-order*))
    (setq modus.mvm::*ir-hot-order*
          (with-open-file (in f)
            (loop for l = (read-line in nil) while l
                  when (plusp (length (string-trim " " l)))
                    collect (string-upcase (string-trim " " l)))))))

;; Function table under MODUS_SMALL_IMAGE (CL-USER::*SMALL-IMAGE*, above): the keys come from ONE string
;; literal and each entry is a call passing #'NAME, instead of a PUTHASH whose
;; key literal is built inline character by character (measured on 68k: ~700
;; bytes of code an entry, 3.4 MB for the table).  Same keys, same functions,
;; same order.
(defun emit-sft-auto-packed (names chunk-size)
  (let ((keys (mapcar (lambda (n) (or (gethash n *scan-defuns-qualified*) n)) names)))
    (dolist (k keys)
      (when (or (find #\Newline k) (string= k ""))
        (error "emit-sft-auto-packed: key ~S is empty or holds a newline" k)))
    (with-output-to-string (out)
      (format out "(defun %sft-auto-text () ~S)~%" (%init-only (format nil "~{~A~^~%~}" keys)))
      (format out "(defun %sft-auto-put (text pos fn)
  (let ((j (or (position #\\Newline text :start pos) (length text))))
    (puthash (modus.runtime::%narrow-copy (subseq text pos j)) *symbol-function-table* fn)
    (+ j 1)))~%")
      (let ((n-chunks (ceiling (length names) chunk-size)))
        (dotimes (c n-chunks)
          (format out "(defun %init-sft-auto-~D (text pos)~%" c)
          (loop for i from (* c chunk-size) below (min (* (1+ c) chunk-size) (length names))
                do (format out "  (setq pos (%sft-auto-put text pos #'~A))~%" (nth i names)))
          (format out "  pos)~%"))
        (format out "(defun %init-sft-auto ()~%  (let ((text (%sft-auto-text)) (pos 0))~%")
        (dotimes (c n-chunks)
          (format out "    (setq pos (%init-sft-auto-~D text pos))~%" c))
        (format out "    pos)~%"))
      (format out "  (%snapshot-kernel-fn-names)~%")
      (format out "  (%snapshot-kernel-global-names (%kernel-global-names-text)))~%")
      (format out "(defun %kernel-global-names-text () ~S)~%"
              (%init-only (format nil "~{~A~^ ~}" *all-global-names*))))))

(defvar *sft-auto-source*
  (if cl-user::*packed-boot-tables*
      (emit-sft-auto-packed *all-defun-names* 200)
      (emit-sft-auto *all-defun-names* 200)))
(format t "  sft-auto: ~D chars~%" (length *sft-auto-source*))

;; sym-name-auto: collect every symbol NAME mentioned in source so
;; runtime symbol-name can recover the name for a native MVM symbol.

(defvar *scanned-keyword-names* (make-hash-table :test 'equal)
  "Every bare NAME a `:NAME' token in the scanned source spells: the names the
   image's keyword literals have.")

(defun scan-symbol-names (text)
  "Return list of distinct symbol-shaped tokens in TEXT."
  (let ((seen (make-hash-table :test 'equal))
        (result nil)
        (pos 0)
        (len (length text)))
    (loop
      (when (>= pos len) (return (nreverse result)))
      (let ((c (char text pos)))
        (cond
          ((or (char= c #\Space) (char= c #\Newline) (char= c #\Tab)
               (char= c #\Return) (char= c #\Page))
           (incf pos))
          ((char= c #\;)
           ;; comment to end of line
           (loop while (and (< pos len)
                            (not (char= (char text pos) #\Newline)))
                 do (incf pos)))
          ((char= c #\")
           ;; string literal — skip to closing quote
           (incf pos)
           (loop while (and (< pos len) (not (char= (char text pos) #\")))
                 do (when (char= (char text pos) #\\) (incf pos))
                    (incf pos))
           (incf pos))
          ;; Sharp dispatch: #\X character literal, #| ... |# block
          ;; comment, #(...) vector literal, #+/#- feature, etc.  Without
          ;; this special-case, #\" / #\; / #\( etc. fool the string- and
          ;; comment-skippers in the branches above and the scanner ends
          ;; up consuming dozens of legitimate tokens as if they were
          ;; inside a string.  In particular COMMA-AT on line 992 of
          ;; cl-reader.lisp was being eaten by the bogus string-skip
          ;; triggered by #\" on line 957.
          ((char= c #\#)
           (incf pos)
           (when (< pos len)
             (let ((next (char text pos)))
               (cond
                 ;; #\X — skip the backslash + next char (which may be
                 ;; any single character) + any trailing word (e.g.
                 ;; #\Newline / #\Space).
                 ((char= next #\\)
                  (incf pos)  ; past the backslash
                  (when (< pos len) (incf pos))  ; the literal char
                  ;; Multi-char names like Newline / Space / Tab — eat
                  ;; the rest of the word.
                  (loop while (and (< pos len)
                                   (alphanumericp (char text pos)))
                        do (incf pos)))
                 ;; #| ... |# block comment
                 ((char= next #\|)
                  (incf pos)
                  (loop while (and (< (1+ pos) len)
                                   (not (and (char= (char text pos) #\|)
                                             (char= (char text (1+ pos)) #\#))))
                        do (incf pos))
                  (when (< (1+ pos) len) (incf pos) (incf pos))))))
           ;; Other # forms (#( vector, #+ feature, etc.) just fall
           ;; through — the next iteration reads them as ordinary
           ;; tokens.
           )
          ((or (char= c #\() (char= c #\)) (char= c #\') (char= c #\`)
               (char= c #\,))
           (incf pos))
          (t
           ;; symbol token
           (let ((start pos))
             (loop while (and (< pos len)
                              (let ((ch (char text pos)))
                                (not (or (char= ch #\Space) (char= ch #\Newline)
                                         (char= ch #\() (char= ch #\))
                                         (char= ch #\Tab) (char= ch #\")
                                         (char= ch #\;)))))
                   do (incf pos))
             (let ((token (string-upcase (subseq text start pos))))
               (unless (or (gethash token seen)
                           (zerop (length token))
                           (every #'digit-char-p token)
                           ;; the build's per-file marker (cross.lisp
                           ;; %SOURCE-FILE-MARKER) compiles to nothing and is
                           ;; not a runtime symbol; counting it renumbered the
                           ;; whole symbol-name table
                           (string= token "%SOURCE-FILE"))
                 (setf (gethash token seen) t)
                 (push token result))
               ;; Also register a keyword token's bare name (without the
               ;; leading colon).  compile-keyword uses (normalize-name
               ;; KW) → hash of "FOO" (not ":FOO"); symbol-name at
               ;; runtime looks up that hash in *sym-name-table*.
               ;; Without this, keywords interned at build-time print
               ;; as :|| because the colon-prefixed entry doesn't match.
               (when (and (> (length token) 1)
                          (char= (char token 0) #\:))
                 (let ((bare (subseq token 1)))
                   (setf (gethash bare *scanned-keyword-names*) t)
                   (unless (or (gethash bare seen)
                               (zerop (length bare)))
                     (setf (gethash bare seen) t)
                     (push bare result))))))))))))

;;; PLUS the deferred-surfaces source, for NAMES only.  It is compiled into the
;;; image (below, in *full-source*) but kept out of *all-runtime-source* so the
;;; defun scanner does not mine it; the price was that its own keyword literals
;;; -- :GENERA, :SB-THREAD, :SB-BSD-SOCKETS, :MODUS-CHANNEL, :SB-MOP ... -- got no
;;; *SYM-NAME-TABLE* entry, so the image pushed them onto *FEATURES* and printed
;;; eleven of them as :||, and `#+genera' read them by hash while
;;; (symbol-name :genera) said "".
(defvar *all-symbol-names*
  (let ((names (scan-symbol-names *all-runtime-source*)))
    (append names
            (remove-if (lambda (n) (member n names :test #'string=))
                       (scan-symbol-names *deferred-surfaces-source*)))))

(format t "  symbol names found: ~D~%" (length *all-symbol-names*))

;;; KEYWORD NAMES OWN THEIR HASH.  A keyword object carries only its name hash, and
;;; SYMBOL-NAME reads its name from *SYM-NAME-TABLE*, where a later name with the
;;; same hash replaces an earlier.  So where a baked keyword's name shares its hash
;;; with another name, the keyword's goes LAST and keeps the entry; the reader then
;;; moves the other name's keyword, if one is ever read, to another key
;;; (cl-packages.lisp %KEYWORD-KEY-PROBE).  Two baked KEYWORD names with one hash
;;; would be one object -- their literals ask for it by the hash alone -- so that
;;; stops the build.  None in the hosted CLI's 17,191 names (2026-12-22): the list
;;; is then unchanged.
(let ((by-hash (make-hash-table)) (moved nil))
  (dolist (nm *all-symbol-names*)
    (pushnew nm (gethash (modus.mvm::compute-name-hash nm) by-hash) :test #'string=))
  (maphash (lambda (h names)
             (when (cdr names)
               (let ((kws (remove-if-not (lambda (n) (gethash n *scanned-keyword-names*)) names)))
                 (when (cdr kws)
                   (error "keywords ~{:~A~^ and ~} have one name hash (~D): they would be ~
                           one keyword.  Rename one." kws h))
                 ;; said for every group: a keyword a macro makes from a symbol's name
                 ;; (a DEFSTRUCT slot's) has no `:NAME' token to be known by
                 (format t "  name hash ~D: ~S~@[; keyword :~A keeps it~]~%" h names (car kws))
                 (when kws (push (car kws) moved)))))
           by-hash)
  (when moved
    (setq *all-symbol-names*
          (append (remove-if (lambda (n) (member n moved :test #'string=)) *all-symbol-names*)
                  moved))))

(defun emit-sym-name-auto (names chunk-size)
  (with-output-to-string (out)
    (let ((n-chunks (ceiling (length names) chunk-size)))
      (dotimes (c n-chunks)
        (format out "(defun %init-sym-name-auto-~D ()~%" c)
        (let ((start (* c chunk-size))
              (end (min (* (1+ c) chunk-size) (length names))))
          (loop for i from start below end
                do (format out "  (puthash (compute-name-hash ~S) *sym-name-table* ~S)~%"
                          (nth i names) (nth i names))))
        (format out ")~%"))
      (format out "(defun %init-sym-name-auto ()~%")
      (dotimes (c n-chunks)
        (format out "  (%init-sym-name-auto-~D)~%" c))
      (format out ")~%"))))

;; MODUS_SMALL_IMAGE=1: the same table from ONE string literal (constant pool)
;; split at boot, as %SNAPSHOT-KERNEL-GLOBAL-NAMES does.  Measured on 68k: the
;; per-name PUTHASH forms above are ~820 bytes of code each, 12.7 MB for 12127
;; names, all run once at boot.  The table's contents and order are identical;
;; the names become heap strings instead of literals.

(defun emit-sym-name-auto-packed (names)
  (dolist (n names)
    (when (find #\Newline n)
      (error "emit-sym-name-auto-packed: symbol name ~S holds a newline" n)))
  (with-output-to-string (out)
    (format out "(defun %sym-name-auto-text () ~S)~%"
            (%init-only (format nil "~{~A~^~%~}" (remove "" names :test #'string=))))
    (format out "(defun %init-sym-name-auto ()
  (let ((text (%sym-name-auto-text)) (i 0))
    (let ((n (length text)))
      (loop
        (when (>= i n) (return))
        (let ((j (or (position #\\Newline text :start i) n)))
          (let ((nm (modus.runtime::%narrow-copy (subseq text i j))))
            (puthash (compute-name-hash nm) *sym-name-table* nm))
          (setq i (+ j 1))))))~:[~;
  (puthash (compute-name-hash \"\") *sym-name-table* \"\")~])~%"
            (member "" names :test #'string=))))

(defvar *sym-name-auto-source*
  (if cl-user::*packed-boot-tables*
      (emit-sym-name-auto-packed *all-symbol-names*)
      (emit-sym-name-auto *all-symbol-names* 200)))

;;; COLD NAMES (the bare Mac, CL-USER::*MAC-COLD-NAMES-OUT*): the same names,
;;; also written to a file of 512-byte pages, sorted by name hash -- each entry
;;; the hash (4 bytes, big-endian), the name's length (1) and its bytes; a page
;;; ends at a zero hash -- which scripts/mac68k-core.lisp puts on the disk after
;;; the code streams.  The image gets each page's first hash (%COLD-NAMES-INDEX,
;;; 8 hex digits a page) and the hash of "CAR" as the build computed it
;;; (%COLD-NAMES-CHECK), so SYMBOL-NAME can read a name from disk once the core
;;; has dropped *SYM-NAME-TABLE* (mac68k-cold.lisp).
(let ((cold-out (or (and (boundp 'cl-user::*mac-cold-names-out*) cl-user::*mac-cold-names-out*)
                    ;; the Nokia 105's flash carries them too (build-cl-repl-common.lisp)
                    (and (boundp 'cl-user::*nokia-cold-names-out*) cl-user::*nokia-cold-names-out*))))
 (when cold-out
  (let ((h (make-hash-table)))
    ;; the table's own rule: a later name with the same hash replaces an earlier
    (dolist (nm *all-symbol-names*)
      (when (and (plusp (length nm)) (< (length nm) 256)
                 (every (lambda (c) (< (char-code c) 256)) nm)
                 ;; NOT NUMBERS: the harvest also yields literals (#x1300000 as
                 ;; "X1300000", "-246415360"), and those are addresses -- the
                 ;; table's page breaks, so its index string's length, then
                 ;; moved with the memory map (mac68k-reloc.lisp found it)
                 (not (every (lambda (c) (or (digit-char-p c) (char= c #\-))) nm))
                 (not (and (> (length nm) 1) (char-equal (char nm 0) #\X)
                           (every (lambda (c) (digit-char-p c 16)) (subseq nm 1)))))
        (setf (gethash (modus.mvm::compute-name-hash nm) h) nm)))
    (let ((entries (sort (loop for k being the hash-keys of h using (hash-value v) collect (cons k v))
                         #'< :key #'car))
          (pages nil) (page (make-array 512 :element-type '(unsigned-byte 8) :initial-element 0))
          (fill 0) (firsts nil))
      (flet ((flush ()
               (when (plusp fill) (push page pages)
                 (setq page (make-array 512 :element-type '(unsigned-byte 8) :initial-element 0)
                       fill 0))))
        (dolist (e entries)
          (let ((need (+ 5 (length (cdr e)))))
            (when (> (+ fill need 4) 512) (flush))
            (when (zerop fill) (push (car e) firsts))
            (let ((k (car e)))
              (setf (aref page fill) (ldb (byte 8 24) k) (aref page (+ fill 1)) (ldb (byte 8 16) k)
                    (aref page (+ fill 2)) (ldb (byte 8 8) k) (aref page (+ fill 3)) (ldb (byte 8 0) k)
                    (aref page (+ fill 4)) (length (cdr e))))
            (loop for c across (cdr e) for j from (+ fill 5) do (setf (aref page j) (char-code c)))
            (incf fill need)))
        (flush))
      (with-open-file (o cold-out :direction :output :if-exists :supersede
                                  :element-type '(unsigned-byte 8))
        (dolist (pg (reverse pages)) (write-sequence pg o)))
      (format t "~&;; cold names: ~D names in ~D pages (~D KB) -> ~A~%"
              (length entries) (length pages) (ceiling (* 512 (length pages)) 1024)
              cold-out)
      (setq *sym-name-auto-source*
            (concatenate 'string *sym-name-auto-source*
                         (format nil "(defun %cold-names-index () ~S)~%(defun %cold-names-check () ~D)~%"
                                 (format nil "~{~8,'0X~}" (reverse firsts))
                                 (modus.mvm::compute-name-hash "CAR"))))))))

;; Macro table — extract every (mvm-define-macro NAME ...) from
;; compiler.lisp at build time so runtime macroexpand-1 can see them.

(defun scan-mvm-define-macro-forms (text)
  "Find (mvm-define-macro \"NAME\" ...) forms and return their names."
  (let ((names nil)
        (pos 0))
    (loop
      (let ((p (search "(mvm-define-macro \"" text :start2 pos)))
        (unless p (return (nreverse names)))
        (let* ((start (+ p (length "(mvm-define-macro \"")))
               (end (position #\" text :start start)))
          (push (subseq text start end) names)
          (setq pos (1+ end)))))))

(defvar *compiler-source* (mvm-text "mvm/compiler.lisp"))
(defvar *macro-names* (scan-mvm-define-macro-forms (or *compiler-source-whole* *compiler-source*)))
(format t "  macro names found: ~D~%" (length *macro-names*))

;; Emit %init-runtime-macros — register each macro NAME → a marker
;; (T) in *macro-table*.  This makes macroexpand-1 report "yes I know
;; about that macro" without actually expanding it.  Real expansion
;; (for runtime EVAL of macro forms) requires the actual lambdas which
;; we can't ship as easily; for now mark them as known.
(defvar *runtime-macros-source*
  (with-output-to-string (out)
    (format out "(defun %init-runtime-macros ()~%")
    (dolist (name *macro-names*)
      (format out "  (puthash (compute-name-hash ~S) *macro-table* t)~%" name))
    (format out ")~%")))

;;; ============================================================
;;; 4. Driver — moved to forward-declaration above so the scanner
;;; picks up its defuns (sys-exit / runtime-bq-expand / etc.).
;;; ============================================================

;;; ============================================================
;;; 5. Assemble *full-source*
;;; ============================================================

(format t "Assembling full source...~%")

;;; RELEASING THE PIECES (a wrapper that reads none of them after this file sets
;;; *CLI-RELEASE-SOURCE-PIECES*: build-generic-cli).  The CL-USER *...-SOURCE*
;;; strings are ~190 MB of 32-bit strings on a hosted modus builder (the builder
;;; target's tooling three times over: each translator's text, then
;;; *SELFHOST-CROSS-TOOLING-SOURCE*, then *CLI-ARCH-JIT-TRANSLATOR-SOURCE*), and
;;; with them live through the blob read check below a builder building the
;;; builder needed 330 MB of live data.  So: every one that is not a part of the
;;; blob is dead once the scans above are done, and is released before the blob
;;; is assembled; the parts are released once it is.  The blob is the same text.
(defvar *cli-release-source-pieces* nil)
(defun %cli-source-piece-symbols ()
  (let ((cu (find-package "COMMON-LISP-USER")) (out nil))
    (do-symbols (s cu)
      (let ((n (symbol-name s)))
        (when (and (eq (symbol-package s) cu) (boundp s)
                   (> (length n) 9) (char= (char n 0) #\*)
                   (or (string= "-SOURCE*" n :start2 (- (length n) 8))
                       (string= "-SOURCES*" n :start2 (- (length n) 9)))
                   (not (string= n "*FULL-SOURCE*"))
                   (stringp (symbol-value s)))
          (pushnew s out))))
    out))
(defun %cli-release-source-pieces (&optional keep)
  (when *cli-release-source-pieces*
    (dolist (s (%cli-source-piece-symbols))
      (unless (member (symbol-value s) keep :test #'eq)
        (setf (symbol-value s) nil)))))

(defvar *full-source-parts*
  (list
    *prelude-source*
    (string #\Newline)
    *softfloat-source*
    (string #\Newline)
    *gc-source*
    (string #\Newline)
    *mcgc-pin-source*
    *rt-source*
    (string #\Newline)
    ;; RTEST package — AFTER rt.lisp so its DO-TESTS wins (last-defun-wins).
    *rtest-pkg-source*
    (string #\Newline)
    *rt-macros-source*
    (string #\Newline)
    *bridge-source*
    (string #\Newline)
    ;; ARCH SLOT: late last-defun-wins overrides.  Must follow the bridge (they
    ;; override cl-fileio.lisp and lib/cli-toplevel.lisp, both baked inside it).
    ;; "" on x64.
    *cli-arch-override-source*
    ;; then the native REPLACE / FILL loops (aarch64, x64, ppc32; "" elsewhere)
    *cli-native-bulk-source*
    ;; HOSTED ACTORS (x86-64 hosted only; "" elsewhere).  POSITION IS
    ;; LOAD-BEARING: after mvm/gc.lisp (whose %gc-region-* / %gc-read64 it
    ;; calls — a forward reference across the blob does not resolve) and after
    ;; the CL bridge (whose CONS/CAR/CONSP it uses), and before the compiler so
    ;; nothing here can shadow a compiler internal.
    *cli-hosted-actors-source*
    ;; STAGE 1: MVM ISA constants/structs + bytecode interpreter.
    *isa-source*
    (string #\Newline)
    *interp-source*
    (string #\Newline)
    *stage1-test-source*
    (string #\Newline)
    ;; STAGE 2: the MVM compiler + in-image float-bits override + mvm-eval probe.
    *compiler-source*
    (string #\Newline)
    *stage2-float-override*
    (string #\Newline)
    *opcode-table-init-source*
    (string #\Newline)
    ;; the FASL cache, then its build fingerprint (overrides the default DEFUN)
    *fasl-source*
    (string #\Newline)
    *fasl-fingerprint-source*
    (string #\Newline)
    *mvm-eval-canonical-source*
    (string #\Newline)
    ;; WS5 rung 2: OPTIONAL native JIT translator (only under MODUS_USE_JIT=1;
    ;; each var is "" when JIT is off → the default image is byte-identical).
    *cli-arch-jit-translator-source*
    *stage2-test-source*
    (string #\Newline)
    ;; BARE-METAL NET SEAM.  "" on hosted builds, so their blob is unchanged.
    ;; A bare-metal image has no host kernel to syscall into, so it bakes its own
    ;; driver/IP/HTTP stack + tarball installer here.  POSITION IS LOAD-BEARING:
    ;; after the CL runtime, the compiler and mvm-eval so the arch adapter's own
    ;; definitions win under last-defun-wins (it deliberately overrides
    ;; WRITE-BYTE), and BEFORE *driver-source*, whose kernel-main calls
    ;; run-net-pipeline.
    *cli-bare-metal-net-source*
    (string #\Newline)
    ;; ARCH LATE SLOT: arch code that calls the compiler and mvm-eval (a forward
    ;; reference across the blob does not resolve), before the driver.  The 68k
    ;; threaded JIT (mvm/jit-68k.lisp) under MODUS_68K_JIT=1; "" otherwise.
    *cli-arch-late-source*
    (string #\Newline)
    *sft-auto-source*
    (string #\Newline)
    *sym-name-auto-source*
    (string #\Newline)
    *runtime-macros-source*
    (string #\Newline)
    ;; :GENERA surface (task #237).  BEFORE *driver-source*, because
    ;; kernel-main lives in the driver and calls %install-genera-compat:
    ;; a forward reference across the blob does NOT resolve — the first
    ;; attempt placed this after the driver and the build reported
    ;; "WARN li-func: unresolved function %INSTALL-GENERA-COMPAT —
    ;; emitting NIL sentinel", i.e. a silent no-op boot hook.
    *genera-source*
    (string #\Newline)
    ;; THE SBCL COMPATIBILITY SURFACE.  Same placement rule and the same
    ;; two reasons as *genera-source*: BEFORE *driver-source* because
    ;; kernel-main calls %install-sb-shims and a forward reference across
    ;; the blob emits a NIL sentinel (a silent no-op boot hook), and NOT in
    ;; *all-runtime-source* because its body is one large string literal
    ;; that the TEXTUAL scan-defuns scanner would mine for names like
    ;; `sb-thread::make-thread' and then emit `#'sb-thread::make-thread'
    ;; into a chunk that cannot compile.
    ;; Gray streams, on demand.  BEFORE *sb-shim-source*: %INSTALL-SB-SHIMS
    ;; calls %PUBLISH-ENSURE-GRAY-STREAMS, and a forward reference across the
    ;; blob would emit a NIL sentinel.
    *sb-gray-source*
    (string #\Newline)
    *sb-shim-source*
    (string #\Newline)
    ;; ASDF interface (net/asdf-interface.lisp).  Same placement rule as
    ;; *genera-source*: BEFORE *driver-source*, because kernel-main calls
    ;; %install-asdf-interface and a forward reference across the blob does
    ;; not resolve (it emits a NIL sentinel — a silent no-op boot hook).
    ;; Also, like *genera-source*, deliberately NOT in *all-runtime-source*:
    ;; that variable feeds the TEXTUAL scan-defuns scanner, which would
    ;; harvest `asdf::load-system' & co. out of the string literal and emit
    ;; `#'asdf::load-system' into a sft-auto chunk that cannot compile,
    ;; silently dropping ~200 functions from runtime EVAL's reach.
    *asdf-source*
    (string #\Newline)
    ;; On-demand installation of the three surfaces above.  BEFORE the driver
    ;; (kernel-main calls %DEFER-BOOT-SURFACES) and AFTER all three (it names
    ;; their installers), for the forward-reference reason given there.
    *deferred-surfaces-source*
    (string #\Newline)
    ;; MODUS_NO_COMPILER: the toplevel runs %IMAGE-MAIN.  BEFORE the extra
    ;; source, whose own %IMAGE-MAIN wins (last-defun-wins).
    *no-compiler-source*
    (%extra-source-text)
    *driver-source*
    (string #\Newline)
    ;; WS5 rung 2: baked JIT boot hook + gate (LAST so %jit-enabled-p wins).
    *jit-boot-source*
    ;; What this image was built with (lib/image-config.lisp): read it with
    ;; (modus:image-configuration).  Source, so the DDC compiles it too.
    *configuration-source*
    (modus.mvm::%build-package-scoped-source
     (modus.image-config:image-configuration-text) "<image configuration>")))
(%cli-release-source-pieces *full-source-parts*)
(defvar *full-source* (apply #'concatenate 'string *full-source-parts*))
(setq *full-source-parts* nil)
(%cli-release-source-pieces)

(format t "Full source: ~D characters~%" (length *full-source*))

;;; MODUS_DUMP_FULL_SOURCE=<path> — write the assembled blob and STOP, without
;;; building an image.  This is the refactor gate: the blob is the ONLY thing a
;;; wrapper contributes to the emitted binary, so a wrapper refactor that leaves
;;; it byte-identical is behaviour-preserving by construction, and proving that
;;; takes ~20s instead of a ~10min image build.  Placed AFTER assembly and
;;; BEFORE build-image so it cannot perturb what it measures -- and before the
;;; blob read check, so a blob that does not read can still be dumped and read.
(let ((p (sb-ext:posix-getenv "MODUS_DUMP_FULL_SOURCE")))
  (when (and p (plusp (length p)))
    (with-open-file (o p :direction :output :if-exists :supersede
                         :external-format :utf-8)
      (write-string *full-source* o))
    (format t "Dumped *full-source* to ~A (~D chars); skipping image build.~%"
            p (length *full-source*))
    (sb-ext:exit :code 0)))

;;; ============================================================
;;; BLOB READ CHECK — the assembled source must READ CLEANLY
;;; ============================================================
;;;
;;; CLAUDE.md's `check-parses' guards each first-party FILE.  Nothing guarded
;;; the ASSEMBLED BLOB, and a wrapper's arch slot can unbalance it without
;;; touching any file: this check was added after a duplicated
;;; `(defun %cli-argv-base ()' line in the aarch64 slot left an open form that
;;; swallowed source to EOF.  The build reader (cross.lisp
;;; READ-ALL-FORMS-WITH-LOCATIONS) is DELIBERATELY lenient -- it must be, since
;;; the same reader ingests ANSI fixtures whose packages need not exist
;;; host-side -- so it printed two "SKIP read at line ..." notes, dropped a few
;;; hundred functions, and built a perfectly valid binary that SIGSEGV'd on a
;;; NIL sentinel before its first write().  Cost: a 20-minute build plus a
;;; qemu -strace session to find what a 30-second check reports directly.
;;;
;;; Scope is deliberately the TWO CLI WRAPPERS, not BUILD-IMAGE.  A check added
;;; inside build-image changes all 29 build scripts at once, and the ANSI gate
;;; runners legitimately carry corpus text this reader skips -- see
;;; [[reference_build_ratchet_corpus_images]], where a fatal-at-0 check in
;;; build-image made all four gate runners unbuildable.
(let* ((log (with-output-to-string (*standard-output*)
              (modus.mvm::read-all-forms-with-locations *full-source*)))
       (skips (let ((n 0) (pos 0))
                (loop
                  (let ((p (search "SKIP read at line" log :start2 pos)))
                    (unless p (return n))
                    (incf n)
                    (setq pos (+ p 17)))))))
  (if (zerop skips)
      (format t "Blob read check: OK (0 skipped forms)~%")
      (error "~&BLOB READ CHECK FAILED: the assembled *full-source* has ~D~%~
              unreadable form(s).  The build reader is lenient, so these would~%~
              be SILENTLY DROPPED and the image would fault on a NIL sentinel.~%~
              Almost always an unbalanced paren or unterminated string in a~%~
              *CLI-ARCH-* slot in the wrapper.  Reader output:~%~A"
             skips log)))

;;; The compile-side partner of the read check above: a form the COMPILER skips
;;; for an error is dropped the same way, and every call to what it defined
;;; becomes a NIL sentinel.  MVM-COMPILE-ALL fails the build instead, after
;;; compiling everything, listing every skipped form.  Set here, not in
;;; BUILD-IMAGE, for the reason the read check gives.
(setf modus.mvm::*fail-on-compile-skip* t)



