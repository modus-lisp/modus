;;;; load-mvm.lisp — Shared MVM system loading boilerplate
;;;;
;;;; Defines *modus-base* and mvm-load, then loads the complete MVM system:
;;;; packages, assembler, ISA, compiler, interpreter, boot descriptors,
;;;; and all architecture translators.
;;;;
;;;; Usage from build scripts:
;;;;   (load "lib/load-mvm.lisp")  ; or via mvm-load after *modus-base* is set

;;; A modus host: the SB-EXT entry points the build scripts call (lib/host-modus.lisp).
#+modus
(load (merge-pathnames "host-modus.lisp" (directory-namestring (truename *load-truename*))))

;;; Base directory (parent of mvm/)
(defvar *modus-base*
  (let* ((this-dir (directory-namestring (truename *load-truename*)))
         (modus-dir (namestring (truename (merge-pathnames "../" this-dir)))))
    (pathname modus-dir)))

;;; vessel: what makes modus a machine.  modus is the Lisp; the bare-metal drivers, boot
;;; stubs and board runtime a kernel image is compiled from live in the modus-lisp/vessel
;;; repo, under kernel/, at the same relative paths they would have here
;;; (kernel/net/dwc2.lisp is "net/dwc2.lisp").  vessel.pin names the commit a build is
;;; meant to use.  The checkout is MODUS_VESSEL; else .vessel/ in this tree (made at the
;;; pin by scripts/vessel-checkout.sh); else the sibling ../vessel of a workspace.
(defvar *vessel-base*
  (let* ((env (sb-ext:posix-getenv "MODUS_VESSEL"))
         (dir (if (and env (plusp (length env)))
                  (probe-file (concatenate 'string (string-right-trim "/" env) "/"))
                  ;; .vessel/: the checkout scripts/vessel-checkout.sh makes at vessel.pin,
                  ;; inside this tree (gitignored) -- what the gate and a fresh clone use
                  (or (probe-file (merge-pathnames ".vessel/kernel/" *modus-base*))
                      (probe-file (merge-pathnames "../vessel/kernel/" *modus-base*))))))
    (cond ((null dir) nil)
          ((and env (plusp (length env))) (pathname dir))
          (t (make-pathname :directory (butlast (pathname-directory dir))   ; .../kernel/ -> the checkout
                            :name nil :type nil :defaults dir))))
  "The vessel checkout modus's bare-metal builds read their drivers from, or NIL.")

(defun host-symbol (name package)
  "The symbol NAME a build script sets in PACKAGE (a compiler or translator
   variable).  FIND-SYMBOL, else INTERN: on a modus host (the builder CLI) a
   kernel global the source never quotes has no symbol object -- compiled code
   reaches its cell by name -- and FIND-SYMBOL is NIL, so a bare
   (SETF (SYMBOL-VALUE (FIND-SYMBOL ...))) set NIL.  A modus host interns it
   in MODUS-INT, where the kernel's globals are homed."
  (or (find-symbol name package)
      (intern name (or (find-package "MODUS-INT") package))))

(defun modus-source (relative-path)
  "The file a build means by RELATIVE-PATH: modus's own if modus has it, else vessel's
   kernel/ copy.  Signals, naming both places, when neither has it -- a missing vessel
   checkout must be loud, not a build that silently leaves a driver out."
  (let ((here (merge-pathnames relative-path *modus-base*)))
    (cond ((probe-file here) here)
          ((and *vessel-base*
                (probe-file (merge-pathnames (concatenate 'string "kernel/" relative-path)
                                             *vessel-base*))))
          (t (error "~A is in neither modus (~A) nor vessel (~A).  The bare-metal ~
                     sources live in modus-lisp/vessel: check it out beside modus at the ~
                     commit in vessel.pin, or set MODUS_VESSEL."
                    relative-path *modus-base*
                    (if *vessel-base* (merge-pathnames "kernel/" *vessel-base*) "no checkout found"))))))

(defun mvm-load (relative-path)
  "LOAD a first-party file.  On a modus host a compiler, boot or translator file
   (mvm/, boot/) is NOT loaded -- the running image is made of it already, and
   loading it would redefine the live compiler (lib/load-mvm.lisp's note below) --
   but its constants are adopted (%HOST-ADOPT-CONSTANTS), which is all of it a
   build script can see that the image does not already answer."
  #+modus
  (when (or (eql 0 (search "mvm/" relative-path)) (eql 0 (search "boot/" relative-path)))
    (return-from mvm-load (%host-adopt-constants relative-path)))
  (load (modus-source relative-path) :verbose nil :print nil))

;;; ON A MODUS HOST: the ISA's constants, as values.  The sources read them at READ
;;; time (#.+OP-W32-ADD+ -- 185 names, interp.lisp and the translators), so the build's
;;; parse check and reader need them bound; in a running image they were folded into its
;;; code and are not.  Only mvm/mvm.lisp's DEFCONSTANTs whose symbol is unbound are
;;; evaluated -- not its DEFPACKAGE or its structs, which are the running kernel's.
(defvar *host-opcode-entries* nil
  "The opcode table read from mvm/mvm.lisp's DEFOPCODE forms, in the file's order.")
;;; Every host reads the opcode table this way (%OPCODE-ENTRIES); a host that has
;;; loaded mvm/mvm.lisp has every constant bound already, so it only collects.
(defun %form-reads-env-p (x)
  "Does form X call POSIX-GETENV (any package)?"
  (cond ((symbolp x) (and x (string= (symbol-name x) "POSIX-GETENV")))
        ((consp x) (or (%form-reads-env-p (car x)) (%form-reads-env-p (cdr x))))
        (t nil)))

(defun %host-adopt-constants (relative-path)
  "READ RELATIVE-PATH and evaluate its DEFPACKAGEs, each DEFCONSTANT whose symbol is
   unbound, in the file's order (later ones are computed from earlier ones), and each
   DEFVAR / DEFPARAMETER that reads a knob; collect mvm/mvm.lisp's DEFOPCODE forms.  Nothing else in the file is evaluated.  Returns the number bound.
   A form that does not read or evaluate is reported, not fatal: what a script then
   misses is an unbound variable naming itself."
  (let ((*package* (find-package "COMMON-LISP-USER")) (n 0)
        (opcodes (string= relative-path "mvm/mvm.lisp")) (entries nil))
    (with-open-file (in (modus-source relative-path))
      (loop for form = (handler-case (read in nil in)
                         (error (e)
                           (format t "~&;; modus host: ~A stops reading: ~A~%" relative-path e)
                           in))
            until (eq form in)
            do (cond ((and (consp form) (eq (car form) 'in-package))
                      (setq *package* (find-package (cadr form))))
                     ;; the file's packages as a loading host has them -- their exports and
                     ;; uses.  DEFPACKAGE of an existing package updates it in place
                     ;; (CLHS 11.1.1.1; mvm/cl-packages.lisp), so the running image's own
                     ;; packages gain what the build's reader expects of them: MODUS.ASM's
                     ;; exported register names, which MODUS.MVM.X64 then inherits, as on
                     ;; SBCL (without them the builder read 'RAX there as a new symbol --
                     ;; 17 extra static-literal slots).
                     ((and (consp form) (eq (car form) 'defpackage))
                      (handler-case (eval form)
                        (error (e)
                          (format t "~&;; modus host: ~A DEFPACKAGE ~S: ~A~%" relative-path (cadr form) e))))
                     ((and (consp form) (eq (car form) 'defconstant)
                           (not (boundp (cadr form))))
                      (handler-case (progn (eval form) (incf n))
                        (error (e)
                          (format t "~&;; modus host: ~A ~S: ~A~%" relative-path (cadr form) e))))
                     ;; a DEFVAR / DEFPARAMETER whose initform reads a MODUS_* knob: a
                     ;; host that LOADS this file reads it there (and records it in the
                     ;; image's knob record); so does this one, and the image's own
                     ;; variable gets the value a fresh load would give it
                     ((and (not opcodes) (consp form) (member (car form) '(defvar defparameter))
                           (consp (cdr form)) (consp (cddr form))
                           (%form-reads-env-p (caddr form)))
                      (handler-case (setf (symbol-value (cadr form)) (eval (caddr form)))
                        (error (e)
                          (format t "~&;; modus host: ~A ~S: ~A~%" relative-path (cadr form) e))))
                     ;; (DEFOPCODE name code operands description): the opcode table,
                     ;; as the data %OPCODE-ENTRIES answers, in the file's order
                     ((and opcodes (consp form) (symbolp (car form))
                           (string= (symbol-name (car form)) "DEFOPCODE"))
                      (destructuring-bind (name code operands description) (cdr form)
                        (let ((hit (assoc code entries)))
                          (if hit
                              (setf (cdr hit) (list name operands description))
                              (push (list code name operands description) entries))))))))
    (when opcodes (setq *host-opcode-entries* (nreverse entries)))
    n))

(defun %host-bind-isa-constants () (%host-adopt-constants "mvm/mvm.lisp"))
;; (a modus host: MVM-LOAD below adopts each file's constants instead of loading it)

;; HOST-ONLY: record every MODUS_* variable this build reads, FIRST, so the knobs
;; the compiler and translators read while loading are in the record too.  The
;; record is baked into the image as data (lib/image-config.lisp).
(unless (find-package :modus.image-config)
  (mvm-load "lib/image-config.lisp"))

(format t "Loading MVM system...~%")

;; Load the whole system inside one compilation unit so SBCL DEFERS
;; forward-reference warnings (undefined-function / undefined-variable) to
;; the end of the load and suppresses those that resolve by then.  The MVM
;; sources reference each other freely across load order (e.g. compiler.lisp
;; uses helpers defined later, boot-aarch64.lisp uses A64-* from
;; translate-aarch64.lisp) — all resolve by the final form, so a single unit
;; makes those refs silent while STILL reporting anything genuinely never
;; defined (this improves the signal-to-noise of the build log; it changes
;; only warning reporting, never codegen).
;;; ON A MODUS HOST (a build running on modus itself, no SBCL): the compiler, the
;;; boot descriptors and the translators are ALREADY IN THE RUNNING IMAGE -- in the
;;; packages the build would load them into (MODUS-INT, MODUS.ASM, MODUS.MVM.X64 ...),
;;; because a baked symbol records its home by package NAME.  Loading this tree's copy
;;; over them would redefine the running compiler in place (a DEFSTRUCT of a live
;;; kernel struct kills the process), so a modus host USES its own: MVM-LOAD adopts
;;; each file's constants and loads nothing else, and the forms marked #-modus below
;;; are what it skips outright.  That is the two-stage bootstrap -- a release image
;;; builds a stage-1 image from this tree, and stage 1, whose compiler IS this tree's,
;;; builds again (docs: project memory "build without SBCL").
(with-compilation-unit ()

;; Packages and x86-64 assembler
(mvm-load "mvm/packages.lisp")
(mvm-load "mvm/x64-asm.lisp")
;; more of MODUS.ASM, for code the host builds and no image runs (scripts/snp-asm.lisp)
#-modus (mvm-load "mvm/x64-asm-host.lisp")

;; MVM core
(mvm-load "mvm/mvm.lisp")
;; the kernel's packages beyond MODUS-INT (builder packages step 3), made now
;; so the build can read source into them
(mvm-load "mvm/kernel-packages.lisp")
#-modus (funcall (find-symbol "%ENSURE-KERNEL-PACKAGES" "MODUS.MVM"))
(mvm-load "mvm/target.lisp")
(mvm-load "mvm/compiler.lisp")
;; %PRIM-U8-VECTOR-P is a compiler intrinsic in an image (prelude.lisp); the
;; host runs interp.lisp's code too, so it gets the same test as a function
#-modus (unless (fboundp (find-symbol "%PRIM-U8-VECTOR-P" "MODUS.MVM"))
          (setf (fdefinition (intern "%PRIM-U8-VECTOR-P" "MODUS.MVM"))
                (lambda (x) (typep x '(simple-array (unsigned-byte 8) (*))))))
(mvm-load "mvm/interp.lisp")

;; Boot descriptors (all architectures)
(mvm-load "boot/snp-x64.lisp")
(mvm-load "boot/boot-x64.lisp")
(mvm-load "boot/boot-riscv.lisp")
(mvm-load "boot/boot-aarch64.lisp")
(mvm-load "boot/boot-rpi.lisp")
(mvm-load "boot/boot-ppc64.lisp")
(mvm-load "boot/boot-ppc32.lisp")
(mvm-load "boot/boot-i386.lisp")
(mvm-load "boot/boot-68k.lisp")
(mvm-load "boot/boot-arm32.lisp")
(mvm-load "boot/boot-uefi-x64.lisp")

;; Architecture translators
(mvm-load "mvm/translate-x64.lisp")
(mvm-load "mvm/translate-riscv.lisp")
(mvm-load "mvm/translate-riscv-threads.lisp")   ; hosted riscv64's native threads
(mvm-load "mvm/translate-riscv-inplace.lisp")   ; hosted riscv32's collector
(mvm-load "mvm/translate-aarch64.lisp")
(mvm-load "mvm/translate-ppc.lisp")
(mvm-load "mvm/translate-i386.lisp")
(mvm-load "mvm/translate-i386-inplace.lisp")   ; hosted i386's collector
(mvm-load "mvm/translate-68k.lisp")
(mvm-load "mvm/translate-68k-inplace.lisp")    ; hosted 68k's collector
(mvm-load "mvm/translate-arm32.lisp")

;; The x64 translator's build-time knobs, read HERE on every host (a modus host never
;; loads translate-x64.lisp, so a read inside it was SBCL's alone, and so was the entry
;; in the image's knob record).
(flet ((set-x64 (name value)
         (let ((s (find-symbol name "MODUS.MVM.X64")))
           (when s (setf (symbol-value s) value)))))
  (let ((v (sb-ext:posix-getenv "MODUS_FAULT_DUMP")))
    (set-x64 "*X64-FAULT-DUMP*" (if v t nil)))
  (let ((v (sb-ext:posix-getenv "MODUS_STW_SCANMODE")))
    (set-x64 "*X64-STW-SCAN-MODE*" (if (and v (plusp (length v))) (parse-integer v) 1)))
  (let ((v (sb-ext:posix-getenv "MODUS_STW_VERIFY")))
    (set-x64 "*X64-STW-VERIFY*" (if v t nil))))
;; MODUS_IMAGE_ARITY_CHECK=all|cl|none: which image functions check their
;; argument count (compiler.lisp *IMAGE-ARITY-CHECK*, default :ALL).  Set here,
;; after the compiler is loaded, and not in its initializer: compiler.lisp is
;; read by the self-hosted compiler too, whose reader has no POSIX-GETENV for a #.
(let ((v (sb-ext:posix-getenv "MODUS_IMAGE_ARITY_CHECK"))
      (s (find-symbol "*IMAGE-ARITY-CHECK*" "MODUS.MVM")))
  (when (and v s)
    (setf (symbol-value s)
          (cond ((string-equal v "none") nil) ((string-equal v "cl") :cl) (t :all)))))

;; The image code that runs the x64 JIT is read in MODUS.MVM (mvm-eval.lisp's
;; page translator, the %JIT-BOOT-INIT glue) and calls the assembler and the
;; translator.  Make the names it writes unqualified READ as the symbols those
;; packages define, so each call names the function it means and none relies
;; on the build compiler's bare-name fallback (builder packages step 2).  Host-
;; only: image text cannot say MODUS.ASM:LABEL-POSITION, because no build
;; package exists in a running image yet (step 4), and the self-host image
;; re-reads this text.  %INIT-X64-TRANSLATOR is interned here, before the
;; co-init text that defines it is read in MODUS.ASM.
#-modus
(let ((mvm (find-package "MODUS.MVM")))
  (dolist (s (list (find-symbol "LABEL-POSITION" "MODUS.ASM")
                   (find-symbol "CODE-BUFFER-POSITION" "MODUS.ASM")
                   (find-symbol "CODE-BUFFER-BYTES" "MODUS.ASM")
                   (intern "%INIT-X64-TRANSLATOR" "MODUS.ASM")
                   (find-symbol "TRANSLATE-MVM-TO-X64" "MODUS.MVM.X64")
                   ;; the cross-compiling images' x86-64 target descriptor
                   (find-symbol "EMIT-FUNCTION-PROLOGUE" "MODUS.MVM.X64")
                   (find-symbol "EMIT-FUNCTION-EPILOGUE" "MODUS.MVM.X64")))
    (import s mvm))
  ;; ...and the x64 co-init, read in MODUS.ASM, asks boot-linux-x64 (MODUS.MVM)
  ;; for the native code offset.
  (import (intern "LINUX-X64-NATIVE-CODE-OFFSET" mvm) (find-package "MODUS.ASM"))
  ;; GLOBALS likewise.  The build compiler keys globals by name hash, so these
  ;; cross-package references worked by accident (and mvm-eval's bare DEFVARs
  ;; of two translator variables were, by accident, the translator's).  Make
  ;; each read name the variable it means (CHECK-CROSS-PACKAGE-GLOBALS).
  (let ((x64 (find-package "MODUS.MVM.X64")) (asm (find-package "MODUS.ASM")))
    ;; the co-init (read in MODUS.ASM) sets the translator's configuration
    (dolist (n '("*X64-GC-REGION-PERCPU*" "*X64-NATIVE-CODE-OFFSET*" "*X64-GC-ENABLED*"
                 "*X64-STW*" "*VREG-TO-X64*" "*JIT-XLATE-ERR-INFO*" "*X64-JIT-CONSTVEC-P*"
                 "*X64-JIT-CONSTVEC-FULL-P*" "*X64-SCHED-LOCK-ADDR*" "*X64-TLS-WINDOW*"
                 "*X64-LINUX-MODE*" "*WS5-FORCE-NO-KINDCHECK*" "*MCGC-KIND-BITMAP-ENABLED*"))
      (import (find-symbol n x64) asm))
    (dolist (n '("*HC-FAULT-FIXUP*" "*TLS-WINDOW*" "*LINUX-X64-R14-OFFSET*" "*PARK-SAFEPOINTS*"))
      (import (intern n mvm) asm))
    ;; the cross-compiling images (aarch64 CLI, self-host) configure the x86-64
    ;; translator from text read in MODUS.MVM
    (dolist (n '("*X64-TLS-WINDOW*" "*X64-NATIVE-CODE-OFFSET*" "*X64-LINUX-MODE*"
                 "*X64-JIT-CONSTVEC-P*" "*X64-JIT-CONSTVEC-FULL-P*" "*X64-GC-ENABLED*"
                 "*WS5-FORCE-NO-KINDCHECK*" "*JIT-XLATE-ERR-INFO*"))
      (import (find-symbol n x64) mvm))
    ;; mvm-eval (MODUS.MVM) reads the translator's relocation lists and state
    (dolist (n '("*X64-FN-ADDR-RELOCS*" "*X64-CALL-RELOCS*" "*X64-LI-CONST-PATCHES*"
                 "*X64-JIT-MODE*" "*X64-CALL-RELOC-NARGS*" "*X64-LAST-GC-TRAMP-LABEL*"
                 "*X64-JIT-SHARED-GC-TRAMP*"))
      (import (find-symbol n x64) mvm))))

;; Cross-compilation pipeline
(mvm-load "mvm/cross.lisp")

;; HOST-ONLY build-time sanity checks (never baked into an image).  Installs
;; an encapsulation around BUILD-IMAGE that audits the assembled blob for
;; globals whose initialisation never runs in that particular image —
;; CLAUDE.md Active Limitation #7.  Must load AFTER cross.lisp, which defines
;; BUILD-IMAGE.  See mvm/build-checks.lisp.
(mvm-load "mvm/build-checks.lisp")

;; HOST-ONLY: the fixed-address registry (low-block words, window slots,
;; per-port extension words) and CHECK H -- two features claiming the same
;; address fail the build here, naming both owners.  See
;; mvm/fixed-addresses.lisp and docs/fixed-addresses.md.
(mvm-load "mvm/fixed-addresses.lisp")

;; HOST-ONLY: MODUS_A64_NO_FRAME_RECORDS=1 builds AArch64 code without frame
;; records (translate-aarch64.lisp, A64-FRAME-RECORDS-P), for A/B comparison.
(let ((v (sb-ext:posix-getenv "MODUS_A64_NO_FRAME_RECORDS")))
  (when (and v (plusp (length v)))
    (setf (symbol-value (intern "*A64-NO-FRAME-RECORDS*" :modus.mvm)) t)
    (format t ";; MODUS_A64_NO_FRAME_RECORDS: no AArch64 frame records~%")))

;; HOST-ONLY knobs for the AOT special-variable cell cache (compiler.lisp,
;; %COMPILE-GLOBAL-READ-AOT).  Read here rather than in compiler.lisp because
;; that file is also image source and must never call POSIX-GETENV.
;;   (the cache is ON by default -- docstring of *GV-CACHE-ENABLED*)
;;   MODUS_GVCACHE=1        force on (the default)
;;   MODUS_NO_GVCACHE=1     force off, even if MODUS_GVCACHE is set
;;   MODUS_GVCACHE_LO/HI=N  triage: only slots in [LO,HI) are emitted cached
;;   MODUS_GVCACHE_ONLY=A,B triage: only these global names are cached
;;   MODUS_GVCACHE_DUMP=F   triage: write the slot -> name table to F
;;   MODUS_GVCACHE_MODE=call  triage: emit only the fill call, no inline load
(let ((on  (sb-ext:posix-getenv "MODUS_GVCACHE"))
      (off (sb-ext:posix-getenv "MODUS_NO_GVCACHE"))
      (md  (sb-ext:posix-getenv "MODUS_GVCACHE_MODE")))
  (when (and on (plusp (length on)) (not (string= on "0")))
    (setf (symbol-value (host-symbol "*GV-CACHE-ENABLED*" :modus.mvm)) t)
    (format t ";; MODUS_GVCACHE: AOT special reads use the cached cell~%"))
  (when (and off (plusp (length off)) (not (string= off "0")))
    (setf (symbol-value (host-symbol "*GV-CACHE-ENABLED*" :modus.mvm)) nil)
    (format t ";; MODUS_NO_GVCACHE: AOT special reads use the %GV-REF call~%"))
  (dolist (k '("MODUS_GVCACHE_LO" "MODUS_GVCACHE_HI"))
    (let ((v (sb-ext:posix-getenv k)))
      (when (and v (plusp (length v)))
        (setf (symbol-value (host-symbol (if (search "_LO" k) "*GV-CACHE-LO*" "*GV-CACHE-HI*") :modus.mvm))
              (parse-integer v))
        (format t ";; ~A=~A~%" k v))))
  (let ((o (sb-ext:posix-getenv "MODUS_GVCACHE_ONLY")))
    (when (and o (plusp (length o)))
      (setf (symbol-value (host-symbol "*GV-CACHE-ONLY*" :modus.mvm))
            (let ((r nil) (start 0))
              (loop for i = (position #\, o :start start)
                    do (push (subseq o start i) r)
                       (if i (setq start (1+ i)) (return (nreverse r))))))
      (format t ";; MODUS_GVCACHE_ONLY=~A~%" o)))
  (when (and md (plusp (length md)))
    (setf (symbol-value (host-symbol "*GV-CACHE-MODE*" :modus.mvm))
          (intern (string-upcase md) :keyword))
    (format t ";; MODUS_GVCACHE_MODE=~A~%" md)))

)  ; end with-compilation-unit

;;; ------------------------------------------------------------------
;;; Source-text helpers every build script uses.  Each script used to carry
;;; its own copy (eighteen of READ-FILE-TEXT, six of MVM-TEXT, all the same
;;; function).
;;; ------------------------------------------------------------------

(defvar *source-text-filter* nil
  "NIL, or a function of (TEXT PATH): what READ-FILE-TEXT answers instead of TEXT.  Hosted riscv64
   puts Linux's generic syscall numbers in here (mvm/riscv64-syscalls.lisp).")

(defun read-file-text (path)
  "Read entire file as a string."
  (with-open-file (s path :direction :input)
    (let* ((buf (make-string (file-length s)))
           (text (subseq buf 0 (read-sequence buf s))))
      (if *source-text-filter* (funcall *source-text-filter* text path) text))))

(defun mvm-text (relative-path)
  "Read a first-party source file (relative to *MODUS-BASE*) as text,
   parse-checking it first: a missing close paren in %format-impl once hid
   behind the lenient mid-build reader for weeks.  The text is wrapped so
   its own (in-package ...) cannot leak into the next file of the
   concatenated build blob (#211, modus.mvm::*build-package-reset-text*)."
  (let ((path (modus-source relative-path)))
    (modus.mvm::check-parses path)
    (modus.mvm::%build-package-scoped-source (read-file-text path) relative-path)))

(defun baked-source-defun (fname relative-path)
  "Source text of (DEFUN FNAME () \"<text>\"): the file at RELATIVE-PATH (from *MODUS-BASE*),
   unchanged, as a string the image holds, for code that evaluates it only when first needed.
   MIT LOOP (vendor/mit-loop/loop.lisp) is baked this way: it is the runtime expander of
   CL:LOOP, loaded the first time a program asks for one."
  (let ((path (modus-source relative-path)))
    (modus.mvm::check-parses path)
    (with-output-to-string (o)
      (format o "~%(defun ~a ()~%  \"" fname)
      (loop for c across (read-file-text path)
            do (when (or (char= c #\") (char= c #\\)) (write-char #\\ o))
               (write-char c o))
      (format o "\")~%"))))

(defun %opcode-entries ()
  "The MVM opcode table as data, in its order: a list of (CODE NAME OPERANDS
   DESCRIPTION).  What the build generates an image's own table from.  Read from
   mvm/mvm.lisp's DEFOPCODE forms on every host (%HOST-BIND-ISA-CONSTANTS), in the
   file's order: walking MODUS.MVM's hash table answered in SBCL's insertion order
   and in CCL's hash order, and the table's text differed by host."
  (or *host-opcode-entries*
      (progn (%host-bind-isa-constants) *host-opcode-entries*)))

(defun host-build-image (&rest args)
  "BUILD-IMAGE as a build script calls it, on any host.  A host that loaded the
   compiler (SBCL, CCL, ABCL): its BUILD-IMAGE, through mvm/build-checks.lisp's encapsulation (which fills
   the image-configuration placeholder).  A modus host -- the builder CLI,
   MODUS_BUILDER=1: the placeholder is filled here, and %BUILDER-BUILD-IMAGE
   (mvm/builder.lisp) runs the image's own BUILD-IMAGE with this image's
   runtime settings out of the way."
  ;; :SOURCE-CELL (TAKE-SOURCE-CELL) hands the source over instead of
  ;; :SOURCE-TEXT.  SBCL's BUILD-IMAGE wrapper (mvm/build-checks.lisp) reads
  ;; :SOURCE-TEXT, and an SBCL build has the room, so it gets the text; a modus
  ;; host passes the cell down, each level emptying it as it takes it over.
  #-modus (apply 'modus.mvm::build-image (%source-cell-as-text args))
  ;; (a builder from before the cell -- a release builder building this tree --
  ;; gets the text: its %BUILDER-BUILD-IMAGE does not take :SOURCE-CELL)
  #+modus
  (apply #'modus-int::%builder-build-image
         :finalize (lambda (src target)
                     (modus.image-config:finalize-image-configuration src target))
         (if (fboundp 'modus-int::%builder-source-cell)
             args
             (%source-cell-as-text args))))

(defun take-source-cell (symbol)
  "A cell (a one-element list) holding SYMBOL's value, which is set to NIL: a
   build script's source handed to HOST-BUILD-IMAGE as :SOURCE-CELL.  On a
   hosted modus builder the ~9 M-character text is then held by the compile
   alone -- not by the global, nor by any frame between the script and the
   reader (a conservative stack scan reads every slot of every live frame)."
  (let ((cell (list (symbol-value symbol))))
    (setf (symbol-value symbol) nil)
    cell))

(defun %source-cell-as-text (args)
  "ARGS with a :SOURCE-CELL replaced by :SOURCE-TEXT of its text."
  (let ((cell (getf args :source-cell)))
    (if (null cell)
        args
        (list* :source-text (car cell)
               (loop for (k v) on args by #'cddr
                     unless (eq k :source-cell) append (list k v))))))
