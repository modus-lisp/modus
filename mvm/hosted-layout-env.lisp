;;;; hosted-layout-env.lisp — the hosted AArch64 layout knobs, read ONCE.
;;;;
;;;; docs/macos-hosting.md.  A hosted image's fixed mappings are link-time
;;;; constants, chosen by environment variables (hex):
;;;;
;;;;   MODUS_CONV_DELTA      runtime-data region: real = virtual + delta   (0)
;;;;   MODUS_CODE_BASE       where the code is linked                (0x400000)
;;;;   MODUS_HEAP_BASE       the fixed heap mapping              (0x2000000000)
;;;;   MODUS_JIT_ARENA_BASE  the fixed JIT arena                 (0x3000000000)
;;;;   MODUS_NO_X18=1        Darwin's register rule: no x18 base, boot poisons x18
;;;;   MODUS_DARWIN=1        a Darwin image: every syscall calls the host shim's
;;;;                         stub through a word one 16 KB page below the code
;;;;                         base (implies MODUS_NO_X18; needs MODUS_CODE_BASE)
;;;;   MODUS_HOST_SHIM=1     a Linux image hosted INSIDE another program's process (Android's
;;;;                         launcher, vessel host/android): every syscall calls the
;;;;                         host's stub through the slot, as MODUS_DARWIN's do, and the
;;;;                         per-thread-window delta lives in the host thread's TLS slot
;;;;                         at TPIDR_EL0 + 16 (bionic's TLS_SLOT_APP), since TPIDR_EL0
;;;;                         is libc's there.  Implies MODUS_NO_X18 (Android's shadow
;;;;                         call stack); needs MODUS_CODE_BASE above 4 GB
;;;;   MODUS_NO_THREADS=1    a CLI without native threads (see ENABLE-LAYOUT-THREADS)
;;;;   MODUS_PCREL=1         every layout address PC-relative (ADRP+ADD), so the
;;;;                         whole layout can be mapped at a uniform slide
;;;;                         (translate-aarch64 *A64-PCREL*)
;;;;
;;;; Every value has TWO homes that must agree: the HOST build that compiles
;;;; and translates the image's fixed code, and the image's JIT co-init that
;;;; configures code compiled at runtime.  Both the CLI (build-cli-common) and
;;;; the ANSI gate (build-ansi-common) load this file, so they read the knobs
;;;; the same way; unset, every build is byte-identical to before.

(in-package :cl-user)

(defun %layout-env-hex (name)
  (let ((v (sb-ext:posix-getenv name)))
    (and v (plusp (length v)) (parse-integer v :radix 16))))

(defvar *layout-conv-delta* (or (%layout-env-hex "MODUS_CONV_DELTA") 0))

(defvar *layout-plist*
  (let ((out nil))
    (dolist (kv '(("MODUS_CODE_BASE" . :code-base)
                  ("MODUS_HEAP_BASE" . :heap-base)
                  ("MODUS_JIT_ARENA_BASE" . :jit-arena-base)
                  ;; the whole heap (both semispaces), when a target must hold less
                  ;; than enable-layout-threads' default: iOS's address budget
                  ("MODUS_HEAP_SIZE" . :heap-size)
                  ;; the JIT arena's address space: iOS runs no JIT, and its budget
                  ;; is ~2.2 GB for the whole app
                  ("MODUS_JIT_ARENA_SIZE" . :jit-arena-size)
                  ;; how much of the runtime-data region is MAPPED, from its low end
                  ;; (+conv-region-low+): a watch's 4 GB holds no 784 MB region, and
                  ;; the runtime touches only the low block (measured, MODUS_SHIM_RESIDENT)
                  ;; once the file-I/O scratch moves into it (build-aarch64-cli.lisp)
                  ("MODUS_REGION_SIZE" . :region-size)))
      (let ((v (%layout-env-hex (car kv))))
        (when v (setq out (list* (cdr kv) v out)))))
    out))

(defvar *layout-no-x18*
  (let ((v (sb-ext:posix-getenv "MODUS_NO_X18")))
    (and v (plusp (length v)) (string/= v "0"))))

(defvar *layout-darwin*
  (let ((v (sb-ext:posix-getenv "MODUS_DARWIN")))
    (and v (plusp (length v)) (string/= v "0"))))

(defvar *layout-host-shim*
  (let ((v (sb-ext:posix-getenv "MODUS_HOST_SHIM")))
    (and v (plusp (length v)) (string/= v "0"))))

(defconstant +layout-host-shim-tls-offset+ 16
  "Where a MODUS_HOST_SHIM image's per-thread delta lives: TPIDR_EL0 + 16, bionic's TLS_SLOT_APP (2), which
   bionic leaves to apps from API level 29 (libc/platform/bionic/tls_defines.h); glibc's is the executable's
   static TLS block, which the host keeps for it.  The image stores it there itself (%SET-THREAD-DELTA,
   translate-aarch64); the host sets 0, the main thread's delta, on the image's first thread.")

(when *layout-host-shim*
  (setq *layout-no-x18* t))                         ; Android's shadow call stack is x18

(when *layout-darwin*
  (setq *layout-no-x18* t)                          ; Darwin zeroes x18
  ;; runtime source asks (%layout :darwin 0) where Darwin needs a different
  ;; shape (gc.lisp's bitmaps: RW data, not the MAP_JIT arena).
  (setq *layout-plist* (list* :darwin 1 *layout-plist*)))

(defvar *layout-pcrel*
  (let ((v (sb-ext:posix-getenv "MODUS_PCREL")))
    (and v (plusp (length v)) (string/= v "0") t)))

(defvar *layout-threads* nil
  "Native threads (translate-aarch64.lisp, THE PER-THREAD WINDOW, AARCH64).  Set
   by ENABLE-LAYOUT-THREADS, which only the CLI calls: the ANSI gate bakes no
   thread support and keeps its historic code.")

(defconstant +layout-darwin-tsd-key+
  (let ((v (sb-ext:posix-getenv "MODUS_DARWIN_TSD_KEY")))
    (if (and v (plusp (length v))) (parse-integer v) 300))
  "The pthread key a Darwin image keeps its per-thread-window delta in.  The
   host shim creates keys until it holds this one (vessel's host/macos/modus-shim.c
   MODUS_TSD_KEY); the image reads it at TPIDRRO_EL0 + 8*key.  A watch's TSD
   slots are 4 bytes (arm64_32), so its image is built with
   MODUS_DARWIN_TSD_KEY=150: the 8-byte read then spans the shim's keys 300 and
   301, which hold the delta's two halves.")

(defun enable-layout-threads ()
  "Turn native threads on for this build unless MODUS_NO_THREADS is set.  The
   layout key :A64-THREADS is what runtime source tests, with %LAYOUT-IF."
  (let ((v (sb-ext:posix-getenv "MODUS_NO_THREADS")))
    (unless (and v (plusp (length v)) (string/= v "0"))
      (setq *layout-threads* t)
      (unless (getf *layout-plist* :a64-threads)
        (setq *layout-plist* (list* :a64-threads 1 *layout-plist*)))
      ;; THE MAIN THREAD'S BINDING STACK (mvm/prelude.lisp): its fixed block.
      ;; #x10020000..#x10026000, as on x86-64 (#x10010000 is AArch64 main's
      ;; handler-frame stack) -- hosted BSS nothing else claims (registered
      ;; in mvm/fixed-addresses.lisp :MAIN-DYNB-BLOCK), inside even a
      ;; compact region (which maps through #x10100000).  Only where the
      ;; region is not moved: the inline paths name the block by literal
      ;; address, and a moved or PC-relative layout (macOS, iOS) keeps main's
      ;; old shallow binding -- no key, so %DYNB-MAIN-INIT declines.
      (when (and (eql *layout-conv-delta* 0) (not *layout-pcrel*) (not *layout-darwin*)
                 (not (getf *layout-plist* :main-dynb)))
        (setq *layout-plist* (list* :main-dynb #x10020000 *layout-plist*)))
      ;; Stop-the-world region-0 collection (translate-aarch64).
      (unless (getf *layout-plist* :stw)
        (setq *layout-plist* (list* :stw 1 *layout-plist*)))
      ;; x86-64's heap geometry: two 896 MB semispaces plus the 16 MB overshoot
      ;; guard (boot-linux-aarch64 +LINUX-AARCH64-GC-GUARD+).  Every thread's
      ;; region, the actor band and the lock arena are carved out of region
      ;; 0's semispace; at 432 MB that affords 12 regions and leaves region 0
      ;; small enough to collect inside the thread tests' measurement windows.
      (unless (getf *layout-plist* :heap-size)
        (setq *layout-plist* (list* :heap-size #x71000000 *layout-plist*))))))

(defun check-layout-overlaps ()
  "Refuse a layout whose heap mapping runs into the JIT arena."
  (let ((heap (or (getf *layout-plist* :heap-base) #x2000000000))
        (size (or (getf *layout-plist* :heap-size) #x38000000))
        (arena (or (getf *layout-plist* :jit-arena-base) #x3000000000)))
    (when (and (< heap arena) (> (+ heap size) arena))
      (error "hosted layout: the heap [#x~X, #x~X) overlaps the JIT arena at #x~X ~
              — move MODUS_JIT_ARENA_BASE to #x~X or above"
             heap (+ heap size) arena (+ heap size)))))

(defun layout-tsd-offset ()
  "Byte offset of the delta from the thread register: in the pthread TSD array (Darwin, TPIDRRO_EL0), in the host
   thread's TLS slots (MODUS_HOST_SHIM, TPIDR_EL0); NIL: the delta IS TPIDR_EL0 (Linux)."
  (cond (*layout-darwin* (* 8 +layout-darwin-tsd-key+))
        (*layout-host-shim* +layout-host-shim-tls-offset+)))

(defun layout-tsd-tpidr-p ()
  "True when the delta's word is found from TPIDR_EL0 (MODUS_HOST_SHIM), not TPIDRRO_EL0 (Darwin)."
  (and *layout-host-shim* t))

(defun layout-darwin-syscall-slot ()
  "The fixed VA of the word holding the shim's syscall-stub address: one
   16 KB page below the code base.  NIL for an image that makes its own syscalls."
  (when (or *layout-darwin* *layout-host-shim*)
    (let ((code (getf *layout-plist* :code-base)))
      (unless (and code (>= code (ash 1 32)))
        (error "MODUS_DARWIN and MODUS_HOST_SHIM need MODUS_CODE_BASE above 4 GB"))
      (- code #x4000))))

(defparameter +layout-slid-keys+ '(:code-base :heap-base :jit-arena-base)
  "The layout keys that are ADDRESSES, and so move with a PC-relative image.")

(defun layout-slid-text (slide-var)
  "Under MODUS_PCREL: source text for *CONV-DELTA*, *HOSTED-LAYOUT* and the
   syscall slot as they are NOW, SLIDE-VAR bytes from where they were linked.
   Every address the image's own code forms is PC-relative, so it moved with
   the layout; these three are the values code compiled at RUNTIME is built
   from, which must move the same way."
  (let ((slot (layout-darwin-syscall-slot)))
    ;; Every integer is (%LINK-INT K): a PC-relative build would otherwise
    ;; take a K that equals a layout address for one, and slide it too.
    (format nil "  (setq *conv-delta* (+ (%link-int ~D) ~A))
  (setq *hosted-layout* (list~{ ~A~}))
  (setq *aarch64-darwin-syscall-slot* ~A)
"
            *layout-conv-delta* slide-var
            (loop for (k v) on *layout-plist* by #'cddr
                  collect (format nil ":~A" (symbol-name k))
                  collect (if (member k +layout-slid-keys+)
                              (format nil "(+ (%link-int ~D) ~A)" v slide-var)
                              (format nil "(%link-int ~D)" v)))
            (if slot (format nil "(+ (%link-int ~D) ~A)" slot slide-var) "nil"))))

(defun layout-coinit-text ()
  "Source text for an image's JIT co-init: the runtime twin of
   APPLY-LAYOUT-HOST.  Spliced inside a DEFUN body, so no double quotes.
   A PC-relative image measures its slide first: (%CONV-ADDR #x10000000)
   compiles PC-relative (compiler.lisp PCREL-LAYOUT-ADDR-P), so it is the
   region's base where it is mapped THIS run."
  (let ((*print-base* 10) (*print-radix* nil))
    (format nil "  (setq *a64-x18-base* ~A)
  (setq *conv-relative* t)
~A~A"
            (if *layout-no-x18* "nil" "t")
            (if *layout-pcrel*
                (format nil "  (let ((%slide (- (%conv-addr #x10000000) (%link-int ~D))))
~A    (setq *layout-slide* %slide))
  (setq *a64-pcrel* t)
  (setq *pcrel-layout* t)
"
                        (+ #x10000000 *layout-conv-delta*)
                        (layout-slid-text "%slide"))
                (format nil "  (setq *conv-delta* ~D)
  (setq *hosted-layout* (quote ~A))
  (setq *aarch64-darwin-syscall-slot* ~A)
"
                        *layout-conv-delta*
                        ;; printed flat: ~S follows *PRINT-PRETTY*, which SBCL's
                        ;; script toplevel has on and modus's off, and this text
                        ;; is image source (the same bytes from every host)
                        (let ((*print-pretty* nil)) (prin1-to-string *layout-plist*))
                        (let ((slot (layout-darwin-syscall-slot)))
                          (if slot (format nil "~D" slot) "nil"))))
            (layout-coinit-rest-text))))

(defun layout-coinit-rest-text ()
  (let ((*print-base* 10) (*print-radix* nil))
    (format nil "  (setq *a64-tls-window* ~A)
  (setq *tls-window* ~:*~A)
  (setq *tls-window-a64* ~:*~A)
  (setq *a64-tls-tsd-offset* ~A)
  (setq *a64-tls-tsd-tpidr* ~A)
  (setq *aarch64-sched-lock-addr* ~A)
"
            (if *layout-threads* "t" "nil")
            (let ((o (and *layout-threads* (layout-tsd-offset)))) (if o (format nil "~D" o) "nil"))
            (if (and *layout-threads* (layout-tsd-tpidr-p)) "t" "nil")
            (if *layout-threads* "268439488" "nil"))))   ; +HOSTED-SCHED-LOCK-ADDR+ #x10000FC0

(defun rv64-layout-coinit-text ()
  "LAYOUT-COINIT-TEXT for hosted riscv64 with threads: the compiler's half (the translator's,
   *RV-TLS-WINDOW* and the rest, comes with RISCV-NATIVE-COINIT-TEXT)."
  (let ((*print-base* 10) (*print-radix* nil) (*print-pretty* nil))
    (format nil "  (setq *conv-relative* t)
  (setq *conv-delta* 0)
  (setq *hosted-layout* (quote ~A))
  (setq *tls-window* t)
  (setq *tls-window-a64* t)
  (setq *park-safepoints* t)
"
            (prin1-to-string *layout-plist*))))

(defun apply-rv64-layout-host ()
  "APPLY-LAYOUT-HOST for hosted riscv64 with threads: call after RISCV-SET-LINUX-MODE.  The only
   layout there is (boot-linux-riscv.lisp's constants), so the knobs that move one are refused."
  (when *layout-threads*
    (when (or (/= *layout-conv-delta* 0) *layout-pcrel* *layout-darwin* *layout-host-shim*
              (getf *layout-plist* :heap-base) (getf *layout-plist* :code-base)
              (/= (getf *layout-plist* :heap-size)
                  (symbol-value (find-symbol "+RV-THREADS-HEAP-SIZE+" :modus.mvm))))
      (error "hosted riscv64 with threads has one layout; unset the MODUS_* layout knobs"))
    (flet ((put (name value)
             (setf (symbol-value (cl-user::host-symbol name :modus.mvm)) value)))
      (put "*CONV-RELATIVE*" t)
      (put "*CONV-DELTA*" 0)
      (put "*HOSTED-LAYOUT*" *layout-plist*)
      (put "*TLS-WINDOW*" t)
      (put "*TLS-WINDOW-A64*" t))
    (funcall (find-symbol "RISCV-SET-THREADS-MODE" :modus.mvm))
    (format t "~&  Native threads: per-thread window via tp~%")))

(defun check-layout-pcrel ()
  "A PC-relative build recognises layout addresses BY VALUE (compiler.lisp
   PCREL-LAYOUT-ADDR-P), which is only sound where the runtime source writes no
   ordinary numbers: refuse a layout that is not wholly above 4 GB.  The stock
   Linux layout's region (0x0F000000..0x40000000) would claim masks like
   #x3FFFFFFF as addresses and slide them."
  (when *layout-pcrel*
    (let ((low (+ #x0F000000 *layout-conv-delta*))
          (code (getf *layout-plist* :code-base)))
      (unless (and (>= low (ash 1 32)) code (>= code (ash 1 32))
                   (getf *layout-plist* :heap-base) (getf *layout-plist* :jit-arena-base))
        (error "MODUS_PCREL needs the whole layout above 4 GB: set MODUS_CONV_DELTA, ~
                MODUS_CODE_BASE, MODUS_HEAP_BASE and MODUS_JIT_ARENA_BASE ~
                (region low now #x~X)" low)))))

(defun apply-layout-host ()
  "Set the host translator and compiler to this build's layout.  Call after
   boot-linux-aarch64.lisp is loaded and the AArch64 translator installed."
  (check-layout-overlaps)
  (check-layout-pcrel)
  (flet ((put (name value)
           (setf (symbol-value (cl-user::host-symbol name :modus.mvm)) value)))
    (put "*CONV-RELATIVE*" t)
    (put "*CONV-DELTA*" *layout-conv-delta*)
    (put "*HOSTED-LAYOUT*" *layout-plist*)
    (let ((code (funcall (find-symbol "HOSTED-LAYOUT" :modus.mvm) :code-base
                         (symbol-value (find-symbol "+LINUX-AARCH64-LOAD-ADDR+" :modus.mvm)))))
      (put "*A64-CODE-ADDR-WIDE*" (>= code (ash 1 32))))
    (when *layout-no-x18* (put "*A64-X18-BASE*" nil))
    (put "*A64-PCREL*" *layout-pcrel*)
    (put "*PCREL-LAYOUT*" *layout-pcrel*)
    (put "*AARCH64-DARWIN-SYSCALL-SLOT*" (layout-darwin-syscall-slot))
    (put "*A64-TLS-WINDOW*" *layout-threads*)
    (put "*TLS-WINDOW*" *layout-threads*)
    (put "*TLS-WINDOW-A64*" *layout-threads*)
    (put "*A64-TLS-TSD-OFFSET*" (and *layout-threads* (layout-tsd-offset)))
    (put "*A64-TLS-TSD-TPIDR*" (and *layout-threads* (layout-tsd-tpidr-p)))
    ;; RESTORE-CTX releases the hosted scheduler lock, as x86-64's does
    ;; (build-generic-cli.lisp *X64-SCHED-LOCK-ADDR*).
    (when *layout-threads*
      (put "*AARCH64-SCHED-LOCK-ADDR*"
           (symbol-value (find-symbol "+HOSTED-SCHED-LOCK-ADDR+" :modus.mvm))))
    (let ((real (funcall (find-symbol "CONV-REAL" :modus.mvm)
                         (symbol-value (find-symbol "+CONV-REGION-BASE+" :modus.mvm)))))
      (format t "~&  Hosted layout: code #x~X  region #x~X (delta #x~X)  heap #x~X (#x~X)  arena #x~X~A~%"
              (funcall (find-symbol "LINUX-AARCH64-CODE-BASE" :modus.mvm))
              real *layout-conv-delta*
              (or (getf *layout-plist* :heap-base) #x2000000000)
              (or (getf *layout-plist* :heap-size) #x38000000)
              (or (getf *layout-plist* :jit-arena-base) #x3000000000)
              (if *layout-no-x18* "  x18: NOT used (poisoned)" ""))
      (when *layout-pcrel*
        (format t "  PC-relative layout addresses (ADRP+ADD): the layout may slide~%"))
      (when *layout-threads*
        (format t "  Native threads: per-thread window via ~A~%"
                (cond ((layout-tsd-tpidr-p) (format nil "the host's TLS slot (TPIDR_EL0+~D)" (layout-tsd-offset)))
                      ((layout-tsd-offset)
                       (format nil "pthread key ~D (TPIDRRO_EL0+~D)" +layout-darwin-tsd-key+ (layout-tsd-offset)))
                      (t "TPIDR_EL0"))))
      (when *layout-darwin*
        (format t "  DARWIN image: syscalls call the shim stub via slot #x~X~%"
                (layout-darwin-syscall-slot)))
      (when *layout-host-shim*
        (format t "  HOST-SHIM image: syscalls call the host's stub via slot #x~X; x18 is the host's~%"
                (layout-darwin-syscall-slot))))))
