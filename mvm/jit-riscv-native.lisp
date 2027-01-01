;;;; jit-riscv-native.lisp -- REPL code as NATIVE RISC-V, by the image's own emitter
;;;;
;;;; The i386 / PowerPC / arm32 native tiers' design (mvm/jit-ppc-native.lisp) on hosted
;;;; riscv64 and riscv32 (one source; *RISCV-64-BIT*, the image's own, picks the width): a function defined at run time goes through translate-riscv.lisp's
;;;; per-instruction translator (TRANSLATE-MVM-INSN-RISCV) -- the same code that translated
;;;; the image, baked into it -- into a code area, instead of staying MVM bytecode for the
;;;; interpreter.
;;;;
;;;; What differs from translating the image:
;;;;   1. WHERE THINGS ARE.  The code's final address (BASE) is known before emission, and
;;;;      this translator names a place by its offset from the buffer's start, so a routine
;;;;      outside it -- an image function, the collector, the handler stack's slow paths -- is
;;;;      just the offset (ADDRESS - BASE): AUIPC+JALR reaches +-2 GB, and the code area is
;;;;      within that of the whole image.  The routines that are not functions are found
;;;;      through the export table in front of %NRV-EXPORT-TABLE.
;;;;   2. CALL OPERANDS name a function-table index, a bytecode offset, or a runtime name
;;;;      (+NRV-RT-BASE+ + n).  This module's functions and native IMAGE functions go through
;;;;      the translator's own CALL and FN-ADDR arms; any other runtime name -- a runtime
;;;;      DEFUN, a generic function, a name not defined yet -- is LATE-BOUND, through a cell
;;;;      of the constant vector that every DEFUN of the name refreshes, dispatched as FUNCALL
;;;;      is (a closure sets the closure environment; NIL signals UNDEFINED-FUNCTION).
;;;;   3. CONSTANTS are heap objects the collector moves, so LI-CONST loads its object from
;;;;      the vector the root word +RV-NATIVE-CONST-ROOT+ holds, inside the low block every
;;;;      collection scans.
;;;; The emitter's configuration is the image's own, carried in by %NRV-COINIT, whose body
;;;; the build writes (translate-riscv RISCV-NATIVE-COINIT-TEXT).
;;;;
;;;; A DEFUN is translated at its first call (%RUNTIME-DEFUN-HOOK installs a stub),
;;;; (compile 'f) at once (%JIT-EAGER-ALL), and a top-level form that builds closures as it
;;;; runs (%RUNTIME-FORM-NATIVE).  Anything this cannot do -- an opcode translate-riscv has no
;;;; arm for, above all -- leaves the module interpreted, with the reason in *NRV-REFUSED*.

(in-package :modus.mvm)

(defconstant +nrv-rt-base+ #x40000000)        ; interp.lisp +mvm-runtime-call-base+

(defun %nrv-area-addr ()
  "The code area, within AUIPC reach (+-2 GB) of the image.  RV64: above the heap's mapping and
   its bitmaps, which end below #x4A000000.  RV32: between the image (from #x10000, 40 MB) and
   the heap at #x10000000, because an address past 2^29 is no fixnum there."
  (if *riscv-64-bit* #x50000000 #x08000000))

(defun %nrv-area-size ()
  "In addresses; a page costs memory once it is written."
  (if *riscv-64-bit* #x10000000 #x07000000))

(defun %nrv-u32 (a)
  "The 32-bit word at A as an exact integer: two loads, since a :U32 one is cut to a fixnum on
   RV32."
  (+ (* 65536 (mem-ref (+ a 2) :u16)) (mem-ref a :u16)))

;;; THE TIER'S STATE HAS NO INITIAL VALUES, on purpose (see jit-i386-native).
(defvar *nrv-off*)
(defvar *nrv-ready*)
(defvar *nrv-exports*)
(defvar *nrv-why*)
(defvar *nrv-at*)
(defvar *nrv-ptr*)
(defvar *nrv-end*)
(defvar *nrv-consts*)
(defvar *nrv-const-slots*)
(defvar *nrv-const-fill*)
(defvar *nrv-translated*)
(defvar *nrv-refused*)
(defvar *nrv-done*)
(defvar *nrv-pending*)
(defvar *nrv-buf*)     ; the code buffer, one for every module
(defvar *nrv-stubs*)   ; name -> (STUB . BOX), first-call stubs not yet told of native code (%NRV-TELL-STUB)
(defvar *nrv-name-slots*)
(defvar *nrv-bare-names* nil "Bare name -> the qualified names with cells that resolve through it.")
(defvar *nrv-forms*)
(defvar *nrv-forms-translated*)

(defun %nrv-coinit ()
  "The emitter's configuration as this image was translated with it."
  '(:nrv-coinit :pending))

;;; ---------------------------------------------------------------------------
;;; Threads
;;;
;;; The tier's state is the process's, so it is changed under the runtime lock (%RT-ENTER, a
;;; no-op with one thread).  What a locked section allocates goes to a small slice of the lock
;;; arena, because it is meant for shared tables; a translation allocates megabytes (1.5 KB for a
;;; byte of bytecode, measured), nearly all of it dropped at the end.  So a translation runs with
;;; the thread's own heap current -- region 0 on the main thread -- and only what the shared
;;; tables keep is made inside %NRV-SHARED, back in the slice.

(defvar *nrv-slice* 0 "While translating on a worker: the lock-arena slice %NRV-SHARED goes to.")

(defun %nrv-unlocked-p ()
  "With one thread the runtime lock is not taken at all."
  (%layout-if :a64-threads (= (mem-ref #x10000DB8 :u32) 0) t))

(defun %nrv-shared-names (names)
  "NAMES where the shared tables may keep them: a worker's own strings may not be."
  (if (%mvm-on-main-thread-p) names (mapcar (function copy-seq) names)))

(defun %nrv-own-heap ()
  "In a locked section: allocate from this thread's own heap.  The region left, or 0."
  (%layout-if :a64-threads
              (cond ((= (mem-ref #x10000DB8 :u32) 0) 0)
                    ((%mvm-on-main-thread-p)
                     (if (= (%gc-region) (%gc-region-0)) 0 (%gc-region-enter (%gc-region-0))))
                    (t (%rt-own-alloc-begin)))
              0))

(defun %nrv-lock-held-p ()
  (%layout-if :a64-threads (= (%gc-read64 (%rt-owner-addr)) (+ (%thr-cpu) 1)) t))

(defun %nrv-region-back (token)
  "Back to region TOKEN (0: none was left).  The store guard's error releases the whole lock
   (%RT-ABANDON), and a slice may only be entered with it held."
  (%layout-if :a64-threads
              (if (or (zerop token) (not (%nrv-lock-held-p)))
                  0
                  (progn (%gc-region-enter token) 0))
              token))

(defmacro %nrv-locked (&body body)
  (list (quote progn) (list (quote %rt-enter))
        (list (quote unwind-protect) (cons (quote progn) body) (list (quote %rt-leave)))))

(defmacro %nrv-shared (&body body)
  (list (quote let)
        (list (list (quote %tok) (list (quote %nrv-region-back-to-slice))))
        (list (quote unwind-protect) (cons (quote progn) body)
              (list (quote %nrv-region-back) (quote %tok)))))

(defun %nrv-region-back-to-slice ()
  (%layout-if :a64-threads
              (if (or (zerop *nrv-slice*) (= (%gc-region) *nrv-slice*))
                  0
                  (%gc-region-enter *nrv-slice*))
              0))

;;; ---------------------------------------------------------------------------
;;; The image's facts

(defun %nrv-export-table ()
  "A marker: the AOT translator writes the export table just in front of this function's code
   (translate-riscv, RV-EMIT-NATIVE-EXPORTS)."
  nil)

(defun %nrv-find-exports ()
  "The export table: a few words before %NRV-EXPORT-TABLE's code.  With native threads it has
   translate-riscv-threads.lisp's routines too."
  (let ((a (- (%val->word (function %nrv-export-table)) 3)) (found nil)
        (count (if *rv-tls-window* 11 6)))
    (loop repeat 64
          until found
          do (setq a (- a 4))
             (when (and (= (%nrv-u32 a) #x75646F6D) (= (%nrv-u32 (+ a 4)) #x4C585273)
                        (= (%nrv-u32 (+ a 8)) count))
               (setq found a)))
    (unless found (error "jit-riscv-native: no export table in the image"))
    (let ((v (make-array 11 :initial-element nil)))
      (dotimes (i count)
        (let ((off (%nrv-u32 (+ found 12 (* 4 i)))))
          (setf (aref v i) (+ found (if (>= off #x80000000) (- off #x100000000) off)))))
      (setq *nrv-exports* v))))

(defun %nrv-area ()
  "The code area: anonymous RWX memory at %NRV-AREA-ADDR exactly
   (PRIVATE|ANONYMOUS|NORESERVE|FIXED_NOREPLACE)."
  (let ((a (syscall6 222 (%nrv-area-addr) (%nrv-area-size) 7 #x104022 -1 0)))
    (unless (eql a (%nrv-area-addr))
      (error "jit-riscv-native: mmap at #x~X failed: ~S" (%nrv-area-addr) a))
    (setq *nrv-ptr* a *nrv-end* (+ a (%nrv-area-size)))))

(defun %nrv-root-set (v)
  "Point the collector's root word at constant vector V (its raw word)."
  (if *riscv-64-bit*
      (setf (mem-ref +rv-native-const-root+ :u64) v)
      (setf (mem-ref +rv-native-const-root+ :u32) (%val->word v))))

(defun %nrv-grow-consts ()
  (%rt-reserve (+ 4096 (* 16 (length *nrv-consts*))))
  (let* ((n *nrv-const-fill*)
         (new (make-array (* 2 (length *nrv-consts*)) :initial-element nil)))
    (dotimes (i n) (setf (svref new i) (svref *nrv-consts* i)))
    (setq *nrv-consts* new)
    (%nrv-root-set new)))

(defun %nrv-const-slot (idx)
  "The slot of *NRV-CONSTS* holding pool constant IDX (filled on first use)."
  (when (>= idx #x10000000)                    ; %E2-THREAD-POOL-BASE: one thread's own object
    (error "riscv native tier: a constant in a worker's own heap"))
  (or (gethash idx *nrv-const-slots*)
      (%nrv-shared
        (let ((n *nrv-const-fill*))
          (when (>= n (length *nrv-consts*)) (%nrv-grow-consts))
          (setf (svref *nrv-consts* n) (%e2-const-ref idx))
          (setq *nrv-const-fill* (+ n 1))
          (setf (gethash idx *nrv-const-slots*) n)))))

(defun %nrv-current-fn (name)
  "What a call to NAME reaches now: its function object, or NIL."
  (%mvm-resolve-runtime-fn name))

(defun %nrv-cell-fn (name)
  "What NAME's cell holds: its function, or one that signals NAME undefined."
  (or (%nrv-current-fn name) (%undefined-call-stub name)))

(defun %nrv-name-slot (name)
  "The cell of runtime function NAME, made on first use holding its object now."
  (or (gethash name *nrv-name-slots*)
      (%nrv-shared
        (let ((n *nrv-const-fill*) (name (copy-seq name)))
          (when (>= n (length *nrv-consts*)) (%nrv-grow-consts))
          (setf (svref *nrv-consts* n) (%nrv-cell-fn name))
          (setq *nrv-const-fill* (+ n 1))
          ;; PKG::NAME not there under its own key is what bare NAME is (%MVM-RESOLVE-RUNTIME-FN),
          ;; now or later: %NRV-REFRESH of NAME finds this cell too
          (let ((bare (and (not (gethash name *symbol-function-table*))
                           (%mvm-runtime-fallback-name name))))
            (when bare
              (setf (gethash bare *nrv-bare-names*) (cons name (gethash bare *nrv-bare-names*)))))
          (setf (gethash name *nrv-name-slots*) n)))))

(defun %nrv-refresh (names)
  "NAMES were (re)defined: their cells, if any, hold what a call reaches now -- and the
   cells of the qualified names that reach them.  A symbol of a system package (MODUS-INT)
   is defined under its bare name and called as MODUS-INT::NAME."
  (when (and (boundp (quote *nrv-name-slots*)) (hash-table-p *nrv-name-slots*))
    (%nrv-locked
      (dolist (nm names)
        (let ((slot (gethash nm *nrv-name-slots*)))
          (when slot (setf (svref *nrv-consts* slot) (%nrv-cell-fn nm))))
        (dolist (q (gethash nm *nrv-bare-names*))
          (setf (svref *nrv-consts* (gethash q *nrv-name-slots*)) (%nrv-cell-fn q)))))))

(defun %fn-binding-changed (name)
  "(SETF FDEFINITION) or FMAKUNBOUND of NAME (mvm/cl-eval.lisp): its cell, if any,
   holds what a call reaches now -- as a DEFUN of it refreshes it (%RUNTIME-DEFUN-HOOK)."
  (%nrv-refresh (list name)))

(defun %nrv-make-buffer ()
  (make-rv-buffer :bytes (make-array 16384 :element-type '(unsigned-byte 8) :initial-element 0)
                  :position 0 :labels nil :fixups nil))

(defun %nrv-try (m with-thunk)
  "%NRV-TRANSLATE in this thread's own heap, the runtime lock held: (values FNS WHY), WHY a
   reason when FNS is NIL."
  (let* ((token (%nrv-own-heap))
         (*nrv-slice* (if (%mvm-on-main-thread-p) 0 token))
         (*nrv-why* nil) (*nrv-at* nil))
    (unwind-protect
         (let ((fns (handler-case (%nrv-translate m with-thunk)
                      (error (c) (setq *nrv-why* (list :error (princ-to-string c) :at *nrv-at*))
                        nil))))
           ;; the store guard's error released the lock: the caller still counts on it
           (unless (or (%nrv-lock-held-p) (%nrv-unlocked-p)) (%rt-enter))
           (values fns *nrv-why*))
      (%nrv-region-back token))))

(defun %nrv-note-refused (name why)
  "In the shared heap: WHY of a translation on a worker is that worker's object."
  (let ((why (if (%mvm-on-main-thread-p) why
                 (list (if (consp why) (car why) why) (princ-to-string why)))))
    (setq *nrv-why* why
          *nrv-refused* (cons (cons name why) *nrv-refused*))))

(defun %nrv-init ()
  (unless *nrv-ready*
    (%nrv-coinit)
    (%nrv-find-exports)
    (%nrv-area)
    ;; every slot given: a baked constructor's omitted slots come out NIL
    (setq *nrv-buf* (%nrv-make-buffer))
    (setq *nrv-consts* (make-array 256 :initial-element nil)
          *nrv-const-slots* (make-hash-table) *nrv-const-fill* 0
          *nrv-name-slots* (make-hash-table :test (function equal))
          *nrv-bare-names* (make-hash-table :test (function equal)))
    (%nrv-root-set *nrv-consts*)
    (setq *nrv-translated* 0 *nrv-refused* nil *nrv-done* nil *nrv-pending* nil
          *nrv-stubs* (make-hash-table :test (quote equal))
          *nrv-tramps* (make-array 16) *nrv-inline-calls* nil
          *nrv-forms* (make-hash-table) *nrv-forms-translated* 0 *nrv-why* nil
          *nrv-at* nil)
    (dotimes (i 16) (setf (svref *nrv-tramps* i) (make-hash-table)))
    (setq *nrv-ready* t))
  t)

;;; ---------------------------------------------------------------------------
;;; Translation

(defun %nrv-image-fn-addr (name)
  "The entry address of image (or native runtime) function NAME, or NIL."
  (let* ((fn (%mvm-resolve-runtime-fn name))
         (w (and fn (%val->word fn))))
    (and w (= (logand w 15) 3) (- w 3))))

(defun %nrv-resolve (operand base rt fn-table calls)
  "Record in CALLS what call operand OPERAND names: the offset from BASE of a native image
   function, (:LATE . slot) for a late-bound runtime name, or, for a function of this module,
   its entry's bytecode offset as (:LOCAL . pc), replaced by its place once that is known.
   NIL when it names nothing (*NRV-WHY*)."
  (if (>= operand +nrv-rt-base+)
      (let* ((name (gethash operand rt))
             (a (and name (%nrv-image-fn-addr name))))
        (cond ((null name) (setq *nrv-why* (list :no-name operand)) nil)
              ;; an IMAGE function: a direct call (the code area holds runtime functions,
              ;; which are late-bound so a redefinition is seen)
              ((and a (< a (%nrv-area-addr))
                    ;; ... but one that takes methods is late-bound too: a DEFMETHOD replaces it
                    (not (modus.runtime::%cl-generic-name-string-p name)))
               (setf (gethash operand calls) (- a (%pad-size) base)) t)    ; its call pad
              (t (setf (gethash operand calls) (cons :late (%nrv-name-slot name))) t)))
      (let* ((pc (if (< operand (length fn-table)) (aref fn-table operand) operand))
             (a (%jit-placed pc)))
        (setf (gethash operand calls) (if a (- a base) (cons :local pc)))
        t)))

(defun %nrv-emit-load-slot (buf dst slot)
  "DST = the object in slot SLOT of the constant vector the root word holds.  t1 is scratch
   for a slot past a load's 12-bit reach; DST is never t1."
  (let* ((off (- (* (rv-word-size) (+ slot 1)) +tag-object+))
         (hi (ash (+ +rv-native-const-root+ #x800) -12)))
    (rv-emit-lui buf dst hi)
    (rv-emit-load-word buf dst dst (- +rv-native-const-root+ (ash hi 12)))
    (if (< off 2048)
        (rv-emit-load-word buf dst dst off)
        (let ((ohi (ash (+ off #x800) -12)))
          (rv-emit-lui buf +rv-t1+ ohi)
          (rv-emit-add buf dst dst +rv-t1+)
          (rv-emit-load-word buf dst dst (- off (ash ohi 12)))))))

(defun %nrv-emit-load-object (buf vd slot)
  "Vd = the object in constant slot SLOT."
  (let* ((pd (rv-resolve-vreg vd)) (dst (or pd +rv-t0+)))
    (%nrv-emit-load-slot buf dst slot)
    (unless pd (rv-store-vreg buf vd dst))))

(defun %nrv-emit-late-call (buf slot undefined &optional tail)
  "CALL through cell SLOT, as FUNCALL dispatches: the object in the cell; NIL ->
   UNDEFINED-FUNCTION (UNDEFINED, its offset from the buffer's start; nargs 0); a closure (tag
   9, subtag +SUBTAG-CLOSURE+) -> its environment into the CENV slot and its code; else the
   function's own code.  t0..t2 only: the arguments are untouched.  TAIL: jump there."
  (%nrv-emit-load-slot buf +rv-t0+ slot)
  (let ((to-nil (rv-current-offset buf)) (to-code nil) (to-code-2 nil) (to-done nil))
    (rv-emit-beq buf +rv-t0+ +rv-s10+ 0)
    (rv-emit-andi buf +rv-t1+ +rv-t0+ 15)
    (rv-emit-addi buf +rv-t2+ +rv-x0+ +tag-object+)
    (setq to-code (rv-current-offset buf))
    (rv-emit-bne buf +rv-t1+ +rv-t2+ 0)
    (rv-emit-lbu buf +rv-t1+ +rv-t0+ (- +tag-object+))          ; the header's low byte
    (rv-emit-addi buf +rv-t2+ +rv-x0+ +subtag-closure+)
    (setq to-code-2 (rv-current-offset buf))
    (rv-emit-bne buf +rv-t1+ +rv-t2+ 0)
    (rv-emit-load-word buf +rv-t2+ +rv-t0+ (- (* 2 (rv-word-size)) +tag-object+))        ; slot 1: env
    (rv-emit-store-abs buf +rv-t2+ (rv-cenv-addr))
    (rv-emit-load-word buf +rv-t0+ +rv-t0+ (- (rv-word-size) +tag-object+))         ; slot 0: fn
    (rv-patch-branch-here buf to-code)
    (rv-patch-branch-here buf to-code-2)
    (rv-emit-jalr buf (if tail +rv-x0+ +rv-ra+) +rv-t0+ (- +tag-function+))
    (unless tail
      (setq to-done (rv-current-offset buf))
      (rv-emit-jal buf +rv-x0+ 0))
    (rv-patch-branch-here buf to-nil)
    (rv-emit-store-abs buf +rv-x0+ (rv-nargs-addr))
    (cond (tail (%nrv-emit-far-jump buf (- undefined (rv-current-offset buf))))
          (t (rv-emit-call buf (- undefined (rv-current-offset buf)))
             (rv-patch-jal-here buf to-done)))))

(defun %nrv-emit-zero-divide-check (buf va vb signaller)
  "In front of :DIV and :MOD: a zero divisor VB calls SIGNALLER (its offset from the buffer's
   start), %TRUNCATE2-GENERIC, which signals DIVISION-BY-ZERO and does not return.  RISC-V's
   divide has no trap.  Compiled code tests for itself since d05fb7c1; a layer written before
   that relies on the instruction."
  (let ((pb (rv-vreg-or-load buf vb +rv-t1+)) (to-ok (rv-current-offset buf)))
    (rv-emit-bne buf pb +rv-x0+ 0)
    (rv-emit-mv buf +rv-a0+ (rv-vreg-or-load buf va +rv-t0+))
    (rv-emit-mv buf +rv-a1+ +rv-x0+)
    (rv-emit-li buf +rv-t2+ 2)                     ; two arguments
    (rv-emit-store-abs buf +rv-t2+ (rv-nargs-addr))
    (rv-emit-call buf (- signaller (rv-current-offset buf)))
    (rv-patch-branch-here buf to-ok)))

(defun %nrv-emit-far-jump (buf offset)
  "Jump to OFFSET from here, through t1 (AUIPC+JALR: +-2 GB)."
  (let* ((lo (logand offset #xFFF)) (lo (if (>= lo #x800) (- lo #x1000) lo)))
    (rv-emit-auipc buf +rv-t1+ (logand (ash (- offset lo) -12) #xFFFFF))
    (rv-emit-jalr buf +rv-x0+ +rv-t1+ lo)))

;;; TRAMPOLINES.  SET-NARGS and the CALL of an image function are 20 bytes at every site.
;;; An image function never moves and is never late-bound, so the count and the jump are
;;; written once for each (function, count), and a site is one JAL of them: 4 bytes.  The
;;; trampoline JUMPS, with the site's return address still in ra, so the callee returns to
;;; the site.  JAL reaches +-1 MB: a trampoline further back than half of that is written
;;; again beside the module that wants it.

;; Argument count -> (address of image function -> address of its latest trampoline).
(defvar *nrv-tramps*)
;; This module's own: (target count . place), TARGET and PLACE from the module's start.
(defvar *nrv-new-tramps*)
;; T: every call written out at its site.
(defvar *nrv-inline-calls*)
(defconstant +nrv-tramp-reach+ #x80000)

(defun %nrv-tramp-call (bc pc end nargs calls)
  "The image function (its offset from BASE) that the CALL at PC, right after a SET-NARGS of
   NARGS, reaches through a trampoline, or NIL: no such CALL, or a branch lands on it."
  (and (< pc end) (= (aref bc pc) +op-call+) (< nargs (length *nrv-tramps*))
       (not (rv-marked-p pc +rv-mark-target+))
       (let ((o (first (nth-value 1 (decode-instruction-mv bc pc)))))
         (and (>= o +nrv-rt-base+)
              (let ((c (gethash o calls))) (and (integerp c) c))))))

(defun %nrv-tramp-place (base target nargs)
  "The place, from BASE, of the trampoline for TARGET (an image function's offset from BASE)
   with NARGS arguments."
  (let ((a (gethash (+ base target) (svref *nrv-tramps* nargs))))
    (if (and a (< (- base a) +nrv-tramp-reach+))
        (- a base)
        (let ((new nil))
          (dolist (x *nrv-new-tramps*)
            (when (and (= (first x) target) (= (second x) nargs)) (setq new x)))
          (unless new
            (setq new (list* target nargs 0))
            (push new *nrv-new-tramps*))
          (cddr new)))))

(defun %nrv-emit-tramps (buf pass2)
  "The code of *NRV-NEW-TRAMPS*, after the module's functions, their places noted: PASS2's
   calls were emitted for the places it was given, so they must be the ones it makes."
  (setq *rv-marks* nil)                 ; no function's bytecode
  (dolist (x *nrv-new-tramps*)
    (when (and pass2 (/= (cddr x) (rv-current-offset buf)))
      (error "riscv native tier: a trampoline expected at ~D is at ~D" (cddr x) (rv-current-offset buf)))
    (setf (cdr (cdr x)) (rv-current-offset buf))
    (translate-mvm-insn-riscv buf +op-set-nargs+ (list (second x)) 0)
    (%nrv-emit-far-jump buf (- (first x) (rv-current-offset buf)))))

(defun %nrv-keep-tramps (base)
  "The module is written: later ones call its trampolines."
  (when *nrv-new-tramps*
    (%nrv-shared
      (dolist (x *nrv-new-tramps*)
        (setf (gethash (+ base (first x)) (svref *nrv-tramps* (second x))) (+ base (cddr x)))))))

(defun %nrv-emit-pass (buf base bc fns rt marks places calls label-map undefined zero-divide inline pass2)
  "Emit FNS' code into BUF from its start: an alist (NAME . POSITION).  Their bytecode, in BC, is
   read an instruction at a time, twice, not kept decoded: that took ten times its size.  MARKS
   has each function's (RV-PLAN-FUNCTION).  Pass 1 fills LABEL-MAP, where the branch targets and
   the functions are, each function's end under the complement of its start, and PLACES, where
   each conditional branch is; %NRV-SHORTEN makes LABEL-MAP's pass 2's places.  BASE is
   16-aligned, so aligned in BUF is aligned in memory.  RT names the runtime operands.  INLINE:
   every call is written out."
  (setf (rv-buffer-position buf) 0)
  (let ((out nil) (k 0))
    (dolist (f fns)
      ;; :fn-addr ORs in tag 3, and a tag is the low four bits
      (loop until (zerop (logand (rv-current-offset buf) 15)) do (rv-emit-nop buf))
      (push (cons (first f) (rv-current-offset buf)) out)
      (setq *rv-marks* (pop marks) *rv-marks-base* (second f))
      (let* ((start (second f)) (end (+ start (third f))) (pc start)
             (sent nil))                ; the last SET-NARGS made its CALL too
        (loop while (< pc end) do
          (multiple-value-bind (op operands npc) (decode-instruction-mv bc pc)
            (setq *nrv-at* pc)
            (when (or (= pc start) (rv-marked-p pc +rv-mark-target+))
              (if pass2
                  (unless (eql (gethash pc label-map) (rv-current-offset buf))
                    (error "riscv native tier: pass 1 put ~D at ~S, pass 2 at ~D"
                           pc (gethash pc label-map) (rv-current-offset buf)))
                  (setf (gethash pc label-map) (rv-current-offset buf))))
            (when (and (not pass2) (<= +op-beq+ op +op-bnnull+))
              (setf (svref places k) (rv-current-offset buf) k (+ k 1)))
            (when (or (= op +op-div+) (= op +op-mod+))
              (%nrv-emit-zero-divide-check buf (second operands) (third operands) zero-divide))
            (let ((c (and (or (= op +op-call+) (= op +op-tailcall+) (= op +op-fn-addr+))
                          (gethash (if (= op +op-fn-addr+) (second operands) (first operands))
                                   calls)))
                  (tramp (and (= op +op-set-nargs+) (not inline)
                              (%nrv-tramp-call bc npc end (first operands) calls))))
              ;; #'NAME of an image function: NAME's cell, so a redefinition is seen
              (when (and (integerp c) (= op +op-fn-addr+) (>= (second operands) +nrv-rt-base+))
                (setq c (cons :late (%nrv-name-slot (gethash (second operands) rt)))))
              (cond
                (sent (setq sent nil))
                (tramp
                 (let ((place (%nrv-tramp-place base tramp (first operands))))
                   (rv-emit-jal buf +rv-ra+ (if pass2 (- place (rv-current-offset buf)) 0))
                   (setq sent t)))
                ((= op +op-li-const+)
                 (%nrv-emit-load-object buf (first operands) (%nrv-const-slot (second operands))))
                ((= op +op-tailcall+)
                 (if (consp c)
                     ;; no tail call through a cell: a call, then the epilogue
                     (progn (%nrv-emit-late-call buf (cdr c) undefined)
                            (rv-emit-epilogue buf *rv-locals-bytes*))
                     (progn (rv-emit-tail-frame-pop buf)
                            (%nrv-emit-far-jump buf (- (or c 0) (rv-current-offset buf))))))
                ((and (consp c) (= op +op-call+)) (%nrv-emit-late-call buf (cdr c) undefined))
                ((consp c) (%nrv-emit-load-object buf (first operands) (cdr c)))
                (t (translate-mvm-insn-riscv buf op operands npc :pass2 pass2
                                             :label-map label-map :function-table calls))))
            (setq pc npc)))
        (unless pass2
          (setf (gethash (lognot start) label-map) (rv-current-offset buf)))))
    (%nrv-emit-tramps buf pass2)
    (nreverse out)))

(defun %nrv-shorten (bc fns marks places label-map)
  "Choose the short branches (RV-PLAN-SHORT) and move LABEL-MAP's places to where they are
   with them: 4 bytes less for each.  Returns the place where the last function ends."
  (let ((at 0) (k 0))
    (dolist (f fns)
      (let* ((pc (second f)) (end (+ pc (third f))) (down 0))
        (setq *rv-marks* (pop marks) *rv-marks-base* pc)
        (when (< pc end)
          (rv-plan-short bc pc end (lambda (pc) (declare (ignore pc)) (setq k (+ k 1)) (svref places (- k 1)))
                         label-map)
          (setq at (logand (+ at 15) -16) down (- (gethash pc label-map) at))
          (setf (gethash pc label-map) at)
          (loop (setq pc (+ pc (instruction-size (aref bc pc))))
                (when (rv-marked-p pc +rv-mark-short+) (setq down (+ down 4)))
                (when (>= pc end) (return))
                (when (rv-marked-p pc +rv-mark-target+)
                  (setf (gethash pc label-map) (- (gethash pc label-map) down))))
          (setq at (- (gethash (lognot (second f)) label-map) down)))))
    at))

(defun %nrv-emit-module (buf base bc fns fn-table rt &optional (inline *nrv-inline-calls*))
  "FNS' code in BUF, for BASE: an alist (NAME . POSITION), or NIL (*NRV-WHY*).  INLINE: with
   every call written out at its site."
  (let ((calls (make-hash-table)) (label-map (make-hash-table)) (locals nil) (marks nil)
        (places 0)
        (undefined (%nrv-image-fn-addr "%SIGNAL-UNDEFINED-FUNCTION"))
        (zero-divide (- (%nrv-image-fn-addr "%TRUNCATE2-GENERIC") base)))
    (unless undefined
      (setq *nrv-why* :no-undefined-function-signaller)
      (return-from %nrv-emit-module nil))
    (dolist (f fns)
      (dolist (o (bytecode-call-operands bc (second f) (+ (second f) (third f))))
        (unless (nth-value 1 (gethash o calls))
          (unless (%nrv-resolve o base rt fn-table calls)
            (return-from %nrv-emit-module nil))
          (let ((c (gethash o calls)))
            (when (and (consp c) (eq (car c) :local))
              (unless (member (cdr c) fns :key (function second))
                (setq *nrv-why* (list :no-callee o))
                (return-from %nrv-emit-module nil))
              ;; its place is not known in pass 1, whose calls are the same size
              (push (cons o (cdr c)) locals)
              (setf (gethash o calls) nil))))))
    ;; the :ADD-CHECKED family's slow paths look their targets up by these keys
    (dolist (g *riscv-genarith-offsets*)
      (setf (gethash (cdr g) calls) (- (%nrv-image-fn-addr (car g)) base)))
    (setq undefined (- undefined base))
    (dolist (f fns)
      (let* ((start (second f)) (end (+ start (third f))))
        (setq *rv-marks* (rv-make-marks start end) *rv-marks-base* start
              places (+ places (rv-plan-function bc start end)))
        (push *rv-marks* marks)))
    (setq marks (nreverse marks) places (make-array places))
    (%nrv-emit-pass buf base bc fns rt marks places calls label-map undefined zero-divide inline nil)
    (when *riscv-unimpl-ops*                   ; no use in the second pass
      (setq *nrv-why* (list :unimplemented (mapcar (function car) (riscv-unimplemented-report))))
      (return-from %nrv-emit-module nil))
    (let ((end (%nrv-shorten bc fns marks places label-map)))
      (when *nrv-new-tramps*
        ;; the first emitted is the list's first; all follow the last function
        (let ((down (- (cddr (first *nrv-new-tramps*)) end)))
          (dolist (x *nrv-new-tramps*) (setf (cdr (cdr x)) (- (cddr x) down)))))
      (when (and (not inline) (>= (rv-current-offset buf) +nrv-tramp-reach+))
        ;; too long for JAL to be sure of reaching: again, every call written out
        (setq *nrv-new-tramps* nil)
        (return-from %nrv-emit-module (%nrv-emit-module buf base bc fns fn-table rt t))))
    (dolist (l locals) (setf (gethash (car l) calls) (gethash (cdr l) label-map)))
    (%nrv-emit-pass buf base bc fns rt marks places calls label-map undefined zero-divide inline t)))

(defun %nrv-translate-module (m with-thunk)
  "Module M (*JIT-MODULE-REGISTRY*'s (bc entry ft-list fn-table rt-table ...)) as native code
   in the code area: an alist (NAME . FUNCTION-OBJECT), or NIL (*NRV-WHY*).  Nothing is
   written unless everything resolves.  WITH-THUNK: the form's %MVM-EVAL-THUNK too."
  (%nrv-init)
  (setq *nrv-why* nil)
  (let* ((fns (sort (if with-thunk
                        (copy-list (third m))
                        (remove "%MVM-EVAL-THUNK" (copy-list (third m)) :key (function car)
                                :test (function string=)))
                    (function <) :key (function second)))
         (base (logand (+ *nrv-ptr* 15) -16))
         (x *nrv-exports*)
         ;; growing the shared buffer on a worker would hang its own vector on it
         (buf (if (zerop *nrv-slice*) *nrv-buf* (%nrv-make-buffer)))
         (*rv-gc-collector-offset* (- (aref x 0) base))
         (*rv-hstack-push-slow-offset* (- (aref x 1) base))
         (*rv-hstack-pop-slow-offset* (- (aref x 2) base))
         (*rv-guard-offset* (and (aref x 6) (- (aref x 6) base)))
         (*rv-clamp-offset* (and (aref x 7) (- (aref x 7) base)))
         (*rv-safepoint-offset* (and (aref x 8) (- (aref x 8) base)))
         (*rv-safe-enter-offset* (and (aref x 9) (- (aref x 9) base)))
         (*rv-safe-leave-offset* (and (aref x 10) (- (aref x 10) base)))
         (*rv-shared-offsets* (vector (- (aref x 3) base) (- (aref x 4) base)
                                      (- (aref x 5) base)))
         (*nrv-new-tramps* nil)
         (*rv-marks* nil) (*rv-marks-base* 0)
         (*rv-last-cmp-rs1* +rv-t3+) (*rv-last-cmp-rs2* +rv-t4+)
         (*rv-locals-bytes* 0)
         (*rv-fn-starts* nil)
         (*riscv-li-const-patches* nil)
         (*riscv-unimpl-ops* nil)
         (*riscv-genarith-offsets* '(("GENERIC-ADD" . :generic-add)
                                     ("GENERIC-SUBTRACT" . :generic-subtract)
                                     ("GENERIC-MULTIPLY" . :generic-multiply)))
         (entries (%nrv-emit-module buf base (first m) fns (fourth m) (fifth m))))
    (when entries
      (let ((size (rv-current-offset buf)) (bytes (rv-buffer-bytes buf)))
        (if (> (+ base size) *nrv-end*)
            (setq *nrv-why* :area-full entries nil)
            (progn
              (dotimes (i size) (setf (mem-ref (+ base i) :u8) (aref bytes i)))
              (%jit-icache-flush base size)
              (%nrv-keep-tramps base)
              (setq *nrv-ptr* (+ base size))))))
    (mapcar (lambda (e) (cons (car e) (%word->val (+ base (cdr e) +tag-function+)))) entries)))

(defun %jit-nested-p ()
  "mvm-eval's seam (overridden here): the translation under way is this thread's."
  (and *jit-translating* (or (%nrv-unlocked-p) (%nrv-lock-held-p))))

(defun %nrv-translate (m &optional with-thunk)
  "%NRV-TRANSLATE-MODULE, and nothing else translated meanwhile (%JIT-NESTED-P)."
  (%while-translating (fifth m)
    (%translate-in-parts m with-thunk (function %nrv-translate-module))))

;;; ---------------------------------------------------------------------------
;;; Publishing, and the seams (jit-ppc-native.lisp's, with its names)

(defun %runtime-has-fpd-p ()
  "The compiler's: may runtime-compiled code use the unboxed float ops?  Yes, as the shared
   layers do, unless floats are soft."
  (not (eql +target-soft-float+ 1)))

(defun %nrv-install (nm fn)
  "Publish FN as runtime DEFUN NM: by name and by name hash; a generic
   function's dispatcher is registered for the new object."
  (when (boundp (quote *symbol-function-table*))
    (let* ((old (gethash nm *symbol-function-table*))
           (gf (and old (boundp (quote *gf-fn-to-name*)) (assoc old *gf-fn-to-name*))))
      (when gf (%register-gf-fn fn (cdr gf))))
    (puthash nm *symbol-function-table* fn)
    (%fn-object-native nm fn))
  (when (boundp (quote *native-sym-function-table*))
    (puthash (compute-name-hash nm) *native-sym-function-table* fn)))

(defun %nrv-done-p (bc)
  (and (member bc *nrv-done* :test (function eq)) t))

(defun %nrv-on-defun (names)
  "Translate the module mvm-eval just installed for NAMES and publish its
   DEFUNs; on any failure they stay interpreted.  T when translated.  A success
   retries the modules that were waiting for a callee, until none resolves."
  (%nrv-locked
    (when (%nrv-on-defun-1 (%nrv-shared-names names))
      (loop
        (let ((waiting *nrv-pending*) (progress nil))
          (setq *nrv-pending* nil)
          (dolist (w waiting)
            (when (%nrv-on-defun-1 w) (setq progress t)))
          (unless progress (return))))
      t)))

(defun %nrv-tell-stub (nm fn)
  "NM's module has native code FN: its first-call stub, which others may hold (#'NM
   taken before the first call, a generic function's adopted default method), goes on
   to it.  T when FN is to be NM's definition too: not once NM was redefined."
  (let ((e (gethash nm *nrv-stubs*)))
    (if (null e)
        t
        (progn (%stub-native (cdr e) fn)
               (remhash nm *nrv-stubs*)
               (eq (%nrv-current-fn nm) (car e))))))

(defun %nrv-on-defun-1 (names)
  (let ((m (and names *jit-module-registry* (gethash (car names) *jit-module-registry*))))
    (when (and m (not (%nrv-done-p (first m))) (not (%jit-nested-p)))
      (multiple-value-bind (fns why) (%nrv-try m nil)
        (if fns
            (progn
              (setq *nrv-translated* (+ *nrv-translated* 1))
              (dolist (f fns)
                (when (and (member (car f) names :test (function string=))
                           (%nrv-tell-stub (car f) (cdr f)))
                  (%nrv-install (car f) (cdr f))))
              (%nrv-refresh names)
              (unless (%jit-module-native m)
                (setq *nrv-done* (cons (first m) *nrv-done*)))
              t)
            (progn
              (%nrv-note-refused (car names) why)
              (if (and (consp why) (member (car why) '(:not-native :no-callee)))
                  (setq *nrv-pending* (cons names *nrv-pending*))
                  (setq *nrv-done* (cons (first m) *nrv-done*)))
              nil))))))

(defun %nrv-ready ()
  "Is the native tier ready?  Readies it if not; one that cannot start turns
   itself off (*NRV-OFF*, *NRV-WHY*)."
  (unless (and (boundp (quote *nrv-ready*)) *nrv-ready*)
    (handler-case (%nrv-locked (%nrv-init))
      (error (c) (setq *nrv-off* t *nrv-why* (list :init (princ-to-string c))))))
  (and (boundp (quote *nrv-ready*)) *nrv-ready* t))

(defun %nrv-first-call-stub (nm names orig)
  "What NM is until it is first called: a stub that translates NM's module (all of
   NAMES), then forwards -- to NM's native code, or to ORIG, the interpreter
   trampoline, put back when the module will not translate.

   A caller that kept the stub object goes on through it, so it must learn of
   native code made without it (while idle, by COMPILE, by another name of the
   module): %NRV-TELL-STUB sets BOX.  It used to look at NM's definition, find
   native code there instead of itself, take itself for superseded and run ORIG
   for good: the Mac desk's VNC row copy, held as #'NAME, stayed interpreted
   (147 ms a row).  Once NM is redefined -- another DEFUN, (SETF FDEFINITION), a
   DEFMETHOD that made NM generic and adopted this object as its default method --
   the stub is still the OLD definition: its own module's code or ORIG, never
   NM's new one (seal's CLOSE methods looped so)."
  (let* ((box (list nil orig)) (entry (cons nil box)))
    (setf (car entry)
          (lambda (&rest args)
            (unless (or (car box) (%jit-nested-p))
              (%nrv-locked
                (when (and (not (car box)) (eq (gethash nm *nrv-stubs*) entry))
                  (%nrv-on-defun names))
                (unless (car box)
                  ;; refused, waiting for a callee, or a newer DEFUN's name now.  Waiting,
                  ;; ENTRY stays: its code comes later, and ORIG is what it replaces.
                  (when (eq (%nrv-current-fn nm) (car entry))
                    (%nrv-install nm (cadr box)) (%nrv-refresh (list nm)))
                  (setf (car entry) (cadr box) (car box) (cadr box)))))
            (apply (%stub-target box) args)))
    (puthash nm *nrv-stubs* entry)
    (car entry)))

(defun %runtime-defun-hook (names)
  "mvm-eval's hook (overridden here, last DEFUN wins): a runtime DEFUN is
   translated at its FIRST CALL; each name gets %NRV-FIRST-CALL-STUB in place
   of its trampoline.  (compile 'f) translates at once (%JIT-EAGER-ALL)."
  (when (and names (not (and (boundp (quote *nrv-off*)) *nrv-off*))
             (%nrv-ready))
    (%nrv-locked
      (let ((m (and *jit-module-registry* (gethash (car names) *jit-module-registry*))))
        (when (and m (not (%nrv-done-p (first m))))
          (setq names (%nrv-shared-names names))
          (dolist (nm names)
            (let ((orig (%nrv-current-fn nm)))
              (when orig
                (%nrv-install nm (%nrv-first-call-stub nm names orig)))))))
      (%nrv-refresh names))))

(defun %runtime-form-native (bc entry ft-list fn-table rt-table lam-offsets)
  "mvm-eval's form seam (overridden here): a top-level form whose module builds
   closures is translated with its thunk; its thunk, or NIL to interpret it.  On a worker
   it is interpreted: the form's module is the worker's own, and the tier keeps the ones it has
   translated."
  (when (and (%mvm-on-main-thread-p) (not (and (boundp (quote *nrv-off*)) *nrv-off*)) (%nrv-ready)
             (not (%nrv-done-p bc)))
    (or (%form-lazy-thunk bc entry ft-list fn-table rt-table lam-offsets)
        (gethash bc *nrv-forms*)
        (%nrv-form-native bc entry ft-list fn-table rt-table lam-offsets))))

(defun %nrv-form-native (bc entry ft-list fn-table rt-table lam-offsets)
  (unless (%jit-nested-p)
    (%nrv-locked
      (multiple-value-bind (fns why)
          (%nrv-try (list bc entry ft-list fn-table rt-table lam-offsets nil nil) t)
        (let ((th (cdr (assoc "%MVM-EVAL-THUNK" fns :test (function string=)))))
          (if th
              (progn (setq *nrv-forms-translated* (+ *nrv-forms-translated* 1))
                     (setf (gethash bc *nrv-forms*) th))
              (progn (%nrv-note-refused :form why)
                     (setq *nrv-done* (cons bc *nrv-done*))
                     nil)))))))

;;; A toplevel form that loops (%NATIVE-THUNK-RUN, mvm/mvm-eval.lisp): the main thread's.
(defun %native-scratch-mark ()
  (when (and (%mvm-on-main-thread-p) (not (and (boundp (quote *nrv-off*)) *nrv-off*)) (%nrv-ready))
    (cons *nrv-ptr* *nrv-const-fill*)))

(defun %native-scratch-translate (m)
  ;; no trampolines: later modules would jump to them, and the code of a module
  ;; that is a thunk alone goes away
  (let ((*nrv-inline-calls* (or *nrv-inline-calls* (null (cdr (third m))))))
    (%nrv-locked (values (%nrv-try m t)))))

(defun %native-scratch-release (mark)
  ;; not with other threads about: one may translate between the look and the store
  (when (%nrv-unlocked-p)
    (setq *nrv-ptr* (car mark))
    (%drop-native-consts *nrv-const-slots* *nrv-consts* (cdr mark))))

(defun %runtime-lambda-native (cell offset)
  "The seam of %LAZY-LAMBDA (overridden here)."
  (or (%lazy-form-known cell offset)
      (%nrv-locked
        (unless (or (svref cell 1) (%jit-nested-p))
          (multiple-value-bind (fns why) (%nrv-try (svref cell 0) nil)
            (unless fns (%nrv-note-refused :lambda why))
            (when fns (setq *nrv-forms-translated* (+ *nrv-forms-translated* 1)))
            (%nrv-shared (%lazy-form-fn cell offset fns))))
        (%lazy-form-known cell offset))))

(defun %jit-first-call-p ()
  "mvm-eval's seam (overridden here): yes, %RUNTIME-DEFUN-HOOK's stubs."
  (and (not (and (boundp (quote *nrv-off*)) *nrv-off*)) (%nrv-ready)))

(defun %jit-eager-all (&optional name)
  "COMPILE's seam: (compile 'F) translates F's module now, or with no NAME every
   module not yet tried.  The number translated."
  (let ((n 0))
    (when (and (not (and (boundp (quote *nrv-off*)) *nrv-off*)) (%nrv-ready)
               *jit-module-registry*)
      (if name
          (let* ((key (%jit-registry-key name)) (m (gethash key *jit-module-registry*)))
            (when (and m (not (%nrv-done-p (first m))))
              (let ((names nil))
                (maphash (lambda (k v) (when (eq v m) (setq names (cons k names))))
                         *jit-module-registry*)
                (when (%nrv-on-defun (cons key (remove key names :test (function string=))))
                  (setq n 1)))))
          (let ((todo nil))
            ;; the list is as long as the registry: in this thread's own heap
            (%nrv-locked
              (let ((token (%nrv-own-heap)))
                (unwind-protect
                     (maphash (lambda (k v)
                                (unless (%nrv-done-p (first v))
                                  (let ((e (assoc (first v) todo :test (function eq))))
                                    (if e (rplacd e (cons k (cdr e)))
                                        (setq todo (cons (list (first v) k) todo))))))
                              *jit-module-registry*)
                  (%nrv-region-back token))))
            (dolist (e todo)
              (when (%nrv-on-defun (cdr e)) (setq n (+ n 1)))))))
    n))

;;; ---------------------------------------------------------------------------
;;; Call pads (mvm/jit-pads.lisp)

(defun %pad-tier-ready () (%nrv-ready))
(defun %pad-tier-slot (name) (%nrv-locked (%nrv-name-slot name)))
(defun %pad-tier-cell (i) (svref *nrv-consts* i))
(defun %pad-tier-bytes () 8)
(defun %pad-tier-flush (pad) (%jit-icache-flush pad 8))
(defun %pad-tier-paged-head () nil)
(defun %pad-tier-area (n) (declare (ignore n)) nil)

(defun %pad-tier-pristine-p (pad)
  (and (= (mem-ref pad :u16) #x0037) (= (mem-ref (+ pad 2) :u16) #x04B5)      ; lui x0, "KP"
       (= (logand (mem-ref (+ pad 4) :u16) #xFFF) #x037)))

(defun %pad-tier-note (pad i)
  (logand (ash (+ (mem-ref (+ pad 5) :u8) (* 256 (mem-ref (+ pad 6) :u16))) (- (+ 4 (* 8 i)))) 255))

(defun %nrv-write-code (buf base)
  "BUF's code at BASE."
  (let ((size (rv-current-offset buf)) (bytes (rv-buffer-bytes buf)))
    (dotimes (i size) (setf (mem-ref (+ base i) :u8) (aref bytes i)))
    (%jit-icache-flush base size)
    size))

(defun %pad-tier-patch (pad to)
  "AUIPC t1 / JALR x0: first a JAL over the pad, then the second word, then the first."
  (let ((b (%nrv-make-buffer)) (w (make-array 2)))
    (%nrv-emit-far-jump b (- to pad))
    (dotimes (i 2)
      (let ((x (rv-buffer-bytes b)) (k (* 4 i)))
        (setf (svref w i) (cons (+ (aref x k) (* 256 (aref x (+ k 1))))
                                (+ (aref x (+ k 2)) (* 256 (aref x (+ k 3))))))))
    (flet ((put (a h)
             (if *riscv-64-bit*          ; one store: other threads may be calling
                 (setf (mem-ref a :u32) (+ (car h) (* 65536 (cdr h))))
                 (progn (setf (mem-ref a :u16) (car h)) (setf (mem-ref (+ a 2) :u16) (cdr h))))
             (%jit-icache-flush a 4)))
      (put pad (cons #x006F #x0080))
      (put (+ pad 4) (svref w 1))
      (put pad (svref w 0)))))

(defun %pad-tier-thunk (slot krest fixed)
  (%nrv-locked
    (let ((base (logand (+ *nrv-ptr* 15) -16)) (buf (%nrv-make-buffer)))
      (when (> (+ base 256) *nrv-end*) (error "riscv native tier: code area full"))
      (when fixed (translate-mvm-insn-riscv buf +op-set-nargs+ (list fixed) 0))
      (cond (krest
             (rv-emit-li buf +rv-t0+ slot)
             (rv-emit-store-abs buf +rv-t0+ (%conv-addr #x10000178))
             (%nrv-emit-far-jump buf (- krest base (rv-current-offset buf))))
            (t (%nrv-emit-late-call buf slot
                                    (- (%nrv-image-fn-addr "%SIGNAL-UNDEFINED-FUNCTION") base) t)))
      (setq *nrv-ptr* (+ base (%nrv-write-code buf base)))
      base)))
