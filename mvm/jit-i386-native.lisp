;;;; jit-i386-native.lisp -- REPL code as NATIVE i386, by the image's own emitter
;;;;
;;;; The 68k native tier's design (mvm/jit-68k-native.lisp, docs/68k-threaded-jit.md)
;;;; for i386: a function defined at run time goes through translate-i386.lisp's
;;;; per-instruction translator (I386-TRANSLATE-INSN) -- the same code that
;;;; translated the image, baked into it (MODUS_I386_JIT=1) -- into a code area,
;;;; instead of staying MVM bytecode for the interpreter (measured: `(fib 24)'
;;;; 7.2 s interpreted, 6.4 ms as image code, under qemu-i386).  Three things
;;;; differ from translating the image, and only three:
;;;;   1. WHERE THINGS ARE.  The buffer's final address (BASE) is known before
;;;;      emission, so anything outside it -- an image function, the collector,
;;;;      the handler-case helpers -- is a label at (ADDRESS - BASE), and the
;;;;      translator's own rel32 / diff32 fixups come out right.  The routines
;;;;      that are not functions are found through the export table the AOT
;;;;      translator writes after %N386-EXPORT-TABLE (I386-EMIT-NATIVE-EXPORTS).
;;;;   2. CALL OPERANDS name a function-table index, a bytecode offset, or a
;;;;      runtime name (+N386-RT-BASE+ + n).  This module's functions and native
;;;;      IMAGE functions are called directly; any other runtime name -- a
;;;;      runtime DEFUN (native or interpreted), a generic function, a name not
;;;;      defined yet -- LATE-BOUND, through a cell of the constant vector that
;;;;      every DEFUN of the name refreshes, dispatched as FUNCALL is (a closure
;;;;      sets the closure environment; NIL signals UNDEFINED-FUNCTION).  So a
;;;;      native caller sees a redefinition, as an interpreted one does.
;;;;   3. CONSTANTS are heap objects the collector moves, so LI-CONST loads its
;;;;      object from the vector the root word +I386-NATIVE-CONST-ROOT+ holds,
;;;;      which every collection forwards.
;;;; The emitter's configuration is the image's own, carried in by %N386-COINIT,
;;;; whose body the build writes (translate-i386 I386-NATIVE-COINIT-TEXT).
;;;;
;;;; A DEFUN is translated at its first call (%RUNTIME-DEFUN-HOOK installs a
;;;; stub), (compile 'f) at once (%JIT-EAGER-ALL), and a top-level form that
;;;; builds closures as it runs (%RUNTIME-FORM-NATIVE).  Anything this cannot
;;;; do leaves the module interpreted, with the reason in *N386-REFUSED*.

(in-package :modus.mvm)

(defconstant +n386-rt-base+ #x40000000)        ; interp.lisp +mvm-runtime-call-base+
(defconstant +n386-area-addr+ #x12000000
  "The code area: hosted i386 leaves [#x10020000, #x17800000) free between
   the low block and the stack; an address here is a fixnum on the 30-bit tower.")
(defconstant +n386-area-size+ #x800000)

;;; THE TIER'S STATE HAS NO INITIAL VALUES, on purpose.  KERNEL-MAIN runs every
;;; DEFVAR's initial-value thunk at (INIT-ALL-GLOBALS), and a top-level form run
;;; natively at boot (the form seam) can ready the tier BEFORE that: the thunks
;;; then reset the code-area pointer to 0 under a tier that believed itself
;;; ready, and every module after it reported :AREA-FULL.  %N386-INIT sets all of
;;; it; what reads it runs after *N386-READY*, which is read through BOUNDP.

;; T: leave runtime DEFUNs interpreted.
(defvar *n386-off*)
(defvar *n386-ready*)
;; Image routine addresses, I386-NATIVE-EXPORT-LABELS' order.
(defvar *n386-exports*)
;; Why the last module was not translated natively.
(defvar *n386-why*)
;; The instruction being translated: (PC OPCODE OPERANDS).
(defvar *n386-at*)
;; The code area's next free byte.
(defvar *n386-ptr*)
;; The code area's end.
(defvar *n386-end*)
;; The constant vector runtime code reads (rooted at +I386-NATIVE-CONST-ROOT+).
(defvar *n386-consts*)
;; Pool index -> slot of *N386-CONSTS*.
(defvar *n386-const-slots*)
(defvar *n386-const-fill*)
;; CENSUS: modules translated natively.
(defvar *n386-translated*)
;; CENSUS: (name . why), newest first.
(defvar *n386-refused*)
;; Modules (their bytecode) translated or refused for good.
(defvar *n386-done*)
;; Name lists of modules refused only because a callee was still interpreted
;; (:NOT-NATIVE / :NO-CALLEE): retried after each module that does translate.
(defvar *n386-pending*)
(defvar *n386-stubs*)   ; name -> (STUB . BOX), first-call stubs not yet told of native code (%N386-TELL-STUB)

(defun %n386-coinit ()
  "The emitter's configuration as this image was translated with it."
  '(:n386-coinit :pending))

;;; ---------------------------------------------------------------------------
;;; The image's facts

(defun %n386-object (w)
  "The Lisp object whose machine word is W (odd: a tagged pointer).  %WORD->VAL
   would shift the tag away; the raw add of word 1 keeps it."
  (%fixnum-+ (ash (- w 1) -1) (%word->val 1)))

(defun %n386-u32 (a)
  "The 32-bit word at A as an exact integer (two 16-bit loads: a :U32 load of
   a word >= 2^30 is not exact on the 30-bit tower)."
  (+ (mem-ref a :u16) (* 65536 (mem-ref (+ a 2) :u16))))

(defun %n386-magic-at-p (a)
  ;; "modusJXL", little-endian halves
  (and (= (mem-ref a :u16) #x6F6D) (= (mem-ref (+ a 2) :u16) #x7564)
       (= (mem-ref (+ a 4) :u16) #x4A73) (= (mem-ref (+ a 6) :u16) #x4C58)))

(defun %n386-export-table ()
  "A marker: the AOT translator writes the export table right after this
   function's code (translate-i386, I386-EMIT-NATIVE-EXPORTS)."
  nil)

(defun %n386-find-exports ()
  "The export table: a few words past %N386-EXPORT-TABLE's code."
  (let ((a (logand (- (%val->word (function %n386-export-table)) 3) -4)) (found nil))
    (loop repeat 1024
          until found
          do (if (and (%n386-magic-at-p a) (<= 3 (%n386-u32 (+ a 8)) 64))
                 (setq found a)
                 (setq a (+ a 4))))
    (unless found (error "jit-i386-native: no export table in the image"))
    (let* ((k (%n386-u32 (+ found 8))) (v (make-array k :initial-element nil)))
      (dotimes (i k)
        (let ((off (%n386-u32 (+ found 12 (* 4 i)))))
          (unless (= off #x7FFFFFFF)
            (setf (aref v i) (+ found (if (>= off #x80000000) (- off #x100000000) off))))))
      (setq *n386-exports* v))))

;; A seam: the bare PC image's code area is the one its boot stub maps
;; (build-cl-repl-common.lisp, MODUS_I386_JIT=1).
(declaim (overridable %n386-area))
(defun %n386-area ()
  "The code area: anonymous RWX memory at +N386-AREA-ADDR+ exactly
   (MAP_FIXED_NOREPLACE).  old_mmap (90), whose one argument is a block of six
   words, because mmap2 takes its sixth in EBP, the frame pointer."
  (let ((blk *cstr-scratch*))
    (setf (mem-ref blk :u32) +n386-area-addr+)
    (setf (mem-ref (+ blk 4) :u32) +n386-area-size+)
    (setf (mem-ref (+ blk 8) :u32) 7)                ; PROT_READ|WRITE|EXEC
    (setf (mem-ref (+ blk 12) :u32) #x100022)        ; FIXED_NOREPLACE|PRIVATE|ANONYMOUS
    (setf (mem-ref (+ blk 16) :u16) #xFFFF)          ; fd = -1
    (setf (mem-ref (+ blk 18) :u16) #xFFFF)
    (setf (mem-ref (+ blk 20) :u32) 0)
    (let ((a (syscall3 90 blk 0 0)))
      (unless (eql a +n386-area-addr+)
        (error "jit-i386-native: mmap at #x~X failed: ~S" +n386-area-addr+ a))
      (setq *n386-ptr* a *n386-end* (+ a +n386-area-size+)))))

(defun %n386-root-set (v)
  "Point the collector's root word at constant vector V (its raw word)."
  (setf (mem-ref modus.mvm.i386::+i386-native-const-root+ :u64) v))

(defun %n386-const-slot (idx)
  "The slot of *N386-CONSTS* holding pool constant IDX (filled on first use)."
  (or (gethash idx *n386-const-slots*)
      (let ((n *n386-const-fill*))
        (when (>= n (length *n386-consts*))
          (let ((new (make-array (* 2 (length *n386-consts*)) :initial-element nil)))
            (dotimes (i n) (setf (svref new i) (svref *n386-consts* i)))
            (setq *n386-consts* new)
            (%n386-root-set new)))
        (setf (svref *n386-consts* n) (%e2-const-ref idx))
        (setq *n386-const-fill* (+ n 1))
        (setf (gethash idx *n386-const-slots*) n))))

;; Runtime name -> slot of *N386-CONSTS* (its late-bound cell).
(defvar *n386-name-slots*)
(defvar *n386-bare-names* nil "Bare name -> the qualified names with cells that resolve through it.")

(defun %n386-current-fn (name)
  "What a call to NAME reaches now: its function object, or NIL."
  (%mvm-resolve-runtime-fn name))

(defun %n386-cell-fn (name)
  "What NAME's cell holds: its function, or one that signals NAME undefined."
  (or (%n386-current-fn name) (%undefined-call-stub name)))

(defun %n386-name-slot (name)
  "The cell of runtime function NAME, made on first use holding its object now."
  (or (gethash name *n386-name-slots*)
      (let ((n *n386-const-fill*))
        (when (>= n (length *n386-consts*))
          (let ((new (make-array (* 2 (length *n386-consts*)) :initial-element nil)))
            (dotimes (i n) (setf (svref new i) (svref *n386-consts* i)))
            (setq *n386-consts* new)
            (%n386-root-set new)))
        (setf (svref *n386-consts* n) (%n386-cell-fn name))
        (setq *n386-const-fill* (+ n 1))
        ;; PKG::NAME not there under its own key is what bare NAME is (%MVM-RESOLVE-RUNTIME-FN),
        ;; now or later: %N386-REFRESH of NAME finds this cell too
        (let ((bare (and (not (gethash name *symbol-function-table*))
                         (%mvm-runtime-fallback-name name))))
          (when bare
            (setf (gethash bare *n386-bare-names*) (cons name (gethash bare *n386-bare-names*)))))
        (setf (gethash name *n386-name-slots*) n))))

(defun %n386-refresh (names)
  "NAMES were (re)defined: their cells, if any, hold what a call reaches now -- and the
   cells of the qualified names that reach them.  A symbol of a system package (MODUS-INT)
   is defined under its bare name and called as MODUS-INT::NAME."
  (when (and (boundp (quote *n386-name-slots*)) (hash-table-p *n386-name-slots*))
    (dolist (nm names)
      (let ((slot (gethash nm *n386-name-slots*)))
        (when slot (setf (svref *n386-consts* slot) (%n386-cell-fn nm))))
      (dolist (q (gethash nm *n386-bare-names*))
        (setf (svref *n386-consts* (gethash q *n386-name-slots*)) (%n386-cell-fn q))))))

(defun %fn-binding-changed (name)
  "(SETF FDEFINITION) of NAME (mvm/cl-eval.lisp): its cell, if any, holds what a
   call reaches now -- as a DEFUN of it refreshes it (%RUNTIME-DEFUN-HOOK)."
  (%n386-refresh (list name)))

(defun %n386-init ()
  (unless *n386-ready*
    (%n386-coinit)
    ;; the emitter's labels come from MVM-MAKE-LABEL's counter, a DEFVAR whose
    ;; initial value never ran here
    (unless (integerp *mvm-label-counter*) (setq *mvm-label-counter* 0))
    (%n386-find-exports)
    (%n386-area)
    (setq *n386-consts* (make-array 256 :initial-element nil)
          *n386-const-slots* (make-hash-table) *n386-const-fill* 0
          *n386-name-slots* (make-hash-table :test (function equal))
          *n386-bare-names* (make-hash-table :test (function equal)))
    (%n386-root-set *n386-consts*)
    (setq *n386-translated* 0 *n386-refused* nil *n386-done* nil *n386-pending* nil
          *n386-stubs* (make-hash-table :test (quote equal))
          *n386-tramps* (make-array 5) *n386-inline-calls* nil
          *n386-forms* (make-hash-table) *n386-forms-translated* 0 *n386-why* nil
          *n386-at* nil)
    (dotimes (i 5) (setf (svref *n386-tramps* i) (make-hash-table)))
    (setq *n386-ready* t))
  t)

;;; ---------------------------------------------------------------------------
;;; Translation

(defun %n386-abs-label (buf base addr)
  "A label at absolute ADDR, for a buffer that will be written at BASE."
  (let ((l (mvm-make-label)))
    (setf (gethash l (modus.mvm.i386::i386-buffer-labels buf)) (- addr base))
    l))

(defun %n386-image-fn-addr (name)
  "The entry address of image (or native runtime) function NAME, or NIL."
  (let* ((fn (%mvm-resolve-runtime-fn name))
         (w (and fn (%val->word fn))))
    (and w (= (logand w 15) 3) (- w 3))))

(defun %n386-resolve (buf base operand rt fn-table entries)
  "What call operand OPERAND names: a label (an entry of this module, or an
   image function's address), (:LATE . SLOT) for a late-bound runtime name, or
   NIL (*N386-WHY*)."
  (if (>= operand +n386-rt-base+)
      (let* ((name (gethash operand rt))
             (a (and name (%n386-image-fn-addr name))))
        (cond ((null name) (setq *n386-why* (list :no-name operand)) nil)
              ;; an IMAGE function: a direct call (the code area holds runtime
              ;; functions, which are late-bound so a redefinition is seen)
              ((and a (< a +n386-area-addr+)
                    ;; ... but one that takes methods is late-bound too: a DEFMETHOD replaces it
                    (not (modus.runtime::%cl-generic-name-string-p name)))
               (%n386-abs-label buf base (- a (%pad-size))))             ; its call pad
              (t (cons :late (%n386-name-slot name)))))
      (let ((pc (if (< operand (length fn-table)) (aref fn-table operand) operand)))
        (or (gethash pc entries)
            (let ((a (%jit-placed pc))) (and a (%n386-abs-label buf base a)))
            (progn (setq *n386-why* (list :no-callee operand)) nil)))))

(defun %n386-emit-li-const (buf vd idx)
  "(LI-CONST Vd idx): the object from the constant vector's slot, through the
   root word, so a collection that moves either is seen.  A spilled VD goes
   through ECX, never EAX, as I386-TRANSLATE-INSN's does: EAX is VR, live here
   -- (setq *u* 7) loads 7 into VR, then *U*'s cell; through EAX the cell was
   stored into itself.  %NLX-THROW sets the catch globals that way, so a
   RETURN-FROM out of a self-recursive local function matched no frame."
  (let* ((slot (%n386-const-slot idx))
         (pd (modus.mvm.i386::i386-vreg-phys vd))
         (dst (or pd modus.mvm.i386::+scratch0+)))
    (modus.mvm.i386::i386-emit-mov-reg-abs buf dst modus.mvm.i386::+i386-native-const-root+)
    (modus.mvm.i386::i386-emit-mov-reg-mem buf dst dst (- (* 4 (+ slot 1)) +tag-object+))
    (unless pd (modus.mvm.i386::i386-store-vreg buf vd dst))))

(defun %n386-emit-late-call (buf slot undefined-label &optional tail)
  "CALL through cell SLOT, as FUNCALL dispatches (compile-funcall): the object
   in the cell; NIL -> UNDEFINED-FUNCTION; a closure -> its environment into
   the CENV slot and its code; else the function's own code.  V2/V3 pushed as
   I386-TRANSLATE-INSN's CALL pushes them.  ECX/EDX only: EAX (VR) is dead
   across a call, the argument registers are not touched.  TAIL: jump there, for
   a caller that has pushed them."
  (let ((ecx modus.mvm.i386::+scratch0+) (edx modus.mvm.i386::+scratch1+)
        (ebp modus.mvm.i386::+i386-ebp+) (esp modus.mvm.i386::+i386-esp+)
        (code (mvm-make-label)) (nil-l (mvm-make-label)) (done (mvm-make-label)))
    (unless tail
      (modus.mvm.i386::i386-emit-push-mem buf ebp -20)               ; V3
      (modus.mvm.i386::i386-emit-push-mem buf ebp -16))              ; V2
    (modus.mvm.i386::i386-emit-mov-reg-abs buf ecx modus.mvm.i386::+i386-native-const-root+)
    (modus.mvm.i386::i386-emit-mov-reg-mem buf ecx ecx (- (* 4 (+ slot 1)) +tag-object+))
    (modus.mvm.i386::i386-emit-cmp-reg-abs buf ecx modus.mvm.i386::*vn-addr*)
    (modus.mvm.i386::i386-emit-jcc buf :e nil-l)
    ;; a closure: tag 9 and subtag #x52
    (modus.mvm.i386::i386-emit-mov-reg-reg buf edx ecx)
    (modus.mvm.i386::i386-emit-and-reg-imm buf edx 15)
    (modus.mvm.i386::i386-emit-cmp-reg-imm buf edx +tag-object+)
    (modus.mvm.i386::i386-emit-jcc buf :ne code)
    (modus.mvm.i386::i386-emit-movzx-byte buf edx ecx (- +tag-object+))
    (modus.mvm.i386::i386-emit-cmp-reg-imm buf edx +subtag-closure+)
    (modus.mvm.i386::i386-emit-jcc buf :ne code)
    (modus.mvm.i386::i386-emit-mov-reg-mem buf edx ecx (- 8 +tag-object+))  ; slot 1: env
    (modus.mvm.i386::i386-emit-mov-abs-reg buf modus.mvm.i386::*cenv-addr* edx)
    (modus.mvm.i386::i386-emit-mov-reg-mem buf ecx ecx (- 4 +tag-object+))  ; slot 0: fn
    (modus.mvm.i386::i386-emit-label buf code)
    (modus.mvm.i386::i386-emit-sub-reg-imm buf ecx 3)                ; the function tag
    (cond (tail (modus.mvm.i386::i386-emit-jmp-reg buf ecx))
          (t (modus.mvm.i386::i386-emit-call-reg buf ecx)
             (modus.mvm.i386::i386-emit-jmp-rel32 buf done)))
    (modus.mvm.i386::i386-emit-label buf nil-l)
    ;; nargs 0, as compile-funcall's NIL guard calls it
    (modus.mvm.i386::i386-translate-insn
     (modus.mvm.i386::make-i386-translate-state :buf buf) +op-set-nargs+ (list 0) 0)
    (cond (tail (modus.mvm.i386::i386-emit-jmp-rel32 buf undefined-label))
          (t (modus.mvm.i386::i386-emit-call-rel32 buf undefined-label)
             (modus.mvm.i386::i386-emit-label buf done)
             (modus.mvm.i386::i386-emit-add-reg-imm buf esp 8)))))

;;; TRAMPOLINES.  A call of an image function is 24 bytes: the argument count into its
;;; word (10), V3 and V2 pushed (6), CALL (5), the pushes dropped (3).  Libraries call the
;;; same few hundred image functions from tens of thousands of places, and an image
;;; function never moves and is never late-bound, so those bytes are written once for
;;; each (function, count) and every site, of any module, is a CALL of them: 5 bytes.
;;; The trampoline runs on the CALLER's frame pointer, so it finds V2 and V3 where the
;;; site would.  AT MOST FOUR ARGUMENTS: the fifth and later are on the stack above V3
;;; ([EBP+16] in the callee), where the extra return address would be read for them.

;; Argument count, 0 to 4 -> (address of image function -> address of its trampoline).
(defvar *n386-tramps*)
;; This module's own: (label function-address count), entered once it is written.
(defvar *n386-new-tramps*)
;; T: every call written out at its site.
(defvar *n386-inline-calls*)

(defun %n386-tramp-label (buf base target nargs)
  "The label of the trampoline for image function address TARGET with NARGS arguments."
  (let ((a (gethash target (svref *n386-tramps* nargs))))
    (if a
        (%n386-abs-label buf base a)
        (let ((new nil))
          (dolist (x *n386-new-tramps*)
            (when (and (= (second x) target) (= (third x) nargs)) (setq new (first x))))
          (unless new
            (setq new (mvm-make-label))
            (push (list new target nargs) *n386-new-tramps*))
          new))))

(defun %n386-tramp-call (buf base label nargs)
  "Emit SET-NARGS NARGS + CALL LABEL as a CALL of a trampoline, or return NIL: LABEL is
   not an image function's (this module's own code), or the count has no table."
  (let ((pos (and label (< nargs (length *n386-tramps*)) (not *n386-inline-calls*)
                  (gethash label (modus.mvm.i386::i386-buffer-labels buf)))))
    ;; an image function's label is resolved, and lies below the code area
    (when (and pos (< (+ base pos) +n386-area-addr+))
      (modus.mvm.i386::i386-emit-call-rel32 buf (%n386-tramp-label buf base (+ base pos) nargs))
      t)))

(defun %n386-emit-tramps (buf base)
  "The code of *N386-NEW-TRAMPS*, after the module's functions."
  (dolist (x *n386-new-tramps*)
    (modus.mvm.i386::i386-emit-label buf (first x))
    (modus.mvm.i386::i386-translate-insn
     (modus.mvm.i386::make-i386-translate-state :buf buf) +op-set-nargs+ (list (third x)) 0)
    (modus.mvm.i386::i386-emit-push-mem buf modus.mvm.i386::+i386-ebp+ -20)  ; V3
    (modus.mvm.i386::i386-emit-push-mem buf modus.mvm.i386::+i386-ebp+ -16)  ; V2
    (modus.mvm.i386::i386-emit-call-rel32 buf (%n386-abs-label buf base (second x)))
    (modus.mvm.i386::i386-emit-add-reg-imm buf modus.mvm.i386::+i386-esp+ 8)
    (modus.mvm.i386::i386-emit-byte buf #xC3)))                              ; RET

(defun %n386-keep-tramps (buf base)
  "The module is written: later ones call its trampolines."
  (dolist (x *n386-new-tramps*)
    (setf (gethash (second x) (svref *n386-tramps* (third x)))
          (+ base (gethash (first x) (modus.mvm.i386::i386-buffer-labels buf))))))

(defun %n386-emit-late-fn-addr (buf vd slot)
  "(FN-ADDR Vd name) of a late-bound name: the object in its cell."
  (let* ((pd (modus.mvm.i386::i386-vreg-phys vd))
         (dst (or pd modus.mvm.i386::+scratch0+)))
    (modus.mvm.i386::i386-emit-mov-reg-abs buf dst modus.mvm.i386::+i386-native-const-root+)
    (modus.mvm.i386::i386-emit-mov-reg-mem buf dst dst (- (* 4 (+ slot 1)) +tag-object+))
    (unless pd (modus.mvm.i386::i386-store-vreg buf vd dst))))

(defun %n386-emit-module (buf base bc fns fn-table rt)
  "Emit FNS' code into BUF written at BASE: an alist (NAME . POSITION), or NIL
   (*N386-WHY*)."
  (let ((entries (make-hash-table)) (calls (make-hash-table)) (out nil) (bad nil)
        (undefined (let ((a (%n386-image-fn-addr "%SIGNAL-UNDEFINED-FUNCTION")))
                     (and a (%n386-abs-label buf base a)))))
    (unless undefined (setq *n386-why* :no-undefined-function-signaller bad t))
    (dolist (f fns) (setf (gethash (second f) entries) (mvm-make-label)))
    ;; every call operand's label, once
    (dolist (f fns)
      (dolist (o (bytecode-call-operands bc (second f) (+ (second f) (third f))))
        (unless (or bad (nth-value 1 (gethash o calls)))
          (let ((l (%n386-resolve buf base o rt fn-table entries)))
            (if l (setf (gethash o calls) l) (setq bad t))))))
    (unless bad
      (dolist (f fns)
        (let* ((off (second f)) (len (third f)) (start 0)
               (fixups (modus.mvm.i386::i386-buffer-fixups buf)) (label *mvm-label-counter*)
               (state (modus.mvm.i386::make-i386-translate-state
                       :buf buf :mvm-bytes bc :mvm-length len :mvm-offset off
                       :gc-label modus.mvm.i386::*i386-gc-collect-label*
                       :function-table calls)))
          ;; 16-aligned at the RUNTIME address: :fn-addr ORs in tag 3
          (loop until (zerop (mod (+ base (modus.mvm.i386::i386-current-pos buf)) 16))
                do (modus.mvm.i386::i386-emit-nop buf))
          (setq start (modus.mvm.i386::i386-current-pos buf))
          (push (cons (first f) start) out)
          (modus.mvm.i386::i386-emit-label buf (gethash off entries))
          (modus.mvm.i386::i386-emit-prologue
           buf (if (zerop len) :legacy (modus.mvm.i386::i386-function-frame-slots bc off)))
          (modus.mvm.i386::i386-scan-branch-targets state)
          (let ((pc off) (limit (+ off len)))
            (loop while (< pc limit)
                  do (let ((l (modus.mvm.i386::i386-label-at state pc)))
                       (when l (modus.mvm.i386::i386-emit-label buf l))
                       (let* ((d (decode-instruction bc pc))
                              (op (car d)) (operands (cadr d)) (npc (cddr d)))
                         (setq *n386-at* (list pc op operands))
                         ;; SET-NARGS and the CALL it is for, unless a branch lands between
                         (when (and (= op +op-set-nargs+) (< npc limit)
                                    (= (aref bc npc) +op-call+)
                                    (not (modus.mvm.i386::i386-label-at state npc)))
                           (let ((n (decode-instruction bc npc)))
                             (progn
                               (let ((l (gethash (first (cadr n)) calls)))
                                 (when (and (not (consp l))
                                            (%n386-tramp-call buf base l (logand (first operands) #xFF)))
                                   (setq pc (cddr n) op nil))))))
                         (when op
                         (let ((late (and (or (= op +op-call+) (= op +op-tailcall+)
                                              (= op +op-fn-addr+))
                                          (let ((c (gethash (if (= op +op-fn-addr+)
                                                                (second operands)
                                                                (first operands))
                                                            calls)))
                                            (cond ((consp c) (cdr c))
                                                  ;; #'NAME of an image function: NAME's
                                                  ;; cell, so a redefinition is seen
                                                  ((and c (= op +op-fn-addr+)
                                                        (>= (second operands) +n386-rt-base+))
                                                   (%n386-name-slot
                                                    (gethash (second operands) rt))))))))
                           (cond
                             ((= op +op-li-const+)
                              (%n386-emit-li-const buf (first operands) (second operands)))
                             ((and late (= op +op-call+))
                              (%n386-emit-late-call buf late undefined))
                             ;; no tail call through a cell: a call, then the
                             ;; epilogue (the callee's values are VR and the
                             ;; MV slots, which RET leaves alone)
                             ((and late (= op +op-tailcall+))
                              (%n386-emit-late-call buf late undefined)
                              (modus.mvm.i386::i386-emit-epilogue buf))
                             (late (%n386-emit-late-fn-addr buf (first operands) late))
                             (t (modus.mvm.i386::i386-translate-insn state op operands npc))))
                         (setq pc npc))))))
          (modus.mvm.i386::i386-shorten-branches buf start fixups label)))
      (%n386-emit-tramps buf base))
    (if bad nil (nreverse out))))

(defun %n386-translate-module (m with-thunk)
  "Module M (*JIT-MODULE-REGISTRY*'s (bc entry ft-list fn-table rt-table ...))
   as native i386 in the code area: an alist (NAME . FUNCTION-OBJECT), or NIL
   (*N386-WHY*).  Nothing is written unless everything resolves.  WITH-THUNK:
   the form's %MVM-EVAL-THUNK too (a top-level form run natively)."
  (%n386-init)
  (setq *n386-why* nil)
  (let* ((bc (first m)) (ft-list (third m)) (fn-table (fourth m)) (rt (fifth m))
         (fns (sort (if with-thunk
                        (copy-list ft-list)
                        (remove "%MVM-EVAL-THUNK" (copy-list ft-list) :key (function car)
                                :test (function string=)))
                    (function <) :key (function second)))
         (base (logand (+ *n386-ptr* 15) -16))
         (x *n386-exports*)
         (buf (modus.mvm.i386::make-i386-buffer :bytes (make-array 4096 :element-type '(unsigned-byte 8))
                                                :labels (make-hash-table))))
    (flet ((ex (i) (let ((a (aref x i))) (and a (%n386-abs-label buf base a))))
           (fnl (name) (let ((a (%n386-image-fn-addr name))) (and a (%n386-abs-label buf base a)))))
      (let* ((shared (+ 4 (length modus.mvm.i386::*i386-os-trap-codes*)))
             (modus.mvm.i386::*i386-shared-gccheck-label* (ex shared))
             (modus.mvm.i386::*i386-shared-cons-label* (ex (+ shared 1)))
             (modus.mvm.i386::*i386-shared-subtag-label* (ex (+ shared 2)))
             (modus.mvm.i386::*i386-shared-arraylen-label* (ex (+ shared 3)))
             (modus.mvm.i386::*i386-shared-allocobj-label* (ex (+ shared 4)))
             (modus.mvm.i386::*i386-shared-addslow-label* (ex (+ shared 5)))
             (modus.mvm.i386::*i386-shared-subslow-label* (ex (+ shared 6)))
             (modus.mvm.i386::*i386-shared-sized-gccheck-label* (ex (+ shared 7)))
             (modus.mvm.i386::*i386-native-code-offset* base)
             (modus.mvm.i386::*i386-gc-collect-label* (ex 0))
             (modus.mvm.i386::*i386-handler-push-label* (ex 1))
             (modus.mvm.i386::*i386-handler-pop-label* (ex 2))
             (modus.mvm.i386::*i386-genadd-label* (fnl "GENERIC-ADD"))
             (modus.mvm.i386::*i386-gensub-label* (fnl "GENERIC-SUBTRACT"))
             (modus.mvm.i386::*i386-genmul-label* (fnl "GENERIC-MULTIPLY"))
             ;; floats on the x87 whatever this image's own code uses: every
             ;; i386 with an FPU has it, and the boot loads its 53-bit control
             ;; word on all of them.  Measured on hosted: within 2% of SSE2
             ;; (boxing dominates).  A soft-float image keeps its own setting.
             (modus.mvm.i386::*i386-x87* (or (not (eql +target-soft-float+ 1))
                                             modus.mvm.i386::*i386-x87*))
             ;; what reaches the system: the image's stubs, so the code is
             ;; the same whatever image translates it (translate-i386,
             ;; *I386-OS-TRAP-CODES*)
             (modus.mvm.i386::*i386-abort-label* (and (> (length x) 3) (ex 3)))
             (modus.mvm.i386::*i386-trap-stubs*
              (loop for c in modus.mvm.i386::*i386-os-trap-codes*
                    for i from 4 below (length x)
                    when (aref x i) collect (cons c (ex i))))
             (modus.mvm.i386::*i386-li-const-patches* nil)
             (*n386-new-tramps* nil)
             (modus.mvm.i386::*i386-unimpl-ops* nil)
             (modus.mvm.i386::*i386-eax-violations* nil)
             (modus.mvm.i386::*i386-check-eax-invariant* nil)
             (modus.mvm.i386::*i386-eax-invariant-fatal* nil)
             (modus.mvm.i386::*i386-cur-opname* nil)
             (modus.mvm.i386::*i386-cur-dest-is-vr* nil)
             (entries (%n386-emit-module buf base bc fns fn-table rt)))
        (when (and entries modus.mvm.i386::*i386-unimpl-ops*)
          (setq *n386-why* (list :unimplemented modus.mvm.i386::*i386-unimpl-ops*) entries nil))
        (when entries
          (modus.mvm.i386::i386-fixup-labels buf)
          (let ((size (modus.mvm.i386::i386-current-pos buf))
                (bytes (modus.mvm.i386::i386-buffer-bytes buf)))
            (if (> (+ base size) *n386-end*)
                (setq *n386-why* :area-full entries nil)
                (progn
                  (dotimes (i size) (setf (mem-ref (+ base i) :u8) (aref bytes i)))
                  (%n386-keep-tramps buf base)
                  (setq *n386-ptr* (+ base size))))))
        (mapcar (lambda (e) (cons (car e) (%n386-object (+ base (cdr e) 3)))) entries)))))

(defun %n386-translate (m &optional with-thunk)
  "%N386-TRANSLATE-MODULE, and nothing else translated meanwhile (%JIT-NESTED-P)."
  (%while-translating (fifth m)
    (%translate-in-parts m with-thunk (function %n386-translate-module))))

;;; ---------------------------------------------------------------------------
;;; Publishing, and the seams

(defun %runtime-has-fpd-p ()
  "The compiler's (compiler.lisp): may runtime-compiled code use the unboxed
   double ops (fpd-*)?  Yes where translate-i386 has the FP-register class
   (I386-TRANSLATE-FP-REG): unless floats are soft."
  (not (eql +target-soft-float+ 1)))

(defun %n386-install (nm fn)
  "Publish FN as runtime DEFUN NM, as the 68k JIT's %T68-INSTALL does: by name
   (later translations link to it) and by name hash (SYMBOL-FUNCTION, FUNCALL);
   a generic function's dispatcher is registered for the new object."
  (when (boundp (quote *symbol-function-table*))
    (let* ((old (gethash nm *symbol-function-table*))
           (gf (and old (boundp (quote *gf-fn-to-name*)) (assoc old *gf-fn-to-name*))))
      (when gf (%register-gf-fn fn (cdr gf))))
    (puthash nm *symbol-function-table* fn)
    (%fn-object-native nm fn))
  (when (boundp (quote *native-sym-function-table*))
    (puthash (compute-name-hash nm) *native-sym-function-table* fn)))

(defun %n386-done-p (bc)
  (and (member bc *n386-done* :test (function eq)) t))

(defun %n386-on-defun (names)
  "Translate the module mvm-eval just installed for NAMES and publish its
   DEFUNs; on any failure they stay interpreted.  T when translated.  A
   success retries the modules that were waiting for a callee (a file's
   function calling one defined further down), until none resolves."
  (when (%n386-on-defun-1 names)
    (loop
      (let ((waiting *n386-pending*) (progress nil))
        (setq *n386-pending* nil)
        (dolist (w waiting)
          (when (%n386-on-defun-1 w) (setq progress t)))
        (unless progress (return))))
    t))

(defun %n386-tell-stub (nm fn)
  "NM's module has native code FN: its first-call stub, which others may hold (#'NM
   taken before the first call, a generic function's adopted default method), goes on
   to it.  T when FN is to be NM's definition too: not once NM was redefined."
  (let ((e (gethash nm *n386-stubs*)))
    (if (null e)
        t
        (progn (%stub-native (cdr e) fn)
               (remhash nm *n386-stubs*)
               (eq (%n386-current-fn nm) (car e))))))

(defun %n386-on-defun-1 (names)
  (let ((m (and names *jit-module-registry* (gethash (car names) *jit-module-registry*))))
    (when (and m (not (%n386-done-p (first m))) (not (%jit-nested-p)))
      (let ((fns (handler-case (%n386-translate m)
                   (error (c) (setq *n386-why* (list :error (princ-to-string c) :at *n386-at*))
                     nil))))
        (if fns
            (progn
              (setq *n386-translated* (+ *n386-translated* 1))
              (dolist (f fns)
                (when (and (member (car f) names :test (function string=))
                           (%n386-tell-stub (car f) (cdr f)))
                  (%n386-install (car f) (cdr f))))
              (%n386-refresh names)
              (unless (%jit-module-native m)
                (setq *n386-done* (cons (first m) *n386-done*)))
              t)
            (progn
              (setq *n386-refused* (cons (cons (car names) *n386-why*) *n386-refused*))
              ;; a callee not translated yet can be later; nothing else changes
              (if (and (consp *n386-why*) (member (car *n386-why*) '(:not-native :no-callee)))
                  (setq *n386-pending* (cons names *n386-pending*))
                  (setq *n386-done* (cons (first m) *n386-done*)))
              nil))))))

;; A seam: may the tier start now?  The bare PC image says no while it boots
;; to be saved as a core (SAVECORE): the core holds the heap but not the code
;; area, so nothing in it may point there (build-cl-repl-common.lisp).
(declaim (overridable %n386-allowed-p))
(defun %n386-allowed-p () t)

(defun %n386-ready ()
  "Is the native tier ready?  Readies it if not; one that cannot start turns
   itself off (*N386-OFF*, *N386-WHY*)."
  (unless (or (and (boundp (quote *n386-ready*)) *n386-ready*)
              (not (%n386-allowed-p)))
    (handler-case (%n386-init)
      (error (c) (setq *n386-off* t *n386-why* (list :init (princ-to-string c))))))
  (and (boundp (quote *n386-ready*)) *n386-ready* t))

(defun %n386-first-call-stub (nm names orig)
  "What NM is until it is first called: a stub that translates NM's module (all of
   NAMES), then forwards -- to NM's native code, or to ORIG, the interpreter
   trampoline, put back when the module will not translate.

   A caller that kept the stub object goes on through it, so it must learn of
   native code made without it (while idle, by COMPILE, by another name of the
   module): %N386-TELL-STUB sets BOX.  It used to look at NM's definition, find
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
              (when (eq (gethash nm *n386-stubs*) entry) (%n386-on-defun names))
              (unless (car box)
                ;; refused, waiting for a callee, or a newer DEFUN's name now.  Waiting,
                ;; ENTRY stays: its code comes later, and ORIG is what it replaces.
                (when (eq (%n386-current-fn nm) (car entry))
                  (%n386-install nm (cadr box)) (%n386-refresh (list nm)))
                (setf (car entry) (cadr box) (car box) (cadr box))))
            (apply (%stub-target box) args)))
    (puthash nm *n386-stubs* entry)
    (car entry)))

(defun %runtime-defun-hook (names)
  "mvm-eval's hook (overridden here, last DEFUN wins): a runtime DEFUN is
   translated at its FIRST CALL, not as it is defined -- the 68k plan's item
   3 -- so a library's functions that are never called cost nothing, and
   neither do boot's.  Each name gets %N386-FIRST-CALL-STUB in place of its
   trampoline.  (compile 'f) translates at once (%JIT-EAGER-ALL)."
  ;; BOUNDP before each read: this runs at every DEFUN from boot on
  (when (and names (not (and (boundp (quote *n386-off*)) *n386-off*))
             (%n386-ready))
    (let ((m (and *jit-module-registry* (gethash (car names) *jit-module-registry*))))
      (when (and m (not (%n386-done-p (first m))))
        (dolist (nm names)
          (let ((orig (%n386-current-fn nm)))
            (when orig
              (%n386-install nm (%n386-first-call-stub nm names orig)))))))
    ;; a late-bound caller reaches what is installed now
    (%n386-refresh names)))

;; Bytecode of a top-level form -> its native thunk.
(defvar *n386-forms*)
;; CENSUS: top-level forms run natively.
(defvar *n386-forms-translated*)

(defun %runtime-form-native (bc entry ft-list fn-table rt-table lam-offsets)
  "mvm-eval's form seam (overridden here): a top-level form whose module
   builds closures -- DEFMETHOD's method functions above all -- is translated
   with its thunk, so the closures it makes are native; its thunk, or NIL to
   interpret it as before.  Cached by bytecode: a re-evaluated form is the same
   module."
  (when (and (not (and (boundp (quote *n386-off*)) *n386-off*)) (%n386-ready)
             (not (%n386-done-p bc)))
    (or (%form-lazy-thunk bc entry ft-list fn-table rt-table lam-offsets)
        (gethash bc *n386-forms*)
        (%n386-form-native bc entry ft-list fn-table rt-table lam-offsets))))

(defun %n386-form-native (bc entry ft-list fn-table rt-table lam-offsets)
  (unless (%jit-nested-p)
    (let* ((m (list bc entry ft-list fn-table rt-table lam-offsets nil nil))
           (fns (handler-case (%n386-translate m t)
                  (error (c) (setq *n386-why* (list :error (princ-to-string c) :at *n386-at*))
                    nil)))
           (th (cdr (assoc "%MVM-EVAL-THUNK" fns :test (function string=)))))
      (if th
          (progn (setq *n386-forms-translated* (+ *n386-forms-translated* 1))
                 (setf (gethash bc *n386-forms*) th))
          (progn (setq *n386-refused* (cons (cons :form *n386-why*) *n386-refused*)
                       *n386-done* (cons bc *n386-done*))
                 nil)))))

;;; A toplevel form that loops (%NATIVE-THUNK-RUN, mvm/mvm-eval.lisp).
(defun %native-scratch-mark ()
  (when (and (not (and (boundp (quote *n386-off*)) *n386-off*)) (%n386-ready))
    (cons *n386-ptr* *n386-const-fill*)))

(defun %native-scratch-translate (m)
  ;; no trampolines: later modules would call them, and the code of a module
  ;; that is a thunk alone goes away
  (let ((*n386-inline-calls* (or *n386-inline-calls* (null (cdr (third m))))))
    (handler-case (%n386-translate m t)
      (error (c) (setq *n386-why* (list :error (princ-to-string c) :at *n386-at*)) nil))))

(defun %native-scratch-release (mark)
  (setq *n386-ptr* (car mark))
  (%drop-native-consts *n386-const-slots* *n386-consts* (cdr mark)))

(defun %runtime-lambda-native (cell offset)
  "The seam of %LAZY-LAMBDA (overridden here)."
  (unless (or (svref cell 1) (%jit-nested-p))
    (let ((fns (handler-case (%n386-translate (svref cell 0) nil)
                 (error (c) (setq *n386-why* (list :error (princ-to-string c) :at *n386-at*))
                   nil))))
      (if fns
          (setq *n386-forms-translated* (+ *n386-forms-translated* 1))
          (setq *n386-refused* (cons (cons :lambda *n386-why*) *n386-refused*)))
      (%lazy-form-fn cell offset fns)))
  (%lazy-form-known cell offset))

(defun %jit-first-call-p ()
  "mvm-eval's seam (overridden here): yes, %RUNTIME-DEFUN-HOOK's stubs.  On a hosted image
   only: a bare board's core is saved after its libraries load, better translated."
  (and modus.mvm.i386::*i386-linux-mode* (not (and (boundp (quote *n386-off*)) *n386-off*)) (%n386-ready)))

(defun %jit-eager-all (&optional name)
  "COMPILE's seam: (compile 'F) translates F's module now (if DEFUN did not),
   or with no NAME every module not yet tried.  The number translated."
  (let ((n 0))
    (when (and (not (and (boundp (quote *n386-off*)) *n386-off*)) (%n386-ready)
               *jit-module-registry*)
      (if name
          (let* ((key (%jit-registry-key name)) (m (gethash key *jit-module-registry*)))
            (when (and m (not (%n386-done-p (first m))))
              (let ((names nil))
                (maphash (lambda (k v) (when (eq v m) (setq names (cons k names))))
                         *jit-module-registry*)
                (when (%n386-on-defun (cons key (remove key names :test (function string=))))
                  (setq n 1)))))
          (let ((todo nil))
            (maphash (lambda (k v)
                       (unless (%n386-done-p (first v))
                         (let ((e (assoc (first v) todo :test (function eq))))
                           (if e (rplacd e (cons k (cdr e)))
                               (setq todo (cons (list (first v) k) todo))))))
                     *jit-module-registry*)
            (dolist (e todo)
              (when (%n386-on-defun (cdr e)) (setq n (+ n 1)))))))
    n))

;;; ---------------------------------------------------------------------------
;;; SHA-256 compression as native code (pea ids, the pod hash)
;;;
;;; FIPS 180-4's compression function, hand-written in i386 (source:
;;; tools/sha256-i386.s; the bytes below are its .text, assembled with
;;; `as --32`, position-independent).  The portable Lisp (lib/pea.lisp, 16-bit
;;; halves) is JIT-native here already and hashes ~4.6 MB/s: 2.8 s of the desk
;;; pod's 19.9 s hosted install.
;;;
;;; Layout, from a 16-aligned BASE: +0..+31 the state H0..H7 (native u32),
;;; +32 the data address, +36 the block count, +40 the magic "SH2A"; the code
;;; at +64.  %JIT-CALL calls it: PUSHAD .. POPAD, EAX = 0 (fixnum 0).
;;; BASE is the tier's code area (bump-allocated once) or the fixed kilobyte a
;;; bare image keeps at the top of the area (%N386-FIXED-AREA): while a bare
;;; image boots to be saved as a core the tier is off (the core has no code
;;; area), and kiln's pod install runs exactly then.  The routine is written
;;; again whenever its magic is missing: a restored core finds an empty area.

(defun %n386-sha-hex ()
  (concatenate 'string
   "60e8000000005d83ed4681ec20010000837d24000f84770100008b752031ff8b04be0fc88904bc4783ff1072f28b44bc"
   "c489c3c1c80789dac1ca1231d0c1eb0331d88b4cbcf889cbc1c91189dac1ca1331d1c1eb0a31d901c80344bcc00344bc"
   "e48904bc4783ff4072c331ff8b44bd008984bc000100004783ff0872ef31ff8b84241001000089c3c1cb0689c1c1c90b"
   "31cb89c1c1c91931cb8b8c241401000021c189c2f7d22394241801000031d101cb039c241c010000031cbc039cbddc01"
   "00008b84240001000089c1c1c90289c2c1ca0d31d189c2c1ca1631d18b94240401000089d60bb4240801000021c62394"
   "240801000009d601f18b8424180100008984241c0100008b842414010000898424180100008b84241001000089842414"
   "0100008b84240c01000001d8898424100100008b8424080100008984240c0100008b842404010000898424080100008b"
   "842400010000898424040100008d040b898424000100004783ff400f820effffff31ff8b84bc000100000144bd004783"
   "ff0872ef83452040ff4d240f8589feffff81c4200100006131c0c390982f8a4291443771cffbc0b5a5dbb5e95bc25639"
   "f111f159a4823f92d55e1cab98aa07d8015b8312be853124c37d0c55745dbe72feb1de80a706dc9b74f19bc1c1699be4"
   "8647beefc69dc10fcca10c246f2ce92daa84744adca9b05cda88f97652513e986dc631a8c82703b0c77f59bff30be0c6"
   "4791a7d55163ca0667292914850ab72738211b2efc6d2c4d130d385354730a65bb0a6a762ec9c281852c7292a1e8bfa2"
   "4b661aa8708b4bc2a3516cc719e892d1240699d685350ef470a06a1016c1a419086c371e4c774827b5bcb034b30c1c39"
   "4aaad84e4fca9c5bf36f2e68ee828f746f63a5781478c8840802c78cfaffbe90eb6c50a4f7a3f9bef27871c6"))

;; Seam: a kilobyte of the code area outside the tier's bump allocation, for
;; fixed routines, or NIL (hosted: none; they are bump-allocated).
(declaim (overridable %n386-fixed-area))
(defun %n386-fixed-area () nil)

;; The SHA routine's BASE, once written.
(defvar *n386-sha*)

(defun %n386-sha-present-p (b)
  (and (= (mem-ref (+ b 40) :u16) #x4853) (= (mem-ref (+ b 42) :u16) #x4132)
       (= (mem-ref (+ b 64) :u16) #xE860)))

(defun %n386-sha-write (b)
  (let* ((h (%n386-sha-hex)) (n (ash (length h) -1)))
    (dotimes (i n)
      (setf (mem-ref (+ b 64 i) :u8)
            (+ (* 16 (digit-char-p (char h (* 2 i)) 16))
               (digit-char-p (char h (+ (* 2 i) 1)) 16))))
    (setf (mem-ref (+ b 40) :u16) #x4853)
    (setf (mem-ref (+ b 42) :u16) #x4132)
    b))

(defun %n386-sha-base ()
  "Where the SHA-256 routine is, written there if need be; NIL when there is
   no code area to put it in."
  (let ((b (and (boundp (quote *n386-sha*)) *n386-sha*)))
    (if (and (integerp b) (%n386-sha-present-p b))
        b
        (let ((nb (or (%n386-fixed-area)
                      (and (%n386-ready)
                           (let ((p (logand (+ *n386-ptr* 15) -16))
                                 (len (+ 64 (ash (length (%n386-sha-hex)) -1))))
                             (when (<= (+ p len) *n386-end*)
                               (setq *n386-ptr* (+ p len))
                               p))))))
          (when nb
            (%n386-sha-write nb)
            (setq *n386-sha* nb))))))

(defun %sha256-blocks (hv buf off nblocks)
  "Compress NBLOCKS 64-octet blocks of BUF (an (unsigned-byte 8) vector) from
   OFF into HV, lib/pea.lisp's state: 16 halves, H0 high, H0 low, H1 high ...
   T, or NIL (nothing done) where the routine has nowhere to go."
  (let ((b (%n386-sha-base)))
    (when b
      (dotimes (i 8)
        (setf (mem-ref (+ b (* 4 i)) :u16) (svref hv (+ (* 2 i) 1)))
        (setf (mem-ref (+ b (* 4 i) 2) :u16) (svref hv (* 2 i))))
      (setf (mem-ref (+ b 36) :u32) nblocks)
      ;; NOTHING MAY CALL OR CONS FROM TAKING THE DATA ADDRESS TO THE CALL:
      ;; i386 collects at a call's prologue, and a collection moves BUF.
      ;; element 0 of a u8 vector: 4 bytes past the 4-byte header, tag 9
      (let ((entry (+ b 64)))
        (setf (mem-ref (+ b 32) :u32) (+ (%val->word buf) -5 off))
        (%jit-call entry))
      (dotimes (i 8)
        (setf (svref hv (* 2 i)) (mem-ref (+ b (* 4 i) 2) :u16))
        (setf (svref hv (+ (* 2 i) 1)) (mem-ref (+ b (* 4 i)) :u16)))
      t)))

;;; ---------------------------------------------------------------------------
;;; Call pads (mvm/jit-pads.lisp)

(defun %pad-tier-ready () (%n386-ready))
(defun %pad-tier-slot (name) (%n386-name-slot name))
(defun %pad-tier-cell (i) (svref *n386-consts* i))
(defun %pad-tier-bytes () 8)
(defun %pad-tier-flush (pad) pad nil)
(declaim (overridable %pad-tier-paged-head))   ; bare: build-cl-repl-common
(defun %pad-tier-paged-head () nil)
(defun %pad-tier-area (n)
  (let ((base (logand (+ *n386-ptr* 15) -16)))
    (when (> (+ base n) *n386-end*) (error "i386 native tier: code area full"))
    (setq *n386-ptr* (+ base n))
    base))

(defun %pad-tier-pristine-p (pad)
  (and (= (mem-ref pad :u16) #x4BA9) (= (mem-ref (+ pad 2) :u8) #x50)         ; test eax,"KP.."
       (= (mem-ref (+ pad 5) :u8) #x8D)))

(defun %pad-tier-note (pad i) (mem-ref (+ pad 3 i) :u8))

(defun %pad-tier-patch (pad to)
  "JMP rel32: first a short jump over the pad, then the displacement's last bytes, then the rest."
  (let ((d (- to pad 5)))
    (setf (mem-ref pad :u16) #x06EB)
    (setf (mem-ref (+ pad 4) :u8) (logand (ash d -24) 255))
    (setf (mem-ref (+ pad 2) :u16) (logand (ash d -8) #xFFFF))
    (setf (mem-ref pad :u16) (logior #xE9 (ash (logand d 255) 8)))))

(defun %pad-tier-thunk (slot krest fixed)
  (let* ((base (logand (+ *n386-ptr* 15) -16))
         (buf (modus.mvm.i386::make-i386-buffer
               :bytes (make-array 512 :element-type '(unsigned-byte 8))
               :labels (make-hash-table)))
         (modus.mvm.i386::*i386-li-const-patches* nil)
         (modus.mvm.i386::*i386-check-eax-invariant* nil)
         (modus.mvm.i386::*i386-eax-invariant-fatal* nil))
    (when (> (+ base 256) *n386-end*) (error "i386 native tier: code area full"))
    (when fixed
      (modus.mvm.i386::i386-translate-insn
       (modus.mvm.i386::make-i386-translate-state :buf buf) +op-set-nargs+ (list fixed) 0))
    (cond (krest
           (modus.mvm.i386::i386-emit-mov-abs-imm buf (%conv-addr #x10000178) slot)
           (modus.mvm.i386::i386-emit-jmp-rel32 buf (%n386-abs-label buf base krest)))
          (t (let ((few (and fixed (<= fixed 2))))
               ;; the image's callers of a fixed function of two arguments or fewer push no
               ;; V2/V3 either (translate-i386, FIXED-ARITY CALLS): a call of our own does
               (%n386-emit-late-call
                buf slot
                (%n386-abs-label buf base (%n386-image-fn-addr "%SIGNAL-UNDEFINED-FUNCTION"))
                (not few))
               (when few (modus.mvm.i386::i386-emit-ret buf)))))
    (modus.mvm.i386::i386-fixup-labels buf)
    (let ((size (modus.mvm.i386::i386-current-pos buf))
          (bytes (modus.mvm.i386::i386-buffer-bytes buf)))
      (dotimes (i size) (setf (mem-ref (+ base i) :u8) (aref bytes i)))
      (setq *n386-ptr* (+ base size)))
    base))
