;;;; jit-68k-hosted.lisp -- the hosted 68k CLI's native tier: run-time code as NATIVE 68k
;;;;
;;;; The i386 / PowerPC / arm32 / RISC-V tiers' design (mvm/jit-ppc-native.lisp) on Linux/68k:
;;;; a function defined at run time -- typed, loaded from source, or installed from a pea --
;;;; goes through translate-68k.lisp's per-instruction emitter (M68K-TRANSLATE-INSN), the code
;;;; that translated the image, baked into it.
;;;;
;;;; The bare Mac keeps mvm/jit-68k.lisp + mvm/jit-68k-native.lisp: threaded code first, a
;;;; module translated as it is defined, and refused while any function it calls is not native.
;;;; For a handful of REPL functions that is right; a library loaded from a pea stayed almost
;;;; wholly interpreted (json-simple: 421 refusals to 267 translations, natrium's SHA-256 no
;;;; faster than with no tier).  Here, as on the other hosted ports:
;;;;   1. A DEFUN IS TRANSLATED AT ITS FIRST CALL (%RUNTIME-DEFUN-HOOK's stubs), (compile 'f)
;;;;      at once, and a closure when it is first called (%RUNTIME-LAMBDA-NATIVE).
;;;;   2. CALLS: this module's functions by BSR, native IMAGE functions by their address, and
;;;;      any other name -- a runtime DEFUN, a generic function, one not defined yet -- through
;;;;      a cell of the constant vector that every definition of the name refreshes.  The cell's
;;;;      object is dispatched, as FUNCALL does it, by ONE routine at the start of the code
;;;;      area (%N68-EMIT-DISPATCH), so a call site is 14 bytes.
;;;;   3. CONSTANTS are slots of the same vector, which the root word +N68-CONST-ROOT+ holds
;;;;      in the low block that every collection scans.
;;;; A looping top-level form runs native too (%NATIVE-THUNK-RUN), as on the Mac.  What cannot
;;;; be translated stays interpreted, the reason in *N68-REFUSED*.

(in-package :modus.mvm)

(defconstant +n68-rt-base+ #x40000000)         ; interp.lisp +mvm-runtime-call-base+
(defconstant +n68-area-addr+ #x08000000
  "The code area: between the image (30 MB from #x10000) and the heap (#x10000000), so an
   address in it is a fixnum on the 30-bit tower.")
(defconstant +n68-area-size+ #x02000000 "32 MB of address space; only pages written are resident.")
(defconstant +n68-const-root+ #x10000FBC
  "The word that holds the constant vector: i386's and PowerPC's, free here too, in the low
   block the collector scans whole.")

;;; THE TIER'S STATE HAS NO INITIAL VALUES, on purpose (see jit-i386-native).
(defvar *n68-off*)
(defvar *n68-ready*)
(defvar *n68-exports*)
(defvar *n68-why*)
(defvar *n68-at*)
(defvar *n68-ptr*)
(defvar *n68-end*)
(defvar *n68-dispatch*)          ; the address of %N68-EMIT-DISPATCH's routine
(defvar *n68-consts*)
(defvar *n68-const-slots*)
(defvar *n68-const-fill*)
(defvar *n68-translated*)
(defvar *n68-refused*)
(defvar *n68-done*)
(defvar *n68-pending*)
(defvar *n68-stubs*)   ; name -> (STUB . BOX), first-call stubs not yet told of native code (%N68-TELL-STUB)
(defvar *n68-name-slots*)
(defvar *n68-bare-names* nil "Bare name -> the qualified names with cells that resolve through it.")
(defvar *n68-forms*)
(defvar *n68-forms-translated*)

(defun %n68-coinit ()
  "The emitter's configuration as this image was translated with it."
  '(:n68-coinit :pending))

;;; ---------------------------------------------------------------------------
;;; The image's facts

(defun %n68-object (w)
  "The Lisp object whose machine word is W (odd: a tagged pointer)."
  (%fixnum-+ (ash (- w 1) -1) (%word->val 1)))

(defun %t68-u32 (a)
  "The big-endian 32-bit word at A as an exact integer (two 16-bit loads)."
  (+ (* 65536 (mem-ref a :u16)) (mem-ref (+ a 2) :u16)))

(defun %n68-scan-exports ()
  "An all-native image's export table: the first \"modusJXL\" after CAR's
   entry, longword by longword (once, when the JIT starts)."
  ;; 16-bit halves: on a 30-bit tower #x6D6F6475 is a bignum, and comparing
  ;; it per longword (%T68-U32) made this scan of ~9 MB a hang on a 68040.
  (let ((a (logand (- (%val->word (function car)) 3) -4)))
    (loop repeat 16000000
          until (and (= (mem-ref a :u16) #x6D6F) (= (mem-ref (+ a 2) :u16) #x6475)
                     (= (mem-ref (+ a 4) :u16) #x734A) (= (mem-ref (+ a 6) :u16) #x584C))
          do (setq a (+ a 4)))
    (unless (and (= (%t68-u32 a) #x6D6F6475) (= (%t68-u32 (+ a 4)) #x734A584C))
      (error "jit-68k-hosted: no export table in the image"))
    a))

(defun %n68-read-exports (a)
  "The export table whose magic is at A, into *N68-EXPORTS*."
  (progn
    (let* ((k (%t68-u32 (+ a 8)))
           (v (make-array k :initial-element nil)))
      (dotimes (i k)
        (let ((hi (mem-ref (+ a 12 (* 4 i)) :u16))
              (lo (mem-ref (+ a 14 (* 4 i)) :u16)))
          (unless (and (= hi #x7FFF) (= lo #xFFFF))
            (setf (aref v i) (+ a (if (>= hi #x8000) (- (* hi 65536) #x100000000) (* hi 65536)) lo)))))
      (setq *n68-exports* v))))

(defun %n68-area ()
  "The code area at +N68-AREA-ADDR+: mmap2(addr, size, RWX, PRIVATE|ANONYMOUS|FIXED_NOREPLACE)."
  (let ((a (syscall6 192 +n68-area-addr+ +n68-area-size+ 7 #x100022 -1 0)))
    (unless (eql a +n68-area-addr+)
      (error "jit-68k-hosted: mmap2 at #x~X failed: ~S" +n68-area-addr+ a)))
  (setq *n68-ptr* +n68-area-addr+ *n68-end* (+ +n68-area-addr+ +n68-area-size+)))

(defun %n68-flush (addr size)
  "Code was just written as data: cacheflush(addr, SCOPE_PAGE, BOTH, len) for a real 68040."
  (syscall6 123 addr 2 3 size 0 0))

(defun %n68-root-set (v)
  "Point the root word at constant vector V: its raw (tagged) word, which the
   collector forwards in place (the low block is scanned whole).  A heap word
   is below 2^29, a fixnum here."
  (let ((a (%conv-addr +n68-const-root+)) (w (%val->word v)))
    ;; in halves: the word need not be a fixnum on a 30-bit tower
    (setf (mem-ref a :u16) (ldb (byte 16 16) w))
    (setf (mem-ref (+ a 2) :u16) (ldb (byte 16 0) w))))

(defun %n68-grow-consts ()
  (let* ((n *n68-const-fill*)
         (new (make-array (* 2 (length *n68-consts*)) :initial-element nil)))
    (dotimes (i n) (setf (svref new i) (svref *n68-consts* i)))
    (setq *n68-consts* new)
    (%n68-root-set new)))

(defun %n68-const-slot (idx)
  "The slot of *N68-CONSTS* holding pool constant IDX (filled on first use)."
  (or (gethash idx *n68-const-slots*)
      (let ((n *n68-const-fill*))
        (when (>= n (length *n68-consts*)) (%n68-grow-consts))
        (setf (svref *n68-consts* n) (%e2-const-ref idx))
        (setq *n68-const-fill* (+ n 1))
        (setf (gethash idx *n68-const-slots*) n))))

(defun %n68-current-fn (name)
  "What a call to NAME reaches now: its function object, or NIL."
  (%mvm-resolve-runtime-fn name))

(defun %n68-cell-fn (name)
  "What NAME's cell holds: its function, or one that signals NAME undefined."
  (or (%n68-current-fn name) (%undefined-call-stub name)))

(defun %n68-name-slot (name)
  "The cell of runtime function NAME, made on first use holding its object now."
  (or (gethash name *n68-name-slots*)
      (let ((n *n68-const-fill*))
        (when (>= n (length *n68-consts*)) (%n68-grow-consts))
        (setf (svref *n68-consts* n) (%n68-cell-fn name))
        (setq *n68-const-fill* (+ n 1))
        ;; PKG::NAME not there under its own key is what bare NAME is (%MVM-RESOLVE-RUNTIME-FN),
        ;; now or later: %N68-REFRESH of NAME finds this cell too
        (let ((bare (and (not (gethash name *symbol-function-table*))
                         (%mvm-runtime-fallback-name name))))
          (when bare
            (setf (gethash bare *n68-bare-names*) (cons name (gethash bare *n68-bare-names*)))))
        (setf (gethash name *n68-name-slots*) n))))

(defun %n68-refresh (names)
  "NAMES were (re)defined: their cells, if any, hold what a call reaches now -- and the
   cells of the qualified names that reach them.  A symbol of a system package (MODUS-INT)
   is defined under its bare name and called as MODUS-INT::NAME."
  (when (and (boundp (quote *n68-name-slots*)) (hash-table-p *n68-name-slots*))
    (dolist (nm names)
      (let ((slot (gethash nm *n68-name-slots*)))
        (when slot (setf (svref *n68-consts* slot) (%n68-cell-fn nm))))
      (dolist (q (gethash nm *n68-bare-names*))
        (setf (svref *n68-consts* (gethash q *n68-name-slots*)) (%n68-cell-fn q))))))

(defun %fn-binding-changed (name)
  "(SETF FDEFINITION) or FMAKUNBOUND of NAME (mvm/cl-eval.lisp): its cell, if any,
   holds what a call reaches now -- as a DEFUN of it refreshes it (%RUNTIME-DEFUN-HOOK)."
  (%n68-refresh (list name)))

(defun %n68-init ()
  (unless *n68-ready*
    (%n68-coinit)
    (unless (integerp *mvm-label-counter*) (setq *mvm-label-counter* 0))
    (%n68-read-exports (%n68-scan-exports))
    (%n68-area)
    (setq *n68-consts* (make-array 256 :initial-element nil)
          *n68-const-slots* (make-hash-table) *n68-const-fill* 0
          *n68-name-slots* (make-hash-table :test (function equal))
          *n68-bare-names* (make-hash-table :test (function equal)))
    (%n68-root-set *n68-consts*)
    (setq *n68-translated* 0 *n68-refused* nil *n68-done* nil *n68-pending* nil
          *n68-stubs* (make-hash-table :test (quote equal))
          *n68-forms* (make-hash-table) *n68-forms-translated* 0 *n68-why* nil *n68-at* nil)
    (%n68-write-dispatch)
    (setq *n68-ready* t))
  t)

;;; ---------------------------------------------------------------------------
;;; Translation

(defun %n68-abs-label (buf base addr)
  "A label at absolute ADDR, for a buffer that will be written at BASE."
  (let ((l (mvm-make-label)))
    (setf (gethash l (m68k-buffer-labels buf)) (- addr base))
    l))

(defun %n68-image-fn-addr (name)
  "The entry address of image (or native runtime) function NAME, or NIL."
  (let* ((fn (%mvm-resolve-runtime-fn name))
         (w (and fn (%val->word fn))))
    (and w (= (logand w 15) 3) (- w 3))))

(defconstant +n68-window+ 6 "How many instructions M68K-INSN-AT looks through.")

(defun %n68-resolve (operand rt fn-table entries)
  "What call operand OPERAND names: (:LOCAL . label) for an entry of this module, (:ABS .
   address) for a native image function, (:LATE . slot) for a late-bound runtime name, or NIL
   (*N68-WHY*)."
  (if (>= operand +n68-rt-base+)
      (let* ((name (gethash operand rt))
             (a (and name (%n68-image-fn-addr name))))
        (cond ((null name) (setq *n68-why* (list :no-name operand)) nil)
              ;; an IMAGE function: a direct call (the code area holds runtime functions,
              ;; which are late-bound so a redefinition is seen)
              ((and a (< a +n68-area-addr+)
                    ;; ... but one that takes methods is late-bound too: a DEFMETHOD replaces it
                    (not (modus.runtime::%cl-generic-name-string-p name)))
               (cons :abs (- a (%pad-size))))                          ; its call pad
              (t (cons :late (%n68-name-slot name)))))
      (let* ((pc (if (< operand (length fn-table)) (aref fn-table operand) operand))
             (l (gethash pc entries)) (a (and (null l) (%jit-placed pc))))
        (cond (l (cons :local l))
              (a (cons :abs a))
              (t (setq *n68-why* (list :no-callee operand)) nil)))))

(defun %n68-emit-load-slot (buf slot)
  "D0 = the object in slot SLOT of the constant vector the root word holds.  A0."
  (let* ((root (conv-real +n68-const-root+)) (d (m68k-a5-disp root))
         (off (- (* 4 (+ slot 1)) +tag-object+)))
    (if d
        (m68k-emit-move-disp-an buf +68k-a5+ d +68k-a0+)
        (progn (m68k-emit-word buf #x2079) (m68k-emit-long buf root)))    ; MOVEA.L root.L,A0
    (if (< off 32768)
        (m68k-emit-move-disp-dn buf +68k-a0+ off +68k-d0+)
        (progn (m68k-emit-word buf #xD1FC) (m68k-emit-long buf off)       ; ADDA.L #off,A0
               (m68k-emit-move-an-ind-dn buf +68k-a0+ +68k-d0+)))))

(defun %n68-emit-dispatch (buf undefined)
  "The one routine every late call reaches, by JSR, the cell's object in D0: as FUNCALL
   dispatches it.  A function -> its code; NIL -> UNDEFINED-FUNCTION (absolute UNDEFINED, nargs
   0); a closure (an object of subtag +SUBTAG-CLOSURE+) -> its environment into the CENV slot
   and its code.  It jumps, so the callee returns to the call site.  D0/D1/A0/A1 only: the
   arguments are untouched."
  (let ((other (mvm-make-label)) (code (mvm-make-label)) (nil-l (mvm-make-label)))
    (m68k-emit-subq buf +68k-d0+ +tag-function+)
    (m68k-emit-move-dn-an buf +68k-d0+ +68k-a0+)
    (m68k-emit-andi buf +68k-d0+ 15)
    (m68k-emit-bne buf other)
    (m68k-emit-jmp-an-ind buf +68k-a0+)
    (m68k-emit-label buf other)
    (m68k-emit-lea-disp buf +68k-a0+ +tag-function+ +68k-a0+)
    (m68k-emit-cmpa-an buf +68k-a4+ +68k-a0+)
    (m68k-emit-beq buf nil-l)
    (m68k-emit-move-an-dn buf +68k-a0+ +68k-d0+)
    (m68k-emit-andi buf +68k-d0+ (- (m68k-granule) 1))
    (m68k-emit-cmpi buf +68k-d0+ +tag-object+)
    (m68k-emit-bne buf code)
    (m68k-emit-move-byte-disp-dn buf +68k-a0+ (- 3 +tag-object+) +68k-d0+)  ; the header's low byte
    (m68k-emit-cmpi-byte buf +68k-d0+ +subtag-closure+)
    (m68k-emit-bne buf code)
    (m68k-emit-move-disp-dn buf +68k-a0+ (- 8 +tag-object+) +68k-d1+)       ; slot 1: env
    (m68k-emit-store-abs buf +68k-d1+ (m68k-cenv-addr))
    (m68k-emit-move-disp-an buf +68k-a0+ (- 4 +tag-object+) +68k-a0+)       ; slot 0: fn
    (m68k-emit-label buf code)
    (m68k-emit-move-an-dn buf +68k-a0+ +68k-d0+)
    (m68k-emit-andi buf +68k-d0+ #xFFFFFFFC)
    (m68k-emit-move-dn-an buf +68k-d0+ +68k-a0+)
    (m68k-emit-jmp-an-ind buf +68k-a0+)
    (m68k-emit-label buf nil-l)
    (m68k-translate-insn buf +op-set-nargs+ (list 0) 0 (make-hash-table) nil)
    (m68k-emit-word buf #x4EF9) (m68k-emit-long buf undefined)))            ; JMP undefined.L

(defun %n68-emit-late-call (buf slot)
  "CALL through cell SLOT."
  (%n68-emit-load-slot buf slot)
  (m68k-emit-word buf #x4EB9) (m68k-emit-long buf *n68-dispatch*))          ; JSR dispatch.L

(defun %n68-emit-zero-divide-check (buf vb)
  "In front of :DIV and :MOD: a zero divisor VB goes to %TRUNCATE2-GENERIC, which signals
   DIVISION-BY-ZERO and does not return.  DIVS.L by zero is an exception, and hosted 68k has
   no handler for it.  Compiled code tests for itself since d05fb7c1; a layer written before
   that relies on the instruction."
  (let ((ok (mvm-make-label)))
    (m68k-load-vreg buf +68k-d0+ vb)
    (m68k-emit-tst buf +68k-d0+)
    (m68k-emit-bne buf ok)
    (m68k-emit-moveq buf +68k-d2+ 0)                                        ; V0, V1: 0 / 0
    (m68k-emit-moveq buf +68k-d3+ 0)
    (m68k-translate-insn buf +op-set-nargs+ (list 2) 0 (make-hash-table) nil)
    (m68k-emit-word buf #x4EB9)
    (m68k-emit-long buf (%n68-image-fn-addr "%TRUNCATE2-GENERIC"))
    (m68k-emit-label buf ok)))

(defun %n68-emit-call-op (buf op operands new-pc c one base)
  "OP (CALL / TAILCALL / FN-ADDR) with its callee resolved to C (%N68-RESOLVE).  ONE: a scratch
   table, a call operand -> its label, for the emitter's own arm."
  (let ((operand (if (= op +op-fn-addr+) (second operands) (first operands))))
    (cond
      ((and c (eq (car c) :late))
       (cond ((= op +op-fn-addr+)
              (%n68-emit-load-slot buf (cdr c))
              (m68k-store-vreg buf (first operands) +68k-d0+))
             (t (%n68-emit-late-call buf (cdr c))
                ;; no tail call through a cell: a call, then the epilogue
                (when (= op +op-tailcall+) (m68k-emit-epilogue buf)))))
      (t (clrhash one)
         (when c                                 ; none: FN-ADDR's undefined-name sentinel
           (setf (gethash operand one)
                 (if (eq (car c) :local) (cdr c) (%n68-abs-label buf base (cdr c)))))
         (m68k-translate-insn buf op operands new-pc one nil)))))

(defun %n68-emit-module (buf base bc fns fn-table rt)
  "Emit FNS' code into BUF, written at BASE: an alist (NAME . POSITION), or NIL (*N68-WHY*)."
  (let ((label-map (make-hash-table)) (entries (make-hash-table)) (calls (make-hash-table))
        (one (make-hash-table)) (out nil) (bad nil))
    (dolist (f fns)
      (let ((start (second f)))
        (setf (gethash start label-map) (mvm-make-label)
              (gethash start entries) (gethash start label-map))))
    (dolist (f fns)
      (let* ((start (second f)) (end (+ start (third f))))
        (map-branch-targets (lambda (target)
                              (unless (gethash target label-map)
                                (setf (gethash target label-map) (mvm-make-label))))
                            bc start end)
        ;; every call operand, resolved once
        (dolist (o (nreverse (bytecode-call-operands bc start end)))
          (unless (or bad (nth-value 1 (gethash o calls)))
            (let ((r (%n68-resolve o rt fn-table entries)))
              (if r (setf (gethash o calls) r) (setq bad t)))))))
    (unless bad
      (let ((*68k-label-map* label-map) (*68k-bytecode* bc))
        (dolist (f fns)
          ;; 16-aligned entries: FN-ADDR ORs in tag 3
          (m68k-word-align buf)
          (loop while (/= 0 (mod (m68k-buffer-position buf) 16)) do (m68k-emit-nop buf))
          (when *68k-branch-distances*           ; pass 1: the planner's margins
            (push (m68k-buffer-position buf) *68k-fn-entry-positions*))
          (push (cons (first f) (m68k-buffer-position buf)) out)
          ;; TAIL: the N instructions from the one to translate on, each (PC OPCODE OPERANDS
          ;; NEXT-PC), as many as the emitter looks ahead.  Each is decoded once, but the
          ;; function is not kept decoded: that took ten times its size.
          (let* ((at (second f)) (end (+ at (third f))) (tail nil) (last nil) (n 0))
           (loop
            (loop while (and (< n +n68-window+) (< at end))
                  do (multiple-value-bind (op operands next) (decode-instruction-mv bc at)
                       (let ((new (list (list at op operands next))))
                         (if tail (setf (cdr last) new) (setq tail new))
                         (setq last new at next n (+ n 1)))))
            (unless tail (return))
            (let ((i (car tail)))
              (setq *68k-insn-tail* tail tail (cdr tail) n (- n 1))
              ;; an instruction an arm already consumed (M68K-RANGE-GUARD-AT fuses
              ;; SHL/SAR/CMP/BNE, and sets *68K-SKIP-TO* past the BNE)
              (unless (and *68k-skip-to* (< (first i) *68k-skip-to*))
                (setq *68k-skip-to* nil)
                (let* ((pc (first i)) (op (second i)) (operands (third i)) (new-pc (fourth i))
                       (l (gethash pc label-map)))
                  (setq *n68-at* (list pc op operands))
                  (when l (m68k-emit-label buf l))
                  (cond
                    ((or (= op +op-call+) (= op +op-tailcall+) (= op +op-fn-addr+))
                     (let ((c (gethash (if (= op +op-fn-addr+) (second operands) (first operands))
                                       calls)))
                       ;; #'NAME of an image function: NAME's cell, so a redefinition is seen
                       (when (and (= op +op-fn-addr+) (eq (car c) :abs)
                                  (>= (second operands) +n68-rt-base+))
                         (setq c (cons :late (%n68-name-slot (gethash (second operands) rt)))))
                       (%n68-emit-call-op buf op operands new-pc c one base)))
                    ((= op +op-li-const+)
                     (%n68-emit-load-slot buf (%n68-const-slot (second operands)))
                     (m68k-store-vreg buf (first operands) +68k-d0+))
                    (t (when (or (= op +op-div+) (= op +op-mod+))
                         (%n68-emit-zero-divide-check buf (third operands)))
                       (m68k-translate-insn buf op operands new-pc label-map nil)))))))))))
    (if bad nil (nreverse out))))

(defun %n68-emit-pass (bc fns fn-table rt base)
  "One emission of the module into a fresh buffer: (VALUES BUF ENTRIES), ENTRIES
   NIL when a call does not resolve.  The image's routines are labels at their
   absolute addresses, for a buffer written at BASE."
  (let* ((buf (make-m68k-buffer :words (make-array 1024) :labels (make-hash-table)))
         (x *n68-exports*))
    (flet ((ex (i) (let ((a (and (< i (length x)) (aref x i))))
                     (and a (%n68-abs-label buf base a)))))
      (let ((*68k-gc-label* (ex 0)) (*68k-barrier-label* (ex 1)) (*68k-cons-label* (ex 2))
            (*68k-subtag-label* (ex 3)) (*68k-car-label* (ex 4)) (*68k-cdr-label* (ex 5))
            (*68k-array-len-label* (ex 6)) (*68k-alloc-obj-label* (ex 7))
            (*68k-mul32-label* (ex 8)) (*68k-mulu64-label* (ex 9)) (*68k-divs32-label* (ex 10))
            (*68k-mac-console-label* (ex 11)) (*68k-mac-getc-label* (ex 12))
            (*68k-mac-service-label* (ex 13)) (*68k-thread-next-label* (ex 14))
            (*68k-barrier-a0-label* (ex 15))
            ;; the handler stack's out-of-line half: a push past the fixed
            ;; frames, a pop of an extension frame (older images: NIL)
            (*68k-hpush-label* (ex 16)) (*68k-hext-addr-label* (ex 17))
            (*68k-exhausted-label* (ex 18)))
        (let ((entries (unwind-protect (%n68-emit-module buf base bc fns fn-table rt)
                         (setq *68k-insn-tail* nil))))
          (when entries (m68k-fixup-labels buf))
          (values buf entries))))))

(defun %n68-translate-module (m with-thunk)
  "Module M (*JIT-MODULE-REGISTRY*'s (bc entry ft-list fn-table rt-table ...))
   as native 68k in the code area: an alist (NAME . FUNCTION-OBJECT), or NIL
   (*N68-WHY*).  Nothing is written unless everything resolves.

   ONE PASS, each branch sized as it is emitted (*68K-BRANCH-ONEPASS*: backward
   as short as its distance allows, forward a word); if a word displacement
   overflows, TWO PASSES, as translate-mvm-to-68k relaxes the image's branches:
   the first with every branch long records where each went, M68K-RELAX-PLAN
   sizes them, the second emits each as short as it can be.  (Every branch long
   on the 68000 is a 6-byte JMP abs.L, a Bcc.S over it for a conditional.)
   Profiled on MAME's Quadra 950, the second pass was half of translating a
   DEFUN, a sixth of the whole."
  (%n68-init)
  (setq *n68-why* nil)
  (let* ((bc (first m)) (ft-list (third m)) (fn-table (fourth m)) (rt (fifth m))
         (fns (sort (if with-thunk
                        (copy-list ft-list)
                        (remove "%MVM-EVAL-THUNK" (copy-list ft-list) :key (function car)
                                :test (function string=)))
                    (function <) :key (function second)))
         (base (logand (+ *n68-ptr* 15) -16))
         (buf nil) (entries nil) (plan nil))
    ;; *68K-THREADED* stays the IMAGE's: native code in a threaded image builds
    ;; the image's 8-word handler frames (with the token pointer), as its hot
    ;; native functions do.  No function is cold here (*68K-COLD-FNS* NIL).
    (let ((*68k-native-p* t) (*68k-cold-fns* nil) (*68k-profile* nil)
          (*68k-paged* nil) (*68k-skip-to* nil)
          (*68k-li-const-patches* nil) (*68k-unimpl-opcodes* nil)
          (*68k-cold-enter-label* nil) (*68k-reload-label* nil) (*68k-stream-table-label* nil)
          (*68k-stream-section-label* nil) (*68k-stream-home-label* nil)
          (*68k-stream-end-label* nil))
      (let ((patches nil) (one-failed nil))
        ;; ONE PASS (docs/68k-threaded-jit.md, plan 1C): branches sized as they
        ;; are emitted (translate-68k *68K-BRANCH-ONEPASS*).  A word displacement
        ;; that overflows signals; then the two passes below.
        (let ((*68k-branch-plan* nil) (*68k-branch-onepass* t) (*68k-branch-ordinal* 0)
              (*68k-branch-distances* nil) (*68k-fn-entry-positions* nil)
              (*68k-abs-patches* nil) (*68k-unimpl-opcodes* nil))
          (multiple-value-setq (buf entries)
            (handler-case (%n68-emit-pass bc fns fn-table rt base)
              (error (c) c (setq one-failed t) (values nil nil))))
          (when entries
            (setq patches *68k-abs-patches*)
            (when *68k-unimpl-opcodes*
              (setq *n68-why* (list :unimplemented *68k-unimpl-opcodes*) entries nil))))
        (when one-failed
          ;; pass 1: every branch long, distances recorded
          (let ((*68k-branch-plan* nil) (*68k-branch-ordinal* 0)
                (*68k-branch-distances* (make-hash-table)) (*68k-fn-entry-positions* nil)
                (*68k-abs-patches* nil))
            (multiple-value-setq (buf entries) (%n68-emit-pass bc fns fn-table rt base))
            (when entries (setq plan (m68k-relax-plan *68k-branch-ordinal*))))
          ;; pass 2: each branch as short as pass 1 says it can be
          (when entries
            (let ((*68k-branch-plan* plan) (*68k-branch-ordinal* 0)
                  (*68k-branch-distances* nil) (*68k-fn-entry-positions* nil)
                  (*68k-abs-patches* nil) (*68k-unimpl-opcodes* nil))
              (multiple-value-setq (buf entries) (%n68-emit-pass bc fns fn-table rt base))
              (setq patches *68k-abs-patches*)
              (when (and entries *68k-unimpl-opcodes*)
                (setq *n68-why* (list :unimplemented *68k-unimpl-opcodes*) entries nil)))))
        (when entries
          (let* ((nw (m68k-buffer-word-count buf)) (size (* 2 nw)) (w (m68k-buffer-words buf)))
            (if (> (+ base size) *n68-end*)
                (setq *n68-why* :area-full entries nil)
                (progn
                  (dotimes (i nw) (setf (mem-ref (+ base (* 2 i)) :u16) (aref w i)))
                  ;; 68000 absolute addresses: base + the target's position
                  (dolist (p patches)
                    (let ((a (+ base (cdr p))) (at (+ base (car p))))
                      (setf (mem-ref at :u16) (logand (ash a -16) #xFFFF))
                      (setf (mem-ref (+ at 2) :u16) (logand a #xFFFF))))
                  (setq *n68-ptr* (+ base size))
                  (%n68-flush base size)))))))
      (mapcar (lambda (e) (cons (car e) (%n68-object (+ base (cdr e) 3)))) entries)))

(defun %n68-translate (m &optional with-thunk)
  "%N68-TRANSLATE-MODULE, and nothing else translated meanwhile (%JIT-NESTED-P)."
  (%while-translating (fifth m)
    (%translate-in-parts m with-thunk (function %n68-translate-module))))

(defun %n68-write-dispatch ()
  "Write %N68-EMIT-DISPATCH's routine at the start of the code area."
  (let ((buf (make-m68k-buffer :words (make-array 1024) :labels (make-hash-table)))
        (base *n68-ptr*) (undefined (%n68-image-fn-addr "%SIGNAL-UNDEFINED-FUNCTION")))
    (unless undefined (error "jit-68k-hosted: no undefined-function signaller"))
    (let ((*68k-branch-plan* nil) (*68k-branch-onepass* t) (*68k-branch-ordinal* 0)
          (*68k-branch-distances* nil) (*68k-fn-entry-positions* nil) (*68k-abs-patches* nil)
          (*68k-native-p* t) (*68k-skip-to* nil) (*68k-insn-tail* nil) (*68k-unimpl-opcodes* nil))
      (%n68-emit-dispatch buf undefined)
      (m68k-fixup-labels buf))
    (let ((nw (m68k-buffer-word-count buf)) (w (m68k-buffer-words buf)))
      (dotimes (i nw) (setf (mem-ref (+ base (* 2 i)) :u16) (aref w i)))
      (%n68-flush base (* 2 nw))
      (setq *n68-dispatch* base *n68-ptr* (+ base (* 2 nw))))))

;;; ---------------------------------------------------------------------------
;;; Publishing, and the seams (jit-ppc-native.lisp's, with its names)

(defun %runtime-has-fpd-p ()
  "The compiler's: may runtime-compiled code use the unboxed float ops?  No: translate-68k has
   no FP-register class, and a module with one of its ops would stay interpreted."
  nil)

(defun %n68-install (nm fn)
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

(defun %n68-done-p (bc)
  (and (member bc *n68-done* :test (function eq)) t))

(defun %n68-on-defun (names)
  "Translate the module mvm-eval just installed for NAMES and publish its
   DEFUNs; on any failure they stay interpreted.  T when translated.  A success
   retries the modules that were waiting for a callee, until none resolves."
  (when (%n68-on-defun-1 names)
    (loop
      (let ((waiting *n68-pending*) (progress nil))
        (setq *n68-pending* nil)
        (dolist (w waiting)
          (when (%n68-on-defun-1 w) (setq progress t)))
        (unless progress (return))))
    t))

(defun %n68-tell-stub (nm fn)
  "NM's module has native code FN: its first-call stub, which others may hold (#'NM
   taken before the first call, a generic function's adopted default method), goes on
   to it.  T when FN is to be NM's definition too: not once NM was redefined."
  (let ((e (gethash nm *n68-stubs*)))
    (if (null e)
        t
        (progn (%stub-native (cdr e) fn)
               (remhash nm *n68-stubs*)
               (eq (%n68-current-fn nm) (car e))))))

(defun %n68-on-defun-1 (names)
  (let ((m (and names *jit-module-registry* (gethash (car names) *jit-module-registry*))))
    (when (and m (not (%n68-done-p (first m))) (not (%jit-nested-p)))
      (let ((fns (handler-case (%n68-translate m)
                   (error (c) (setq *n68-why* (list :error (princ-to-string c) :at *n68-at*))
                     nil))))
        (if fns
            (progn
              (setq *n68-translated* (+ *n68-translated* 1))
              (dolist (f fns)
                (when (and (member (car f) names :test (function string=))
                           (%n68-tell-stub (car f) (cdr f)))
                  (%n68-install (car f) (cdr f))))
              (%n68-refresh names)
              (unless (%jit-module-native m)
                (setq *n68-done* (cons (first m) *n68-done*)))
              t)
            (progn
              (setq *n68-refused* (cons (cons (car names) *n68-why*) *n68-refused*))
              (if (and (consp *n68-why*) (member (car *n68-why*) '(:not-native :no-callee)))
                  (setq *n68-pending* (cons names *n68-pending*))
                  (setq *n68-done* (cons (first m) *n68-done*)))
              nil))))))

(defun %n68-ready ()
  "Is the native tier ready?  Readies it if not; one that cannot start turns
   itself off (*N68-OFF*, *N68-WHY*)."
  (unless (and (boundp (quote *n68-ready*)) *n68-ready*)
    (handler-case (%n68-init)
      (error (c) (setq *n68-off* t *n68-why* (list :init (princ-to-string c))))))
  (and (boundp (quote *n68-ready*)) *n68-ready* t))

(defun %n68-first-call-stub (nm names orig)
  "What NM is until it is first called: a stub that translates NM's module (all of
   NAMES), then forwards -- to NM's native code, or to ORIG, the interpreter
   trampoline, put back when the module will not translate.

   A caller that kept the stub object goes on through it, so it must learn of
   native code made without it (while idle, by COMPILE, by another name of the
   module): %N68-TELL-STUB sets BOX.  It used to look at NM's definition, find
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
              (when (eq (gethash nm *n68-stubs*) entry) (%n68-on-defun names))
              (unless (car box)
                ;; refused, waiting for a callee, or a newer DEFUN's name now.  Waiting,
                ;; ENTRY stays: its code comes later, and ORIG is what it replaces.
                (when (eq (%n68-current-fn nm) (car entry))
                  (%n68-install nm (cadr box)) (%n68-refresh (list nm)))
                (setf (car entry) (cadr box) (car box) (cadr box))))
            (apply (%stub-target box) args)))
    (puthash nm *n68-stubs* entry)
    (car entry)))

(defun %runtime-defun-hook (names)
  "mvm-eval's hook (overridden here, last DEFUN wins): a runtime DEFUN is
   translated at its FIRST CALL; each name gets %N68-FIRST-CALL-STUB in place
   of its trampoline.  (compile 'f) translates at once (%JIT-EAGER-ALL)."
  (when (and names (not (and (boundp (quote *n68-off*)) *n68-off*))
             (%n68-ready))
    (let ((m (and *jit-module-registry* (gethash (car names) *jit-module-registry*))))
      (when (and m (not (%n68-done-p (first m))))
        (dolist (nm names)
          (let ((orig (%n68-current-fn nm)))
            (when orig
              (%n68-install nm (%n68-first-call-stub nm names orig)))))))
    (%n68-refresh names)))

(defun %runtime-form-native (bc entry ft-list fn-table rt-table lam-offsets)
  "mvm-eval's form seam (overridden here): a top-level form whose module builds
   closures is translated with its thunk; its thunk, or NIL to interpret it."
  (when (and (not (and (boundp (quote *n68-off*)) *n68-off*)) (%n68-ready)
             (not (%n68-done-p bc)))
    (or (and (%jit-first-call-p)
             (%form-lazy-thunk bc entry ft-list fn-table rt-table lam-offsets))
        (gethash bc *n68-forms*)
        (%n68-form-native bc entry ft-list fn-table rt-table lam-offsets))))

(defun %n68-form-native (bc entry ft-list fn-table rt-table lam-offsets)
  (unless (%jit-nested-p)
    (let* ((m (list bc entry ft-list fn-table rt-table lam-offsets nil nil))
           (fns (handler-case (%n68-translate m t)
                  (error (c) (setq *n68-why* (list :error (princ-to-string c) :at *n68-at*))
                    nil)))
           (th (cdr (assoc "%MVM-EVAL-THUNK" fns :test (function string=)))))
      (if th
          (progn (setq *n68-forms-translated* (+ *n68-forms-translated* 1))
                 (setf (gethash bc *n68-forms*) th))
          (progn (setq *n68-refused* (cons (cons :form *n68-why*) *n68-refused*)
                       *n68-done* (cons bc *n68-done*))
                 nil)))))

(defun %jit-first-call-p ()
  "mvm-eval's seam (overridden here): yes, %RUNTIME-DEFUN-HOOK's stubs.  On a hosted image
   only: a bare board's core is saved after its libraries load, better translated."
  (and *68k-linux-mode* (not (and (boundp (quote *n68-off*)) *n68-off*)) (%n68-ready)))

(defun %runtime-lambda-native (cell offset)
  "The seam of %LAZY-LAMBDA (overridden here)."
  (unless (or (svref cell 1) (%jit-nested-p))
    (let ((fns (handler-case (%n68-translate (svref cell 0) nil)
                 (error (c) (setq *n68-why* (list :error (princ-to-string c) :at *n68-at*))
                   nil))))
      (if fns
          (setq *n68-forms-translated* (+ *n68-forms-translated* 1))
          (setq *n68-refused* (cons (cons :lambda *n68-why*) *n68-refused*)))
      (%lazy-form-fn cell offset fns)))
  (%lazy-form-known cell offset))

(defun %jit-eager-all (&optional name)
  "COMPILE's seam: (compile 'F) translates F's module now, or with no NAME every
   module not yet tried.  The number translated."
  (let ((n 0))
    (when (and (not (and (boundp (quote *n68-off*)) *n68-off*)) (%n68-ready)
               *jit-module-registry*)
      (if name
          (let* ((key (%jit-registry-key name)) (m (gethash key *jit-module-registry*)))
            (when (and m (not (%n68-done-p (first m))))
              (let ((names nil))
                (maphash (lambda (k v) (when (eq v m) (setq names (cons k names))))
                         *jit-module-registry*)
                (when (%n68-on-defun (cons key (remove key names :test (function string=))))
                  (setq n 1)))))
          (let ((todo nil))
            (maphash (lambda (k v)
                       (unless (%n68-done-p (first v))
                         (let ((e (assoc (first v) todo :test (function eq))))
                           (if e (rplacd e (cons k (cdr e)))
                               (setq todo (cons (list (first v) k) todo))))))
                     *jit-module-registry*)
            (dolist (e todo)
              (when (%n68-on-defun (cdr e)) (setq n (+ n 1)))))))
    n))

;;; A toplevel form that loops (%NATIVE-THUNK-RUN, mvm/mvm-eval.lisp).
(defun %native-scratch-mark ()
  (when (and (not (and (boundp (quote *n68-off*)) *n68-off*)) (%n68-ready))
    (cons *n68-ptr* *n68-const-fill*)))

(defun %native-scratch-translate (m)
  (handler-case (%n68-translate m t)
    (error (c) (setq *n68-why* (list :error (princ-to-string c) :at *n68-at*)) nil)))

(defun %native-scratch-release (mark)
  (setq *n68-ptr* (car mark))
  (%drop-native-consts *n68-const-slots* *n68-consts* (cdr mark)))

;;; ---------------------------------------------------------------------------
;;; Call pads (mvm/jit-pads.lisp)

(defun %pad-tier-ready () (%n68-ready))
(defun %pad-tier-slot (name) (%n68-name-slot name))
(defun %pad-tier-cell (i) (svref *n68-consts* i))
(defun %pad-tier-bytes () 8)
(defun %pad-tier-flush (pad) (%n68-flush pad 8))
(defun %pad-tier-paged-head () nil)
(defun %pad-tier-area (n) (declare (ignore n)) nil)

(defun %pad-tier-pristine-p (pad)
  (and (= (mem-ref pad :u16) #x6006) (= (mem-ref (+ pad 2) :u16) #x4B50)))    ; bra.s .+8

(defun %pad-tier-note (pad i) (mem-ref (+ pad 4 i) :u8))

(defun %pad-tier-patch (pad to)
  "JMP to.L: the address first, which the pad's BRA still skips."
  (setf (mem-ref (+ pad 2) :u16) (ash to -16))
  (setf (mem-ref (+ pad 4) :u16) (logand to #xFFFF))
  (%n68-flush pad 8)
  (setf (mem-ref pad :u16) #x4EF9)
  (%n68-flush pad 8))

(defun %pad-tier-thunk (slot krest fixed)
  (let ((base (logand (+ *n68-ptr* 15) -16))
        (buf (make-m68k-buffer :words (make-array 256) :labels (make-hash-table))))
    (when (> (+ base 256) *n68-end*) (error "68k native tier: code area full"))
    (let ((*68k-branch-plan* nil) (*68k-branch-onepass* t) (*68k-branch-ordinal* 0)
          (*68k-branch-distances* nil) (*68k-fn-entry-positions* nil) (*68k-abs-patches* nil)
          (*68k-native-p* t) (*68k-skip-to* nil) (*68k-insn-tail* nil) (*68k-unimpl-opcodes* nil))
      (when fixed (m68k-translate-insn buf +op-set-nargs+ (list fixed) 0 (make-hash-table) nil))
      (cond (krest
             (m68k-emit-move-imm-dn buf slot +68k-d0+)
             (m68k-emit-store-abs buf +68k-d0+ (%conv-addr #x10000178)))
            (t (%n68-emit-load-slot buf slot)))
      (m68k-emit-word buf #x4EF9) (m68k-emit-long buf (or krest *n68-dispatch*))   ; JMP abs.L
      (m68k-fixup-labels buf))
    (let ((nw (m68k-buffer-word-count buf)) (w (m68k-buffer-words buf)))
      (dotimes (i nw) (setf (mem-ref (+ base (* 2 i)) :u16) (aref w i)))
      (%n68-flush base (* 2 nw))
      (setq *n68-ptr* (+ base (* 2 nw))))
    base))
