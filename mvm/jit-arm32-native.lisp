;;;; jit-arm32-native.lisp -- REPL code as NATIVE arm32, by the image's own emitter
;;;;
;;;; The PowerPC native tier's design (mvm/jit-ppc-native.lisp, itself i386's and the
;;;; 68k's) on 32-bit ARM: a function defined at run time goes through
;;;; translate-arm32.lisp's per-instruction translator (ARM32-TRANSLATE-INSN) -- the same
;;;; code that translated the image, baked into it (MODUS_ARM32_JIT=1) -- into a code
;;;; area, instead of staying MVM bytecode for the interpreter.  Without it everything
;;;; loaded at run time (glass, scribe: a window manager and its fonts) is interpreted.
;;;;
;;;; What differs from translating the image:
;;;;   1. WHERE THINGS ARE.  The buffer's final address (BASE) is known before emission,
;;;;      so a routine outside it -- the collector, the handler-frame helpers, the
;;;;      software divide, the shared CONS / OBJ-SUBTAG / ARRAY-LEN routines -- is a label
;;;;      at (ADDRESS - BASE)/4, found through the export table the AOT translator writes
;;;;      in front of %NARM-EXPORT-TABLE.  The code area (+ARM32-NATIVE-AREA-ADDR+) is
;;;;      within a BL's +-32 MB of the whole image, so an image function is a BL too.
;;;;   2. CALL OPERANDS name a function-table index, a bytecode offset, or a runtime name
;;;;      (+NARM-RT-BASE+ + n).  This module's functions and native IMAGE functions are
;;;;      reached through the translator's own CALL / TAILCALL / FN-ADDR arms: each gets a
;;;;      fresh NEGATIVE key in the label map, which no bytecode offset or table index can
;;;;      be.  Any other runtime name -- a runtime DEFUN, a generic function, a name not
;;;;      defined yet -- is LATE-BOUND, through a cell of the constant vector that every
;;;;      DEFUN of the name refreshes, dispatched as FUNCALL is (a closure sets the closure
;;;;      environment; NIL signals UNDEFINED-FUNCTION).
;;;;   3. CONSTANTS are heap objects the collector moves, so LI-CONST loads its object
;;;;      from the vector the root word +ARM32-NATIVE-CONST-ROOT+ holds (inside the low
;;;;      block, which every collection scans).
;;;;   4. THE STUBS a translation makes for itself (genarith, the per-register CONS and
;;;;      reg routines, constant stores) follow each module's functions.
;;;; The emitter's configuration is the image's own, carried in by %NARM-COINIT, whose
;;;; body the build writes (translate-arm32 ARM32-NATIVE-COINIT-TEXT).
;;;;
;;;; A DEFUN is translated at its first call (%RUNTIME-DEFUN-HOOK installs a stub),
;;;; (compile 'f) at once (%JIT-EAGER-ALL), and a top-level form that builds closures as
;;;; it runs (%RUNTIME-FORM-NATIVE).  Anything this cannot do leaves the module
;;;; interpreted, with the reason in *NARM-REFUSED*.

(in-package :modus.mvm)

(defconstant +narm-rt-base+ #x40000000)        ; interp.lisp +mvm-runtime-call-base+

;;; THE TIER'S STATE HAS NO INITIAL VALUES, on purpose (see jit-i386-native).
(defvar *narm-off*)
(defvar *narm-shared-stubs* nil
  "An EQUAL hash table, KEY -> the absolute address of a shared stub some earlier module
   wrote into the code area: (:STORE ADDR VALUE) a SET-NARGS/SET-MV-COUNT store, (:CONS
   CAR CDR) a CONS entry, (:ROUTINE . KEY) a register routine.  The area only grows, so
   a stub once written serves every later module; each module wrote its own before
   (~3,800 copies of the nargs store alone in the Palm signer image).")

(defvar *narm-cold-names* nil "The cold name pages (a u8 vector in the cold span), or NIL.")
(defvar *narm-cold-names-index* nil "Each page's first hash, 4 bytes little-endian (cold span).")
(defvar *narm-cold-names-memo* nil)
(defvar *narm-cold-names-on* t
  "Does %JIT-PAGE-OUT-BYTECODE move *SYM-NAME-TABLE*'s names to the cold span too?")
(defvar *narm-cold-fns* nil "The cold function pages (a u8 vector in the cold span), or NIL.")
(defvar *narm-cold-fns-index* nil)
(defvar *narm-cold-fns-misses* nil)
(defvar *narm-cold-fns-on* t
  "Does %JIT-PAGE-OUT-BYTECODE move the image's function-table entries to the cold span too?")
(defvar *narm-ready*)
(defvar *narm-exports*)
(defvar *narm-why*)
(defvar *narm-at*)
(defvar *narm-ptr*)
(defvar *narm-end*)
(defvar *narm-consts*)
(defvar *narm-const-slots*)
(defvar *narm-const-fill*)
(defvar *narm-bare-names* nil "Bare name -> the qualified names with cells that resolve through it.")
(defvar *narm-translated*)
(defvar *narm-refused*)
(defvar *narm-done*)
(defvar *narm-pending*)
(defvar *narm-stubs*)   ; name -> (STUB . BOX), first-call stubs not yet told of native code (%NARM-TELL-STUB)
(defvar *narm-name-slots*)
(defvar *narm-forms*)
(defvar *narm-forms-translated*)
(defvar *narm-words*)
(defvar *narm-ok* nil "The modules (their bytecode) translated whole, for NARM-PRUNE (unbound in
the image: a DEFVAR's initform does not run there).")

(defun %narm-coinit ()
  "The emitter's configuration as this image was translated with it."
  '(:narm-coinit :pending))

;;; ---------------------------------------------------------------------------
;;; The image's facts

(defun %narm-object (w)
  "The Lisp object whose machine word is W (odd: a tagged pointer)."
  (%fixnum-+ (ash (- w 1) -1) (%word->val 1)))

(defun %narm-u32 (a)
  "The little-endian 32-bit word at A as an exact integer (two 16-bit loads)."
  (+ (* 65536 (mem-ref (+ a 2) :u16)) (mem-ref a :u16)))

(defun %narm-magic-at-p (a)
  ;; "modusAXL", little-endian halves
  (and (= (mem-ref a :u16) #x6F6D) (= (mem-ref (+ a 2) :u16) #x7564)
       (= (mem-ref (+ a 4) :u16) #x4173) (= (mem-ref (+ a 6) :u16) #x4C58)))

(defun %narm-export-table ()
  "A marker: the AOT translator writes the export table just in front of this
   function's code (translate-arm32, ARM32-EMIT-NATIVE-EXPORTS)."
  nil)

(defconstant +narm-export-count+ 8
  "The export table's routines (translate-arm32 ARM32-NATIVE-EXPORT-LABELS).  A constant:
   a DEFPARAMETER's initform runs late in boot, after E2SMOKE's DEFUNs have called the hook.")

(defun %narm-find-exports ()
  "The export table: a few words before %NARM-EXPORT-TABLE's code."
  (let ((a (logand (- (%val->word (function %narm-export-table)) 3) -4)) (found nil))
    (loop repeat 64
          until found
          do (setq a (- a 4))
             (when (and (%narm-magic-at-p a) (= (%narm-u32 (+ a 8)) +narm-export-count+))
               (setq found a)))
    (unless found (error "jit-arm32-native: no export table in the image"))
    (let* ((k (%narm-u32 (+ found 8))) (v (make-array k :initial-element nil)))
      (dotimes (i k)
        (let ((off (%narm-u32 (+ found 12 (* 4 i)))))
          (unless (= off #x7FFFFFFF)
            (setf (aref v i) (+ found (if (>= off #x80000000) (- off #x100000000) off))))))
      (setq *narm-exports* v))))

(defun %narm-area ()
  "The code area, *ARM32-NATIVE-AREA*: RAM the bare boot stub kept out of its pool."
  (setq *narm-ptr* (first *arm32-native-area*)
        *narm-end* (+ (first *arm32-native-area*) (second *arm32-native-area*))))

(defun %narm-limit ()
  "Where code may go up to: the area's end, or less when the boot stub says so (its variable
   +176: a restored core's code and its slack, the rest of the area the heap's); bare only."
  (let ((v (and (fboundp (quote %narm-stub-limit)) (funcall (quote %narm-stub-limit)))))
    (if (and (integerp v) (plusp v)) (min v *narm-end*) *narm-end*)))

(defun %narm-root-set (v)
  "Point the root word at constant vector V: its raw (tagged) word, which the
   collector forwards in place (the low block is scanned whole)."
  (setf (mem-ref +arm32-native-const-root+ :u32) (%val->word v)))

(defun %narm-size-consts (size)
  "*NARM-CONSTS* as a vector of SIZE, holding what it holds now."
  (let ((new (make-array size :initial-element nil)))
    (dotimes (i *narm-const-fill*) (setf (svref new i) (svref *narm-consts* i)))
    (setq *narm-consts* new)
    (%narm-root-set new)))

(defun %narm-grow-consts ()
  ;; by a quarter once it is long: twice a saved core's 20000 slots is 160 KB on a machine
  ;; whose heap is a few times that
  (let ((n (length *narm-consts*)))
    (%narm-size-consts (+ n (if (< n 4096) n (ash n -2))))))

(defun %narm-const-slot (idx)
  "The slot of *NARM-CONSTS* holding pool constant IDX (filled on first use)."
  (or (gethash idx *narm-const-slots*)
      (let ((n *narm-const-fill*))
        (when (>= n (length *narm-consts*)) (%narm-grow-consts))
        (setf (svref *narm-consts* n) (%e2-const-ref idx))
        (setq *narm-const-fill* (+ n 1))
        (setf (gethash idx *narm-const-slots*) n))))

(defun %narm-current-fn (name)
  "What a call to NAME reaches now: its function object, or NIL."
  (%mvm-resolve-runtime-fn name))

(defun %narm-cell-fn (name)
  "What NAME's cell holds: its function, or one that signals NAME undefined."
  (or (%narm-current-fn name) (%undefined-call-stub name)))

(defun %narm-name-slot (name)
  "The cell of runtime function NAME, made on first use holding its object now."
  (or (gethash name *narm-name-slots*)
      (let ((n *narm-const-fill*))
        (when (>= n (length *narm-consts*)) (%narm-grow-consts))
        (setf (svref *narm-consts* n) (%narm-cell-fn name))
        (setq *narm-const-fill* (+ n 1))
        ;; PKG::NAME not there under its own key is what bare NAME is (%MVM-RESOLVE-RUNTIME-FN),
        ;; now or later: %NARM-REFRESH of NAME finds this cell too
        (let ((bare (and (not (gethash name *symbol-function-table*))
                         (%mvm-runtime-fallback-name name))))
          (when bare
            (setf (gethash bare *narm-bare-names*) (cons name (gethash bare *narm-bare-names*)))))
        (setf (gethash name *narm-name-slots*) n))))

(defun %narm-refresh (names)
  "NAMES were (re)defined: their cells, if any, hold what a call reaches now -- and the cells
   of the qualified names that reach them.  A symbol of a system package (MODUS-INT) is
   defined under its bare name and called as MODUS-INT::NAME; a call translated before the
   DEFUN kept NIL in its cell for good (\"The function NIL is undefined\")."
  (when (and (boundp (quote *narm-name-slots*)) (hash-table-p *narm-name-slots*))
    (dolist (nm names)
      (let ((slot (gethash nm *narm-name-slots*)))
        (when slot (setf (svref *narm-consts* slot) (%narm-cell-fn nm))))
      (dolist (q (gethash nm *narm-bare-names*))
        (setf (svref *narm-consts* (gethash q *narm-name-slots*)) (%narm-cell-fn q))))))

(defun %fn-binding-changed (name)
  "(SETF FDEFINITION) or FMAKUNBOUND of NAME (mvm/cl-eval.lisp): its cell, if any,
   holds what a call reaches now -- as a DEFUN of it refreshes it (%RUNTIME-DEFUN-HOOK)."
  (%narm-refresh (list name)))

(defun %narm-init ()
  (unless *narm-ready*
    (%narm-coinit)
    (unless (integerp *mvm-label-counter*) (setq *mvm-label-counter* 0))
    (%narm-find-exports)
    (%narm-area)
    (setq *narm-shared-stubs* nil)          ; the area starts empty
    ;; mvm-eval's registry is made lazily, and only while the variable is BOUND
    (unless (hash-table-p *jit-module-registry*)
      (setq *jit-module-registry* (make-hash-table :test (function equal))))
    (setq *narm-consts* (make-array 256 :initial-element nil)
          *narm-const-slots* (make-hash-table) *narm-const-fill* 0
          *narm-name-slots* (make-hash-table :test (function equal))
          *narm-bare-names* (make-hash-table :test (function equal)))
    (%narm-root-set *narm-consts*)
    (setq *narm-translated* 0 *narm-refused* nil *narm-done* nil *narm-pending* nil
          *narm-stubs* (make-hash-table :test (quote equal))
          *narm-forms* (make-hash-table) *narm-forms-translated* 0 *narm-why* nil
          *narm-at* nil *narm-words* 0 *narm-ready* t))
  t)

;;; ---------------------------------------------------------------------------
;;; Translation

(defvar *narm-veneers*)

(defun %narm-stubs-in-reach (buf base)
  "Bind this module's stub alists to the shared stubs within a BL's reach of BASE, marked
   emitted: a site asking for one branches to the copy already in the area."
  (when (hash-table-p *narm-shared-stubs*)
    (maphash (lambda (key addr)
               (when (< (abs (- addr base)) #x1F00000)
                 (let ((l (%narm-abs-label buf base addr)))
                   (push l *arm32-stubs-emitted*)
                   (case (car key)
                     (:store (push (cons (cons (second key) (third key)) l) *arm32-const-store-stubs*))
                     (:cons (push (cons (cons (second key) (third key)) l) *arm32-cons-stubs*))
                     (:routine (push (cons (cdr key) l) *arm32-reg-routines*))))))
             *narm-shared-stubs*)))

(defun %narm-stubs-record (buf base)
  "After a module is written at BASE: the stubs it emitted itself, into *NARM-SHARED-STUBS*."
  (unless (hash-table-p *narm-shared-stubs*)
    (setq *narm-shared-stubs* (make-hash-table :test (function equal))))
  (let ((labels (arm32-buffer-labels buf)))
    (flet ((rec (key l)
             (let ((i (gethash l labels)))
               (when (and i (not (gethash key *narm-shared-stubs*)))
                 (setf (gethash key *narm-shared-stubs*) (+ base (* 4 i)))))))
      (dolist (e *arm32-const-store-stubs*)
        (rec (list :store (car (car e)) (cdr (car e))) (cdr e)))
      (dolist (e *arm32-cons-stubs*)
        (rec (list :cons (car (car e)) (cdr (car e))) (cdr e)))
      (dolist (e *arm32-reg-routines*)
        (rec (cons :routine (car e)) (cdr e))))))

(defun %narm-abs-label (buf base addr)
  "A label a branch from this module reaches absolute ADDR by, for a buffer written at BASE:
   ADDR itself (instruction index (ADDR - BASE) / 4) within a BL's reach, else a VENEER at
   the module's end -- LDR pc, [pc, #-4] and ADDR -- which keeps the caller's LR, so it
   serves BL and B alike.  The code area sits above a saved core of glass.wm's size, past
   the reach of the image's routines (+-32 MB)."
  (let ((l (mvm-make-label)))
    (if (< (abs (- addr base)) #x1F00000)
        (setf (gethash l (arm32-buffer-labels buf)) (ash (- addr base) -2))
        (push (cons l addr) *narm-veneers*))
    l))

(defun %narm-emit-veneers (buf)
  (dolist (v (reverse *narm-veneers*))
    (arm32-emit-label buf (car v))
    (arm32-emit buf #xE51FF004)                                  ; LDR pc, [pc, #-4]
    (arm32-emit buf (cdr v))))

(defun %narm-image-fn-addr (name)
  "The entry address of image (or native runtime) function NAME, or NIL."
  (let* ((fn (%mvm-resolve-runtime-fn name))
         (w (and fn (%val->word fn))))
    (and w (= (logand w 15) 3) (- w 3))))

(defun %narm-resolve (operand rt fn-table entries buf base)
  "What call operand OPERAND names: (:LABEL . label) for an entry of this module or a
   native image function, (:LATE . slot) for a late-bound runtime name, or NIL
   (*NARM-WHY*)."
  (if (>= operand +narm-rt-base+)
      (let* ((name (gethash operand rt))
             (a (and name (%narm-image-fn-addr name))))
        (cond ((null name) (setq *narm-why* (list :no-name operand)) nil)
              ;; an IMAGE function: a direct call (the code area holds runtime
              ;; functions, which are late-bound so a redefinition is seen)
              ((and a (< a (first *arm32-native-area*))
                    ;; ... but one that takes methods is late-bound too: a DEFMETHOD replaces it
                    (not (modus.runtime::%cl-generic-name-string-p name)))
               (cons :image (- a (%pad-size))))                       ; its call pad
              (t (cons :late (%narm-name-slot name)))))
      (let* ((pc (if (< operand (length fn-table)) (aref fn-table operand) operand))
             (l (gethash pc entries)) (a (and (null l) (%jit-placed pc))))
        (cond (l (cons :label l))
              (a (cons :image a))
              (t (setq *narm-why* (list :no-callee operand)) nil)))))

(defun %narm-scan-branch-targets (bc start end label-map)
  "Labels for every branch target in [START, END), as the AOT translator's first
   pass makes them."
  (map-branch-targets (lambda (target)
                        (unless (gethash target label-map)
                          (setf (gethash target label-map) (mvm-make-label))))
                      bc start end))

(defun %narm-emit-load-slot (buf dst slot)
  "DST = the object in slot SLOT of the constant vector the root word holds.  DST may
   be r12; LR is clobbered."
  ;; The root's high part is one MOV (#x10000000) and its low 12 bits ride in the
  ;; LDR; a slot past the first 4 KB is one ADD of the offset's 4 KB part (a valid
  ;; rotated immediate below 1 MB) and an LDR of the rest: 3-4 instructions, not 8.
  (let* ((off (- (* 4 (+ slot 1)) +arm32-object-tag+))
         (root-lo (logand +arm32-native-const-root+ #xFFF))
         (off-hi (logand off (lognot #xFFF)))
         (enc (and (plusp off-hi) (arm32-encode-imm off-hi))))
    (arm32-load-imm32 buf +arm-lr+ (- +arm32-native-const-root+ root-lo))
    (arm32-ldr buf dst +arm-lr+ root-lo)
    (cond ((< off 4096) (arm32-ldr buf dst dst off))
          (enc (arm32-add-imm buf +arm-lr+ dst (car enc) (cdr enc))
               (arm32-ldr buf dst +arm-lr+ (logand off #xFFF)))
          (t (arm32-load-imm32 buf +arm-lr+ off)
             (arm32-emit-ldr-reg buf dst dst +arm-lr+)))))

(defun %narm-emit-late-call (buf slot undefined-label &optional tail)
  "CALL through cell SLOT, as FUNCALL dispatches: the object in the cell; NIL ->
   UNDEFINED-FUNCTION (nargs 0); a closure (object tag, subtag +SUBTAG-CLOSURE+) -> its
   environment into the CENV slot and its code; else the function's own code.  r12 and
   LR only (the closure's object kept on the stack meanwhile): the arguments are
   untouched.  TAIL, the address of the undefined-function signaller: jump there, LR as
   it came."
  (let ((code (mvm-make-label)) (nil-l (mvm-make-label)) (done (mvm-make-label)))
    (when tail (arm32-str-pre buf +arm-lr+ +arm-sp+ -4))
    (%narm-emit-load-slot buf +arm-r12+ slot)
    (arm32-cmp buf +arm-r12+ +arm-r8+)                          ; NIL?
    (arm32-b-cond buf +arm-cc-eq+ nil-l)
    (arm32-and-imm buf +arm-lr+ +arm-r12+ 0 #xF)
    (arm32-cmp-imm buf +arm-lr+ 0 +arm32-object-tag+)
    (arm32-b-cond buf +arm-cc-ne+ code)
    (arm32-ldrb buf +arm-lr+ +arm-r12+ (- +arm32-object-tag+))  ; the header's low byte
    (arm32-cmp-imm buf +arm-lr+ 0 +subtag-closure+)
    (arm32-b-cond buf +arm-cc-ne+ code)
    ;; a closure: slot 1 the environment, slot 0 the function
    (arm32-str-pre buf +arm-r12+ +arm-sp+ -4)
    (arm32-ldr buf +arm-r12+ +arm-r12+ (- 8 +arm32-object-tag+))
    (arm32-emit-store-abs buf +arm-r12+ (arm32-cenv-addr))
    (arm32-ldr-post buf +arm-r12+ +arm-sp+ 4)
    (arm32-ldr buf +arm-r12+ +arm-r12+ (- 4 +arm32-object-tag+))
    (arm32-emit-label buf code)
    (arm32-bic-imm buf +arm-r12+ +arm-r12+ 0 3)                 ; the function tag off
    (if tail
        (arm32-ldr-post buf +arm-lr+ +arm-sp+ 4)
        (arm32-mov buf +arm-lr+ +arm-pc+))
    (arm32-bx buf +arm-r12+)
    (unless tail (arm32-b buf done))
    (arm32-emit-label buf nil-l)
    (arm32-mov-imm buf +arm-r12+ 0 0)
    (arm32-emit-store-abs buf +arm-r12+ (arm32-nargs-addr))
    (cond (tail (arm32-ldr-post buf +arm-lr+ +arm-sp+ 4)
                (%narm-emit-far-jump buf tail))
          (t (arm32-bl buf undefined-label)
             (arm32-emit-label buf done)))))

(defun %narm-emit-far-jump (buf addr)
  "Jump to absolute ADDR."
  (arm32-emit buf #xE51FF004)                                     ; LDR pc, [pc, #-4]
  (arm32-emit buf addr))

(defun %narm-emit-zero-divide-check (buf base va vb npc label-map genarith)
  "In front of :DIV and :MOD: a zero divisor VB goes to %TRUNCATE2-GENERIC, which signals
   DIVISION-BY-ZERO and does not return.  Arm's divide answers 0.  Compiled code tests for
   itself since d05fb7c1; a layer written before that relies on the instruction."
  (let ((ok (mvm-make-label)) (pb (or (arm32-phys-reg vb) +arm-r12+)))
    (arm32-load-vreg buf pb vb)
    (arm32-cmp-imm buf pb 0 0)
    (arm32-b-cond buf +arm-cc-ne+ ok)
    (arm32-load-vreg buf +arm-r0+ va)
    (arm32-mov-imm buf +arm-r1+ 0 0)
    (arm32-translate-insn buf +op-set-nargs+ (list 2) npc label-map genarith)
    (arm32-bl buf (%narm-abs-label buf base (%narm-image-fn-addr "%TRUNCATE2-GENERIC")))
    (arm32-emit-label buf ok)))

(defun %narm-emit-module (buf base bc fns fn-table rt)
  "Emit FNS' code into BUF written at BASE: an alist (NAME . POSITION in words), or NIL
   (*NARM-WHY*)."
  (let* ((entries (make-hash-table)) (calls (make-hash-table)) (out nil) (bad nil)
         (undefined (%narm-image-fn-addr "%SIGNAL-UNDEFINED-FUNCTION"))
         (undefined-label (and undefined (%narm-abs-label buf base undefined)))
         (label-map (make-hash-table)) (next-key -1)
         (genarith nil))
    (unless undefined (setq *narm-why* :no-undefined-function-signaller bad t))
    (dolist (f fns) (setf (gethash (second f) entries) (mvm-make-label)))
    ;; every call operand, resolved once; a :LABEL gets its negative key
    (dolist (f fns)
      (dolist (o (bytecode-call-operands bc (second f) (+ (second f) (third f))))
        (unless (or bad (nth-value 1 (gethash o calls)))
          (let ((r (%narm-resolve o rt fn-table entries buf base)))
            (cond ((null r) (setq bad t))
                  ((eq (car r) :label)
                   (setf (gethash next-key label-map) (cdr r)
                         (gethash o calls) (cons :key next-key))
                   (setq next-key (- next-key 1)))
                  ;; an image function: CALL / TAILCALL by its label (direct or a veneer),
                  ;; FN-ADDR by its exact address (a veneer's would not be EQ to #'F)
                  ((eq (car r) :image)
                   (setf (gethash next-key label-map) (%narm-abs-label buf base (cdr r))
                         (gethash o calls) (list :image next-key (cdr r)))
                   (setq next-key (- next-key 1)))
                  (t (setf (gethash o calls) r)))))))
    ;; GENERIC-ADD / -SUBTRACT / -MULTIPLY, the checked arithmetic's slow paths
    (unless bad
      (dolist (g '("GENERIC-ADD" "GENERIC-SUBTRACT" "GENERIC-MULTIPLY"))
        (let ((a (%narm-image-fn-addr g)))
          (when a
            (setf (gethash next-key label-map) (%narm-abs-label buf base a))
            (push (list g next-key 0) genarith)
            (setq next-key (- next-key 1))))))
    (unless bad
      (dolist (f fns)
        (%narm-scan-branch-targets bc (second f) (+ (second f) (third f)) label-map))
      (dolist (f fns)
        (let ((off (second f)) (len (third f)))
          (arm32-pool-flush buf)
          ;; 16-aligned at the RUNTIME address (BASE is): :fn-addr ORs in tag 3
          (loop until (zerop (mod (arm32-current-index buf) 4))
                do (arm32-emit buf #xE1A00000))                   ; MOV r0, r0
          (push (cons (first f) (arm32-current-index buf)) out)
          (arm32-emit-label buf (gethash off entries))
          (let ((pc off) (limit (+ off len)))
            (loop while (< pc limit)
                  do (arm32-pool-check buf)
                     (let ((l (gethash pc label-map)))
                       (when l (arm32-emit-label buf l)))
                     (let* ((d (decode-instruction bc pc))
                            (op (car d)) (operands (cadr d)) (npc (cddr d))
                            (cop (and (or (= op +op-call+) (= op +op-tailcall+) (= op +op-fn-addr+))
                                      (if (= op +op-fn-addr+) (second operands) (first operands))))
                            (c (and cop (gethash cop calls))))
                       (setq *narm-at* (list pc op operands))
                       ;; #'NAME of an image function: NAME's cell, so a redefinition is seen
                       (when (and (= op +op-fn-addr+) (eq (car c) :image)
                                  (>= cop +narm-rt-base+))
                         (setq c (cons :late (%narm-name-slot (gethash cop rt)))))
                       (when (or (= op +op-div+) (= op +op-mod+))
                         (%narm-emit-zero-divide-check buf base (second operands) (third operands)
                                                       npc label-map genarith))
                       (cond
                         ((= op +op-li-const+)
                          (let* ((vd (first operands)) (pd (arm32-phys-reg vd)))
                            (%narm-emit-load-slot buf (or pd +arm-r12+) (%narm-const-slot (second operands)))
                            (unless pd (arm32-store-vreg buf +arm-r12+ vd))))
                         ((null c)
                          (arm32-translate-insn buf op operands npc label-map genarith))
                         ;; this module's function, or an image function: the translator's
                         ;; own arm, its target under the negative key
                         ((and (eq (car c) :image) (= op +op-fn-addr+))
                          (let* ((vd (first operands)) (pd (arm32-phys-reg vd)))
                            (arm32-load-imm32 buf (or pd +arm-r12+) (+ (third c) +tag-function+))
                            (unless pd (arm32-store-vreg buf +arm-r12+ vd))))
                         ((eq (car c) :image)
                          (arm32-translate-insn buf op (cons (second c) (rest operands))
                                                npc label-map genarith))
                         ((eq (car c) :key)
                          (arm32-translate-insn buf op
                                                (if (= op +op-fn-addr+)
                                                    (list (first operands) (cdr c))
                                                    (cons (cdr c) (rest operands)))
                                                npc label-map genarith))
                         ;; late-bound
                         ((= op +op-call+) (%narm-emit-late-call buf (cdr c) undefined-label))
                         ((= op +op-tailcall+)
                          ;; no tail call through a cell: a call, then the epilogue
                          (%narm-emit-late-call buf (cdr c) undefined-label)
                          (arm32-emit-epilogue buf))
                         (t                                       ; FN-ADDR
                          (let* ((vd (first operands)) (pd (arm32-phys-reg vd)))
                            (%narm-emit-load-slot buf (or pd +arm-r12+) (cdr c))
                            (unless pd (arm32-store-vreg buf +arm-r12+ vd)))))
                       (setq pc npc)))))))
    (if bad nil (nreverse out))))

(defun %narm-translate-1 (m with-thunk)
  "The module's native functions, or NIL.  One whose bytecode alone is longer than what is
   left of the area (the code is about twice it) is refused before it is translated: at the
   area's end that work, 0.1 s a function, was all thrown away."
  (setq *narm-why* nil)
  (if (> (+ *narm-ptr* (let ((n 0)) (dolist (f (third m) n) (setq n (+ n (third f)))))) (%narm-limit))
      (progn (setq *narm-why* :area-full) nil)
      (%narm-translate-2 m with-thunk)))

(defun %narm-translate-2 (m with-thunk)
  (let* ((bc (first m)) (ft-list (third m)) (fn-table (fourth m)) (rt (fifth m))
         (fns (sort (if with-thunk
                        (copy-list ft-list)
                        (remove "%MVM-EVAL-THUNK" (copy-list ft-list) :key (function car)
                                :test (function string=)))
                    (function <) :key (function second)))
         (base (logand (+ *narm-ptr* 15) -16))
         (x *narm-exports*)
         ;; EVERY slot given: a baked constructor's omitted slots come out NIL rather
         ;; than their DEFSTRUCT initforms
         (buf (make-arm32-buffer :code (make-array 8192) :labels (make-hash-table)
                                 :fixups nil :div-label nil :position 0)))
    (setq *narm-veneers* nil)
    (flet ((ex (i) (let ((a (aref x i))) (and a (%narm-abs-label buf base a)))))
      (setf (arm32-buffer-div-label buf) (ex 3))
      (let* ((*arm32-gc-label* (ex 0))
             (*arm32-hstack-push-slow-label* (ex 1))
             (*arm32-hstack-pop-ext-label* (ex 2))
             (*arm32-exhausted-label* (ex 4))
             (*arm32-cons-label* (ex 5))
             (*arm32-subtag-label* (ex 6))
             (*arm32-array-len-label* (ex 7))
             (*arm32-frame-bytes* +arm32-frame-size+)
             (*arm32-li-const-patches* nil)
             (*arm32-pool-pending* nil)
             (*arm32-unimpl-opcodes* nil)
             (*arm32-island* nil) (*arm32-island-cap* 0) (*arm32-island-used* 0)
             (*arm32-island-veneers* nil)
             (*arm32-genarith-stubs* nil)
             (*arm32-const-store-stubs* nil)
             (*arm32-cons-stubs* nil)
             (*arm32-reg-routines* nil)
             (*arm32-stubs-emitted* nil)
             (*arm32-op-bytes* nil)
             (*arm32-bytecode* bc)
             (*arm32-label-map* nil)
             (entries (progn (%narm-stubs-in-reach buf base)
                             (%narm-emit-module buf base bc fns fn-table rt))))
        (when (and entries *arm32-unimpl-opcodes*)
          (setq *narm-why* (list :unimplemented *arm32-unimpl-opcodes*) entries nil))
        (when entries
          (arm32-pool-flush buf)
          (arm32-emit-genarith-stubs buf)
          (arm32-emit-const-store-stubs buf)
          (%narm-emit-veneers buf)
          (arm32-resolve-fixups buf)
          (let* ((n (arm32-buffer-position buf)) (size (* 4 n))
                 (code (arm32-buffer-code buf)))
            (if (> (+ base size) (%narm-limit))
                (setq *narm-why* :area-full entries nil)
                (progn
                  (dotimes (i (* 2 n))             ; halves, low first
                    (setf (mem-ref (+ base (* 2 i)) :u16) (aref code i)))
                  (%jit-icache-flush base size)
                  (setq *narm-words* (+ *narm-words* n))
                  (setq *narm-ptr* (+ base size))
                  (%narm-stubs-record buf base)))))
        (mapcar (lambda (e) (cons (car e) (%narm-object (+ base (* 4 (cdr e)) 3)))) entries)))))

(defun %narm-translate-module (m with-thunk)
  "Module M (*JIT-MODULE-REGISTRY*'s (bc entry ft-list fn-table rt-table ...)) as
   native arm32 in the code area: an alist (NAME . FUNCTION-OBJECT), or NIL
   (*NARM-WHY*).  Nothing is written unless everything resolves."
  (%narm-init)
  (%narm-translate-1 m with-thunk))

(defun %narm-translate (m &optional with-thunk)
  "%NARM-TRANSLATE-MODULE, and nothing else translated meanwhile (%JIT-NESTED-P)."
  (%while-translating (fifth m)
    (%translate-in-parts m with-thunk (function %narm-translate-module))))

;;; ---------------------------------------------------------------------------
;;; Publishing, and the seams (jit-ppc-native.lisp's, with its names)

(defun %runtime-has-fpd-p ()
  "The compiler's: may runtime-compiled code use the unboxed float ops?  On a board with
   a VFP (translate-arm32's FP arms: ARMv7, the iPhone's ARM1176JZF-S); not on a
   soft-float one (the ARM926), whose image has no float instructions."
  (not (eql +target-soft-float+ 1)))

(defun %narm-install (nm fn)
  "Publish FN as runtime DEFUN NM: by name and by name hash; a generic function's
   dispatcher is registered for the new object."
  (when (boundp (quote *symbol-function-table*))
    (let* ((old (gethash nm *symbol-function-table*))
           (gf (and old (boundp (quote *gf-fn-to-name*)) (assoc old *gf-fn-to-name*))))
      (when gf (%register-gf-fn fn (cdr gf))))
    (puthash nm *symbol-function-table* fn)
    (%fn-object-native nm fn))
  (when (boundp (quote *native-sym-function-table*))
    (puthash (compute-name-hash nm) *native-sym-function-table* fn)))

(defun %narm-done-p (bc)
  (and (member bc *narm-done* :test (function eq)) t))

(defun %narm-native-name-p (name)
  "NAME reaches code in the area now: its function's word is an address there, tagged 3."
  (let ((f (%narm-current-fn name)))
    (and f (let ((a (- (%val->word f) 3)))
             (and (<= (first *arm32-native-area*) a) (< a *narm-end*))))))

(defun %jit-prune-module-p (bc names)
  "mvm-eval's JIT-PRUNE seam (overridden here): module BC may go when this tier translated
   it (*NARM-DONE*, which a refused module joins too) and every one of its NAMES is still
   that code.  A saved core with libraries loaded kept every module's bytecode and tables:
   1.4 MB of bytecode in 519 modules after natrium/secp256k1 on the Palm."
  (and names (%narm-done-p bc)
       (let ((all t))
         (dolist (nm names) (unless (%narm-native-name-p nm) (setq all nil)))
         all)))

(defun %jit-forget-modules (bcs)
  "mvm-eval's JIT-PRUNE seam (overridden here): BCS are pruned; off the done and whole lists."
  (when bcs
    (when (boundp (quote *narm-done*))
      (setq *narm-done* (remove-if (lambda (bc) (member bc bcs :test (function eq))) *narm-done*)))
    (when (boundp (quote *narm-ok*))
      (setq *narm-ok* (remove-if (lambda (bc) (member bc bcs :test (function eq))) *narm-ok*))))
  nil)

;;; ---------------------------------------------------------------------------
;;; COLD BYTECODE.  An interpreted module's bytecode is a u8 vector in the heap, and a saved
;;; core keeps the heap raw: on the Palm, whose image code is LZ4 pages decoded on demand
;;; (boot-arm32-cl :PAGED :LZ4), the bytecode a payload left interpreted was the bulk of the
;;; core (2.4 MB of 5.3 after natrium/secp256k1).
;;; %JIT-PAGE-OUT-BYTECODE, just before a core save, copies each registered module's bytecode
;;; to the TOP of the code area, down from its end, and points the module at the copy: the
;;; registry's holders reach the bytecode through the module list's car, so one store moves it
;;; for them; an interpreted DEFUN's trampoline holds it itself, and is pointed at the copy too
;;; (%NARM-RETARGET-TRAMPOLINES).  The heap copy is garbage for the save's collection.  The copies are static objects outside both semispaces, which the collector
;;; leaves alone.  Bytecode is never written once its module is registered (fasl relocation
;;; patches it before), so its pages may be clean, evictable ones.  The low end of the cold
;;; span goes to #x1314 for scripts/arm32-core.py, which writes the span into the file at its
;;; address; vessel tools/palm/palm-pack.lisp makes its pages paged ones.

(defconstant +narm-cold-word+ #x1314 "Where a core save finds the cold span's low end (0: none).")

(defun %narm-static-p (v)
  "V is an object in the code area (a cold copy)."
  (let ((a (logand (%val->word v) -16)))
    (and (<= (first *arm32-native-area*) a)
         (< a (+ (first *arm32-native-area*) (second *arm32-native-area*))))))

(defun %narm-cold-u8 (v)
  "A copy of u8 vector V just below the cold span (*NARM-END*, which moves down past it), or
   NIL when that would come within 512 KB (+ARM32-NATIVE-SLACK+) of the code: the room a
   restored core's stub keeps for code translated later."
  (let* ((n (length v))
         (lo (- *narm-end* (logand (+ n 4 15) -16)))
         (bottom (+ (logand (+ *narm-ptr* 4095) -4096) #x80000)))
    (when (>= lo bottom)
      ;; the header, n << 8 | #x11, in halves: n << 8 is past a fixnum for long vectors
      (setf (mem-ref lo :u16) (logior (ash (logand n #xFF) 8) #x11))
      (setf (mem-ref (+ lo 2) :u16) (ash n -8))
      (setq *narm-end* lo)
      (let ((c (%narm-object (+ lo 9))))
        (replace c v)
        c))))

(defun %jit-page-out-bytecode ()
  "Move every registered module's bytecode to the cold span (see above) and record its low
   end, 8 KB-aligned, for the core save.  (:MODULES n :BYTES b :COLD-LO a :LEFT m), M the
   modules that did not fit (they stay in the heap).  First the code's end goes up to 8 KB:
   the packer makes the code's pages paged ones too, so code translated after a restore
   must start on a page of its own (the slack the stub maps as RAM)."
  (let ((n 0) (bytes 0) (left 0) (moved nil))
    (when (and (boundp (quote *narm-ptr*)) (integerp *narm-ptr*))
      (setq *narm-ptr* (logand (+ *narm-ptr* 8191) -8192)))
    ;; the symbol names first (COLD NAMES, below): the table goes with the bytecode
    (when (and *narm-cold-names-on* (boundp (quote *narm-end*)) (integerp *narm-end*))
      (%narm-cold-names-out))
    (when (and *narm-cold-fns-on* (boundp (quote *narm-end*)) (integerp *narm-end*))
      (%narm-cold-fns-out))
    (when (and (boundp (quote *narm-end*)) (integerp *narm-end*) *jit-module-registry*)
      (maphash (lambda (k m)
                 k
                 (let ((bc (car m)))
                   (when (and (typep bc (quote (simple-array (unsigned-byte 8) (*))))
                              (not (%narm-static-p bc)))
                     (let ((c (%narm-cold-u8 bc)))
                       (if c
                           (progn (setf (car m) c) (setq moved (cons (cons bc c) moved))
                                  (setq n (+ n 1) bytes (+ bytes (length bc))))
                           (setq left (+ left 1)))))))
               *jit-module-registry*)
      (%narm-retarget-trampolines moved)
      ;; the tiers' lists name modules by their bytecode: the moved ones' copies, so a kept
      ;; module still reads as tried after a restore; any other's (pruned, or redefined)
      ;; would only keep its bytecode in the heap
      (when (boundp (quote *narm-done*)) (setq *narm-done* (%narm-remap-bytecode *narm-done* moved)))
      (when (boundp (quote *narm-ok*)) (setq *narm-ok* (%narm-remap-bytecode *narm-ok* moved)))
      (setq *jit-eager-built* (%narm-remap-bytecode *jit-eager-built* moved))
      (when (or (> n 0) *narm-cold-names* *narm-cold-fns*)
        (setq *narm-end* (logand *narm-end* -8192))
        (setf (mem-ref +narm-cold-word+ :u16) (logand *narm-end* #xFFFF))
        (setf (mem-ref (+ +narm-cold-word+ 2) :u16) (ash *narm-end* -16))))
    (list :modules n :bytes bytes :cold-lo (and (or (> n 0) *narm-cold-names* *narm-cold-fns*) *narm-end*)
          :left left)))

;;; COLD NAMES (the bare Mac's mvm/mac68k-cold.lisp, the Nokia's vessel kernel/nokia/nokia-cold.lisp),
;;; in the cold span.  *SYM-NAME-TABLE* maps the hash of every symbol-shaped name in the source to
;;; its string, so SYMBOL-NAME can name a symbol that holds only its hash: on the Palm signer core
;;; 15,517 entries, 266 KB of table and its index, and the strings only it holds -- almost none of
;;; it read in a session.  Before the save (with %JIT-PAGE-OUT-BYTECODE) the names go to the cold
;;; span as 512-byte pages sorted by hash -- each entry the hash (4 bytes, little-endian), the
;;; length (1) and the bytes; a page ends at a zero hash -- with an index of each page's first hash,
;;; and the table is dropped.  A miss is a binary search of the index and one page scanned (a page
;;; of the paged code area, loaded on demand); a name read once is kept (*NARM-COLD-NAMES-MEMO*).


(defun %narm-u32le (v i)
  (+ (aref v i) (ash (aref v (+ i 1)) 8) (ash (aref v (+ i 2)) 16) (ash (aref v (+ i 3)) 24)))

(defun %narm-cold-names-out ()
  "Before the save: *SYM-NAME-TABLE*'s names as cold pages, and the table dropped.  NIL when
   there is no table or no room (the table stays); else (:NAMES n :PAGES p)."
  (when (and (hash-table-p *sym-name-table*) (null *narm-cold-names*))
    (let ((entries nil))
      (maphash (lambda (h nm)
                 (when (and (fixnump h) (> h 0) (stringp nm)
                            (> (length nm) 0) (< (length nm) 256)
                            (every (lambda (c) (< (char-code c) 256)) nm))
                   (setq entries (cons (cons h nm) entries))))
               *sym-name-table*)
      (setq entries (sort entries (function <) :key (function car)))
      ;; the page count first, so each vector is made once
      (let ((pages 0) (fill 512))
        (dolist (e entries)
          (let ((need (+ 5 (length (cdr e)))))
            (when (> (+ fill need 4) 512) (setq pages (+ pages 1) fill 0))
            (setq fill (+ fill need))))
        (let ((v (make-array (* 512 pages) :element-type (quote (unsigned-byte 8)) :initial-element 0))
              (ix (make-array (* 4 pages) :element-type (quote (unsigned-byte 8)) :initial-element 0))
              (page -1) (fill 512))
          (dolist (e entries)
            (let* ((h (car e)) (nm (cdr e)) (need (+ 5 (length nm))))
              (when (> (+ fill need 4) 512)
                (setq page (+ page 1) fill 0)
                (dotimes (k 4) (setf (aref ix (+ (* 4 page) k)) (logand (ash h (* -8 k)) 255))))
              (let ((at (+ (* 512 page) fill)))
                (dotimes (k 4) (setf (aref v (+ at k)) (logand (ash h (* -8 k)) 255)))
                (setf (aref v (+ at 4)) (length nm))
                (dotimes (k (length nm)) (setf (aref v (+ at 5 k)) (char-code (char nm k)))))
              (setq fill (+ fill need))))
          (let* ((cv (%narm-cold-u8 v)) (cix (and cv (%narm-cold-u8 ix))))
            (when cix
              (setq *narm-cold-names* cv *narm-cold-names-index* cix *sym-name-table* nil)
              (list :names (length entries) :pages pages))))))))

(defun %cold-sym-name (h)
  "The name whose hash is H, from the cold name pages; NIL when there are none or it is not
   there.  (Overrides cl-packages' default.)"
  (let ((v *narm-cold-names*) (ix *narm-cold-names-index*))
    (when (and v ix (fixnump h) (> h 0))
      (or (and *narm-cold-names-memo* (gethash h *narm-cold-names-memo*))
          (let ((n (ash (length ix) -2)))
            (when (and (> n 0) (<= (%narm-u32le ix 0) h))
              (let ((lo 0) (hi (- n 1)) (found nil))
                (loop (when (>= lo hi) (return nil))
                  (let ((mid (ash (+ lo hi 1) -1)))
                    (if (<= (%narm-u32le ix (* 4 mid)) h) (setq lo mid) (setq hi (- mid 1)))))
                (let ((base (* lo 512)) (i 0))
                  (loop
                    (when (> i 507) (return nil))
                    (let ((k (%narm-u32le v (+ base i))) (len (aref v (+ base i 4))))
                      (when (eql k 0) (return nil))
                      (when (eql k h)
                        (let ((s (make-string len)))
                          (dotimes (j len) (setf (char s j) (code-char (aref v (+ base i 5 j)))))
                          (setq found s))
                        (return nil))
                      (setq i (+ i 5 len)))))
                (when found
                  (unless *narm-cold-names-memo* (setq *narm-cold-names-memo* (make-hash-table)))
                  (setf (gethash h *narm-cold-names-memo*) found))
                found)))))))

(defun %static-symbol-tableless-p ()
  "With the table dropped for cold names, every name resolves from them.  (Overrides
   cl-packages' default, as the bare Mac's does.)"
  (if *narm-cold-names* t nil))

;;; COLD FUNCTIONS (the bare Mac's mvm/mac68k-cold.lisp, the Nokia's vessel kernel/nokia/nokia-cold.lisp),
;;; in the cold span.  The function table (*SYMBOL-FUNCTION-TABLE*, name -> function), *KERNEL-FN-NAMES*
;;; (most of those names again) and *KERNEL-GLOBAL-NAMES* hold every name of the image's own, of which a
;;; session asks for a few dozen.  Before the save every entry whose function is compiled code (its word
;;; never moves: the image's, or this tier's in the code area) leaves those tables as a record -- the
;;; name's hash (4 bytes, little-endian), the function's word (4; 0 for none), flags (1: bit 0 a kernel
;;; function name, bit 1 a kernel global's name, bit 2 the record holds a function), the name's length
;;; (1) and its bytes -- in 512-byte pages sorted by hash (a page ends at a zero hash), with an index of
;;; each page's first hash.  A miss in one of the tables asks %HT-COLD-MISS (prelude's GETHASH,
;;; *%HT-COLD-TABLES*), which finds the record and enters the name again; REMHASH on the function table
;;; cleared the pair a call cell kept, so a cached call resolves through here too.  A walk of a table
;;; (MAPHASH, APROPOS) sees only what a session added or asked for.

(defun %narm-cold-pages (records)
  "RECORDS ((hash . bytes) ...), sorted by hash, as (pages . index): u8 vectors, 512-byte pages
   (an entry never straddles one; a page ends at a zero hash) and each page's first hash."
  (let ((npages 0) (fill 512))
    (dolist (r records)
      (let ((need (length (cdr r))))
        (when (> (+ fill need 4) 512) (setq npages (+ npages 1) fill 0))
        (setq fill (+ fill need))))
    (let ((v (make-array (* 512 npages) :element-type (quote (unsigned-byte 8)) :initial-element 0))
          (ix (make-array (* 4 npages) :element-type (quote (unsigned-byte 8)) :initial-element 0))
          (page -1) (fill 512))
      (dolist (r records)
        (let* ((b (cdr r)) (need (length b)))
          (when (> (+ fill need 4) 512)
            (setq page (+ page 1) fill 0)
            (dotimes (k 4) (setf (aref ix (+ (* 4 page) k)) (logand (ash (car r) (* -8 k)) 255))))
          (replace v b :start1 (+ (* 512 page) fill))
          (setq fill (+ fill need))))
      (cons v ix))))

(defun %narm-cold-page-of (ix h)
  "The page of index IX whose entries may hold hash H (the last whose first hash is <= H, one back
   when that page starts with H: a run of H may begin on the page before), or NIL."
  (let ((n (ash (length ix) -2)))
    (when (and (> n 0) (<= (%narm-u32le ix 0) h))
      (let ((lo 0) (hi (- n 1)))
        (loop (when (>= lo hi) (return nil))
          (let ((mid (ash (+ lo hi 1) -1)))
            (if (<= (%narm-u32le ix (* 4 mid)) h) (setq lo mid) (setq hi (- mid 1)))))
        (if (and (> lo 0) (eql (%narm-u32le ix (* 4 lo)) h)) (- lo 1) lo)))))


(defun %narm-image-function-p (v)
  "Is V compiled code whose word never moves (the image's own, or this tier's in the area)?"
  (and (functionp v) (eql (logand (%val->word v) 7) 3)))

(defun %narm-cold-fns-out ()
  "Before the save: the function and kernel-name tables' entries for compiled code to the cold span
   (see above).  NIL when there is no room (the tables stay whole); else (:RECORDS n :PAGES p)."
  (when (and (hash-table-p *symbol-function-table*) (null *narm-cold-fns*))
    (let ((kfn *kernel-fn-names*) (kgl *kernel-global-names*) (recs nil)
          (seen (make-hash-table :test (function equal))))
      (flet ((rec (k fn)
               (let* ((len (length k))
                      (kernel (and fn (hash-table-p kfn) (nth-value 1 (gethash k kfn))))
                      (global (and (hash-table-p kgl) (nth-value 1 (gethash k kgl))))
                      (h (compute-name-hash k)) (w (if fn (%val->word fn) 0))
                      (b (make-array (+ 10 len) :element-type (quote (unsigned-byte 8)))))
                 (dotimes (i 4)
                   (setf (aref b i) (logand (ash h (* -8 i)) 255)
                         (aref b (+ 4 i)) (logand (ash w (* -8 i)) 255)))
                 (setf (aref b 8) (logior (if kernel 1 0) (if global 2 0) (if fn 4 0))
                       (aref b 9) len)
                 (dotimes (j len) (setf (aref b (+ 10 j)) (char-code (char k j))))
                 (setq recs (cons (cons h b) recs)))))
        (maphash (lambda (k v)
                   (when (and (stringp k) (> (length k) 0) (< (length k) 256)
                              (every (lambda (c) (< (char-code c) 256)) k)
                              (%narm-image-function-p v))
                     (setf (gethash k seen) t)
                     (rec k v)))
                 *symbol-function-table*)
        ;; a kernel global's name that names no such function: a record with none
        (when (hash-table-p kgl)
          (maphash (lambda (k v)
                     v
                     (when (and (stringp k) (> (length k) 0) (< (length k) 256)
                                (every (lambda (c) (< (char-code c) 256)) k)
                                (not (gethash k seen)))
                       (rec k nil)))
                   kgl)))
      (setq recs (sort recs (function <) :key (function car)))
      (let* ((pg (%narm-cold-pages recs))
             (cv (%narm-cold-u8 (car pg))) (cix (and cv (%narm-cold-u8 (cdr pg)))))
        (when cix
          (setq *narm-cold-fns* cv *narm-cold-fns-index* cix)
          (dolist (r recs)
            (let* ((b (cdr r)) (len (aref b 9)) (k (make-string len)) (flags (aref b 8)))
              (dotimes (j len) (setf (char k j) (code-char (aref b (+ 10 j)))))
              (when (logbitp 2 flags) (remhash k *symbol-function-table*))
              (when (and (logbitp 0 flags) (hash-table-p kfn)) (remhash k kfn))
              (when (and (logbitp 1 flags) (hash-table-p kgl)) (remhash k kgl))))
          (setq *%ht-cold-tables* t)
          (list :records (length recs) :pages (ash (length (cdr pg)) -2)))))))

(defun %narm-cold-fn-find (key)
  "(VALUE . FLAGS) for the name KEY from the cold function pages, or NIL."
  (let ((v *narm-cold-fns*) (ix *narm-cold-fns-index*))
    (when (and v ix (stringp key) (> (length key) 0) (< (length key) 256)
               (not (and *narm-cold-fns-misses* (gethash key *narm-cold-fns-misses*))))
      (let* ((h (compute-name-hash key)) (len (length key)) (p (%narm-cold-page-of ix h))
             (found nil))
        (when p
          (let ((i (* p 512)) (end (min (length v) (* (+ p 2) 512))))
            (loop
              (when (or found (>= (+ i 10) end)) (return nil))
              (let ((k (%narm-u32le v i)))
                (cond ((eql k 0) (setq i (* 512 (+ 1 (floor i 512)))))   ; the page's end
                      ((> k h) (return nil))
                      (t (let ((l (aref v (+ i 9))))
                           (when (and (eql k h) (eql l len)
                                      (let ((j 0))
                                        (loop (when (>= j len) (return t))
                                          (unless (eql (aref v (+ i 10 j)) (char-code (char key j)))
                                            (return nil))
                                          (setq j (+ j 1)))))
                             (let ((w (%narm-u32le v (+ i 4))))
                               (setq found (cons (if (eql w 0) nil (%word->val w)) (aref v (+ i 8))))))
                           (setq i (+ i 10 l)))))))))
        (unless found
          (unless *narm-cold-fns-misses* (setq *narm-cold-fns-misses* (make-hash-table :test (function equal))))
          (setf (gethash key *narm-cold-fns-misses*) t))
        found))))

(defun %ht-cold-miss (key ht)
  "A miss in a table whose entries went cold (prelude's GETHASH): (VALUE), entered again, or NIL.
   (Overrides prelude's default.)"
  (cond ((null *narm-cold-fns*) nil)
        ((eq ht *symbol-function-table*)
         (let ((r (and (not (and *narm-cold-fns-gone* (gethash key *narm-cold-fns-gone*)))
                       (%narm-cold-fn-find key))))
           (when (and r (logbitp 2 (cdr r))) (setf (gethash key ht) (car r)) (list (car r)))))
        ((eq ht *kernel-fn-names*)
         (let ((r (%narm-cold-fn-find key)))
           (when (and r (logbitp 0 (cdr r))) (setf (gethash key ht) t) (list t))))
        ((eq ht *kernel-global-names*)
         (let ((r (%narm-cold-fn-find key)))
           (when (and r (logbitp 1 (cdr r))) (setf (gethash key ht) t) (list t))))
        (t nil)))

;; A name taken out of the function table (FMAKUNBOUND) stays out: the cold copy of its entry
;; must not bring it back on the next miss.  Gone names are few; a later DEFUN's hot entry is
;; found before the miss path asks.
(defvar *narm-cold-fns-gone* nil)

(defun %ht-cold-forget (key ht)
  "(Overrides prelude's default.)"
  (when (and *narm-cold-fns* (eq ht *symbol-function-table*) (stringp key))
    (unless *narm-cold-fns-gone* (setq *narm-cold-fns-gone* (make-hash-table :test (function equal))))
    (setf (gethash key *narm-cold-fns-gone*) t)))

(defun %cold-fn-name (fn)
  "The function table name of FN from the cold pages, or NIL: a scan of every record, for the
   printer and FUNCTION-LAMBDA-EXPRESSION, which ask seldom.  (Overrides cl-eval's default.)"
  (let ((v *narm-cold-fns*))
    (when (and v (functionp fn))
      (let ((w (%val->word fn)) (i 0) (n (length v)) (found nil))
        (loop
          (when (or found (>= (+ i 10) n)) (return nil))
          (let ((k (%narm-u32le v i)))
            (if (eql k 0)
                (setq i (* 512 (+ 1 (floor i 512))))
                (let ((l (aref v (+ i 9))))
                  (when (and (logbitp 2 (aref v (+ i 8))) (eql (%narm-u32le v (+ i 4)) w))
                    (let ((name (make-string l)))
                      (dotimes (j l) (setf (char name j) (code-char (aref v (+ i 10 j)))))
                      (unless (and *narm-cold-fns-gone* (gethash name *narm-cold-fns-gone*))
                        (setq found name))))
                  (setq i (+ i 10 l))))))
        found))))

(defun %narm-retarget-trampolines (moved)
  "An interpreted DEFUN's trampoline (mvm interp %MVM-MAKE-TRAMPOLINE) closes over its
   module's bytecode itself, not through the module list: its env, word 2 of the closure,
   is (entry cenv bc ...).  Each such function *%FN-NAMES* knows whose bytecode MOVED
   ((old . copy) ...) has is pointed at the copy, or the heap bytecode would stay live.
   The count retargeted."
  (let ((map (make-hash-table :test (quote eq))) (n 0))
    (dolist (e moved) (setf (gethash (car e) map) (cdr e)))
    (when (and (> (hash-table-count map) 0) (hash-table-p *%fn-names*))
      (maphash (lambda (fn name)
                 name
                 (let* ((w (and (functionp fn) (%val->word fn)))
                        (a (and w (eql (logand w 15) 9) (logand w -16)))
                        (ew (and a (eql (logand (mem-ref a :u16) #xFF) #x52) (%narm-u32 (+ a 8))))
                        (env (and ew (eql (logand ew 15) 1) (%narm-object ew))))
                     (when (and (consp env) (consp (cdr env)))
                       (let ((cell (cddr env)))
                         (if (consp cell)
                             (let ((c (gethash (car cell) map)))
                               (when c (setf (car cell) c) (setq n (+ n 1))))
                             (let ((c (gethash cell map)))
                               (when c (setf (cddr env) c) (setq n (+ n 1)))))))))
               *%fn-names*))
    n))

(defun %narm-remap-bytecode (list moved)
  "LIST's bytecode vectors through MOVED ((old . copy) ...): a moved one as its copy, one
   not moved (no module of the registry has it any more) dropped."
  (let ((out nil))
    (dolist (bc list (nreverse out))
      (let ((e (assoc bc moved :test (function eq))))
        (cond (e (setq out (cons (cdr e) out)))
              ((%narm-static-p bc) (setq out (cons bc out))))))))

(defun %narm-on-defun (names)
  "Translate the module mvm-eval just installed for NAMES and publish its DEFUNs; on
   any failure they stay interpreted.  T when translated.  A success retries the
   modules that were waiting for a callee, until none resolves."
  (when (%narm-on-defun-1 names)
    (loop
      (let ((waiting *narm-pending*) (progress nil))
        (setq *narm-pending* nil)
        (dolist (w waiting)
          (when (%narm-on-defun-1 w) (setq progress t)))
        (unless progress (return))))
    t))

(defun %narm-tell-stub (nm fn)
  "NM's module has native code FN: its first-call stub, which others may hold (#'NM
   taken before the first call, a generic function's adopted default method), goes on
   to it.  T when FN is to be NM's definition too: not once NM was redefined."
  (let ((e (gethash nm *narm-stubs*)))
    (if (null e)
        t
        (progn (%stub-native (cdr e) fn)
               (remhash nm *narm-stubs*)
               (eq (%narm-current-fn nm) (car e))))))

(defun %narm-on-defun-1 (names)
  (let ((m (and names *jit-module-registry* (gethash (car names) *jit-module-registry*))))
    (when (and m (not (%narm-done-p (first m))) (not (%jit-nested-p)))
      (let ((fns (handler-case (%narm-translate m)
                   (error (c) (setq *narm-why* (list :error (princ-to-string c) :at *narm-at*))
                     nil))))
        (if fns
            (progn
              (setq *narm-translated* (+ *narm-translated* 1))
              (dolist (f fns)
                (when (and (member (car f) names :test (function string=))
                           (%narm-tell-stub (car f) (cdr f)))
                  (%narm-install (car f) (cdr f))))
              (%narm-refresh names)
              (unless (%jit-module-native m)
                (setq *narm-done* (cons (first m) *narm-done*)
                      *narm-ok* (cons (first m) (if (boundp (quote *narm-ok*)) *narm-ok* nil))))
              t)
            (progn
              (setq *narm-refused* (cons (cons (car names) *narm-why*) *narm-refused*))
              (if (and (consp *narm-why*) (member (car *narm-why*) '(:not-native :no-callee)))
                  (setq *narm-pending* (cons names *narm-pending*))
                  (setq *narm-done* (cons (first m) *narm-done*)))
              nil))))))

(defun narm-prune ()
  "JIT-PRUNE's step for this tier, before a core is saved: a module translated whole keeps,
   for nothing, its bytecode and tables in *JIT-MODULE-REGISTRY*, its interpreter trampolines
   and the done list; and a top-level form's translated thunk, run once, stays in *NARM-FORMS*.
   Drop them: the native code keeps its own constants and linkage cells, and
   *JIT-SOURCE-LINKS* the way back to the source.  A name redefined since has a new module,
   which is kept.  (:PRUNED modules :NAMES n :KEPT modules)."
  (let ((ok (if (boundp (quote *narm-ok*)) *narm-ok* nil)) (names 0) (gone nil) (kept 0))
    (when (and (boundp (quote *jit-module-registry*)) *jit-module-registry*)
      (let ((doomed nil))
        (maphash (lambda (k m)
                   (if (member (first m) ok :test (function eq))
                       (setq doomed (cons k doomed))
                       (setq kept (+ kept 1))))
                 *jit-module-registry*)
        (dolist (k doomed)
          (let ((m (gethash k *jit-module-registry*)))
            (unless (member (first m) gone :test (function eq)) (setq gone (cons (first m) gone))))
          (remhash k *jit-module-registry*)
          (when (and (boundp (quote *jit-defun-trampolines*)) *jit-defun-trampolines*)
            (remhash k *jit-defun-trampolines*))
          (when (and (boundp (quote *jit-trampoline-forwards*)) *jit-trampoline-forwards*)
            (remhash k *jit-trampoline-forwards*))
          (setq names (+ names 1)))))
    (when (boundp (quote *narm-done*))
      (setq *narm-done* (remove-if (lambda (bc) (member bc gone :test (function eq))) *narm-done*)))
    (setq *narm-ok* nil)
    (when (and (boundp (quote *narm-forms*)) (hash-table-p *narm-forms*)) (clrhash *narm-forms*))
    ;; Which slot a pool constant has is asked only while translating, and mostly by the module
    ;; being translated: forgotten, a constant met again takes a second slot.  The table was
    ;; 530 KB of the Palm Signer's saved core, for 20000 constants; the vector's unused end 48.
    (when (and (boundp (quote *narm-const-slots*)) (hash-table-p *narm-const-slots*))
      (setq *narm-const-slots* (make-hash-table))
      (when (> (length *narm-consts*) (+ *narm-const-fill* 1024))
        (%narm-size-consts (+ *narm-const-fill* 1024))))
    (list :pruned (length gone) :names names :kept kept)))

(defun %narm-ready ()
  "Is the native tier ready?  Readies it if not; one that cannot start turns itself
   off (*NARM-OFF*, *NARM-WHY*)."
  (unless (and (boundp (quote *narm-ready*)) *narm-ready*)
    (handler-case (%narm-init)
      (error (c) (setq *narm-off* t *narm-why* (list :init (princ-to-string c))))))
  (and (boundp (quote *narm-ready*)) *narm-ready* t))

(defun %narm-first-call-stub (nm names orig)
  "What NM is until it is first called: a stub that translates NM's module (all of
   NAMES), then forwards -- to NM's native code, or to ORIG, the interpreter
   trampoline, put back when the module will not translate.

   A caller that kept the stub object goes on through it, so it must learn of
   native code made without it (while idle, by COMPILE, by another name of the
   module): %NARM-TELL-STUB sets BOX.  It used to look at NM's definition, find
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
              (when (eq (gethash nm *narm-stubs*) entry) (%narm-on-defun names))
              (unless (car box)
                ;; refused, waiting for a callee, or a newer DEFUN's name now.  Waiting,
                ;; ENTRY stays: its code comes later, and ORIG is what it replaces.
                (when (eq (%narm-current-fn nm) (car entry))
                  (%narm-install nm (cadr box)) (%narm-refresh (list nm)))
                (setf (car entry) (cadr box) (car box) (cadr box))))
            (apply (%stub-target box) args)))
    (puthash nm *narm-stubs* entry)
    (car entry)))

(defun %runtime-defun-hook (names)
  "mvm-eval's hook (overridden here, last DEFUN wins): a runtime DEFUN is translated
   at its FIRST CALL; each name gets %NARM-FIRST-CALL-STUB in place of its trampoline.
   (compile 'f) translates at once (%JIT-EAGER-ALL)."
  (when (and names (not (and (boundp (quote *narm-off*)) *narm-off*))
             (%narm-ready))
    (let ((m (and *jit-module-registry* (gethash (car names) *jit-module-registry*))))
      (when (and m (not (%narm-done-p (first m))))
        (dolist (nm names)
          (let ((orig (%narm-current-fn nm)))
            (when orig
              (%narm-install nm (%narm-first-call-stub nm names orig)))))))
    (%narm-refresh names)))

(defun %runtime-form-native (bc entry ft-list fn-table rt-table lam-offsets)
  "mvm-eval's form seam (overridden here): a top-level form whose module builds
   closures is translated with its thunk; its thunk, or NIL to interpret it."
  (when (and (not (and (boundp (quote *narm-off*)) *narm-off*)) (%narm-ready)
             (not (%narm-done-p bc)))
    (or (and (%jit-first-call-p)
             (%form-lazy-thunk bc entry ft-list fn-table rt-table lam-offsets))
        (gethash bc *narm-forms*)
        (%narm-form-native bc entry ft-list fn-table rt-table lam-offsets))))

(defun %narm-form-native (bc entry ft-list fn-table rt-table lam-offsets)
  (unless (%jit-nested-p)
    (let* ((m (list bc entry ft-list fn-table rt-table lam-offsets nil nil))
           (fns (handler-case (%narm-translate m t)
                  (error (c) (setq *narm-why* (list :error (princ-to-string c) :at *narm-at*))
                    nil)))
           (th (cdr (assoc "%MVM-EVAL-THUNK" fns :test (function string=)))))
      (if th
          (progn (setq *narm-forms-translated* (+ *narm-forms-translated* 1))
                 (setf (gethash bc *narm-forms*) th))
          (progn (setq *narm-refused* (cons (cons :form *narm-why*) *narm-refused*)
                       *narm-done* (cons bc *narm-done*))
                 nil)))))

;;; A toplevel form that loops (%NATIVE-THUNK-RUN, mvm/mvm-eval.lisp).
(defun %native-scratch-mark ()
  (when (and (not (and (boundp (quote *narm-off*)) *narm-off*)) (%narm-ready))
    (cons *narm-ptr* *narm-const-fill*)))

(defun %native-scratch-translate (m)
  (handler-case (%narm-translate m t)
    (error (c) (setq *narm-why* (list :error (princ-to-string c) :at *narm-at*)) nil)))

(defun %native-scratch-release (mark)
  ;; and the shared stubs it wrote, which later modules would branch to
  (when (hash-table-p *narm-shared-stubs*)
    (let ((gone nil))
      (maphash (lambda (k a) (when (>= a (car mark)) (push k gone))) *narm-shared-stubs*)
      (dolist (k gone) (remhash k *narm-shared-stubs*))))
  (setq *narm-ptr* (car mark))
  (%drop-native-consts *narm-const-slots* *narm-consts* (cdr mark)))

(defun %jit-first-call-p ()
  "mvm-eval's seam (overridden here): yes, %RUNTIME-DEFUN-HOOK's stubs.  On a hosted image
   only: a bare board's core is saved after its libraries load, and is smaller for holding
   them translated (NARM-PRUNE)."
  (and *arm32-linux-mode* (not (and (boundp (quote *narm-off*)) *narm-off*)) (%narm-ready)))

(defun %runtime-lambda-native (cell offset)
  "The seam of %LAZY-LAMBDA (overridden here)."
  (unless (or (svref cell 1) (%jit-nested-p))
    (let ((fns (handler-case (%narm-translate (svref cell 0) nil)
                 (error (c) (setq *narm-why* (list :error (princ-to-string c) :at *narm-at*))
                   nil))))
      (if fns
          (setq *narm-forms-translated* (+ *narm-forms-translated* 1))
          (setq *narm-refused* (cons (cons :lambda *narm-why*) *narm-refused*)))
      (%lazy-form-fn cell offset fns)))
  (%lazy-form-known cell offset))

(defun %jit-eager-all (&optional name)
  "COMPILE's seam: (compile 'F) translates F's module now, or with no NAME every module
   not yet tried.  The number translated."
  (let ((n 0))
    (when (and (not (and (boundp (quote *narm-off*)) *narm-off*)) (%narm-ready)
               *jit-module-registry*)
      (if name
          (let* ((key (%jit-registry-key name)) (m (gethash key *jit-module-registry*)))
            (when (and m (not (%narm-done-p (first m))))
              (let ((names nil))
                (maphash (lambda (k v) (when (eq v m) (setq names (cons k names))))
                         *jit-module-registry*)
                (when (%narm-on-defun (cons key (remove key names :test (function string=))))
                  (setq n 1)))))
          (let ((todo nil))
            (maphash (lambda (k v)
                       (unless (%narm-done-p (first v))
                         (let ((e (assoc (first v) todo :test (function eq))))
                           (if e (rplacd e (cons k (cdr e)))
                               (setq todo (cons (list (first v) k) todo))))))
                     *jit-module-registry*)
            (dolist (e todo)
              (when (%narm-on-defun (cdr e)) (setq n (+ n 1)))))))
    n))

(defun narm-status ()
  "The native tier at a glance: (:ready R :translated N :forms F :words W :refused K)."
  (list :ready (and (boundp (quote *narm-ready*)) *narm-ready*)
        :translated (and (boundp (quote *narm-translated*)) *narm-translated*)
        :forms (and (boundp (quote *narm-forms-translated*)) *narm-forms-translated*)
        :words (and (boundp (quote *narm-words*)) *narm-words*)
        :refused (and (boundp (quote *narm-refused*)) (length *narm-refused*))))

;;; ---------------------------------------------------------------------------
;;; Call pads (mvm/jit-pads.lisp)

(defun %pad-tier-ready () (%narm-ready))
(defun %pad-tier-slot (name) (%narm-name-slot name))
(defun %pad-tier-cell (i) (svref *narm-consts* i))
(defun %pad-tier-bytes () 8)
(defun %pad-tier-flush (pad) (%jit-icache-flush pad 8))
;; a board with paged code defines these two (build-cl-repl-common)
(defun %pad-tier-paged-head ()
  (if (fboundp (quote %arm32-pads-paged-head)) (%arm32-pads-paged-head) nil))
(defun %pad-tier-there-p (pad)
  (if (fboundp (quote %arm32-pad-there-p)) (%arm32-pad-there-p pad) t))
(defun %pad-tier-area (n)
  (let ((base (logand (+ *narm-ptr* 15) -16)))
    (when (> (+ base n) (%narm-limit)) (error "arm32 native tier: code area full"))
    (setq *narm-ptr* (+ base n))
    base))

(defun %pad-tier-pristine-p (pad)
  (and (%pad-tier-there-p pad)
       (= (mem-ref (+ pad 2) :u16) #xE31B) (= (mem-ref (+ pad 1) :u8) 5)      ; tst r11, #n ror 10
       (= (mem-ref (+ pad 6) :u16) #xE31A) (= (mem-ref (+ pad 5) :u8) 5)))    ; tst r10, #n ror 10

(defun %pad-tier-note (pad i) (mem-ref (+ pad (* 4 i)) :u8))

(defun %pad-tier-patch (pad to)
  "LDR pc, [pc, #-4] and the address, the address first, behind a B .+8 while it is written."
  (setf (mem-ref pad :u16) 0)
  (setf (mem-ref (+ pad 2) :u16) #xEA00)
  (%jit-icache-flush pad 8)
  (setf (mem-ref (+ pad 4) :u16) (logand to #xFFFF))
  (setf (mem-ref (+ pad 6) :u16) (ash to -16))
  (setf (mem-ref pad :u16) #xF004)
  (setf (mem-ref (+ pad 2) :u16) #xE51F)
  (%jit-icache-flush pad 8))

(defun %pad-tier-thunk (slot krest fixed)
  (let* ((base (logand (+ *narm-ptr* 15) -16))
         (buf (make-arm32-buffer :code (make-array 256) :labels (make-hash-table)
                                 :fixups nil :div-label nil :position 0))
         (*arm32-pool-pending* nil))
    (when (> (+ base 256) (%narm-limit)) (error "arm32 native tier: code area full"))
    ;; LR is still the caller's return address, and an absolute store may take it as scratch
    (arm32-str-pre buf +arm-lr+ +arm-sp+ -4)
    (when fixed (arm32-translate-insn buf +op-set-nargs+ (list fixed) 0 (make-hash-table) nil))
    (when krest
      (arm32-load-imm32 buf +arm-r12+ slot)
      (arm32-emit-store-abs buf +arm-r12+ (%conv-addr #x10000178)))
    (arm32-ldr-post buf +arm-lr+ +arm-sp+ 4)
    (cond (krest (%narm-emit-far-jump buf krest))
          (t (%narm-emit-late-call buf slot nil
                                   (%narm-image-fn-addr "%SIGNAL-UNDEFINED-FUNCTION"))))
    (arm32-pool-flush buf)
    (arm32-resolve-fixups buf)
    (let ((n (arm32-buffer-position buf)) (code (arm32-buffer-code buf)))
      (dotimes (i (* 2 n)) (setf (mem-ref (+ base (* 2 i)) :u16) (aref code i)))
      (%jit-icache-flush base (* 4 n))
      (setq *narm-ptr* (+ base (* 4 n))))
    base))
