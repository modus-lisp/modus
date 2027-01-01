;;;; jit-ppc-native.lisp -- REPL code as NATIVE PowerPC, by the image's own emitter
;;;;
;;;; The i386 native tier's design (mvm/jit-i386-native.lisp, itself the 68k
;;;; tier's) on 32-bit PowerPC: a function defined at run time goes through
;;;; translate-ppc.lisp's per-instruction translator (PPC-TRANSLATE-INSN) -- the
;;;; same code that translated the image, baked into it (MODUS_PPC_JIT=1) --
;;;; into a code area, instead of staying MVM bytecode for the interpreter.  The
;;;; port has no other JIT: without this, everything loaded at run time (glass,
;;;; scribe: a window manager and its fonts) is interpreted.
;;;;
;;;; What differs from translating the image:
;;;;   1. WHERE THINGS ARE.  The buffer's final address (BASE) is known before
;;;;      emission, so a routine outside it -- the collector, the handler-frame
;;;;      stubs -- is a label at (ADDRESS - BASE), found through the export table
;;;;      the AOT translator writes in front of %NPPC-EXPORT-TABLE.  Those
;;;;      routines are at the image's END, within a `bl''s +-32 MB of the code
;;;;      area just above it; image FUNCTIONS are not (the image is 35 MB), so
;;;;      a call to one is absolute: lis/ori r12, mtctr, bctrl.
;;;;   2. CALL OPERANDS name a function-table index, a bytecode offset, or a
;;;;      runtime name (+NPPC-RT-BASE+ + n).  This module's functions are called
;;;;      by `bl', native IMAGE functions absolutely; any other runtime name --
;;;;      a runtime DEFUN, a generic function, a name not defined yet -- is
;;;;      LATE-BOUND, through a cell of the constant vector that every DEFUN of
;;;;      the name refreshes, dispatched as FUNCALL is (a closure sets the
;;;;      closure environment; NIL signals UNDEFINED-FUNCTION).
;;;;   3. CONSTANTS are heap objects the collector moves, so LI-CONST loads its
;;;;      object from the vector the root word +PPC-NATIVE-CONST-ROOT+ holds
;;;;      (inside the low block, which every collection scans).
;;;; The emitter's configuration is the image's own, carried in by %NPPC-COINIT,
;;;; whose body the build writes (translate-ppc PPC-NATIVE-COINIT-TEXT).
;;;;
;;;; A DEFUN is translated at its first call (%RUNTIME-DEFUN-HOOK installs a
;;;; stub), (compile 'f) at once (%JIT-EAGER-ALL), and a top-level form that
;;;; builds closures as it runs (%RUNTIME-FORM-NATIVE).  Anything this cannot
;;;; do leaves the module interpreted, with the reason in *NPPC-REFUSED*.

(in-package :modus.mvm)

(defconstant +nppc-rt-base+ #x40000000)        ; interp.lisp +mvm-runtime-call-base+
(defconstant +nppc-area-addr+ #x02F00000
  "The code area, above the image and the threads' stacks (the build keeps both below it): the
   collector and the handler stubs at the image's end are within `bl' reach,
   and an address here is a fixnum on the 30-bit tower.  Hosted: mapped here
   (MAP_FIXED).  The PowerPC Mac: plain RAM under boot-ppcmac's DBAT0, below
   the dead buffer Open Firmware read the file into.")
(defconstant +nppc-area-size+ #x01100000
  "17 MB, to #x04000000: a bare Mac's desk, every module translated, used 10.8 MB
   (2026-12-09).  A full area only stops translation -- and what is refused then
   is interpreted for good: see +NPPC-AREA2-ADDR+.")
(defconstant +nppc-area2-addr+ #x0F000000
  "The second code area, for when the first is full: the last 16 MB of the PowerPC
   Mac's low window (boot-ppcmac.lisp +PPCMAC-LOW-WINDOW+), above the static
   region and the gateway's RAM disk; IBAT5 makes it executable.  A desk with the
   nostr gateway filled the first area in the middle of a TLS handshake, and the
   record layer, interpreted, was too slow for any relay (2026-12-23).  Only where
   the boot stub mapped the window.")
(defconstant +nppc-area2-size+ #x00F00000
  "15 MB: the window's top MB is build-cl-repl-common.lisp's *%DIRENT-BUF-ADDR*.")

;;; THE TIER'S STATE HAS NO INITIAL VALUES, on purpose (see jit-i386-native).
(defvar *nppc-off*)
(defvar *nppc-ready*)
(defvar *nppc-exports*)
(defvar *nppc-why*)
(defvar *nppc-at*)
(defvar *nppc-ptr*)
(defvar *nppc-end*)
(defvar *nppc-consts*)
(defvar *nppc-const-slots*)
(defvar *nppc-const-fill*)
(defvar *nppc-translated*)
(defvar *nppc-refused*)
(defvar *nppc-done*)
(defvar *nppc-pending*)
(defvar *nppc-stubs*)   ; name -> (STUB . BOX), first-call stubs not yet told of native code (%NPPC-TELL-STUB)
(defvar *nppc-name-slots*)
(defvar *nppc-bare-names* nil "Bare name -> the qualified names with cells that resolve through it.")
(defvar *nppc-forms*)
(defvar *nppc-forms-translated*)

(defun %nppc-coinit ()
  "The emitter's configuration as this image was translated with it."
  '(:nppc-coinit :pending))

;;; ---------------------------------------------------------------------------
;;; The image's facts

(defun %nppc-object (w)
  "The Lisp object whose machine word is W (odd: a tagged pointer)."
  (%fixnum-+ (ash (- w 1) -1) (%word->val 1)))

(defun %nppc-u32 (a)
  "The big-endian 32-bit word at A as an exact integer (two 16-bit loads)."
  (+ (* 65536 (mem-ref a :u16)) (mem-ref (+ a 2) :u16)))

(defun %nppc-magic-at-p (a)
  ;; "modusPXL", big-endian halves
  (and (= (mem-ref a :u16) #x6D6F) (= (mem-ref (+ a 2) :u16) #x6475)
       (= (mem-ref (+ a 4) :u16) #x7350) (= (mem-ref (+ a 6) :u16) #x584C)))

(defun %nppc-export-table ()
  "A marker: the AOT translator writes the export table just in front of this
   function's code (translate-ppc, PPC-EMIT-NATIVE-EXPORTS)."
  nil)

(defun %nppc-find-exports ()
  "The export table: a few words before %NPPC-EXPORT-TABLE's code."
  (let ((a (logand (- (%val->word (function %nppc-export-table)) 3) -4)) (found nil))
    (loop repeat 64
          until found
          do (setq a (- a 4))
             (when (and (%nppc-magic-at-p a) (= (%nppc-u32 (+ a 8)) 4))
               (setq found a)))
    (unless found (error "jit-ppc-native: no export table in the image"))
    (let* ((k (%nppc-u32 (+ found 8))) (v (make-array k :initial-element nil)))
      (dotimes (i k)
        (let ((off (%nppc-u32 (+ found 12 (* 4 i)))))
          (unless (= off #x7FFFFFFF)
            (setf (aref v i) (+ found (if (>= off #x80000000) (- off #x100000000) off))))))
      (setq *nppc-exports* v))))

(defun %nppc-area ()
  "The code area at +NPPC-AREA-ADDR+.  Hosted: mmap(addr, size, RWX,
   PRIVATE|ANONYMOUS|FIXED); on the Mac the address is RAM already."
  (unless *ppc-mac-mode*
    (let ((a (syscall6 90 +nppc-area-addr+ +nppc-area-size+ 7 #x32 -1 0)))
      (unless (eql a +nppc-area-addr+)
        (error "jit-ppc-native: mmap at #x~X failed: ~S" +nppc-area-addr+ a))))
  (setq *nppc-ptr* +nppc-area-addr+ *nppc-end* (+ +nppc-area-addr+ +nppc-area-size+)))

(defun %nppc-next-area ()
  "The first area is full: go on in the second.  NIL when there is none, or it
   is the one that is full."
  (when (and *ppc-mac-mode*
             (< *nppc-end* +nppc-area2-addr+)
             ;; the boot info's word for the window (+PPCMAC-BOOT-LOW-WINDOW+)
             (= (mem-ref #x07F80048 :u32) #x0C000000))
    (setq *nppc-ptr* +nppc-area2-addr+
          *nppc-end* (+ +nppc-area2-addr+ +nppc-area2-size+))
    t))

(defun %nppc-root-set (v)
  "Point the root word at constant vector V: its raw (tagged) word, which the
   collector forwards in place (the low block is scanned whole).  A heap word
   is below 2^29, a fixnum here."
  (setf (mem-ref +ppc-native-const-root+ :u32) (%val->word v)))

(defun %nppc-grow-consts ()
  (let* ((n *nppc-const-fill*)
         (new (make-array (* 2 (length *nppc-consts*)) :initial-element nil)))
    (dotimes (i n) (setf (svref new i) (svref *nppc-consts* i)))
    (setq *nppc-consts* new)
    (%nppc-root-set new)))

(defun %nppc-const-slot (idx)
  "The slot of *NPPC-CONSTS* holding pool constant IDX (filled on first use)."
  (or (gethash idx *nppc-const-slots*)
      (let ((n *nppc-const-fill*))
        (when (>= n (length *nppc-consts*)) (%nppc-grow-consts))
        (setf (svref *nppc-consts* n) (%e2-const-ref idx))
        (setq *nppc-const-fill* (+ n 1))
        (setf (gethash idx *nppc-const-slots*) n))))

(defun %nppc-current-fn (name)
  "What a call to NAME reaches now: its function object, or NIL."
  (%mvm-resolve-runtime-fn name))

(defun %nppc-cell-fn (name)
  "What NAME's cell holds: its function, or one that signals NAME undefined."
  (or (%nppc-current-fn name) (%undefined-call-stub name)))

(defun %nppc-name-slot (name)
  "The cell of runtime function NAME, made on first use holding its object now."
  (or (gethash name *nppc-name-slots*)
      (let ((n *nppc-const-fill*))
        (when (>= n (length *nppc-consts*)) (%nppc-grow-consts))
        (setf (svref *nppc-consts* n) (%nppc-cell-fn name))
        (setq *nppc-const-fill* (+ n 1))
        ;; PKG::NAME not there under its own key is what bare NAME is (%MVM-RESOLVE-RUNTIME-FN),
        ;; now or later: %NPPC-REFRESH of NAME finds this cell too
        (let ((bare (and (not (gethash name *symbol-function-table*))
                         (%mvm-runtime-fallback-name name))))
          (when bare
            (setf (gethash bare *nppc-bare-names*) (cons name (gethash bare *nppc-bare-names*)))))
        (setf (gethash name *nppc-name-slots*) n))))

(defun %nppc-refresh (names)
  "NAMES were (re)defined: their cells, if any, hold what a call reaches now -- and the
   cells of the qualified names that reach them.  A symbol of a system package (MODUS-INT)
   is defined under its bare name and called as MODUS-INT::NAME."
  (when (and (boundp (quote *nppc-name-slots*)) (hash-table-p *nppc-name-slots*))
    (dolist (nm names)
      (let ((slot (gethash nm *nppc-name-slots*)))
        (when slot (setf (svref *nppc-consts* slot) (%nppc-cell-fn nm))))
      (dolist (q (gethash nm *nppc-bare-names*))
        (setf (svref *nppc-consts* (gethash q *nppc-name-slots*)) (%nppc-cell-fn q))))))

(defun %fn-binding-changed (name)
  "(SETF FDEFINITION) or FMAKUNBOUND of NAME (mvm/cl-eval.lisp): its cell, if any,
   holds what a call reaches now -- as a DEFUN of it refreshes it (%RUNTIME-DEFUN-HOOK)."
  (%nppc-refresh (list name)))

(defun %nppc-init ()
  (unless *nppc-ready*
    (%nppc-coinit)
    (unless (integerp *mvm-label-counter*) (setq *mvm-label-counter* 0))
    (%nppc-find-exports)
    (%nppc-area)
    (setq *nppc-consts* (make-array 256 :initial-element nil)
          *nppc-const-slots* (make-hash-table) *nppc-const-fill* 0
          *nppc-name-slots* (make-hash-table :test (function equal))
          *nppc-bare-names* (make-hash-table :test (function equal)))
    (%nppc-root-set *nppc-consts*)
    (setq *nppc-translated* 0 *nppc-refused* nil *nppc-done* nil *nppc-pending* nil
          *nppc-stubs* (make-hash-table :test (quote equal))
          *nppc-forms* (make-hash-table) *nppc-forms-translated* 0 *nppc-why* nil
          *nppc-at* nil *nppc-ready* t))
  t)

;;; ---------------------------------------------------------------------------
;;; Translation

(defun %nppc-abs-label (buf base addr)
  "A label at absolute ADDR, for a buffer that will be written at BASE."
  (let ((l (mvm-make-label)))
    (setf (gethash l (ppc-buffer-labels buf)) (- addr base))
    l))

(defun %nppc-image-fn-addr (name)
  "The entry address of image (or native runtime) function NAME, or NIL."
  (let* ((fn (%mvm-resolve-runtime-fn name))
         (w (and fn (%val->word fn))))
    (and w (= (logand w 15) 3) (- w 3))))

;;; The bytecode is read an instruction at a time, never kept decoded: that took ten times its size.
(defun %nppc-local-regs (bc start end)
  "PPC-FN-LOCAL-REGS without its lists: the local registers (r22..r28) [START, END) of BC names."
  (let ((seen 0) (pc start))
    (loop while (< pc end)
          do (let ((spec (%opcode-spec (aref bc pc))))
               (setq pc (+ pc 1))
               (dolist (ty spec)
                 (if (eq ty :reg)
                     (let ((r (logand (aref bc pc) #x1F)))
                       (when (<= 9 r 15) (setq seen (logior seen (ash 1 r))))
                       (setq pc (+ pc 1)))
                     (setq pc (+ pc (%operand-size ty)))))))
    (let ((regs nil))
      (do ((v 15 (- v 1))) ((< v 9) regs)
        (when (logbitp v seen) (push (+ v 13) regs))))))

(defun %nppc-resolve (operand rt fn-table entries)
  "What call operand OPERAND names: (:LOCAL . label) for an entry of this
   module, (:ABS . address) for a native image function, (:LATE . slot) for a
   late-bound runtime name, or NIL (*NPPC-WHY*)."
  (if (>= operand +nppc-rt-base+)
      (let* ((name (gethash operand rt))
             (a (and name (%nppc-image-fn-addr name))))
        (cond ((null name) (setq *nppc-why* (list :no-name operand)) nil)
              ;; an IMAGE function: a direct call (the code area holds runtime
              ;; functions, which are late-bound so a redefinition is seen)
              ((and a (< a +nppc-area-addr+)
                    ;; ... but one that takes methods is late-bound too: a DEFMETHOD replaces it
                    (not (modus.runtime::%cl-generic-name-string-p name)))
               (cons :abs (- a (%pad-size))))                    ; its call pad
              (t (cons :late (%nppc-name-slot name)))))
      (let* ((pc (if (< operand (length fn-table)) (aref fn-table operand) operand))
             (l (gethash pc entries)) (a (and (null l) (%jit-placed pc))))
        (cond (l (cons :local l))
              (a (cons :abs a))
              (t (setq *nppc-why* (list :no-callee operand)) nil)))))

(defun %nppc-emit-abs-call (buf addr &optional tail)
  "Call (or with TAIL, jump to) absolute ADDR through CTR: r12 is scratch."
  (ppc-emit-li buf +ppc-r12+ addr)
  (ppc-emit-mtctr buf +ppc-r12+)
  (if tail (ppc-emit-bctr buf) (ppc-emit-bctrl buf)))

(defun %nppc-emit-load-slot (buf dst slot)
  "DST = the object in slot SLOT of the constant vector the root word holds."
  ;; LIS of the root's high half, its low half in the LWZ; a slot past the first
  ;; 32 KB is ADDIS of the offset's adjusted high half and LWZ of the signed rest:
  ;; 3-4 instructions, not 4-7.  (RA = r0 reads as zero, so not for DST r0.)
  (let* ((off (- (* 4 (+ slot 1)) +tag-object+))
         (root +ppc-native-const-root+)
         (root-ha (ash (+ root #x8000) -16))
         (root-lo (- root (ash root-ha 16)))
         (off-ha (ash (+ off #x8000) -16))
         (off-lo (- off (ash off-ha 16))))
    (cond ((= dst +ppc-r0+)
           (ppc-emit-li buf dst root)
           (ppc-emit-lwz buf dst dst 0)
           (if (< off 32768)
               (ppc-emit-lwz buf dst dst off)
               (error "constant slot ~D past 32 KB into r0" slot)))
          (t
           (ppc-emit-addis buf dst 0 root-ha)
           (ppc-emit-lwz buf dst dst root-lo)
           (if (< off 32768)
               (ppc-emit-lwz buf dst dst off)
               (progn (ppc-emit-addis buf dst dst off-ha)
                      (ppc-emit-lwz buf dst dst off-lo)))))))

(defun %nppc-emit-tail-frame-pop (buf)
  "What +OP-TAILCALL+ does before its branch: callee-saved registers, VFP and LR
   back from this frame, then the frame popped."
  (let* ((ws 4) (base (* 6 ws)))
    (ppc-emit-mr buf +ppc-r1+ +ppc-r31+)          ; as PPC-EMIT-EPILOGUE does
    (ppc-emit-load-word buf +ppc-r14+ +ppc-r1+ base)
    (ppc-emit-load-word buf +ppc-r15+ +ppc-r1+ (+ base (* 1 ws)))
    (ppc-emit-load-word buf +ppc-r16+ +ppc-r1+ (+ base (* 2 ws)))
    (ppc-emit-load-word buf +ppc-r17+ +ppc-r1+ (+ base (* 3 ws)))
    (ppc-emit-load-word buf +ppc-r18+ +ppc-r1+ (+ base (* 4 ws)))
    (ppc-emit-restore-locals buf)
    (ppc-emit-load-word buf +ppc-r31+ +ppc-r1+ (+ base (* 8 ws)))
    (ppc-emit-load-word buf +ppc-r0+ +ppc-r1+ (ppc-lr-slot))
    (ppc-emit-mtlr buf +ppc-r0+)
    (ppc-emit-addi buf +ppc-r1+ +ppc-r1+ (ppc-frame-size))))

(defun %nppc-emit-late-call (buf slot undefined &optional tail)
  "CALL through cell SLOT, as FUNCALL dispatches: the object in the cell; NIL ->
   UNDEFINED-FUNCTION (absolute UNDEFINED, nargs 0); a closure (tag 9, subtag
   +SUBTAG-CLOSURE+) -> its environment into the CENV slot and its code; else
   the function's own code.  r11/r12/r0 only: the arguments are untouched.  TAIL: jump there."
  (let ((code (mvm-make-label)) (nil-l (mvm-make-label)) (done (mvm-make-label)))
    (%nppc-emit-load-slot buf +ppc-r11+ slot)
    (ppc-emit-cmpw buf +ppc-r11+ +ppc-r21+)
    (ppc-emit-beq buf nil-l)
    (ppc-emit-andi-dot buf +ppc-r12+ +ppc-r11+ 15)
    (ppc-emit-cmpwi buf +ppc-r12+ +tag-object+)
    (ppc-emit-bne buf code)
    (ppc-emit-lbz buf +ppc-r12+ +ppc-r11+ (- 3 +tag-object+))   ; the header's low byte
    (ppc-emit-cmpwi buf +ppc-r12+ +subtag-closure+)
    (ppc-emit-bne buf code)
    ;; env in r0 as DATA, the address in r12: r0 is never a base (rA=0 reads 0)
    (ppc-emit-lwz buf +ppc-r0+ +ppc-r11+ (- 8 +tag-object+))    ; slot 1: env
    (ppc-emit-li buf +ppc-r12+ (ppc-cenv-addr))
    (ppc-emit-stw buf +ppc-r0+ +ppc-r12+ 0)
    (ppc-emit-lwz buf +ppc-r11+ +ppc-r11+ (- 4 +tag-object+))   ; slot 0: fn
    (ppc-emit-label buf code)
    (ppc-emit-mtctr buf +ppc-r11+)                               ; BCCTR ignores the tag's low bits
    (cond (tail (ppc-emit-bctr buf))
          (t (ppc-emit-bctrl buf)
             (ppc-emit-b buf done)))
    (ppc-emit-label buf nil-l)
    (ppc-translate-insn buf +op-set-nargs+ (list 0) 0 (make-hash-table) nil)
    (%nppc-emit-abs-call buf undefined tail)
    (ppc-emit-label buf done)))

(defun %nppc-emit-zero-divide-check (buf va vb)
  "In front of :DIV and :MOD: a zero divisor VB goes to %TRUNCATE2-GENERIC, which signals
   DIVISION-BY-ZERO and does not return.  PowerPC's divide answers whatever it likes.  Compiled
   code tests for itself since d05fb7c1; a layer written before that relies on the instruction."
  (let ((ok (mvm-make-label)) (pb (or (ppc-vreg-phys vb) +ppc-scratch1+)))
    (ppc-load-vreg buf pb vb)
    (ppc-emit-cmpwi buf pb 0)
    (ppc-emit-bne buf ok)
    (ppc-load-vreg buf +ppc-r3+ va)
    (ppc-emit-li buf +ppc-r4+ 0)
    (ppc-translate-insn buf +op-set-nargs+ (list 2) 0 (make-hash-table) nil)
    (%nppc-emit-abs-call buf (%nppc-image-fn-addr "%TRUNCATE2-GENERIC"))
    (ppc-emit-label buf ok)))

(defun %nppc-emit-module (buf base bc fns fn-table rt)
  "Emit FNS' code, their bytecode in BC, into BUF written at BASE: an alist (NAME . POSITION), or NIL (*NPPC-WHY*)."
  (let ((entries (make-hash-table)) (calls (make-hash-table)) (out nil) (bad nil)
        (undefined (%nppc-image-fn-addr "%SIGNAL-UNDEFINED-FUNCTION"))
        (label-map (make-hash-table)))
    (unless undefined (setq *nppc-why* :no-undefined-function-signaller bad t))
    (dolist (f fns) (setf (gethash (second f) entries) (mvm-make-label)))
    ;; every call operand, resolved once
    (dolist (f fns)
      (dolist (o (bytecode-call-operands bc (second f) (+ (second f) (third f))))
        (unless (or bad (nth-value 1 (gethash o calls)))
          (let ((r (%nppc-resolve o rt fn-table entries)))
            (if r (setf (gethash o calls) r) (setq bad t))))))
    (unless bad
      (dolist (f fns)
        (map-branch-targets (lambda (target)
                              (unless (gethash target label-map)
                                (setf (gethash target label-map) (mvm-make-label))))
                            bc (second f) (+ (second f) (third f))))
      (dolist (f fns)
        (let* ((off (second f)) (end (+ off (third f))) (pc off))
          ;; 16-aligned at the RUNTIME address: :fn-addr ORs in tag 3
          (loop until (zerop (mod (+ base (ppc-buffer-position buf)) 16))
                do (ppc-emit-nop buf))
          (push (cons (first f) (ppc-buffer-position buf)) out)
          (setq *ppc-saved-locals* (%nppc-local-regs bc off end))
          (ppc-emit-label buf (gethash off entries))
          (loop while (< pc end) do
                    (let ((l (gethash pc label-map)))
                       (when l (ppc-emit-label buf l))
                       (multiple-value-bind (op operands npc) (decode-instruction-mv bc pc)
                        (let ((c (and (or (= op +op-call+) (= op +op-tailcall+) (= op +op-fn-addr+))
                                      (gethash (if (= op +op-fn-addr+) (second operands) (first operands))
                                               calls))))
                         (setq *nppc-at* (list pc op operands))
                         ;; #'NAME of an image function: NAME's cell, so a redefinition is seen
                         (when (and (= op +op-fn-addr+) (eq (car c) :abs)
                                    (>= (second operands) +nppc-rt-base+))
                           (setq c (cons :late (%nppc-name-slot (gethash (second operands) rt)))))
                         (when (or (= op +op-div+) (= op +op-mod+))
                           (%nppc-emit-zero-divide-check buf (second operands) (third operands)))
                         (let ((*ppc-cur-mvm-pc* pc))
                           (cond
                             ((= op +op-li-const+)
                              (let* ((vd (first operands)) (pd (ppc-vreg-phys vd))
                                     (dst (or pd +ppc-scratch1+)))
                                (%nppc-emit-load-slot buf dst (%nppc-const-slot (second operands)))
                                (unless pd (ppc-store-vreg buf vd dst))))
                             ((null c)
                              (ppc-translate-insn buf op operands npc label-map nil))
                             ;; CALL
                             ((= op +op-call+)
                              (case (car c)
                                (:local (ppc-emit-bl buf (cdr c)))
                                (:abs (%nppc-emit-abs-call buf (cdr c)))
                                (t (%nppc-emit-late-call buf (cdr c) undefined))))
                             ;; TAILCALL
                             ((= op +op-tailcall+)
                              (case (car c)
                                (:local (%nppc-emit-tail-frame-pop buf) (ppc-emit-b buf (cdr c)))
                                (:abs (%nppc-emit-tail-frame-pop buf)
                                 (%nppc-emit-abs-call buf (cdr c) t))
                                ;; no tail call through a cell: a call, then the epilogue
                                (t (%nppc-emit-late-call buf (cdr c) undefined)
                                   (ppc-emit-epilogue buf))))
                             ;; FN-ADDR
                             (t
                              (let* ((vd (first operands)) (pd (ppc-vreg-phys vd))
                                     (dst (or pd +ppc-scratch1+)))
                                (case (car c)
                                  (:local
                                   (ppc-emit-word buf #x48000005)          ; bl .+4
                                   (ppc-emit-mflr buf dst)
                                   (ppc-emit-addis buf dst dst 0)
                                   (ppc-emit-fixup buf (cdr c) :pcrel-ha)
                                   (ppc-emit-addi buf dst dst 0)
                                   (ppc-emit-fixup buf (cdr c) :pcrel-lo)
                                   (ppc-emit-ori buf dst dst +tag-function+))
                                  (:abs (ppc-emit-li buf dst (+ (cdr c) +tag-function+)))
                                  (t (%nppc-emit-load-slot buf dst (cdr c))))
                                (unless pd (ppc-store-vreg buf vd dst)))))))
                         (setq pc npc)))))))
    (if bad nil (nreverse out))))

(defconstant +nppc-pool-slots+ 16
  "Veneer slots in a module's own pool: one per far target (the collector and
   the handler stubs: three today).")

(defun %nppc-maybe-pool (buf base)
  "A module that may lie beyond a `bl''s +-32 MB from the routines it calls at
   the image's end (*NPPC-EXPORTS*) gets a small veneer pool of its own at the
   front, so PPC-FIXUP-LABELS sends those branches through a slot (translate-ppc,
   VENEER POOLS) instead of refusing the module.  The area starts within reach,
   but a 35 MB image puts its end out of it: on a PowerBook (2026-12-08) every
   module translated past #x034D9BA4 -- the last 73 loaded, closures and
   handler-cases among them -- failed with \"no veneer pool within reach\" and
   stayed interpreted (a sound closure: 1.35 ms a sample).  T when one was
   emitted."
  (let ((low nil))
    (dotimes (i (length *nppc-exports*))
      (let ((a (aref *nppc-exports* i)))
        (when (and a (or (null low) (< a low))) (setq low a))))
    ;; 16 MB of slack for the module itself: a module is far smaller
    (when (and low (> (- (+ base #x01000000) low)
                      (- (ash 1 25) (* 4 +ppc-pool-slots+ +ppc-veneer-words+))))
      (let ((n (* +nppc-pool-slots+ +ppc-veneer-words+)))
        (ppc-emit-word buf (logior (ash 18 26) (* 4 (1+ n))))       ; b over the pool
        (let ((first (ppc-buffer-word-count buf)))
          (dotimes (i n) (ppc-emit-word buf #x7FE00008))            ; tw 31,0,0
          (push (list first +nppc-pool-slots+ (make-hash-table :test (quote eql)) 0)
                (ppc-buffer-pools buf))))
      t)))

(defun %nppc-translate-1 (m fns long)
  (setq *nppc-why* nil)
  (let* ((fn-table (fourth m)) (rt (fifth m))
         (base (logand (+ *nppc-ptr* 15) -16))
         (x *nppc-exports*)
         ;; EVERY slot given: a baked constructor's omitted slots come out NIL
         ;; rather than their DEFSTRUCT initforms (POSITION NIL: the first word
         ;; emitted signalled "NIL is not of type REAL")
         (buf (make-ppc-buffer :words (make-array 4096) :labels (make-hash-table)
                               :fixups nil :position 0 :word-count 0 :pools nil :split t)))
    (flet ((ex (i) (let ((a (aref x i))) (and a (%nppc-abs-label buf base a)))))
      (let* ((*ppc-64-bit* nil)
             (*ppc-saved-locals* nil)
             (*ppc-gc-label* (ex 0))
             (*ppc-hstack-push-slow-label* (ex 1))
             (*ppc-hstack-pop-ext-label* (ex 2))
             (*ppc-exhausted-label* (ex 3))
             (*ppc-li-const-patches* nil)
             ;; :SAFEPOINT's call when a time slice is over (net/ppcmac-threads.lisp)
             (*ppc-preempt-target* (%nppc-image-fn-addr "%CO-PREEMPT"))
             (*ppc-unimpl-opcodes* nil)
             (*ppc-long-branch-pcs* long)
             (*ppc-branch14-sites* (make-hash-table))
             (*ppc-branch14-overflow* nil)
             (entries (progn (%nppc-maybe-pool buf base)
                             (%nppc-emit-module buf base (first m) fns fn-table rt))))
        (when (and entries *ppc-unimpl-opcodes*)
          (setq *nppc-why* (list :unimplemented *ppc-unimpl-opcodes*) entries nil))
        (when entries
          (ppc-fixup-labels buf)
          (when *ppc-branch14-overflow*
            ;; a conditional branch out of reach: again, those emitted long
            (dolist (p *ppc-branch14-overflow*) (setf (gethash p long) t))
            (return-from %nppc-translate-1 :again))
          (let* ((n (ppc-buffer-word-count buf)) (size (* 4 n))
                 (words (ppc-buffer-words buf)))
            (when (and (> (+ base size) *nppc-end*) (%nppc-next-area))
              (return-from %nppc-translate-1 :again))        ; at its address there
            (if (> (+ base size) *nppc-end*)
                (setq *nppc-why* :area-full entries nil)
                (progn
                  (dotimes (i n)
                    (let ((a (+ base (* 4 i))))       ; split: high half, low half
                      (setf (mem-ref a :u16) (aref words (* 2 i)))
                      (setf (mem-ref (+ a 2) :u16) (aref words (+ (* 2 i) 1)))))
                  (%jit-icache-flush base size)
                  (setq *nppc-ptr* (+ base size))))))
        (mapcar (lambda (e) (cons (car e) (%nppc-object (+ base (cdr e) 3)))) entries)))))

(defconstant +nppc-long-guess-bytes+ 8192
  "A conditional branch spanning this much bytecode is emitted long from the
   first pass: native code is ~1.5x the bytecode here, so at 4x it would still
   reach (+-32 KB).")

(defun %nppc-seed-long (bc fns long)
  "Mark in LONG the MVM pcs of FNS' conditional branches that span +NPPC-LONG-GUESS-BYTES+ of
   bytecode, in BC, or more.  Every pass costs the same, and a module that needed the relaxation
   retry paid for two or three (%RUN-TIMER's: 2 x 200 ms on the 7447); the retry stays, for a
   guess that falls short."
  (dolist (f fns long)
    (let* ((pc (second f)) (end (+ pc (third f))))
      (loop while (< pc end)
            do (let ((next (+ pc (instruction-size (aref bc pc)))))
                 (when (or (<= +op-br+ (aref bc pc) +op-bnnull+) (= (aref bc pc) +op-bvs+))
                   (multiple-value-bind (op operands) (decode-instruction-mv bc pc)
                     (let ((off (insn-branch-offset op operands)))
                       (when (and off (>= (abs off) +nppc-long-guess-bytes+))
                         (setf (gethash pc long) t)))))
                 (setq pc next))))))

(defun %nppc-translate-module (m with-thunk)
  "Module M (*JIT-MODULE-REGISTRY*'s (bc entry ft-list fn-table rt-table ...))
   as native PowerPC in the code area: an alist (NAME . FUNCTION-OBJECT), or NIL
   (*NPPC-WHY*).  Nothing is written unless everything resolves."
  (%nppc-init)
  (let* ((fns (sort (if with-thunk
                        (copy-list (third m))
                        (remove "%MVM-EVAL-THUNK" (copy-list (third m)) :key (function car)
                                :test (function string=)))
                    (function <) :key (function second)))
         (long (%nppc-seed-long (first m) fns (make-hash-table))))
    (loop repeat 5
          do (let ((r (%nppc-translate-1 m fns long)))
               (unless (eq r :again) (return r))))))

(defun %nppc-translate (m &optional with-thunk)
  "%NPPC-TRANSLATE-MODULE, and nothing else translated meanwhile (%JIT-NESTED-P)."
  (%while-translating (fifth m)
    (%translate-in-parts m with-thunk (function %nppc-translate-module))))

;;; ---------------------------------------------------------------------------
;;; Publishing, and the seams (jit-i386-native.lisp's, with its names)

(defun %runtime-has-fpd-p ()
  "The compiler's: may runtime-compiled code use the unboxed float ops?  Yes:
   translate-ppc's FP-register class (PPC-TRANSLATE-FP, F0..F11 = f14..f25).
   The tier runs only on a classic-FPU ppc32 (hosted, the Mac)."
  t)

(defun %nppc-install (nm fn)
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

(defun %nppc-done-p (bc)
  (and (member bc *nppc-done* :test (function eq)) t))

(defun %nppc-on-defun (names)
  "Translate the module mvm-eval just installed for NAMES and publish its
   DEFUNs; on any failure they stay interpreted.  T when translated.  A success
   retries the modules that were waiting for a callee, until none resolves."
  (when (%nppc-on-defun-1 names)
    (loop
      (let ((waiting *nppc-pending*) (progress nil))
        (setq *nppc-pending* nil)
        (dolist (w waiting)
          (when (%nppc-on-defun-1 w) (setq progress t)))
        (unless progress (return))))
    t))

(defun %nppc-tell-stub (nm fn)
  "NM's module has native code FN: its first-call stub, which others may hold (#'NM
   taken before the first call, a generic function's adopted default method), goes on
   to it.  T when FN is to be NM's definition too: not once NM was redefined."
  (let ((e (gethash nm *nppc-stubs*)))
    (if (null e)
        t
        (progn (%stub-native (cdr e) fn)
               (remhash nm *nppc-stubs*)
               (eq (%nppc-current-fn nm) (car e))))))

(defun %nppc-on-defun-1 (names)
  (let ((m (and names *jit-module-registry* (gethash (car names) *jit-module-registry*))))
    (when (and m (not (%nppc-done-p (first m))) (not (%jit-nested-p)))
      (let ((fns (handler-case (%nppc-translate m)
                   (error (c) (setq *nppc-why* (list :error (princ-to-string c) :at *nppc-at*))
                     nil))))
        (if fns
            (progn
              (setq *nppc-translated* (+ *nppc-translated* 1))
              (dolist (f fns)
                (when (and (member (car f) names :test (function string=))
                           (%nppc-tell-stub (car f) (cdr f)))
                  (%nppc-install (car f) (cdr f))))
              (%nppc-refresh names)
              (unless (%jit-module-native m)
                (setq *nppc-done* (cons (first m) *nppc-done*)))
              t)
            (progn
              (setq *nppc-refused* (cons (cons (car names) *nppc-why*) *nppc-refused*))
              (if (and (consp *nppc-why*) (member (car *nppc-why*) '(:not-native :no-callee)))
                  (setq *nppc-pending* (cons names *nppc-pending*))
                  (setq *nppc-done* (cons (first m) *nppc-done*)))
              nil))))))

(defun %nppc-ready ()
  "Is the native tier ready?  Readies it if not; one that cannot start turns
   itself off (*NPPC-OFF*, *NPPC-WHY*)."
  (unless (and (boundp (quote *nppc-ready*)) *nppc-ready*)
    (handler-case (%nppc-init)
      (error (c) (setq *nppc-off* t *nppc-why* (list :init (princ-to-string c))))))
  (and (boundp (quote *nppc-ready*)) *nppc-ready* t))

(defun %nppc-first-call-stub (nm names orig)
  "What NM is until it is first called: a stub that translates NM's module (all of
   NAMES), then forwards -- to NM's native code, or to ORIG, the interpreter
   trampoline, put back when the module will not translate.

   A caller that kept the stub object goes on through it, so it must learn of
   native code made without it (while idle, by COMPILE, by another name of the
   module): %NPPC-TELL-STUB sets BOX.  It used to look at NM's definition, find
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
              (when (eq (gethash nm *nppc-stubs*) entry) (%nppc-on-defun names))
              (unless (car box)
                ;; refused, waiting for a callee, or a newer DEFUN's name now.  Waiting,
                ;; ENTRY stays: its code comes later, and ORIG is what it replaces.
                (when (eq (%nppc-current-fn nm) (car entry))
                  (%nppc-install nm (cadr box)) (%nppc-refresh (list nm)))
                (setf (car entry) (cadr box) (car box) (cadr box))))
            (apply (%stub-target box) args)))
    (puthash nm *nppc-stubs* entry)
    (car entry)))

(defun %runtime-defun-hook (names)
  "mvm-eval's hook (overridden here, last DEFUN wins): a runtime DEFUN is
   translated at its FIRST CALL; each name gets %NPPC-FIRST-CALL-STUB in place
   of its trampoline.  (compile 'f) translates at once (%JIT-EAGER-ALL)."
  (when (and names (not (and (boundp (quote *nppc-off*)) *nppc-off*))
             (%nppc-ready))
    (let ((m (and *jit-module-registry* (gethash (car names) *jit-module-registry*))))
      (when (and m (not (%nppc-done-p (first m))))
        (dolist (nm names)
          (let ((orig (%nppc-current-fn nm)))
            (when orig
              (%nppc-install nm (%nppc-first-call-stub nm names orig)))))))
    (%nppc-refresh names)))

(defun %runtime-form-native (bc entry ft-list fn-table rt-table lam-offsets)
  "mvm-eval's form seam (overridden here): a top-level form whose module builds
   closures is translated with its thunk; its thunk, or NIL to interpret it."
  (when (and (not (and (boundp (quote *nppc-off*)) *nppc-off*)) (%nppc-ready)
             (not (%nppc-done-p bc)))
    (or (and (%jit-first-call-p)
             (%form-lazy-thunk bc entry ft-list fn-table rt-table lam-offsets))
        (gethash bc *nppc-forms*)
        (%nppc-form-native bc entry ft-list fn-table rt-table lam-offsets))))

(defun %nppc-form-native (bc entry ft-list fn-table rt-table lam-offsets)
  (unless (%jit-nested-p)
    (let* ((m (list bc entry ft-list fn-table rt-table lam-offsets nil nil))
           (fns (handler-case (%nppc-translate m t)
                  (error (c) (setq *nppc-why* (list :error (princ-to-string c) :at *nppc-at*))
                    nil)))
           (th (cdr (assoc "%MVM-EVAL-THUNK" fns :test (function string=)))))
      (if th
          (progn (setq *nppc-forms-translated* (+ *nppc-forms-translated* 1))
                 (setf (gethash bc *nppc-forms*) th))
          (progn (setq *nppc-refused* (cons (cons :form *nppc-why*) *nppc-refused*)
                       *nppc-done* (cons bc *nppc-done*))
                 nil)))))

;;; A toplevel form that loops (%NATIVE-THUNK-RUN, mvm/mvm-eval.lisp).
(defun %native-scratch-mark ()
  (when (and (not (and (boundp (quote *nppc-off*)) *nppc-off*)) (%nppc-ready))
    (cons *nppc-ptr* *nppc-const-fill*)))

(defun %native-scratch-translate (m)
  (handler-case (%nppc-translate m t)
    (error (c) (setq *nppc-why* (list :error (princ-to-string c) :at *nppc-at*)) nil)))

(defun %native-scratch-release (mark)
  (setq *nppc-ptr* (car mark))
  (%drop-native-consts *nppc-const-slots* *nppc-consts* (cdr mark)))

(defun %jit-first-call-p ()
  "mvm-eval's seam (overridden here): yes, %RUNTIME-DEFUN-HOOK's stubs.  On a hosted image
   only: a bare board's core is saved after its libraries load, better translated."
  (and *ppc-linux-mode* (not (and (boundp (quote *nppc-off*)) *nppc-off*)) (%nppc-ready)))

(defun %runtime-lambda-native (cell offset)
  "The seam of %LAZY-LAMBDA (overridden here)."
  (unless (or (svref cell 1) (%jit-nested-p))
    (let ((fns (handler-case (%nppc-translate (svref cell 0) nil)
                 (error (c) (setq *nppc-why* (list :error (princ-to-string c) :at *nppc-at*))
                   nil))))
      (if fns
          (setq *nppc-forms-translated* (+ *nppc-forms-translated* 1))
          (setq *nppc-refused* (cons (cons :lambda *nppc-why*) *nppc-refused*)))
      (%lazy-form-fn cell offset fns)))
  (%lazy-form-known cell offset))

(defun %jit-eager-all (&optional name)
  "COMPILE's seam: (compile 'F) translates F's module now, or with no NAME every
   module not yet tried.  The number translated."
  (let ((n 0))
    (when (and (not (and (boundp (quote *nppc-off*)) *nppc-off*)) (%nppc-ready)
               *jit-module-registry*)
      (if name
          (let* ((key (%jit-registry-key name)) (m (gethash key *jit-module-registry*)))
            (when (and m (not (%nppc-done-p (first m))))
              (let ((names nil))
                (maphash (lambda (k v) (when (eq v m) (setq names (cons k names))))
                         *jit-module-registry*)
                (when (%nppc-on-defun (cons key (remove key names :test (function string=))))
                  (setq n 1)))))
          (let ((todo nil))
            (maphash (lambda (k v)
                       (unless (%nppc-done-p (first v))
                         (let ((e (assoc (first v) todo :test (function eq))))
                           (if e (rplacd e (cons k (cdr e)))
                               (setq todo (cons (list (first v) k) todo))))))
                     *jit-module-registry*)
            (dolist (e todo)
              (when (%nppc-on-defun (cdr e)) (setq n (+ n 1)))))))
    n))

;;; ---------------------------------------------------------------------------
;;; Call pads (mvm/jit-pads.lisp)

(defun %pad-tier-ready () (%nppc-ready))
(defun %pad-tier-slot (name) (%nppc-name-slot name))
(defun %pad-tier-cell (i) (svref *nppc-consts* i))
(defun %pad-tier-bytes () 16)
(defun %pad-tier-flush (pad) (%jit-icache-flush pad 16))
(defun %pad-tier-paged-head () nil)
(defun %pad-tier-area (n) (declare (ignore n)) nil)

(defun %pad-tier-pristine-p (pad)
  (and (= (mem-ref pad :u16) #x4800) (= (mem-ref (+ pad 2) :u16) #x0010)      ; b .+16
       (= (mem-ref (+ pad 4) :u16) #x4B50)))

(defun %nppc-small-buffer ()
  (make-ppc-buffer :words (make-array 256) :labels (make-hash-table)
                   :fixups nil :position 0 :word-count 0 :pools nil :split t))

(defun %nppc-write-code (buf base first)
  "BUF's words from FIRST on, at BASE + 4 FIRST and up: how many bytes BUF is."
  (let* ((n (ppc-buffer-word-count buf)) (words (ppc-buffer-words buf)))
    (loop for i from first below n
          do (let ((a (+ base (* 4 i))))
               (setf (mem-ref a :u16) (aref words (* 2 i)))
               (setf (mem-ref (+ a 2) :u16) (aref words (+ (* 2 i) 1)))))
    (%jit-icache-flush base (* 4 n))
    (* 4 n)))

(defun %pad-tier-note (pad i) (mem-ref (+ pad 6 i) :u8))

(defun %pad-tier-patch (pad to)
  "LIS / ORI / MTCTR / BCTR through r12: all but the first, which the pad's B still skips."
  (let ((buf (%nppc-small-buffer)))
    (ppc-emit-word buf (logior #x3D800000 (logand (ash to -16) #xFFFF)))      ; lis r12, hi
    (ppc-emit-ori buf +ppc-r12+ +ppc-r12+ (logand to #xFFFF))
    (ppc-emit-mtctr buf +ppc-r12+)
    (ppc-emit-bctr buf)
    (%nppc-write-code buf pad 1)
    (let ((w (ppc-buffer-words buf)))
      (setf (mem-ref pad :u16) (aref w 0))
      (setf (mem-ref (+ pad 2) :u16) (aref w 1)))
    (%jit-icache-flush pad 16)))

(defun %pad-tier-thunk (slot krest fixed)
  (when (> (+ *nppc-ptr* 256) *nppc-end*)
    (unless (%nppc-next-area) (error "ppc native tier: code area full")))
  (let ((base (logand (+ *nppc-ptr* 15) -16)) (buf (%nppc-small-buffer)) (*ppc-64-bit* nil))
    (when fixed (ppc-translate-insn buf +op-set-nargs+ (list fixed) 0 (make-hash-table) nil))
    (cond (krest
           (ppc-emit-li buf +ppc-r11+ slot)
           (ppc-emit-li buf +ppc-r12+ (%conv-addr #x10000178))
           (ppc-emit-stw buf +ppc-r11+ +ppc-r12+ 0)
           (%nppc-emit-abs-call buf krest t))
          (t (%nppc-emit-late-call buf slot (%nppc-image-fn-addr "%SIGNAL-UNDEFINED-FUNCTION") t)))
    (ppc-fixup-labels buf)
    (setq *nppc-ptr* (+ base (%nppc-write-code buf base 0)))
    base))
