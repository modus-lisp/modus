;;;; interp.lisp - MVM Bytecode Interpreter
;;;;
;;;; A decode-dispatch interpreter for the Modus Virtual Machine.
;;;; Portable Common Lisp -- runs on SBCL or embedded in Modus.
;;;;
;;;; Mapping to CL data structures:
;;;;   Virtual registers -> simple-vector of 23 slots
;;;;   Stack -> CL list       Heap -> CL cons cells / vectors
;;;;   Memory -> hash-table   Flags -> keyword (:eq :lt :gt)
;;;;
;;;; Tagging (mirrors Modus):
;;;;   Fixnum: value << 1, Cons: pointer|0x1, Object: pointer|0x9, NIL: 0

(in-package :modus.mvm)

;;; THE INTERPRETER'S SAFEPOINT.  A :SAFEPOINT (compiler.lisp *PARK-SAFEPOINTS*:
;;; a loop back-edge of a function that holds no raw word) calls this.  Nothing
;;; here; the bare PowerPC Mac's threads (net/ppcmac-threads.lisp) replace it
;;; with the time-slice check, so a long form typed at a REPL is preempted.
(declaim (overridable %interp-safepoint))
(defun %interp-safepoint () nil)

;;; Forward references to specials defined later: *MVM-LAST-MV* at the bottom
;;; of this file; *SYMBOL-FUNCTION-TABLE* in the image bridge source
;;; (cl-eval.lisp), which is not host-loaded here.  Declaring them special up
;;; front keeps SBCL from warning on the guarded uses above their definition.
(declaim (special *symbol-function-table* *mvm-last-mv*))

;;; Tag constants and helpers

(defconstant +tag-fixnum+ 0)
;; +TAG-CONS+ / +TAG-OBJECT+: per target (target.lisp TARGET-TAG-SCHEME).
;; NIL/T immediates must match the COMPILER's representation (compiler.lisp
;; +nil-value+ #xDEAD0001 / +t-value+ #xDEAD1009), not the obsolete 0/2 fixnum
;; model.  Truthiness is "not NIL": every value except #xDEAD0001 (and host
;; Lisp NIL) is true.  Comparison opcodes in the compiler build their T as
;; (nil | 8) = #xDEAD0009 — also non-NIL, so truthy.  mvm-nil-p must therefore
;; key on #xDEAD0001 exactly.
(defconstant +mvm-nil+ +nil-value+)
(defconstant +mvm-t+   +t-value+)
;; The LI arm recognises NIL and T by their wire bytes (little-endian in the
;; bytecode): both share NIL's page's top half (#xDEAD, or the 68k Mac's RAM
;; page), then NIL's low half, or T's byte 1 and its tag byte.
(defconstant +mvm-nil-b3+ (logand (ash +nil-value+ -24) #xFF))
(defconstant +mvm-nil-b2+ (logand (ash +nil-value+ -16) #xFF))
(defconstant +mvm-nil-b1+ (logand (ash +nil-value+ -8) #xFF))
(defconstant +mvm-nil-b0+ (logand +nil-value+ #xFF))
(defconstant +mvm-t-b1+ (logand (ash +t-value+ -8) #xFF))
(defconstant +mvm-t-low-byte+ (logand +t-value+ #xFF))

(declaim (inline tag-fixnum untag-fixnum mvm-nil-p mvm-boolean))
(defun tag-fixnum (n) (ash n 1))
(defun untag-fixnum (tagged) (ash tagged -1))
(defun mvm-nil-p (val) (or (null val) (eql val +mvm-nil+)))
(defun mvm-boolean (b) (if b +mvm-t+ +mvm-nil+))

;; GC-safe register access (unified representation, WS1).  The interpreter
;; operates on RAW WORDS, but storing a raw pointer-word as a Lisp integer hides
;; it from the moving collector (it looks like a fixnum) -> stale after a
;; collection.  Fix: the regs vector slots hold REAL VALUES (so GC traces/updates
;; pointers normally, no collector changes), and these accessors convert with the
;; single-shift reinterprets: reg-get returns the slot value's raw word,
;; reg-set stores a raw word as the value it denotes.  Round-trips for fixnum,
;; cons, object, nil, t.  (Transient fast-path MASK words become bogus pointer
;; values briefly, but are consumed before the next allocation, so no GC scans
;; them; the conservative kind-bitmap gate also rejects such non-object-starts.)
(declaim (inline reg-get reg-set))
(defun reg-get (regs v) (%val->word (svref regs v)))
(defun %interp-fpd-cmp (lt a b)
  "The :FPD-LT (LT true) / :FPD-LE result for host doubles A and B: 1 or 0."
  (if (if lt (< a b) (<= a b)) 1 0))

(defun reg-set (regs v w) (setf (svref regs v) (%word->val w)))

;; Store the NIL / T IMMEDIATES into a register slot WITHOUT going through
;; %word->val.
;;
;; The regs vector holds VALUES, and the value denoted by word #xDEAD0001 is
;; exactly NIL (and #xDEAD1009 exactly T), so these are what reg-set already
;; computes on a 62-bit tower — a semantic no-op there.
;;
;; They are NOT a no-op on a 30-bit one.  #xDEAD0001 is 3735879681, far past
;; that fixnum range, so the constant is a BIGNUM in-image; %word->val is an
;; unguarded `:sar' by 1 (MVM Active Limitation 8), which shifts the bignum's
;; HEAP POINTER rather than its value.  VN — the register compile-nil moves
;; from for every NIL an mvm-eval-compiled form produces — therefore held
;; garbage: not NIL, not a cons.  `(eval '(cons 2 nil))' built (2 . <garbage>)
;; and every list built under mvm-eval carried one extra element, which is
;; what made a runtime DEFMACRO expand to (+ 41 1 NIL).
(defun reg-set-nil (regs v) (setf (svref regs v) nil))
(defun reg-set-t   (regs v) (setf (svref regs v) t))
(defun reg-set-boolean (regs v b) (if b (reg-set-t regs v) (reg-set-nil regs v)))

;; Is register V NIL?  Tests the slot's VALUE instead of asking
;; `(mvm-nil-p (reg-get regs v))'.
;;
;; That round trip is not equivalent on a 32-bit word.  reg-get is %val->word,
;; a shift LEFT by one, and NIL's word #xDEAD0001 does not survive it: the top
;; bit is shifted out and the result read back as a tagged fixnum is the SIGNED
;; interpretation, -559087615, which no longer `eql's +mvm-nil+ (3735879681).
;; Computed both ways rather than by hand:
;;     64-bit  %val->word(NIL) -> 3735879681  = +mvm-nil+   -> NIL is NIL
;;     32-bit  %val->word(NIL) -> -559087615 /= +mvm-nil+   -> NIL is NOT NIL
;; So on i386 every BNULL fell through and every BNNULL branched.  What that
;; broke was HANDLER-CASE under eval: the compiled form is
;; `trap SETJMP (VR:=NIL) / mov d,VR / BNNULL d,handler', so the handler ran on
;; the NORMAL path, no clause matched a NIL *current-condition*, and the
;; dispatch's `(t (%hc-longjmp))' fallback fired TRAP #x0511 on an empty
;; handler stack -- "MVM LONGJMP with no active handler-case", for a body that
;; could not signal at all.
;;
;; Same family as VN holding garbage (reg-set-nil above) and as CONSP seeing
;; NIL's low nibble as the cons tag: NIL's bit pattern is a perfectly ordinary
;; value on a 32-bit word, so it must never be recovered by arithmetic.
(defun reg-nil-p (regs v) (null (svref regs v)))

;; Raw-wrapping fixnum add/sub for op-add / op-sub.  Native :add/:sub run
;; hardware ADD/SUB on the 64-bit register words (each = value<<1) and let the
;; result WRAP at int64 — that wrap is LOAD-BEARING: bignum-add/sub limb
;; carry/borrow detection relies on two ~2^62 limbs summing to a "negative"
;; wrapped fixnum value to signal the carry (see %add-limbs-mag in cl-eval).
;; So op-add/op-sub must reproduce native's int64 wrap, NOT return a host-exact
;; promoted sum (that would give the true value / promote to a bignum and break
;; the carry contract).
;;
;; The FIX must not re-hit the bug it repairs, and must not depend on the
;; boundary correctness of the in-image bignum tower.  Both are solved by using
;; `%fixnum-+` / `%fixnum--` on the register VALUES directly.  interp.lisp is
;; compiled to NATIVE code and runs natively (only mvm-eval'd code runs through
;; mvm-interpret), so these primops emit the very same native :add / :sub
;; hardware instructions — with the identical int64 wrap — that the mvm-eval
;; opcode is modelling.  There is NO promotion, NO bignum intermediate, and NO
;; recursion back into this handler.  The old `(+ (reg-get va) (reg-get vb))`
;; instead round-tripped each operand through %val->word (SHL 1): for a fixnum
;; VALUE near 2^62, value<<1 already sets bit 63, so the compiled :shl's
;; value<<2 intermediate overflowed the register and the following :sar read
;; garbage — collapsing `(+ -3 4611686018427387900)` to -7 under mvm-eval while
;; native was correct.  Taking the slot VALUE straight into %fixnum-+ avoids
;; the extra shift entirely, so the wrap happens exactly once, in hardware.
;; Bitwise AND/OR/XOR on two register VALUES.  For two fixnums the word op is
;; the value op (2a op 2b = 2(a op b) for and/or/xor), so compute it in value
;; space: the reg-get round trip is %val->word, a SHL that overflows for
;; |value| >= 2^61, which made (logior 0 most-positive-fixnum) => -1 under
;; mvm-interpret while native was right.  Anything else (a pointer word) keeps
;; the word-level path.
;;; ------------------------------------------------------------
;;; EXACT WORDS.  The registers hold Lisp VALUES; an op on the machine WORD has
;;; to get from one to the other.  %val->word / %word->val (REG-GET / REG-SET)
;;; do that with one native shift, so they only work while the word itself
;;; fits a Lisp fixnum -- and it does not: a machine word is TWO bits wider
;;; than a fixnum value.  On the 30-bit tower every fixnum with |v| >= 2^29 has
;;; a word past 2^30, and REG-GET of it wrapped.  Measured: `(ash 16388 16)`
;;; in eval'd code printed a heap address on i386 and RV32, and so did every
;;; tag test (TEST v <word 1>) on such a value.
;;;
;;; So: a fixnum's word is computed EXACTLY as (* 2 v) -- generic arithmetic,
;;; a bignum if need be; a word is WRAPPED to the machine width the way the
;;; hardware wraps it; and it is stored back EXACTLY: an even word is the
;;; fixnum w/2, an odd one is built with the native raw add (below).
;;; Every machine word has an exact form here, including the ones a Lisp
;;; fixnum cannot hold (an odd word >= 2^30 on the 30-bit tower, e.g. a bignum
;;; pointer OR'd with a mask in a tag test): the NATIVE raw add builds and
;;; takes apart any bit pattern.  RAW1 is the register object whose bits are 1.
;;;
;;; WIDE WORDS.  An EVEN word past the fixnum range -- a fixnum's word shifted
;;; left, as compile-mul's and compile-ash's range checks do (SHL, SAR back,
;;; CMP) -- is held the way native code holds it: the fixnum-tagged bit
;;; pattern, out of range (a WIDE fixnum), built and read with raw adds of
;;; MOST-POSITIVE-FIXNUM.  It used to be stored as the BIGNUM w/2, and
;;; %MVM-WORD of a non-fixnum reads its BITS, so the next SAR shifted the
;;; bignum's heap POINTER: `(* i 7)' in an interpreted loop on i386 faulted
;;; once a bignum landed at an address with bit 21 set (SHL 21 / SAR 21 of
;;; i >= 32768), and the iteration it died at moved with the heap.  An ODD
;;; word past the range had the same flaw ((ash (- w 1) -1) a bignum).
(defun %mvm-narrow-fixnum-p (v)
  "Is V a fixnum IN RANGE (not a wide machine word with a fixnum's tag)?"
  (and (typep v 'fixnum) (<= most-negative-fixnum v most-positive-fixnum)))

(defun %mvm-word (v)
  "The machine word of register VALUE V, as an exact integer."
  (cond ((%mvm-narrow-fixnum-p v) (* v 2))
        ;; a wide even word: two raw steps of MOST-POSITIVE-FIXNUM's word
        ;; (2M) bring it into range; w = 2v' +/- 4M
        ((typep v 'fixnum)
         (let ((m most-positive-fixnum))
           (if (> v m)
               (+ (* 2 (%fixnum-- (%fixnum-- v m) m)) (* 4 m))
               (- (* 2 (%fixnum-+ (%fixnum-+ v m) m)) (* 4 m)))))
        ;; V's bits are odd (every non-fixnum is): bits - 1 is an even word,
        ;; which the raw subtract hands back as a fixnum, narrow or wide.
        (t (+ 1 (%mvm-word (%fixnum-- v (%word->val 1)))))))

(defun %mvm-word-order (a b)
  "How the machine words of register values A and B compare, as CMP finds them: -1, 0 or 1.
   A register may hold a raw word -- a byte just loaded, say -- whose low bits look like a
   pointer's, so this never looks behind A or B: INTEGERP of the byte 9 read a header at
   address 0.  A non-fixnum's word is odd; less one it is a fixnum's (see %MVM-WORD)."
  (if (eq a b)
      0
      (let* ((fa (typep a 'fixnum)) (fb (typep b 'fixnum))
             (x (if fa a (%fixnum-- a (%word->val 1))))
             (y (if fb b (%fixnum-- b (%word->val 1)))))
        (declare (type fixnum x y))
        (cond ((< x y) -1)
              ((> x y) 1)
              ;; the same but for the low bit: the fixnum is the smaller
              (fa -1)
              (t 1)))))

(defun %mvm-wrap-word (w)
  "W wrapped to a signed machine word: +fixnum-bits+ + 2 bits (32 / 64)."
  ;; A machine word is two bits wider than a fixnum, so EVERY fixnum W is
  ;; already a signed machine word: return it.  Only a bignum W can wrap.
  ;; Without this every SHL / INC / DEC built the bignum modulus 2^64 and
  ;; took a bignum MOD -- ~40% of all time in an interpreted loop.
  (if (typep w 'fixnum)
      w
      (let* ((m (ash 1 (+ +fixnum-bits+ 2)))
             (r (mod w m)))
        (if (>= r (ash m -1)) (- r m) r))))

(defun %mvm-word->val (w)
  "The register object whose machine word is W (exact, machine-width)."
  (cond ((oddp w)
         ;; the value whose bits are w-1, then the raw add of RAW1 makes them w
         (%fixnum-+ (%mvm-word->val (- w 1)) (%word->val 1)))
        ((typep (ash w -1) 'fixnum) (ash w -1))
        ;; wide (see %MVM-WORD): w -/+ 4M is in range; two raw adds of M
        ((> w 0)
         (let ((m most-positive-fixnum))
           (%fixnum-+ (%fixnum-+ (ash (- w (* 4 m)) -1) m) m)))
        (t
         (let ((m most-positive-fixnum))
           (%fixnum-- (%fixnum-- (ash (+ w (* 4 m)) -1) m) m)))))

(defun %mvm-put-word (regs vd w)
  "Store machine word W (an exact integer, already machine-width) into VD."
  (setf (svref regs vd) (%mvm-word->val w)))

;;; ---- W32 semantics (docs/w32.md; spec 4.4, C4) ---------------------------
;;; Defined on the MATHEMATICAL value: a W32 operand is an integer in
;;; [0, 2^32), "mod" is mod 2^32, a shift count is 0..31 (the compiler
;;; guarantees it), and ltu/lts/eq/hi16/lo16 answer FIXNUMS.  These are the
;;; reference every translator's arm is tested against.
(defun %w32-s32 (x) (if (>= x #x80000000) (- x #x100000000) x))
(defun %w32-binop (op a b)
  (cond ((eql op #.+op-w32-add+)   (logand (+ a b) #xFFFFFFFF))
        ((eql op #.+op-w32-sub+)   (logand (- a b) #xFFFFFFFF))
        ((eql op #.+op-w32-mul+)   (logand (* a b) #xFFFFFFFF))
        ((eql op #.+op-w32-mulhu+) (ash (* a b) -32))
        ((eql op #.+op-w32-and+)   (logand a b))
        ((eql op #.+op-w32-or+)    (logior a b))
        ((eql op #.+op-w32-xor+)   (logxor a b))
        ((eql op #.+op-w32-ltu+)   (if (< a b) 1 0))
        ((eql op #.+op-w32-lts+)   (if (< (%w32-s32 a) (%w32-s32 b)) 1 0))
        ((eql op #.+op-w32-eq+)    (if (= a b) 1 0))
        ;; join: A and B are FIXNUMS 0..65535, the two halves
        (t                         (logand (+ (ash a 16) b) #xFFFFFFFF))))
(defun %w32-unop (op a)
  (cond ((eql op #.+op-w32-not+)      (logxor a #xFFFFFFFF))
        ;; from-fix: A is a FIXNUM; its value mod 2^32, two's complement
        ((eql op #.+op-w32-from-fix+) (logand a #xFFFFFFFF))
        ((eql op #.+op-w32-hi16+)     (ash a -16))
        (t                            (logand a #xFFFF))))      ; lo16
(defun %w32-shift (op a n)
  (cond ((eql op #.+op-w32-shl+) (logand (ash a n) #xFFFFFFFF))
        ((eql op #.+op-w32-shr+) (ash a (- 0 n)))
        ((eql op #.+op-w32-sar+) (logand (ash (%w32-s32 a) (- 0 n)) #xFFFFFFFF))
        (t                       (logand (logior (ash a n) (ash a (- n 32))) #xFFFFFFFF))))
(defun %w32-step-rrr (regs bc pc op)
  "(op Vd Va Vb): set Vd, return the next PC."
  (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
    (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
      (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
        (setf (svref regs vd) (%w32-binop op (svref regs va) (svref regs vb)))
        npc3))))
(defun %w32-step-rr (regs bc pc op)
  (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
    (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
      (setf (svref regs vd) (%w32-unop op (svref regs vs)))
      npc2)))
(defun %w32-step-ri (regs bc pc op)
  (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
    (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
      (multiple-value-bind (n npc3) (%ifetch-byte bc npc2)
        (setf (svref regs vd) (%w32-shift op (svref regs vs) n))
        npc3))))

(defun %mvm-untag-value (v)
  "untag(word(V)) -- the fixnum V itself when it is one, without a round trip."
  (if (%mvm-narrow-fixnum-p v) v (ash (%mvm-word v) -1)))

(defun %mvm-bitop-words (op a b)
  (if (and (typep a 'fixnum) (typep b 'fixnum))
      (cond ((eql op 0) (logand a b))
            ((eql op 1) (logior a b))
            (t (logxor a b)))
      ;; Mixed (a fixnum against a mask/pointer word): exact words, and the
      ;; result stored by parity -- %val->word of a large fixnum wrapped.
      (let* ((wa (%mvm-word a)) (wb (%mvm-word b))
             (w (cond ((eql op 0) (logand wa wb))
                      ((eql op 1) (logior wa wb))
                      (t (logxor wa wb)))))
        (%mvm-word->val w))))

(declaim (inline %mvm-wrap-tagword-add %mvm-wrap-tagword-sub))
(defun %mvm-wrap-tagword-add (a b) (%fixnum-+ a b))
(defun %mvm-wrap-tagword-sub (a b) (%fixnum-- a b))

;;; Interpreter state

(defparameter *mvm-trace* nil)  ; when non-nil, mvm-interpret prints each opcode

;; Runtime-call bridge (unified-representation WS1): CALL targets at or above this
;; base are not in-module bytecode offsets but indices into the interpreter's
;; RUNTIME-TABLE (synthetic-offset -> native function name).  op-call funcalls the
;; real native function with %word->val'd args — the no-marshalling path proven in
;; WS1.0.  Base is far above any real mvm-eval module size and fits in a u32.
(defconstant +mvm-runtime-call-base+ #x40000000)

(defun %mvm-runtime-fallback-name (name)
  "The BARE key %MVM-RESOLVE-RUNTIME-FN falls back to for a package-qualified
   NAME (PKG::NAME), or NIL when NAME has none or must not take it."
  (let ((n (length name)) (i 0) (cut nil))
    (loop
      (when (>= (+ i 1) n) (return))
      (when (and (char= (char name i) #\:) (char= (char name (+ i 1)) #\:))
        (setq cut (+ i 2)) (return))
      (setq i (+ i 1)))
    ;; Not for a name that shadows a CL external: its bare entry is
    ;; CL's function, and P::LDB is not CL:LDB -- see %FN-INFO-FOR-KEY.
    (and cut (< cut n)
         ;; nor for a non-kernel symbol named like a kernel function:
         ;; it is its own symbol, never the kernel's (cl-eval.lisp)
         (not (and (fboundp '%shadows-cl-name-p)
                   (let* ((kp (%find-package-internal (subseq name 0 (- cut 2))))
                          (s (and kp (find-symbol (subseq name cut) kp))))
                     (and s (funcall '%shadows-cl-name-p s)))))
         (let ((nm (subseq name cut)))
           (unless (and (not (%kernel-home-pkg-name-p (subseq name 0 (- cut 2))))
                        *kernel-fn-names* (gethash nm *kernel-fn-names*))
             nm)))))

(defun %mvm-resolve-runtime-fn (name)
  "Resolve a native function by NAME (string) via the symbol-function table.
   A package-qualified key (PKG::NAME — what the compiler emits for a symbol
   whose home package folds, MODUS.MVM included) falls back to its BARE name,
   the same strict-superset rule %FN-INFO-FOR-KEY applies at compile time.
   Without it a self-hosting image's read-time #.(compute-name-hash ...) —
   read in a runtime-created MODUS.MVM — resolved MODUS.MVM::COMPUTE-NAME-HASH,
   found nothing, and the reader dropped 114 forms the host compiled."
  (and (boundp '*symbol-function-table*)
       *symbol-function-table*
       (or (gethash name *symbol-function-table*)
           (let ((nm (%mvm-runtime-fallback-name name)))
             (and nm (gethash nm *symbol-function-table*)))
           (%mvm-resolve-symbol-fn name))))

;;; A NAME THE TABLE NEVER HAD.  Compiling a call to a baked function under its
;;; own symbol -- SB-EXT:POSIX-GETENV, defined in the image, in a package that
;;; exists at boot -- enters PKG::NAME in *SYMBOL-FUNCTION-TABLE* as a side
;;; effect of the compile.  A FASL replay compiles nothing, so the same module,
;;; replayed in a fresh process, called a name the table did not hold:
;;; UNDEFINED-FUNCTION POSIX-GETENV on every warm load after the first (the
;;; ANSI driver test/ansi-upstream/shard.lisp, a one-line file).  So a miss on
;;; a qualified name asks the symbol itself -- found, never interned -- and
;;; enters its function as that compile would have.
(defun %mvm-resolve-symbol-fn (name)
  "The function of the symbol PKG::NAME names, entered in *SYMBOL-FUNCTION-TABLE*
   under NAME; NIL when NAME is not qualified, or its symbol is absent or unbound."
  (let ((n (length name)) (i 0) (cut nil))
    (loop
      (when (>= (+ i 1) n) (return))
      (when (and (char= (char name i) #\:) (char= (char name (+ i 1)) #\:))
        (setq cut i) (return))
      (setq i (+ i 1)))
    (when (and cut (> cut 0) (< (+ cut 2) n))
      (let* ((pkg (%find-package-internal (subseq name 0 cut)))
             (sym (and pkg (find-symbol (subseq name (+ cut 2)) pkg)))
             (fn (and sym (fboundp sym) (not (macro-function sym)) (not (special-operator-p sym))
                      (symbol-function sym))))
        (when (functionp fn)
          (puthash name *symbol-function-table* fn)
          fn)))))

(defun %mvm-runtime-key (name)
  "The symbol-function-table KEY that %MVM-RESOLVE-RUNTIME-FN resolves NAME
   through: NAME itself, or its bare fallback.  NAME when neither is defined.
   Native code links a callee's stub, cell or thunk under this key, because it
   is the key a redefinition invalidates: a MODUS-INT DEFUN is keyed bare, so a
   caller linked under \"MODUS-INT::F\" never saw F redefined."
  (if (and name (boundp '*symbol-function-table*) *symbol-function-table*
           (not (gethash name *symbol-function-table*)))
      (let ((nm (%mvm-runtime-fallback-name name)))
        (if (and nm (gethash nm *symbol-function-table*)) nm name))
      name))

(defun %rt-stub-count (runtime-table)
  "Number of runtime stubs in RUNTIME-TABLE: keys #x40000000, +1, ... are
   contiguous.  Not HASH-TABLE-COUNT, which also counts the stubs' cache cells
   (negative keys, see %MVM-RT-CELL-FN)."
  (let ((n 0))
    (loop
      (unless (gethash (+ +mvm-runtime-call-base+ n) runtime-table) (return n))
      (setq n (+ n 1)))))

(defun %mvm-rt-entry-1 (runtime-table n)
  "The runtime stub the CALL / FN-ADDR target at PC names, as (NAME . CELL),
   from a vector RUNTIME-TABLE keeps under :RT-VEC, indexed by the stub's
   number.  The target itself is +MVM-RUNTIME-CALL-BASE+ + n: a BIGNUM on a
   30-bit tower, so forming it from the bytes, comparing it, hashing it and
   negating it for the cell was most of an interpreted call on a 68000 Mac.  N
   comes from the bytes; an entry is made on the stub's first call.  The FASL
   writer keeps only positive integer keys and the JIT's callee scan only
   string values, so neither sees the vector."
  (let ((vec (gethash :rt-vec runtime-table)))
    (unless (and (simple-vector-p vec) (< n (length vec)))
      (let ((new (make-array (max (+ n 1) (%rt-stub-count runtime-table)) :initial-element nil)))
        (when (simple-vector-p vec) (replace new vec))
        (setf (gethash :rt-vec runtime-table) new)
        (setq vec new)))
    (or (svref vec n)
        (let ((target (+ +mvm-runtime-call-base+ n)))
          (setf (svref vec n)
                (cons (gethash target runtime-table) (gethash (- target) runtime-table)))))))

;;; A WORKER FILLS A SHARED MODULE'S STUB CACHE UNDER THE RUNTIME LOCK, as it makes a
;;; shared table's pair (prelude.lisp, %HT-DICT-PAIR).  A module's RUNTIME-TABLE is
;;; the thread's that compiled it -- main's, for a DEFUN of the script -- and its
;;; :RT-VEC vector and (NAME . CELL) entries are made on a stub's FIRST call.  When
;;; that call came on a worker they were the worker's own objects stored into main's
;;; table, which the shared-store guard refuses ("a thread stored one of its own
;;; objects into shared memory" at %MVM-RT-ENTRY): measured on AArch64, a thread
;;; started from a DEFVAR's initform, whose body was even (+ 1 2), died before its
;;; first form, while the same thread started from a LET -- after main had already
;;; called through those stubs -- ran.  Inside the lock the vector and conses come
;;; from the lock arena; a hit needs no lock, and main, a process with no threads,
;;; and a worker's own table are unchanged.
(defun %mvm-rt-entry (runtime-table bc pc)
  "The runtime stub the CALL / FN-ADDR target at PC names, as (NAME . CELL) --
   %MVM-RT-ENTRY-1, under the runtime lock when a worker fills a table not its
   own."
  (declare (type (simple-array (unsigned-byte 8) (*)) bc))
  (let* ((n (+ (* (- (aref bc (+ pc 3)) #x40) 16777216) (* (aref bc (+ pc 2)) 65536)
               (* (aref bc (+ pc 1)) 256) (aref bc pc)))
         (vec (gethash :rt-vec runtime-table)))
    (or (and (simple-vector-p vec) (< n (length vec)) (svref vec n))
        (if (or (eql (mem-ref #x10000DB8 :u32) 0) (eql (%dynb-block) 0)
                (%own-region-object-p runtime-table))
            (%mvm-rt-entry-1 runtime-table n)
            (progn
              (%rt-enter)
              (unwind-protect (%mvm-rt-entry-1 runtime-table n)
                (%rt-leave)))))))

(defun %mvm-rt-target-p (runtime-table bc pc)
  "Is the u32 target at PC a runtime stub (>= +MVM-RUNTIME-CALL-BASE+, #x40000000)?
   Its top byte says so, without forming the number."
  (declare (type (simple-array (unsigned-byte 8) (*)) bc))
  (and runtime-table (>= (aref bc (+ pc 3)) #x40)))

(defun %mvm-rt-cell-fn-1 (cell name)
  "%MVM-RT-CELL-FN with the stub's cache cell in hand."
  (if (consp cell)
      (let ((pair (car cell)))
        (if (and (consp pair) (cdr pair))
            (cdr pair)
            (let ((p (and (boundp '*symbol-function-table*)
                          *symbol-function-table*
                          (stringp name)
                          (%gethash-pair name *symbol-function-table*))))
              (if (and (consp p) (cdr p))
                  (progn (rplaca cell p) (cdr p))
                  (%mvm-resolve-runtime-fn name)))))
      (%mvm-resolve-runtime-fn name)))

(defun %interp-undefined-call (entry name)
  "The function to call for the runtime call ENTRY, whose callee NAME is undefined: signal
   UNDEFINED-FUNCTION with SBCL's restarts, as compiled code's bridge does
   (%JIT-BRIDGE-UNDEFINED).  CONTINUE looks the name up again -- a handler that has just
   defined it resumes the call in place, and one that has not is asked again; USE-VALUE calls
   the function it is given.  The interpreter used to signal with no restarts, so a handler
   that could supply the function -- cortez's resolver, pulling a definition on demand -- had
   nothing to resume, and EVAL'd code alone failed where compiled code went on."
  (loop
    (restart-case (error (quote undefined-function) :name (%runtime-fn-name-symbol name))
      (continue ()
        :report "Retry calling the function."
        (let ((f (%mvm-rt-cell-fn-1 (cdr entry) name)))
          (when f (return f))))
      (use-value (f)
        :report "Call a function given in its place."
        (return (if (functionp f) f (fdefinition f)))))))

(defun %setf-fallback-callable-p (name)
  "True when the SET-NAME a SETF site of accessor NAME falls back to can be
   called, looked for as that call looks for it.  True as well when there is no
   telling (NAME uninterned): the call itself then says."
  (let ((pkg (symbol-package name)))
    (or (null pkg)
        (let ((setter (find-symbol (concatenate 'string "SET-" (symbol-name name)) pkg)))
          (or (null setter)
              (let ((*mvm-eval-runtime-p* t))
                (%mvm-resolve-runtime-fn (%rt-fn-name setter)))
              (fboundp setter))))))

(defun %setf-undefined-setter (site name)
  "Signal UNDEFINED-FUNCTION for (SETF NAME), as SBCL does, from the SETF site
   whose cache cons is SITE, with the restarts of any undefined call; the answer
   is what the site calls, new value first.  It used to be reported as SET-NAME,
   so a handler that supplies definitions on demand was asked for a function
   that exists nowhere."
  (restart-case (error (quote undefined-function) :name (list 'setf name))
    (continue ()
      :report "Retry calling the function."
      (%setf-site-setter site name))
    (use-value (f)
      :report "Call a function given in its place."
      (if (functionp f) f (fdefinition f)))))

(defun %undefined-call-stub (name)
  "A function that stands for the undefined NAME in a native tier's call cell
   (jit-i386-native.lisp and its siblings): called before NAME is defined, it signals
   UNDEFINED-FUNCTION as %INTERP-UNDEFINED-CALL does, under the name -- the cell held NIL
   once, and the error said \"The function NIL is undefined\".  One taken as #'NAME calls
   the definition made since."
  (lambda (&rest args)
    (apply (or (%mvm-resolve-runtime-fn name) (%interp-undefined-call (list name) name))
           args)))

(defun %mvm-rt-cell-store-p-1 (cell name)
  "%MVM-RT-CELL-STORE-P with the stub's cache cell in hand."
  (if (consp cell)
      (let ((v (cdr cell)))
        (if (eql v 0)
            (let ((r (if (%mvm-store-fn-name-p name) t nil)))
              (rplacd cell r)
              r)
            v))
      (%mvm-store-fn-name-p name)))

(defun %mvm-rt-cell-fn (runtime-table target name)
  "The native function a runtime stub TARGET calls, through the stub's cache
   cell: the (pair . store-p) cons mvm-eval made under key (- TARGET) when it
   built RUNTIME-TABLE.  The cell caches the *SYMBOL-FUNCTION-TABLE* entry
   CONS, which PUTHASH updates in place, so a redefinition is seen with no
   invalidation; only the first call per stub pays the string-keyed lookup
   (an EQUAL hash of the whole name, ~10% of a Quicklisp load when every
   interpreted call paid it).  Only a direct key hit is cached; the bare-name
   fallback, and tables built without cells, resolve every time.  The
   interpreter reaches the cell through %MVM-RT-ENTRY instead."
  (%mvm-rt-cell-fn-1 (gethash (- target) runtime-table) name))

(defun %mvm-rt-cell-store-p (runtime-table target name)
  "%MVM-STORE-FN-NAME-P of the stub's NAME, memoized in its cache cell's CDR
   (0 = not yet asked; the answer depends on NAME alone)."
  (%mvm-rt-cell-store-p-1 (gethash (- target) runtime-table) name))

(defconstant +num-vregs+ 23)

(defvar *nlx-state-serial* 0)
;;; The interpreter runs at boot BEFORE INIT-ALL-GLOBALS (e.g. %DEFGENERIC ->
;;; EVAL from %INIT-MAKE-LOAD-FORM), when *NLX-STATE-SERIAL* is still NIL
;;; (CLAUDE.md limitation 7).  (INCF NIL) only "works" because generic + does
;;; a raw word add on a non-number (unchecked -- test/numeric-type-checks.lisp
;;; says why); don't depend on that, count from 0 here.
(defun %nlx-next-serial ()
  (setq *nlx-state-serial*
        (if (integerp *nlx-state-serial*) (+ *nlx-state-serial* 1) 1)))

(defstruct (mvm-state (:conc-name mvm-))
  (regs    (make-array +num-vregs+ :initial-element 0) :type simple-vector)
  (stack   nil :type list)
  ;; Compare result: -1 / 0 / 1 (lt / eq / gt).  Were the keywords :LT :EQ
  ;; :GT -- and in image code every keyword literal is a %INTERN-KEYWORD
  ;; call (lock + GETHASH), so every CMP/TEST and every conditional branch
  ;; paid one.
  (flags   0 :type fixnum)
  ;; MEMORY / PERCPU / IO-PORTS are created on first WRITE (%mvm-ensure-*):
  ;; every interpreter entry -- every call through a trampoline -- built all
  ;; three hash tables, and only save-ctx / percpu / port ops ever touch them.
  ;; (Held back once because it made the ANSI adjust-array cluster crash; the
  ;; cause was a rank-0 ADJUST-ARRAY heap overrun that allocation order merely
  ;; exposed -- fixed in cl-clos.lisp.)
  (memory  nil)
  ;; NO "HEAP" RETENTION LIST.  There used to be one: every op-cons /
  ;; op-alloc-cons / op-alloc-obj / -array / -string / -u8 pushed its fresh
  ;; object onto a `heap' list slot, commented "keep alive (anti-collection)".
  ;; That list was WRITE-ONLY — nothing in the tree ever read, trimmed or reset
  ;; it — so it retained every object an interpreted run ever allocated, for the
  ;; life of the state.  An unbounded leak: 200K interpreted list/array
  ;; allocations peaked at 490MB RSS with the list, 20MB without it.
  ;;
  ;; It was also INEFFECTIVE for the hazard it was written to cover.  That
  ;; hazard is real: the MEMORY hash below stores simulated memory as split raw
  ;; BYTES (mem-write-byte masks #xFF), so a heap pointer written to simulated
  ;; memory is invisible to the collector.  But Cheney COPIES — retaining an
  ;; object does not stop it moving, and the raw word reassembled out of MEMORY
  ;; still names the stale from-space address.  Retention bought leak, not
  ;; safety.  (The MV region already got the real fix: it is routed to the
  ;; value-domain MV-VALS vector below, precisely so the GC traces it.)
  ;;
  ;; What makes dropping the list safe is that REGS is a simple-vector holding
  ;; VALUES (reg-set = %word->val), so the collector traces registers directly
  ;; and updates them across a move.  Anything an interpreted program can still
  ;; reach is reachable from there or from the object graph.  If a future opcode
  ;; needs to stash a heap value outside REGS, give it a value-domain slot like
  ;; MV-VALS — do not bring back a retention list.
  (halted  nil :type boolean)
  (call-stack nil :type list)
  (percpu  nil)
  (interrupts-enabled t :type boolean)
  (io-ports nil)
  ;; Calling-convention registers (native: RAX=nargs, a closure-env reg, and
  ;; the MV-COUNT slot).  Modeled as state fields so set/get-nargs, set/get-cenv,
  ;; and set-mv-count have somewhere to live.
  (nargs    0)
  (cenv     nil)
  (mv-count 1)
  ;; Simulated MV slots (#x10000090 count + #x10000098.. extras) in VALUE
  ;; domain.  Slot 0 = the count word's value; slots 1..20 = the extra
  ;; values.  These USED to live as raw byte-split words in the MEMORY hash
  ;; — a heap pointer stored there was invisible to the moving GC, so any
  ;; collection between a callee's op-values write and the caller's read
  ;; (e.g. the cons-per-element loop in %mvm-collect-mv-secs) stranded the
  ;; not-yet-read extras at their old from-space addresses.  Same class as
  ;; the op-set-cenv raw-word bug (and the native trampoline's MV-area
  ;; root-scan fix).  Probe: 700K interpreted 3-valued heap-value returns
  ;; under ~2.5KB/iter alloc pressure = bad=58 (hash words) vs bad=0
  ;; (value vector).
  (mv-vals (make-array 21 :initial-element 0) :type simple-vector)
  ;; handler-case / catch / throw setjmp-longjmp stack.  Each entry is a
  ;; "jmp-buf": the bytecode resume-PC for the matching SETJMP (TRAP #x0510)
  ;; plus the snapshot of dynamic interp state to restore on LONGJMP (TRAP
  ;; #x0511 / a host condition signalled by a bridged `error`/`throw` call).
  ;; LONGJMP pops the top entry, restores the snapshot, sets pc to resume-PC
  ;; and VR to a non-NIL marker so the handler-case's `:bnnull` takes the
  ;; handler path (mirroring the native setjmp's non-zero return).
  (handlers nil :type list)
  (serial (%nlx-next-serial)))

;; A jmp-buf saved by SETJMP (TRAP #x0510): everything the interpreter needs to
;; resume the handler-case body's setjmp point after a LONGJMP.  pc is the
;; bytecode offset of the instruction AFTER the setjmp trap (where the native
;; code does `mov dest,VR; bnnull dest,handler`); the rest is dynamic interp
;; state captured so the unwind restores the operand stack / call frames / the
;; calling-convention scratch registers to exactly the setjmp-time values.
(defvar *nlx-trace* nil
  "When T, print a line at every interp SETJMP/LONGJMP/CLEAR-HANDLER.")

(defstruct (mvm-jmpbuf (:conc-name mvm-jb-))
  (pc         0   :type fixnum)
  (stack      nil :type list)
  (call-stack nil :type list)
  (vfp        0)
  (nargs      0)
  (cenv       nil)
  (mv-count   1))

(defun %mvm-ensure-memory (state)
  (or (mvm-memory state) (setf (mvm-memory state) (make-hash-table :test 'eql))))
(defun %mvm-ensure-percpu (state)
  (or (mvm-percpu state) (setf (mvm-percpu state) (make-hash-table :test 'eql))))
(defun %mvm-ensure-io-ports (state)
  (or (mvm-io-ports state) (setf (mvm-io-ports state) (make-hash-table :test 'eql))))

(declaim (inline vref vset))
(defun vref (state reg) (svref (mvm-regs state) reg))
(defun vset (state reg val) (setf (svref (mvm-regs state) reg) val))
(defsetf vref vset)

;;; Memory helpers

;; REAL memory, not a simulation.  The MVM's LOAD/STORE are ordinary machine
;; loads and stores — x64 emits `MOVZX r64,byte [addr]` / `MOV [addr],r8`,
;; aarch64 `LDRB/STRB` — and the interpreter is itself native code, so it can
;; and must perform the same access.  These used to key a per-STATE hash table,
;; which made every interpreted `(setf (mem-ref A :u8) v)` a SILENT NO-OP: the
;; write landed in a throwaway hash that MVM-INTERPRET discards when it
;; returns, and the next form's fresh state read the address back as 0.  That
;; manufactures FALSE PASSES — a probe that scribbles on a live structure and
;; then "observes" that the structure still parses has in fact written nothing
;; (task #272; it nearly shipped as a robustness result in #271).  Same family
;; as the SHR/SAR word-level fix: a simulation that is "safer" than the ISA is
;; still a divergence from it.
;;
;; The one deliberate deviation kept is the MV region (see %mv-slot-index):
;; those u64 slots stay in the VALUE-domain MV-VALS vector so the moving GC
;; traces them, and they are intercepted before any of this runs.
;;
;; Byte order follows the machine: MEM-READ/MEM-WRITE assemble little-endian,
;; except on a big-endian target (+TARGET-BIG-ENDIAN+, folded at build time),
;; where byte I of an N-byte access is the value's byte N-1-I.  68k was the first
;; big-endian image to run this interpreter, and before the flip every
;; interpreted (setf (mem-ref a :u32) #x12345678) wrote 78 56 34 12 -- which
;; native code then read back as a different number.
(defun mem-read-byte (state addr)
  (declare (ignore state))
  (mem-ref addr :u8))

(defun mem-write-byte (state addr byte)
  (declare (ignore state))
  (let ((stored (setf (mem-ref addr :u8) (logand byte #xFF))))
    stored))

;; The simulated MV region: count slot #x10000090, extra-value slots
;; #x10000098 + i*8 (i = 0..19; the native reserved region ends at
;; +closure-env-addr+ #x10000140).  u64 accesses to this range are routed
;; to the VALUE-domain mv-vals vector so the moving GC traces the stored
;; values (see the mv-vals field comment).  Sub-word accesses (never
;; emitted for MV slots) and all other addresses keep the byte-hash path.
(declaim (inline %mv-slot-index))
(defun %mv-slot-index (addr width)
  "Vector index into mvm-mv-vals for a u64 access to the MV region, else NIL."
  (and (= width 3)
       (>= addr (%conv-addr #x10000090))
       (< addr (%conv-addr #x10000138))
       (= 0 (logand addr 7))
       (ash (- addr (%conv-addr #x10000090)) -3)))

(defun mem-read (state addr width)
  (let ((mv (%mv-slot-index addr width)))
    (if mv
        (%val->word (svref (mvm-mv-vals state) mv))
        (let ((val 0))
          ;; Byte I is shifted by 8I and read from the address holding the
          ;; value's I-th least significant byte -- so the accumulation is
          ;; low byte first in BOTH orders.  High byte first made every step
          ;; after the first a bignum LOGIOR on a 32-bit target.
          (dotimes (i (ash 1 width) val)
            (setf val (logior val (ash (mem-read-byte state
                                                      (+ addr (if (eql +target-big-endian+ 1)
                                                                  (- (ash 1 width) 1 i)
                                                                  i)))
                                       (* i 8)))))))))

(defun mem-write (state addr val width)
  (let ((mv (%mv-slot-index addr width)))
    (if mv
        (setf (svref (mvm-mv-vals state) mv) (%word->val val))
        (dotimes (i (ash 1 width))
          (mem-write-byte state (+ addr (if (eql +target-big-endian+ 1)
                                            (- (ash 1 width) 1 i)
                                            i))
                          (logand (ash val (* i -8)) #xFF))))))

;;; A THREAD-LOCAL ACCESS IN THE INTERPRETER.  Native code reaches a window
;;; slot (+WIDTH-TLS-BIT+: handler frames, the dynamic-binding block, the self
;;; slot at #x10000C30 that says whose window this is) through its segment
;;; base, which is this computation's window offset; the interpreter used to
;;; drop the bit and read the slot at its plain address -- MAIN's window.  So
;;; on a worker thread or a coroutine, interpreted code saw main's self slot
;;; (zero), took the "main binds shallowly" fast path of every special read,
;;; and read the global cell straight through the computation's own binding:
;;; a HANDLER-CASE that EVAL ran in a coroutine dispatched on main's
;;; *CURRENT-CONDITION* -- the last condition main had handled -- and a clause
;;; for the real condition's type never matched.  The offset is what native
;;; code itself reads at the self slot (zero on main, and when threads were
;;; never armed); the MV slots the interpreter models itself stay as they are.
(defun %interp-tls-addr (addr width)
  "ADDR as native code reaches it with WIDTH: with +WIDTH-TLS-BIT+, plus this
   computation's window offset; otherwise ADDR."
  (if (or (eql (logand width +width-tls-bit+) 0)
          (eql (mem-ref #x10000DB8 :u32) 0)
          (%mv-slot-index addr (logand width 3)))
      addr
      (let ((lo (mem-ref #x10000C30 :u32))
            (hi (mem-ref #x10000C34 :u32)))
        (cond ((and (eql hi 0) (eql lo 0)) addr)
              ((>= hi #x80000000) (+ addr (+ (* (* (- hi 4294967296) 65536) 65536) lo)))
              (t (+ addr (+ (* (* hi 65536) 65536) lo)))))))

;; VALUE-domain load/store — what OP-LOAD and OP-STORE actually need.
;;
;; A register slot holds a VALUE whose native WORD is what the machine
;; register would contain, so :load must deposit "the value whose word is the
;; loaded bits" and :store must write "the word of the value in the register".
;; For u64 that is EXACTLY what a compiled `(mem-ref a :u64)` /
;; `(setf (mem-ref a :u64) v)` does — memory-width-code marks u64 needs-tag
;; NIL, so compile-mem-ref emits a bare `:load w=3` with no re-tag and
;; compile-setf a bare `:store w=3` with no untag.  Delegating to them keeps
;; the value domain intact end to end: a stored heap pointer or a negative
;; fixnum round-trips bit-for-bit, where the byte-splitting path below would
;; reassemble it as an unsigned magnitude and %word->val would hand back the
;; wrong sign.  It is also 8 memory touches cheaper.
;;
;; For u8/u16/u32 the loaded word is small, so the word-integer path is exact;
;; %word->val / %val->word here are precisely REG-SET / REG-GET.
(defun mem-read-value (state addr width)
  "The VALUE a register receives from (:load Vd Vaddr WIDTH) at ADDR."
  (let ((mv (%mv-slot-index addr width)))
    (cond (mv (svref (mvm-mv-vals state) mv))
          ((= width 3) (mem-ref addr :u64))
          ;; ONE access of the width, as compiled code makes -- not bytes.  A device
          ;; register does not answer byte reads: the Pi's power-management block
          ;; gave its true low byte and the ASCII of its name above it ("pm" for the
          ;; watchdog), and ignored byte stores, so an interpreted watchdog reset
          ;; never fired while the same form compiled did.
          ((= width 2) (%word->val (mem-ref addr :u32)))
          ((= width 1) (%word->val (mem-ref addr :u16)))
          (t (%word->val (mem-read state addr width))))))

(defun mem-write-value (state addr val width)
  "Store VAL — the VALUE held in a register — as (:store Vaddr Vs WIDTH) does."
  (let ((mv (%mv-slot-index addr width)))
    (cond (mv (setf (svref (mvm-mv-vals state) mv) val))
          ((= width 3)
           (let ((stored (setf (mem-ref addr :u64) val))) stored))
          ;; One store of the width (see MEM-READ-VALUE), truncated as the byte path did.
          ((= width 2)
           (let ((stored (setf (mem-ref addr :u32) (logand (%val->word val) #xFFFFFFFF)))) stored))
          ((= width 1)
           (let ((stored (setf (mem-ref addr :u16) (logand (%val->word val) #xFFFF)))) stored))
          (t (mem-write state addr (%val->word val) width)))))

;;; Object representation — REAL native CL objects (no simulation).  The
;;; interpreter is itself native code, so it allocates native objects and
;;; reads/writes their slots with the native slot primitives %prim-aref /
;;; %prim-aset / %prim-array-length (these compile to obj-ref/aref/etc. that run
;;; NATIVELY, not back through this interpreter).  So strings, vectors, floats,
;;; ratios, bignums are all REAL CL objects that cross the native bridge.
(defun %alloc-native (size subtag)
  "Allocate a native object of SIZE slots with SUBTAG (the alloc-obj/-array/
   -string opcodes route here).  Fixed-size numeric boxes use their typed
   allocators; arrays/strings take the runtime size."
  (cond ((= subtag #x31) (make-string size :initial-element #\Space)) ; string
        ;; ZERO-filled like the native :alloc-obj (GC allocators zero-init).
        ;; NIL here made an interpreted (make-array n) -- and the (signed-byte
        ;; 32) / fixnum spellings that inline to this op -- read NIL where the
        ;; same bytecode JIT'd read 0: reel's DEC coefficient blocks, wrong
        ;; picture whenever one decoder defun ran interpreted.
        ((= subtag #x32) (make-array size :initial-element 0))        ; simple-vector
        ((= subtag #x60) (%make-float2))   ; 2-slot boxed double-float
        ;; N1 typed floats: the float-literal compiler emits #x64 for a SINGLE
        ;; (which is what `1.5' is under *read-default-float-format*=single),
        ;; #x65 short, #x66 long.  Without these the #x64 alloc fell through to
        ;; the (t ...) make-array fallback → a #x32 simple-vector holding the
        ;; raw hi/lo words: floatp NIL, generic-add hit %fixnum-+ on two
        ;; pointers (garbage), every float diverged from native (WS4 oracle).
        ((= subtag #x64) (%make-single2))  ; 2-slot boxed single-float
        ((= subtag #x65) (%make-short2))   ; 2-slot boxed short-float
        ((= subtag #x66) (%make-long2))    ; 2-slot boxed long-float
        ((= subtag #x33) (%make-ratio))    ; 2-slot ratio (num . den)
        ((= subtag #x30) (%make-bignum))   ; 2-slot bignum header (limbs in a slot)
        ;; Closure (#x52): compile-make-closure emits `alloc-obj 2 #x52` then
        ;; obj-set slot 0 = fn-addr, slot 1 = env.  Allocate a REAL closure
        ;; object (not the make-array fallback) so op-obj-subtag reports #x52
        ;; — funcall's dispatch checks subtag #x52 to take the set-cenv +
        ;; call-indirect closure path.  A make-array (#x32) here made every
        ;; CAPTURING lambda fall through to the direct-call path (subtag !=
        ;; #x52) → empty/NIL result (WS4 oracle).  The placeholder slots are
        ;; overwritten by the following obj-sets; %prim-aset is uniform across
        ;; object types.
        ;; THREE slots: the third caches this closure's native trampoline, so
        ;; the closure keeps ONE identity however often it escapes to native
        ;; code (%MVM-ESCAPE-TRAMPOLINE).
        ((= subtag #x52) (%make-closure3 0 nil))
        (t (make-array size :initial-element 0))))
;; Slot ref/set/len via the NATIVE primitives.  %prim-aref returns the raw slot
;; (char CODE for a string), %prim-aset stores it; uniform across object types.
(defun %obj-elt-ref (obj idx) (%prim-aref obj idx))
(defun %obj-elt-set (obj idx val) (%prim-aset obj idx val))
(defun %obj-elt-len (obj) (%prim-array-length obj))

;;; BULK-MOVE / BULK-FILL, element by element: the semantics the native arms
;;; must reproduce.  KIND 0 word slots, 1 bytes of a u8 vector, 2 packed u32
;;; elements to raw memory at DST+DI (DST a fixnum address) with the top byte cleared,
;;; 3 bytes of a u8 vector to raw memory at DST+DI.
(defun %interp-bulk-move (dst di src si n kind)
  "memmove N elements SRC[SI..] -> DST[DI..]: a same-object move upward runs from the top."
  (when (= kind 4)
    (let ((k 0))
      (loop (when (>= k n) (return nil))
        (let ((v (%c32-ref src (+ si k))) (o (+ di (* 3 k))))
          (%u8-set dst o (logand v 255))
          (%u8-set dst (+ o 1) (logand (ash v -8) 255))
          (%u8-set dst (+ o 2) (logand (ash v -16) 255)))
        (setq k (+ k 1))))
    (return-from %interp-bulk-move nil))
  (when (= kind 3)
    (let ((k 0))
      (loop (when (>= k n) (return nil))
        (setf (mem-ref (+ dst di k) :u8) (%u8-ref src (+ si k)))
        (setq k (+ k 1))))
    (return-from %interp-bulk-move nil))
  (when (= kind 2)
    (let ((k 0))
      (loop (when (>= k n) (return nil))
        (setf (mem-ref (+ dst di (* 4 k)) :u32) (logand (%c32-ref src (+ si k)) #xFFFFFF))
        (setq k (+ k 1))))
    (return-from %interp-bulk-move nil))
  (if (and (eq dst src) (> di si))
      (let ((k (- n 1)))
        (loop (when (< k 0) (return nil))
          (if (= kind 0)
              (%obj-elt-set dst (+ di k) (%obj-elt-ref src (+ si k)))
              (%u8-set dst (+ di k) (%u8-ref src (+ si k))))
          (setq k (- k 1))))
      (let ((k 0))
        (loop (when (>= k n) (return nil))
          (if (= kind 0)
              (%obj-elt-set dst (+ di k) (%obj-elt-ref src (+ si k)))
              (%u8-set dst (+ di k) (%u8-ref src (+ si k))))
          (setq k (+ k 1))))))

(defun %interp-kernel (src i val n kind)
  "KERNEL's result: kind 0, how many of the N u32 lanes SRC[I..] equal VAL; kind 1,
   Adler-32's (B<<16)|A after the N bytes SRC[I..], from VAL = (B<<16)|A, reduced
   mod 65521 every 5552 bytes as the native arm does."
  ;; Kinds 3 and 4 (AES-NI counter mode, PCLMULQDQ GHASH) exist only as x86-64 code.  Kind
  ;; 5 (CPUID) answers 0 here -- no AES-NI -- so the runtime functions that ask it first
  ;; never reach 3 or 4 through the interpreter.
  (when (= kind 5) (return-from %interp-kernel 0))
  (when (or (= kind 3) (= kind 4)) (error "KERNEL kind ~D is x86-64 native code only" kind))
  (when (= kind 2)
    (let ((k 0))
      (loop (when (>= k n) (return nil))
        (let ((v (%prim-aref src (+ i k))))
          (%prim-aset src (+ i k) (if (>= v val) (- v val) -1)))
        (setq k (+ k 1))))
    (return-from %interp-kernel 0))
  (if (= kind 0)
      (let ((k 0))
        (loop (when (or (>= k n) (/= (%c32-ref src (+ i k)) val)) (return k))
          (setq k (+ k 1))))
      (let ((a (logand val #xFFFF)) (b (ash val -16)) (k 0))
        (loop (when (>= k n) (return (logior (ash b 16) a)))
          (let ((lim (min n (+ k 5552))))
            (loop (when (>= k lim) (return nil))
              (setq a (+ a (%u8-ref src (+ i k))) b (+ b a) k (+ k 1)))
            (setq a (mod a 65521) b (mod b 65521)))))))

(defun %interp-bulk-fill (arr i n val kind)
  "ARR[I..I+N) := VAL -- the value itself in word slots, its low byte in bytes."
  (let ((k 0))
    (loop (when (>= k n) (return nil))
      (if (= kind 0)
          (%obj-elt-set arr (+ i k) val)
          (%u8-set arr (+ i k) (logand val 255)))
      (setq k (+ k 1)))))

;;; Bytecode fetch helpers

(declaim (inline fetch-byte fetch-reg fetch-u16 fetch-s32 fetch-u32 fetch-u64 fetch-li-value))

;;; ---- integer-lane reference helpers (SIMD 2b).  A lane value is a 16-byte
;;; u8 vector; KIND is the lane width in bytes (1/2/4); lanes are little-endian.
;;; Pure fixnum arithmetic, no runtime calls: an interpreter arm must not
;;; re-enter an opcode (see the fround32 note).
(defun %vlane-new () (make-array 16 :element-type '(unsigned-byte 8) :initial-element 0))
(defun %vlane-get (v k kind signed)
  "Lane K of KIND bytes; SIGNED = two's complement."
  (let ((u 0) (i (* k kind)))
    (dotimes (b kind) (setq u (logior u (ash (aref v (+ i b)) (* 8 b)))))
    (if (and signed (logbitp (- (* 8 kind) 1) u)) (- u (ash 1 (* 8 kind))) u)))
(defun %vlane-set (v k kind x)
  "Store X into lane K of KIND bytes, wrapping modulo 2^(8*kind)."
  (let ((i (* k kind)) (u (logand x (- (ash 1 (* 8 kind)) 1))))
    (dotimes (b kind) (setf (aref v (+ i b)) (logand (ash u (- (* 8 b))) 255)))
    v))
(defun %vlane-sat (x lo hi) (if (< x lo) lo (if (> x hi) hi x)))
(defun %vlane-sqdmulh (a b round)
  ;; (2*a*b [+ 2^15]) >> 16, saturated to s16 (only -32768*-32768 overflows)
  (%vlane-sat (ash (+ (* 2 a b) (if round 32768 0)) -16) -32768 32767))
(defun %vlane-bin (sub d a b)
  "The :vi-bin table.  D is the destination's OLD value (accumulator ops)."
  (let ((v (%vlane-new)))
    (cond
      ((<= sub 6)                                     ; s16x8: add sub mul mla mls sqdmulh sqrdmulh
       (dotimes (k 8)
         (let ((x (%vlane-get a k 2 t)) (y (%vlane-get b k 2 t)) (acc (%vlane-get d k 2 t)))
           (%vlane-set v k 2 (cond ((= sub 0) (+ x y)) ((= sub 1) (- x y)) ((= sub 2) (* x y))
                                ((= sub 3) (+ acc (* x y))) ((= sub 4) (- acc (* x y)))
                                ((= sub 5) (%vlane-sqdmulh x y nil)) (t (%vlane-sqdmulh x y t)))))))
      ((= sub 7) (dotimes (k 16) (setf (aref v k) (abs (- (aref a k) (aref b k))))))          ; uabd u8
      ((= sub 8) (dotimes (k 16) (setf (aref v k) (if (>= (aref a k) (aref b k)) 255 0))))    ; cmhs u8
      ((= sub 9) (dotimes (k 16) (setf (aref v k) (logand (aref a k) (aref b k)))))           ; and
      ((= sub 10) (dotimes (k 16) (setf (aref v k) (logior (aref a k) (aref b k)))))          ; orr
      ((= sub 11) (dotimes (k 16) (setf (aref v k) (logxor (aref a k) (aref b k)))))          ; eor
      ((= sub 12) (dotimes (k 16)                                                             ; bsl: d = (d&a) | (~d&b)
                    (setf (aref v k) (logior (logand (aref d k) (aref a k))
                                             (logand (logxor (aref d k) 255) (aref b k))))))
      ((= sub 13) (dotimes (k 16) (%vlane-set v k 1 (%vlane-sat (+ (%vlane-get a k 1 t) (%vlane-get b k 1 t)) -128 127))))  ; sqadd s8
      ((= sub 14) (dotimes (k 16) (%vlane-set v k 1 (%vlane-sat (- (%vlane-get a k 1 t) (%vlane-get b k 1 t)) -128 127))))  ; sqsub s8
      ((= sub 15) (dotimes (k 16) (%vlane-set v k 1 (+ (aref a k) (aref b k)))))                 ; add u8 (wrap)
      ((= sub 16) (dotimes (k 16) (%vlane-set v k 1 (- (aref a k) (aref b k)))))                 ; sub u8 (wrap)
      ((= sub 24) (dotimes (k 8) (%vlane-set v k 2 (min (%vlane-get a k 2 t) (%vlane-get b k 2 t)))))  ; smin s16
      ((= sub 25) (dotimes (k 8) (%vlane-set v k 2 (max (%vlane-get a k 2 t) (%vlane-get b k 2 t)))))  ; smax s16
      ((= sub 26) (dotimes (k 16) (setf (aref v k) (min (aref a k) (aref b k)))))                 ; umin u8
      ((= sub 27) (dotimes (k 16) (setf (aref v k) (max (aref a k) (aref b k)))))                 ; umax u8
      ((<= sub 19) (dotimes (k 4)                                                             ; s32x4 add sub mul
                     (let ((x (%vlane-get a k 4 t)) (y (%vlane-get b k 4 t)))
                       (%vlane-set v k 4 (cond ((= sub 17) (+ x y)) ((= sub 18) (- x y)) (t (* x y)))))))
      ((= sub 28) (dotimes (k 8) (setf (aref v k) (if (evenp k) (aref a k) (aref b (- k 1))))))      ; trn1 .8b
      ((= sub 29) (dotimes (k 8) (setf (aref v k) (if (evenp k) (aref a (+ k 1)) (aref b k)))))      ; trn2 .8b
      ((= sub 30) (%vlane-set v 0 4 (%vlane-get a 0 4 nil)) (%vlane-set v 1 4 (%vlane-get b 0 4 nil)))  ; trn1 .2s
      ((= sub 31) (%vlane-set v 0 4 (%vlane-get a 1 4 nil)) (%vlane-set v 1 4 (%vlane-get b 1 4 nil)))  ; trn2 .2s
      ((= sub 32) (dotimes (k 4)                                                              ; sdot .4s += .16b . .16b
                    (let ((acc (%vlane-get d k 4 t)))
                      (dotimes (j 4)
                        (setq acc (+ acc (* (%vlane-get a (+ (* 4 k) j) 1 t) (%vlane-get b (+ (* 4 k) j) 1 t)))))
                      (%vlane-set v k 4 acc))))
      ((= sub 33) (%vlane-set v 0 4 (+ (%vlane-get a 0 4 t) (%vlane-get a 1 4 t)))              ; addp .4s
                  (%vlane-set v 1 4 (+ (%vlane-get a 2 4 t) (%vlane-get a 3 4 t)))
                  (%vlane-set v 2 4 (+ (%vlane-get b 0 4 t) (%vlane-get b 1 4 t)))
                  (%vlane-set v 3 4 (+ (%vlane-get b 2 4 t) (%vlane-get b 3 4 t))))
      (t (dotimes (k 4)                                                                       ; trn1/trn2/zip1/zip2 .4h (low 8 bytes)
           (let ((x (cond ((= sub 20) (if (evenp k) (%vlane-get a k 2 nil) (%vlane-get b (- k 1) 2 nil)))
                          ((= sub 21) (if (evenp k) (%vlane-get a (+ k 1) 2 nil) (%vlane-get b k 2 nil)))
                          ((= sub 22) (if (evenp k) (%vlane-get a (ash k -1) 2 nil) (%vlane-get b (ash k -1) 2 nil)))
                          (t (if (evenp k) (%vlane-get a (+ 2 (ash k -1)) 2 nil) (%vlane-get b (+ 2 (ash k -1)) 2 nil))))))
             (%vlane-set v k 2 x)))))
    v))
(defun %vlane-lane (sub d a b lane)
  "The :vi-lane table: s16x8 by-element with B.h[LANE]."
  (let ((v (%vlane-new)) (y (%vlane-get b lane 2 t)))
    (dotimes (k 8)
      (let ((x (%vlane-get a k 2 t)) (acc (%vlane-get d k 2 t)))
        (%vlane-set v k 2 (cond ((= sub 0) (+ acc (* x y))) ((= sub 1) (- acc (* x y))) ((= sub 2) (* x y))
                             ((= sub 3) (%vlane-sqdmulh x y nil)) (t (%vlane-sqdmulh x y t))))))
    v))

(defun fetch-byte (bc pc)
  (values (aref bc pc) (1+ pc)))

(defun fetch-reg (bc pc)
  (values (logand (aref bc pc) #x1F) (1+ pc)))

(defun fetch-u16 (bc pc)
  (values (logior (aref bc pc) (ash (aref bc (+ pc 1)) 8))
          (+ pc 2)))

;;; FETCH-S32 / -U32 / -U64 use Horner's rule from the MOST significant byte,
;;; like FETCH-LI-VALUE: every partial result is the final value floored by a
;;; power of 256, so no intermediate is larger in magnitude than the answer.
;;; The shift-and-LOGIOR forms built (ash b3 24) and lo + hi*2^32, which leave
;;; the fixnum range on the 30-bit tower for EVERY operand: 67% of an i386
;;; interpreted loop was bignum arithmetic decoding small immediates.
;;; Same values on every width; only the intermediates change.
(defun fetch-s32 (bc pc)
  (let ((b3 (aref bc (+ pc 3))))
    (values (+ (ash (+ (ash (+ (ash (if (>= b3 128) (- b3 256) b3) 8)
                               (aref bc (+ pc 2)))
                            8)
                       (aref bc (+ pc 1)))
                    8)
               (aref bc pc))
            (+ pc 4))))

(defun fetch-u32 (bc pc)
  (values (+ (ash (+ (ash (+ (ash (aref bc (+ pc 3)) 8) (aref bc (+ pc 2))) 8)
                     (aref bc (+ pc 1)))
                  8)
             (aref bc pc))
          (+ pc 4)))

(defun fetch-u64 (bc pc)
  ;; The 8-byte little-endian immediate as a SIGNED 64-bit value (the top byte
  ;; is read signed).  It was once formed UNSIGNED, (logior lo (ash hi 32)),
  ;; and every negative tagged literal read back as garbage near 2^62.
  (let* ((b7 (aref bc (+ pc 7)))
         (acc (if (>= b7 128) (- b7 256) b7))
         (i 6))
    (loop
      (when (< i 0) (return (values acc (+ pc 8))))
      (setq acc (+ (ash acc 8) (aref bc (+ pc i))))
      (setq i (- i 1)))))

(defun fetch-li-value (bc pc)
  "Read an 8-byte little-endian LI immediate (a tagged WORD W = value<<1) and
   return %word->val(W) = floor(W/2) DIRECTLY -- without ever forming W itself,
   which does not fit a fixnum VALUE for a boundary literal on ANY width: |W|
   reaches 2^63 on the 62-bit tower, and 2^31 on the 30-bit one, where every
   literal with |value| >= 2^29 has a word past 2^30.

   Horner's rule over the bytes, MOST significant first:
     floor(W/2) = ((((hi*256 + b3)*256 + b2)*256 + b1)*128 + floor(b0/2))
   where hi is bytes 4..7 as a SIGNED 32-bit number.  Each partial result is a
   floor of the final value by a power of two, so no intermediate is ever
   larger in magnitude than the answer: nothing overflows unless the answer
   itself is not a fixnum, and then the checked * and + promote it correctly.

   The old form assembled the low 32 bits with inline shifts, (ash b3 24), and
   computed hi_signed*2^31 -- both past the fixnum range on a 30-bit tower, so
   (print 536870912) printed a heap address on i386 and RV32."
  (let* ((b7 (aref bc (+ pc 7)))
         (hi (+ (* (+ (* (+ (* (if (>= b7 128) (- b7 256) b7) 256)
                               (aref bc (+ pc 6)))
                            256)
                         (aref bc (+ pc 5)))
                      256)
                (aref bc (+ pc 4)))))
    (values (+ (* (+ (* (+ (* (+ (* hi 256) (aref bc (+ pc 3))) 256)
                           (aref bc (+ pc 2)))
                        256)
                     (aref bc (+ pc 1)))
                  128)
               (ash (aref bc pc) -1))
            (+ pc 8))))

;;; The INTERPRETER'S OWN FETCHES: the same functions with BC declared a
;;; byte vector, which is what every module's bytecode is (the compiler's
;;; buffer, the FASL decoder).  Undeclared, each (aref bc i) compiled to the
;;; whole public AREF dispatch plus a bounds check -- FETCH-S32 was 17 KB of
;;; code and the FETCH-* were a third of interpreted time.  %MVM-INTERPRET-1
;;; checks the type once per entry; other callers keep the general FETCH-*.
(declaim (inline %ifetch-byte %ifetch-reg %ifetch-u16 %ifetch-s32 %ifetch-u32 %ifetch-u64 %ifetch-li-value))
(defun %ifetch-byte (bc pc)
  (declare (type (simple-array (unsigned-byte 8) (*)) bc))
  (values (aref bc pc) (1+ pc)))

(defun %ifetch-reg (bc pc)
  (declare (type (simple-array (unsigned-byte 8) (*)) bc))
  (values (logand (aref bc pc) #x1F) (1+ pc)))

(defun %ifetch-u16 (bc pc)
  (declare (type (simple-array (unsigned-byte 8) (*)) bc))
  (values (logior (aref bc pc) (ash (aref bc (+ pc 1)) 8))
          (+ pc 2)))

(defun %ifetch-s32 (bc pc)
  (declare (type (simple-array (unsigned-byte 8) (*)) bc))
  (let ((b3 (aref bc (+ pc 3))))
    (values (+ (ash (+ (ash (+ (ash (if (>= b3 128) (- b3 256) b3) 8)
                               (aref bc (+ pc 2)))
                            8)
                       (aref bc (+ pc 1)))
                    8)
               (aref bc pc))
            (+ pc 4))))

(defun %ifetch-u32 (bc pc)
  (declare (type (simple-array (unsigned-byte 8) (*)) bc))
  (values (+ (ash (+ (ash (+ (ash (aref bc (+ pc 3)) 8) (aref bc (+ pc 2))) 8)
                     (aref bc (+ pc 1)))
                  8)
             (aref bc pc))
          (+ pc 4)))

(defun %ifetch-u64 (bc pc)
  (declare (type (simple-array (unsigned-byte 8) (*)) bc))
  ;; The 8-byte little-endian immediate as a SIGNED 64-bit value (the top byte
  ;; is read signed).  It was once formed UNSIGNED, (logior lo (ash hi 32)),
  ;; and every negative tagged literal read back as garbage near 2^62.
  (let* ((b7 (aref bc (+ pc 7)))
         (acc (if (>= b7 128) (- b7 256) b7))
         (i 6))
    (loop
      (when (< i 0) (return (values acc (+ pc 8))))
      (setq acc (+ (ash acc 8) (aref bc (+ pc i))))
      (setq i (- i 1)))))

(defun %ifetch-li-value (bc pc)
  "Read an 8-byte little-endian LI immediate (a tagged WORD W = value<<1) and
   return %word->val(W) = floor(W/2) DIRECTLY -- without ever forming W itself,
   which does not fit a fixnum VALUE for a boundary literal on ANY width: |W|
   reaches 2^63 on the 62-bit tower, and 2^31 on the 30-bit one, where every
   literal with |value| >= 2^29 has a word past 2^30.

   Horner's rule over the bytes, MOST significant first:
     floor(W/2) = ((((hi*256 + b3)*256 + b2)*256 + b1)*128 + floor(b0/2))
   where hi is bytes 4..7 as a SIGNED 32-bit number.  Each partial result is a
   floor of the final value by a power of two, so no intermediate is ever
   larger in magnitude than the answer: nothing overflows unless the answer
   itself is not a fixnum, and then the checked * and + promote it correctly.

   The old form assembled the low 32 bits with inline shifts, (ash b3 24), and
   computed hi_signed*2^31 -- both past the fixnum range on a 30-bit tower, so
   (print 536870912) printed a heap address on i386 and RV32."
  (declare (type (simple-array (unsigned-byte 8) (*)) bc))
  (let* ((b7 (aref bc (+ pc 7)))
         (hi (+ (* (+ (* (+ (* (if (>= b7 128) (- b7 256) b7) 256)
                               (aref bc (+ pc 6)))
                            256)
                         (aref bc (+ pc 5)))
                      256)
                (aref bc (+ pc 4)))))
    (values (+ (* (+ (* (+ (* (+ (* hi 256) (aref bc (+ pc 3))) 256)
                           (aref bc (+ pc 2)))
                        256)
                     (aref bc (+ pc 1)))
                  128)
               (ash (aref bc pc) -1))
            (+ pc 8))))


;;; Conditions

(define-condition mvm-trap (error)
  ((code :initarg :code :reader mvm-trap-code))
  (:report (lambda (c s) (format s "MVM trap ~D" (mvm-trap-code c)))))

(define-condition mvm-type-error (error)
  ((expected :initarg :expected :reader mvm-type-error-expected)
   (got :initarg :got :reader mvm-type-error-got)
   (operation :initarg :operation :reader mvm-type-error-operation))
  (:report (lambda (c s) (format s "MVM type error in ~A: expected ~A, got ~S"
                                 (mvm-type-error-operation c)
                                 (mvm-type-error-expected c)
                                 (mvm-type-error-got c)))))

;;; ============================================================
;;; Native-HOF re-entrancy trampoline
;;; ============================================================
;;;
;;; The hard mvm-eval gap: a NATIVE higher-order function (mapcar/reduce/…) that
;;; funcalls an mvm-eval lambda VALUE.  funcall/apply/mapcar of #'NAME already
;;; work (the value is a real native fn the bridge funcalls), and an IN-module
;;; (funcall (lambda …) x) works (op-call-ind jumps within the same interpret
;;; loop).  But when an in-module bytecode lambda ESCAPES to native code — its
;;; value is handed to native mapcar via the op-CALL bridge's raw svref — native
;;; mapcar's `(funcall it elt)` gets an in-module bytecode OFFSET (a fixnum) or a
;;; #x52 closure whose slot-0 is such an offset.  Native funcall can't run
;;; bytecode → the call fails.
;;;
;;; Fix: when an mvm-eval lambda value crosses to native code (only at the op-CALL /
;;; op-CALL-IND runtime bridges), wrap it in a TRAMPOLINE — a real native Modus
;;; closure that, when funcalled with args, RE-ENTERS mvm-interpret on the SAME
;;; bytecode at the lambda's offset (with the args marshalled into a fresh
;;; register file and the closure env restored).  The interpreter is itself
;;; native code, so a nested mvm-interpret call is plain recursion; registers and
;;; the operand/call stacks are per-call (fresh state), while the heap and the
;;; real native objects the lambda manipulates are shared.
;;;
;;; Only the value ESCAPING to native is wrapped — the in-module op-CALL-IND
;;; jump path and funcall's closure (#x52 set-cenv) path are untouched, so the
;;; working (funcall (lambda …) x) and capturing-closure cases keep their fast
;;; in-loop dispatch.

;;; ARITY OF A MODULE FUNCTION.  A trampoline's code is shared by every
;;; trampoline, so the closure says nothing about which function it runs; the
;;; module's LAM-OFFSETS does, and keeps each function's (REQUIRED . MAX)
;;; under the key (- -1 OFFSET) -- negative, so no entry offset can take it,
;;; and an integer, so a fasl carries it like the rest.  A trampoline asked
;;; with *%ARITY-PROBE* bound answers that instead of running its function
;;; (%FUNCTION-ARITY, mvm-eval.lisp).
(defvar *%arity-probe* nil)

(defun %lam-offsets-note-arity (lam-offsets offset arity)
  (when (and lam-offsets (integerp offset) arity)
    (puthash (- -1 offset) lam-offsets arity)))

(defun %module-fn-arity (offset lam-offsets)
  (and (integerp offset) lam-offsets (hash-table-p lam-offsets)
       (gethash (- -1 offset) lam-offsets)))

;;; The code objects every trampoline of each kind shares, for %FUNCTION-ARITY
;;; to know one when it sees it.  Noted by the first one made on the main
;;; thread (a worker's object must not reach a global; image code is not one).
(defvar *%trampoline-codes* nil)

(defun %note-trampoline-code (f)
  (when (%mvm-on-main-thread-p)
    (let ((c (%prim-aref f 0)))
      (unless (member c *%trampoline-codes* :test (function eq))
        (setq *%trampoline-codes* (cons c *%trampoline-codes*)))))
  f)

(defun %mvm-make-trampoline (bc ftab rt offset env lam-offsets)
  "Return a native Modus closure that re-enters mvm-interpret at OFFSET (a
   bytecode entry) on BC with FTAB/RT, marshalling its call args into a fresh
   register file and restoring the closure ENV (NIL for a captureless lambda).
   Native HOFs (mapcar/reduce/…) funcall this exactly like any other function.
   LAM-OFFSETS is threaded through so a lambda that itself escapes a lambda to a
   native HOF (nested mapcar) keeps working on the re-entry."
  (%note-trampoline-code
  (lambda (&rest args)
   (if *%arity-probe*
    (%module-fn-arity offset lam-offsets)
    ;; Wrap the RESULT like mvm-eval-forms does (%mvm-wrap-escaping-result):
    ;; a body that returns an in-module #x52 lambda closure must hand the
    ;; native caller a re-entrant trampoline, not the raw module closure
    ;; (whose slot-0 is a bytecode offset native funcall would misread as a
    ;; fn address).  Before this, `(funcall (funcall tramp-returning-lambda))`
    ;; silently called garbage — surfaced by the WS3 Phase-3 %e2ic entry
    ;; (closure-returning-closure probe) but latent for persisted defuns too.
    ;; Pass-through for everything else (see %mvm-wrap-escaping-result).
    ;;
    ;; MV PROPAGATION: the nested mvm-interpret stashes the callee's
    ;; secondary values in *mvm-last-mv* (read RIGHT AFTER the call, before
    ;; anything else can clobber it — the wrap helpers never re-enter the
    ;; interpreter).  Re-emit them via a TAIL values-list so a native caller
    ;; of the trampoline (e.g. %with-handler-bind's body-fn funcall) sees the
    ;; full MV state — before this, a handler-bind body returning (values 1
    ;; 2 3) under mvm-eval was truncated to its primary (probe 106).  values-
    ;; list in tail position is exempt from the set-mv-count=1 epilogue
    ;; (tail-form-is-values-p descends LET).
    (let ((r (%mvm-wrap-escaping-result
               (%mvm-interpret-1 bc offset ftab rt nil args env lam-offsets)
               bc ftab rt lam-offsets))
          (mv *mvm-last-mv*))
      ;; The SECONDARY values escape to the native caller too, so they get
      ;; the same wrap as the primary.  They were re-emitted raw, so a
      ;; closure returned as a second or later value -- (values 1 (lambda
      ;; ...)) -- reached native code as a bare module closure and any call
      ;; of it jumped to a bytecode offset (the upstream REMOVE-RANDOM fault:
      ;; its generator returns its :KEY lambda as the 9th of 11 values).
      ;; Zero values stay zero (DEFGENERIC.5: a method returning (VALUES)).
      (values-list (if (if mv (eql (car mv) 0) nil)
                       nil
                     (if (if mv (> (car mv) 1) nil)
                       (cons r (let ((acc nil))
                                 (dolist (x (cdr mv) (nreverse acc))
                                   (setq acc (cons (%mvm-wrap-escaping-result
                                                    x bc ftab rt lam-offsets)
                                                   acc)))))
                       (list r)))))))))

;;; NOTE (retired predicate): there used to be a `%mvm-lambda-offset-p' here,
;;; used by %MVM-WRAP-ESCAPING to decide whether a BARE FIXNUM argument
;;; crossing the native bridge was really a captureless lambda's bytecode
;;; entry offset.  That test is UNDECIDABLE and the branch is now GONE — see
;;; the "NO BARE-INTEGER BRANCH" comment in %MVM-WRAP-ESCAPING below.  The
;;; successive 0-guards it accumulated (make-list 0 / member 0 / identity 0)
;;; were patches on an unfixable premise: ANY small data fixnum can equal a
;;; lambda offset, not just 0.

(defun %lam-offset-defun-tag (nm)
  "LAM-OFFSETS value for a module function that is not a lambda body: its
   name when that is a global function's symbol (no $$ -- FLET/LABELS and
   thunks are mangled), else :DEFUN.  %MVM-WRAP-ESCAPING uses the name."
  (if (and nm (symbolp nm) (not (keywordp nm))
           (not (search "$$" (symbol-name nm)))
           (not (search "%MVM-EVAL" (symbol-name nm))))
      nm
      :defun))

(defun %mvm-module-fn-offset-p (n lam-offsets)
  "True if integer N is the bytecode entry offset of ANY function in the
   current mvm-eval module — a $$LAMBDA/$$CLOSURE body (entry T) or an ordinary
   defun/flet/thunk (entry :DEFUN, recorded since compile-function-ref
   materializes #'IN-MODULE-FN as a #x52 closure).  There is NO 0-exclusion:
   this predicate is consulted
   ONLY on the slot-0 of a #x52 closure object (never on a bare integer that
   could be DATA), and slot-0 of a materialized #'SELF closure is very often
   0 (the first module function).  A native #x52 closure's slot-0 is a
   native fn value (not a small integer), so the gethash miss keeps native
   closures on the native-bridge path."
  (and (integerp n) lam-offsets
       (gethash n lam-offsets)))

(defun %mvm-wrap-escaping (v bc ftab rt lam-offsets)
  "If V is an mvm-eval lambda value about to cross to NATIVE code, wrap it in a
   trampoline so native funcall can invoke it.  ONE escaping shape:
     - a #x52 CLOSURE object whose slot-0 is a module bytecode offset: wrap
       (slot0 offset, slot1 env).  This covers BOTH the CAPTURING escaped
       lambda `(mapcar (lambda (x) (+ x k)) …)` and — under mvm-eval, which is
       the only place LAM-OFFSETS is ever populated — the CAPTURELESS one
       `(mapcar (lambda (x) (* x 10)) …)` and #'IN-MODULE-FN, because
       compile-lambda / compile-function-ref materialize those as #x52
       closures with a NIL env whenever *MVM-EVAL-RUNTIME-P* is set.
     - everything else (data fixnums, conses, strings, real native fns, etc.)
       passes through unchanged.

   NO BARE-INTEGER BRANCH — and this is load-bearing, not an omission.
   A bare fixnum carrying a lambda's bytecode ENTRY OFFSET is bit-identical to
   ordinary integer DATA, so no predicate can tell them apart; the old
   `%mvm-lambda-offset-p' branch wrapped ANY argument fixnum whose value
   happened to equal a recorded $$LAMBDA/$$CLOSURE offset into a #x52
   trampoline, handing the native callee a CLOSURE where it expected a number.
   Offsets are small (hundreds to low thousands), which is exactly the range
   ordinary program data lives in, so the collision is routine rather than
   exotic — it silently corrupts a SINGLE call out of a long run and is
   invisible until the result is checked.

   Found via alexandria's EXTREMUM.1: `(extremum <shuffled 0..1999> #'<)`
   returned 2 instead of 0.  EXTREMUM's `(funcall predicate a b)` inside a
   CAPTURING closure is a native bridge call, so its data arguments went
   through this wrapper; the flet body sat at bytecode offset 393, so the
   single element whose VALUE was 393 became a trampoline and `(< 393 x)`
   answered NIL — resetting the fold accumulator once, mid-loop, and yielding
   the minimum of a suffix.  Shifting every element by 10^6 made the same
   permutation correct; that is the whole bug in one experiment.  The failure
   looked \"intermittent and scale-dependent\" only because whether a
   mis-compare changes the final answer depends on the data, and WHICH integer
   is poisoned moves whenever the module's code layout moves.

   Dropping the branch loses nothing: LAM-OFFSETS is built only by
   MVM-EVAL-FORMS, which unconditionally sets *MVM-EVAL-RUNTIME-P*, and under
   that flag no captureless lambda / #'IN-MODULE-FN is ever emitted as a bare
   `:li-func' offset in the first place (compiler.lisp compile-lambda and
   compile-function-ref both materialize a #x52 closure — see their comments,
   which already cite this exact hazard).  So the branch could only ever fire
   on data.  Native builds never populate LAM-OFFSETS at all."
  (cond
    ;; #x52 closure with a lambda offset in slot 0 → capturing lambda.
    ;; NB: native functionp is TRUE for a #x52 closure object, so this MUST be
    ;; checked WITHOUT a functionp guard — gate on cons/integer only.  A genuine
    ;; native function (#'NAME) is NOT a tagged object, so obj-subtag reads
    ;; garbage on it; requiring slot-0 to be a recorded LAMBDA offset rejects
    ;; such a false #x52 read.
    ((and v (not (consp v)) (not (integerp v))
          (= (obj-subtag v) #x52)
          (%mvm-module-fn-offset-p (%prim-aref v 0) lam-offsets))
     ;; #'GLOBAL-DEFUN with no environment: hand native code the function's
     ;; GLOBAL definition -- the JIT'd native one once the module is
     ;; translated -- rather than a trampoline that INTERPRETS its bytecode
     ;; on every call, allocating an interpreter state each time.  CLHS-wise
     ;; #'NAME is the global definition anyway.  cl-bench DDERIV's
     ;; (mapcar #'dderiv args) paid ~16 us per call this way.
     (let ((tag (gethash (%prim-aref v 0) lam-offsets)))
       (if (and (null (%prim-aref v 1)) tag (symbolp tag) (not (keywordp tag))
                (fboundp tag))
           (symbol-function tag)
           (%mvm-escape-trampoline v bc ftab rt lam-offsets))))
    ;; (No bare-integer branch — see the docstring.)
    (t v)))

(defun %mvm-escape-trampoline (v bc ftab rt lam-offsets)
  "The native trampoline for the in-module closure V, made ONCE and kept in V's
   third slot.  A fresh trampoline per escape made every interpreted lambda a
   different object each time it was passed to a function or returned:
   (let ((f (lambda () 1))) (eq (identity f) f)) was NIL on every port that
   interprets (i386, arm32, RISC-V), and with it (setf (symbol-function s) f)'s
   value, *DEBUGGER-HOOK*'s argument and #'F of a LABELS function (upstream
   SYMBOL-FUNCTION.1, INVOKE-DEBUGGER.1, LABELS.37-40).  A closure made before
   the interpreter allocated three slots (two-slot) still gets a fresh one."
  (if (>= (%prim-array-length v) 3)
      (let ((cached (%prim-aref v 2)))
        (if cached
            cached
            (let ((tr (%mvm-make-trampoline bc ftab rt (%prim-aref v 0) (%prim-aref v 1)
                                            lam-offsets)))
              (%prim-aset v 2 tr)
              tr)))
      (%mvm-make-trampoline bc ftab rt (%prim-aref v 0) (%prim-aref v 1) lam-offsets)))

(defconstant %mvm-arg-wrap-budget 64
  "How far (in conses) an ordinary native-call argument is searched for
   in-module closures.  A closure inside a LIST argument used to stay a raw
   bytecode offset, and the native callee FUNCALLed it into address 0x365:
   (mapcar #'funcall <list of lambdas>) -- upstream DO.15 / DO*.15 -- and a
   restart-case :INTERACTIVE lambda inside %RC-ENTER's cell list
   (RESTART-CASE.33).  Storage sinks keep the larger 1000.")

(defun %mvm-wrap-escaping-result (v bc ftab rt lam-offsets)
  "Wrap an mvm-eval RESULT value (the thunk's return) that is an in-module
   #x52 lambda closure in a re-entrant trampoline, so the value production
   EVAL hands back is natively funcallable -- one trampoline per closure, so
   the value keeps its identity (%MVM-ESCAPE-TRAMPOLINE).
   Unlike the bridge-arg wrapper (%mvm-wrap-escaping), a BARE integer is
   NEVER wrapped here: eval results are ordinary data far more often than
   captureless-lambda offsets, and under *mvm-eval-runtime-p* compile-lambda
   materializes captureless lambdas as #x52 closures, so the raw-offset
   shape doesn't escape as a result value.  A closure inside a LIST result
   escapes too: (funcall (car (f))), F returning (list (lambda ...)), jumped
   to a bytecode offset.  So a list is searched as an argument list is
   (%MVM-ARG-WRAP-BUDGET conses).  Everything else passes through unchanged."
  (cond ((consp v)
         (%mvm-wrap-escaping-deep v bc ftab rt lam-offsets %mvm-arg-wrap-budget))
        ((and v (not (integerp v))
              (= (obj-subtag v) #x52)
              (%mvm-module-fn-offset-p (%prim-aref v 0) lam-offsets))
         (%mvm-escape-trampoline v bc ftab rt lam-offsets))
        (t v)))

;;; ============================================================
;;; Native-call argument collection (register file + overflow stack)
;;; ============================================================

(defun %mvm-store-fn-name-p (name)
  "True if NAME is a STORAGE-SINK native bridge fn — one that merely STORES its
   lambda argument (into a global cell / the symbol-function table) rather than
   CALLING it.  Such an argument must NOT be trampoline-wrapped: the wrap turns
   an in-module mvm-eval lambda (offset / #x52 closure) into a NATIVE trampoline
   closure, whose slot-0 is a native fn-addr — NOT a bytecode offset.  mvm-eval's
   own funcall CLOSURE path call-indirects slot-0 as a bytecode offset, so a
   stored-then-mvm-eval-funcalled trampoline jumps to a bogus PC and returns stale
   VR (= the fn itself: `(eq (funcall stored) stored)` was T).  Storing the RAW
   mvm-eval representation instead lets a later mvm-eval funcall dispatch it via the
   normal in-module offset/closure path (the same path a direct funcall uses).
   Comparison is by NAME string (case-insensitive) since NAME is the runtime-
   table key the mvm-eval compiler emitted for the CALL."
  ;; WS5 #203 gap 2 — REPURPOSED.  This no longer means "do not wrap"; it means
  ;; "this sink's argument OUTLIVES the module, so wrap it DEEPLY".
  ;;
  ;; The original no-wrap was correct against the OLD funcall dispatch, which
  ;; reported #x52 for any closure object and so call-indirected a native
  ;; trampoline's slot 0 as a bytecode pc.  op-obj-subtag has since grown the
  ;; arm that fixes exactly that (a #x52 whose slot 0 is not a recorded offset
  ;; of the CURRENT module is reported #x51 and routed to the native bridge),
  ;; so storing a trampoline became safe — and storing RAW became the defect:
  ;; the stored offset indexes the DEFINING module's bytecode, which the later
  ;; module does not have.  That was fixed by wrapping here (9fefc2e).
  ;;
  ;; But wrapping only reached the value the sink was HANDED.  For
  ;; `(defparameter *tbl* (list (lambda () 7)))` that value is the CONS, so the
  ;; closure INSIDE it stayed raw and `(funcall (car *tbl*))` from a later form
  ;; still died.  Measured: the bare stored closure has a native slot 0
  ;; (#<fn>), the one inside the cons still had a raw offset (86).  Confirmed
  ;; on x64 and i386 too, so this is shared, not an aarch64 nicety — and it is
  ;; the shape libraries use for handler/hook tables and method lists.
  (and (stringp name)
       (or (string-equal name "SET-SYMBOL-VALUE")
           (string-equal name "SET-SYMBOL-FUNCTION")
           ;; DEFVAR / DEFPARAMETER's compiled store.  Not plain %GV-SET: a
           ;; deep walk on every SETQ of a list would make a push loop on a
           ;; global quadratic.
           (string-equal name "%GV-SET-DEF"))))

(defun %mvm-wrap-escaping-deep (v bc ftab rt lam-offsets budget)
  "%MVM-WRAP-ESCAPING, but reaching THROUGH cons structure.

   Used only at the storage sinks (see %mvm-store-fn-name-p), whose argument
   escapes into a global and outlives the module that built it.  Every other
   bridge argument keeps the cheap shallow wrap.

   Rewrites IN PLACE (set-car/set-cdr) rather than rebuilding, so object
   IDENTITY is preserved; safe because the replaced value is an in-module
   closure, meaningless outside its defining module.

   BUDGET bounds the TOTAL number of nodes visited across the whole walk.  It
   used to be passed DOWN each car as (- left 1), a fresh allowance per
   branch, so a large nested value with shared substructure -- the ansi-test's
   *UNIVERSE*, once DEFPARAMETER became a sink -- was walked combinatorially
   and loading hung.  One shared counter makes the walk linear and bounded."
  (%mvm-wrap-deep-1 v bc ftab rt lam-offsets (cons budget nil)))

(defun %mvm-wrap-deep-1 (v bc ftab rt lam-offsets left)
  "Worker for %MVM-WRAP-ESCAPING-DEEP; LEFT is a one-cons shared counter."
  (if (or (null v) (<= (car left) 0))
      v
      (if (consp v)
          (let ((node v))
            (loop
              (when (or (not (consp node)) (<= (car left) 0)) (return nil))
              (set-car left (- (car left) 1))
              (let* ((a (car node))
                     (wa (if (consp a)
                             (%mvm-wrap-deep-1 a bc ftab rt lam-offsets left)
                             (%mvm-wrap-escaping a bc ftab rt lam-offsets))))
                (unless (eq wa a) (set-car node wa)))
              (let ((d (cdr node)))
                (if (consp d)
                    (setq node d)
                    (progn
                      (let ((wd (%mvm-wrap-escaping d bc ftab rt lam-offsets)))
                        (unless (eq wd d) (set-cdr node wd)))
                      (return nil)))))
            v)
          (%mvm-wrap-escaping v bc ftab rt lam-offsets))))

(defun %mvm-wrap-stored-list (v bc ftab rt lam-offsets)
  "V as a store into a cons leaves it.  The cons may be anyone's -- a special's value cell is
   one, and an inline binding is a SET-CDR of it -- so a list's closures become functions first,
   as an argument list's do.  Only the first few conses: a loop that links lists stores one at
   every step."
  (if (consp v)
      (%mvm-wrap-escaping-deep v bc ftab rt lam-offsets 8)
      (%mvm-wrap-escaping v bc ftab rt lam-offsets)))

(defun %mvm-wrap-stored-car (cell v bc ftab rt lam-offsets)
  "V as a store into CELL's CAR leaves it: as %MVM-WRAP-STORED-LIST, but a bare closure stays as
   it is in the box of a captured variable (%CELL-MARK), which this module calls directly.  In
   any other cons another module finds it: (setf (car *hook*) (lambda ...)) left a bytecode
   offset there, and calling it jumped to that address."
  (if (and (not (consp v)) (eql (cdr cell) #xB0C5E1))
      v
      (%mvm-wrap-stored-list v bc ftab rt lam-offsets)))

(defun %mvm-collect-call-args (state regs nargs bc ftab rt lam-offsets &optional no-wrap)
  "Collect the NARGS arguments for a native bridge call, in order
   (arg0 arg1 … arg{nargs-1}), wrapping any escaping mvm-eval lambda value.
   NO-WRAP is a legacy parameter NAME: it now selects the DEEP wrap for
   storage-sink fns (see %mvm-store-fn-name-p), not the absence of wrapping.

   The MVM calling convention places the FIRST 4 args (compiler.lisp's
   +max-reg-args+ — hardcoded 4 here because that constant is defined in
   compiler.lisp, which loads AFTER interp.lisp) in registers V0..V3.  Args
   with index >= 4 are OVERFLOW: compile-call / compile-funcall :push them
   onto the mvm-stack (top of stack = arg4, next below = arg5, …) just
   before the :call / :call-indirect.  The original bridge read EVERY arg
   from regs[0..nargs-1], so for nargs>4 it read STALE register slots for
   args 4+ — every native fn bridge-called from mvm-eval with >=5 args got
   garbage for its 5th+ argument (the assoc/member/adjoin/remove/… clusters:
   the keyword validators saw garbage where :allow-other-keys / :test / :key
   should be → spurious PROGRAM-ERROR returned as a value).  Read the
   overflow args from the mvm-stack here (non-destructively — the caller's
   post-call POP cleanup still drains them)."
  (let ((args nil))
    ;; Prepend the overflow args FIRST in reverse (arg{nargs-1} … arg4) so the
    ;; final list begins arg0..arg3 (added below) then arg4..arg{nargs-1}.
    (when (> nargs 4)
      (let ((over (- nargs 4))
            (rev nil)
            (s (mvm-stack state)))
        ;; Walk the top OVER stack cells: car=arg4, cadr=arg5, …  Collect into
        ;; REV so rev = (arg{nargs-1} … arg4).
        (dotimes (i over)
          (setq rev (cons (car s) rev))
          (setq s (cdr s)))
        ;; rev = (arg{nargs-1} … arg4); prepend each (wrapped) → args now =
        ;; (arg4 … arg{nargs-1}).
        (dolist (v rev)
          ;; NO-WRAP is now the STORAGE-SINK flag (see %mvm-store-fn-name-p):
          ;; the argument outlives this module, so wrap it DEEPLY — reaching
          ;; through cons structure — instead of shallowly.  Everything else
          ;; keeps the cheap shallow wrap.
          (push (%mvm-wrap-escaping-deep v bc ftab rt lam-offsets
                                         (if no-wrap 1000 %mvm-arg-wrap-budget))
                args))))
    ;; Prepend the register args (indices min(nargs,4)-1 … 0) so they lead.
    (let ((i (- (if (> nargs 4) 4 nargs) 1)))
      (loop
        (when (< i 0) (return))
        (push (%mvm-wrap-escaping-deep (svref regs i) bc ftab rt lam-offsets
                                       (if no-wrap 1000 %mvm-arg-wrap-budget))
              args)
        (setq i (- i 1))))
    args))

;;; ============================================================
;;; The Main Interpreter
;;; ============================================================

;;; THE REGISTER FILE IS NOT A SEQUENCE TO THE RUNTIME.  Slot 0 is V0, the first argument, and a
;;; vector whose slot 0 is the symbol %STRUCT-INSTANCE is a structure (cl-clos.lisp
;;; %STRUCT-INSTANCE-P): SUBSEQ of the registers, at the call of a function given that symbol,
;;; signalled "#S(NIL) is not of type SEQUENCE" -- so did writing a pea on an interpreted image
;;; (%PEA-COLLECT-NEEDS walks a DEFSTRUCT's constants).  REPLACE said the same of the saved
;;; registers, whose slot 0 is V4.  So: slot by slot.
(defun %regs-save-callee (regs)
  "A fresh vector of REGS' callee-saved V4..V13."
  (let* ((n (- (+ +vreg-v13+ 1) +vreg-v4+)) (v (make-array n)) (i 0))
    (loop (when (>= i n) (return v))
      (setf (svref v i) (svref regs (+ +vreg-v4+ i)))
      (setq i (+ i 1)))))

(defun %regs-restore-callee (regs saved)
  "V4..V13 of REGS back from SAVED (%REGS-SAVE-CALLEE)."
  (let ((n (- (+ +vreg-v13+ 1) +vreg-v4+)) (i 0))
    (loop (when (>= i n) (return regs))
      (setf (svref regs (+ +vreg-v4+ i)) (svref saved i))
      (setq i (+ i 1)))))

(defun %regs-copy (from to)
  "The whole register file FROM into TO; TO."
  (let ((i 0))
    (loop (when (>= i +num-vregs+) (return to))
      (setf (svref to i) (svref from i))
      (setq i (+ i 1)))))

(defun %mvm-longjmp-restore (state)
  "Perform an MVM LONGJMP: pop the nearest jmp-buf saved by SETJMP (TRAP #x0510),
   restore the dynamic interp state it captured, set VR to a non-NIL marker so
   the handler-case's BNNULL takes the handler path, and RETURN the bytecode
   resume-PC the loop should jump to.  Returns NIL when no handler frame is
   active (an unbalanced longjmp — the caller re-signals)."
  (let ((jb (pop (mvm-handlers state))))
    (when jb
      (setf (mvm-stack state) (mvm-jb-stack jb))
      (setf (mvm-call-stack state) (mvm-jb-call-stack jb))
      (setf (mvm-nargs state) (mvm-jb-nargs jb))
      (setf (mvm-cenv state) (mvm-jb-cenv jb))
      (setf (mvm-mv-count state) (mvm-jb-mv-count jb))
      (let ((regs (mvm-regs state)))
        (setf (svref regs +vreg-vfp+) (mvm-jb-vfp jb))
        (reg-set-t regs +vreg-vr+))
      (mvm-jb-pc jb))))

;; WS3 flip MV propagation: secondary values of the LAST completed
;; mvm-interpret call, as (count . secondaries-list), or NIL when the run
;; ended with MV-count = 1 (the single-value case).  Production EVAL must
;; return the evaluated form's MULTIPLE values to its native caller
;; ((multiple-value-list (eval '(values 1 2 3))) → (1 2 3)) — but the
;; interpreter models the MV slots in its per-state SIMULATED memory hash,
;; which is unreachable once mvm-interpret returns.  So the return path
;; (return-raw NIL only — the mvm-eval path) stashes the simulated MV state
;; here; mvm-eval-forms / %mvm-eval-run-tuple read it IMMEDIATELY after their
;; mvm-interpret call returns and re-emit the values via values-list (a
;; native fn that writes the REAL MV slots and is exempt from the
;; set-mv-count=1 epilogue).  Read-right-after-set means nesting is safe:
;; an inner (eval …) inside an outer interpret overwrites this, but its
;; reader (the inner mvm-eval tail) consumed it before the outer interpret
;; resumed.  Defvar defaults NIL at boot — exactly the wanted initial state.
(defvar *mvm-last-mv* nil)


(defun %mvm-collect-mv-secs (state mvc)
  "Read the MVC-1 SECONDARY values (indices 0..MVC-2) from the simulated
   MV-value slots (#x10000098 + i*8), in order.  Reads back-to-front so
   each element prepends — no reverse needed.  Read as VALUES, as op-load
   does: a word round trip (%val->word, then %word->val) loses bit 30 where
   a fixnum is 31 bits -- 2^29 came back as -2^29 on ppc32."
  (let ((secs nil)
        (i (- mvc 2)))
    (loop
      (when (< i 0) (return secs))
      (setq secs (cons (mem-read-value state (+ (%conv-addr #x10000098) (* i 8)) 3)
                       secs))
      (setq i (- i 1)))))

;;; AOT wrappers for the three WS4 JIT trap primitives, so the interpreter's
;;; #x0531/#x0532/#x0533 arms can reach the NATIVE trap of whatever target this
;;; image is built for (the compiler inlines the primitives at every call
;;; site, so there is no other defun to call).  Never call these from compiled
;;; code — write the primitive itself.
(defun %runtime-fn-name-symbol (name)
  "The symbol a runtime function-table key NAME (PKG::SYM, PKG:SYM or SYM)
   names, when it can be found; else NAME itself."
  (if (not (stringp name))
      name
      (let* ((u (and (boundp (quote *%uninterned-fn-keys*)) *%uninterned-fn-keys*
                     (gethash name *%uninterned-fn-keys*)))
             (p2 (search "::" name))
             (p1 (and (not p2) (position (code-char 58) name)))
             (pkg-name (cond (p2 (subseq name 0 p2)) (p1 (subseq name 0 p1)) (t nil)))
             (sym-name (cond (p2 (subseq name (+ p2 2))) (p1 (subseq name (+ p1 1))) (t name)))
             (pkg (if pkg-name (%find-package-internal pkg-name) *package*)))
        (or u (and pkg (find-symbol sym-name pkg)) name))))

(defun %mmap-exec-page-1 (n) (%mmap-exec-page n))
;; The same for %MMAP-SHARED-PAGE (#x0504) and %JIT-FREE-PAGE (#x0534): inside the range the FRAME-ALLOC arm
;; below takes as a no-op, so interpreted code that asked for a shared page got its own SIZE back as the
;; address (test/hosted-term-encode-syms.lisp wrote to #x1000; CLAUDE.md's "echoed its argument").
(defun %mmap-shared-page-1 (n) (%mmap-shared-page n))
(defun %jit-free-page-1 (base len) (%jit-free-page base len))
(defun %jit-call-1 (entry) (%jit-call entry))
(defun %jit-icache-flush-1 (addr len) (%jit-icache-flush addr len))

(defun mvm-interpret (bytecode &key (entry-point 0) function-table runtime-table
                                    (return-raw t) initial-args initial-cenv
                                    lambda-offsets)
  "Keyword front end of %MVM-INTERPRET-1 (see there)."
  (%mvm-interpret-1 bytecode entry-point function-table runtime-table
                    return-raw initial-args initial-cenv lambda-offsets))

;;; Positional: the trampoline calls this once per interpreted CALL, and the
;;; keyword entry's &KEY parse (seven keywords, each a runtime-interned literal)
;;; was a measurable share of every cross-module call.
(defun %interp-propagate (c)
  "Pass condition C, ALREADY SIGNALLED, on to the next enclosing handler-case.
   The interpreter's per-opcode HANDLER-CASE catches every error a bridged
   native call signals; when the bytecode has no handler frame of its own the
   condition must keep going outward.  It used to (ERROR C) -- a SECOND signal,
   so every HANDLER-BIND handler between here and the catcher ran twice for one
   error (an outer handler-bind's count of 1 read 2).  The handlers have had
   their turn; this longjmps to the next frame the way the first signal would
   have, with C as the condition, and re-signals only where nothing is armed
   (and on the build host, which has no handler-frame stack)."
  ;; %HC-LONGJMP is a compiler intrinsic (TRAP #x0511), not a function: call
  ;; it directly.  The host never gets that far.
  ;; %ERROR-HANDLER-ACTIVE-P is an intrinsic as well; the image-only function
  ;; %INTERP-INFLIGHT-CONDITION (cl-conditions) is what says "in the image".
  (if (and (fboundp '%interp-inflight-condition)
           (%error-handler-active-p))
      (progn (setq *current-condition* c)
             (%hc-longjmp))
      (error c)))

(defun %mvm-interpret-1 (bytecode entry-point function-table runtime-table
                         return-raw initial-args initial-cenv lambda-offsets)
  "Execute MVM bytecode starting at ENTRY-POINT.
   When RET or HALT is reached, return VR.  RETURN-RAW (default T, for callers
   that re-tag the result themselves via `(ash result -1)`) returns the RAW WORD
   %val->word(VR); pass RETURN-RAW NIL to get VR's VALUE directly — needed for
   boundary fixnums (|value| >= 2^61) whose word exceeds the in-image 62-bit
   fixnum range, so %val->word (and the caller's later %word->val) would overflow.
   RUNTIME-TABLE (optional, synthetic-offset -> native fn name string) routes
   CALLs to functions outside the bytecode module to a direct native funcall.

   INITIAL-ARGS / INITIAL-CENV (re-entrancy support, the native-HOF-over-an-
   mvm-eval-lambda path): when a native higher-order function (mapcar/reduce/…)
   funcalls an mvm-eval lambda VALUE that escaped to native code, the escaping
   value is a trampoline closure (see %mvm-make-trampoline) that RE-ENTERS this
   interpreter at the lambda's bytecode offset.  INITIAL-ARGS is the list of
   call arguments — they are loaded into V0..Vn (the normal arg registers) and
   NARGS is set, exactly as an in-module CALL caller would set them, so the
   lambda's frame-enter prologue spills them into its frame.  INITIAL-CENV is
   the closure env (slot 1 of a #x52 closure) so a CAPTURING escaped lambda can
   resolve its captured vars via op-get-cenv.  The args are VALUES (the native
   funcall passes real values) so they are stored with raw svref, matching the
   in-module call convention (op-call's bridge reads args via svref too)."
  (let* ((state (make-mvm-state))
         ;; NIL's top half (the LI arm's NIL/T test), from NIL itself: as
         ;; +MVM-NIL-B3+/-B2+ constants these were bytes of an address folded
         ;; into the code, which a Mac image cannot relocate (mac68k-reloc.lisp)
         (nil-hi16 (logand (ash (%val->word nil) -16) #xFFFF))
         (bc (if (typep bytecode '(simple-array (unsigned-byte 8) (*)))
                 bytecode
                 (coerce bytecode '(simple-array (unsigned-byte 8) (*)))))
         (pc entry-point) (len (length bc))
         ;; HALTED, as a local: the only two writers are arms of this
         ;; function (HALT, and RET with no frame), and the struct accessor
         ;; was a call on every instruction.  The slot is still set.
         (%halted nil)
         ;; Read ONCE per entry, not per instruction: a special read in image
         ;; code is a globals-table probe (%GV-REF), and the per-opcode
         ;; (when *mvm-trace* ...) made it ~10% of a Quicklisp load.  Setting
         ;; *MVM-TRACE* takes effect at the next interpreter entry.
         (%trace-on *mvm-trace*)
         (ftab (or function-table (vector)))
         (regs (mvm-regs state))
         ;; Unboxed single-float FP register file (F0..F5) for the interpreter
         ;; arm — a LOCAL, not a defvar: images that never run
         ;; init-all-globals (the ANSI corpus runner) left a global unbound and
         ;; the arm faulted (gate23: plus.25 / plus.reassociation.1).
         (fregs (make-array 12 :initial-element 0.0f0)))
    (declare (type fixnum pc len) (type simple-vector regs) (ignorable ftab))
    (reg-set-nil regs +vreg-vn+)  ; VN holds the canonical NIL immediate
    (reg-set regs +vreg-vpc+ pc)
    ;; Re-entry arg marshalling: store each initial arg VALUE into V0..Vn and
    ;; set NARGS, then set the closure env.  Mirrors what a normal CALL caller
    ;; does (args in V0..V3 via push/pop, :set-nargs) so the callee's
    ;; frame-enter / &rest prologue see them.
    (when initial-args
      (let ((i 0) (tail-call nil))
        ;; More than 120 (compiler.lisp's +APPLY-SPREAD-MAX+): 120 positional
        ;; and the list of the rest as the 121st, nargs 254
        ;; (+REST-TAIL-NARGS+) -- what a native APPLY passes, and what the
        ;; callee's &rest prologue (and the #x0530 copy, capped at 121) take.
        (when (nthcdr 120 initial-args)
          (setq tail-call t)
          (setq initial-args (append (subseq initial-args 0 120)
                                     (list (nthcdr 120 initial-args)))))
        (dolist (a initial-args)
          ;; Args 0..3 go in V0..V3 — the MVM calling convention's register
          ;; window (4 = compiler.lisp's +max-reg-args+, hardcoded here for
          ;; the same load-order reason as %mvm-collect-call-args).  Args 4+
          ;; go on the mvm-stack, top = arg4 — exactly where an in-module
          ;; CALLER's push sequence leaves them, so the callee's frame-enter
          ;; overflow copy (>4 fixed params) and the &rest prologue's 0x0530
          ;; trap find them.  Registers V4+ alone were invisible to both: a
          ;; trampoline-called function with >4 params read 0 for every arg
          ;; past the register window (the ensure-inherited 8-arg TYPE-ERROR
          ;; cluster, asdf gauntlet).  NEVER store past the register window:
          ;; the old `V0+i < +num-vregs+` guard let a 17th+ arg overwrite the
          ;; SPECIAL registers (VR=16 … VN=19 the canonical NIL … VPC=22), so
          ;; any trampoline call with >=20 args corrupted NIL and the callee
          ;; TYPE-ERRORed (ensure-package's 27-arg apply, define-package).
          (if (< i 4)
              (setf (svref regs (+ +vreg-v0+ i)) a)
              (setf (mvm-stack state)
                    (append (mvm-stack state) (list a))))
          (setf i (+ i 1)))
        (setf (mvm-nargs state) (if tail-call 254 i))))
    ;; The closure-env register is stored as a VALUE (op-set-cenv stores
    ;; `svref regs vs` directly; op-get-cenv stores it back into the dest
    ;; slot).  Storing the raw WORD here (the old `%val->word` round-trip)
    ;; hid the env pointer from the moving GC — see the op-set-cenv comment.
    ;; INITIAL-CENV is already a VALUE (slot 1 of the #x52 closure).
    (when initial-cenv
      (setf (mvm-cenv state) initial-cenv))

    ;; Initialize the SIMULATED MV-count slot to 1 (single value) so the
    ;; return path below can trust it even for a module that never writes
    ;; it (a bare literal thunk with a values-preserving tail shape).  In
    ;; native code the real slot always holds the last callee's count; the
    ;; fresh per-state memory hash would otherwise read as 0 (= "zero
    ;; values"), corrupting single-value results.  Word encoding matches
    ;; op-store / the bridge mirror: the WORD of the fixnum count.
    (mem-write state (%conv-addr #x10000090) (%val->word 1) 3)

    (loop
      ;; Re-load regs from the state each iteration: the compiled in-image
      ;; interpreter may cache `regs` in a register, but a GC during
      ;; interpretation copies the regs array and only updates the live root
      ;; (the state's slot) — a cached local would go stale and svref/setf
      ;; would read/write the dead from-space copy.  Reading mvm-regs fresh
      ;; each step always sees the current copy.  (Host SBCL is unaffected;
      ;; this is belt-and-suspenders there.)
      (setf regs (mvm-regs state))
      (when (or %halted (>= pc len))
        (if return-raw
            (return (reg-get regs +vreg-vr+))       ; raw word (caller re-tags)
            ;; Value path (mvm-eval): stash the run's MULTIPLE-VALUE state for
            ;; the caller (see *mvm-last-mv*).  The simulated MV-count slot
            ;; is authoritative here: compile-values / the bridge mirror
            ;; write it, the fn epilogue's op-set-mv-count resets it to 1
            ;; (matching native, where they are ONE real location), and the
            ;; entry above initialized it to 1.  Counts outside [0..21], more
            ;; than MV-VALS holds, are treated as 1 (defensive: a raw store
            ;; aliasing the slot).
            (let ((%mvc (%word->val (mem-read state (%conv-addr #x10000090) 3))))
              (if (and (integerp %mvc) (>= %mvc 0) (<= %mvc 21) (not (eql %mvc 1)))
                  (setq *mvm-last-mv* (cons %mvc (%mvm-collect-mv-secs state %mvc)))
                  (setq *mvm-last-mv* nil))
              (return (svref regs +vreg-vr+)))))    ; value directly (boundary-safe)
      (when %trace-on
        ;; pc, opcode, flags, then V0..V7 as MACHINE WORDS (hex) -- the words
        ;; are what the word-level ops see, and a value<->word round trip that
        ;; goes wrong (the 30-bit tower's failure mode) shows up here directly.
        (format t "  TRACE pc=~D op=~D flags=~S vr=~X regs=~{~X~^ ~}~%"
                pc (aref bc pc) (mvm-flags state) (reg-get regs +vreg-vr+)
                (list (reg-get regs 0) (reg-get regs 1) (reg-get regs 2)
                      (reg-get regs 3) (reg-get regs 4) (reg-get regs 5)
                      (reg-get regs 6) (reg-get regs 7))))
      (let ((opcode (aref bc pc))
            ;; %lj — set non-NIL by the condition handler below when a host
            ;; condition signalled DURING this opcode (a bridged `error`/`throw`
            ;; native call) must be converted into an MVM LONGJMP to the nearest
            ;; active handler-case frame.  Performed AFTER the handler-case
            ;; unwinds the host stack back here, so the loop's pc/regs locals
            ;; (in the enclosing let*) survive and can be redirected.
            (%lj nil))
        (setf pc (1+ pc))
        (handler-case
        (case opcode
          ;; THE MOST FREQUENT FIRST.  CASE tests its keys in order and this one has
          ;; 148, laid out as the opcode table is -- so OBJ-REF (every read of a local),
          ;; OBJ-SET, CALL, RET and SET-NARGS, among the commonest instructions there
          ;; are, sat past a hundred others, and each one executed walked there.  On a
          ;; 68000 the interpreter is 176 KB of threaded code paged through a 104 KB
          ;; cache: that walk read most of it from disk for a single instruction.
          ;; These are the instructions a REPL session's code is made of, commonest
          ;; first (counted over its DEFUNs' IR; TRAP is the frame instructions).
          (#.+op-nop+ nil)
          (#.+op-break+ (break "MVM BREAK at PC ~D" (1- pc)))
          (#.+op-mov+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               ;; Plain register-to-register copy: move the slot VALUE directly.
               ;; The old `(reg-set vd (reg-get vs))` round-tripped through
               ;; %val->word (SHL 1) then %word->val (SAR 1) — an identity ONLY
               ;; while %val->word's value<<1 fits int64.  For a fixnum VALUE
               ;; near 2^62 the compiled :shl's value<<2 overflows the register
               ;; and the :sar reads garbage, CORRUPTING the moved operand.  The
               ;; mvm-eval pairwise-arith step (%compile-arith-arg-step-e2) emits
               ;; `:mov temp dest` on a freshly compiled ~2^62 literal, so
               ;; `(+ -3 4611686018427387900)` fed generic-add a garbage second
               ;; operand and returned -7 (native was correct).  A move needs no
               ;; reinterpretation — the slots already hold real VALUES.
               (setf (svref regs vd) (svref regs vs)) (setf pc npc2))))
          (#.+op-obj-ref+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vobj npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (idx npc3) (%ifetch-byte bc npc2)
                 (let ((obj (svref regs vobj)))
                   (setf (svref regs vd) (%obj-elt-ref obj idx)))
                 (setf pc npc3)))))
          (#.+op-br+
           (multiple-value-bind (off npc) (%ifetch-s32 bc pc)
             (setf pc (+ npc off))))
          ;; PUSH/POP store real VALUES on mvm-stack (not raw words) so the GC
          ;; traces/updates pushed pointers — same GC-safety reason as the regs
          ;; vector.  (A pushed float/cons raw-word integer would be invisible to
          ;; the collector and go stale across an allocation, e.g. when building
          ;; several boxed-float args.)
          (#.+op-push+
           (multiple-value-bind (vs npc) (%ifetch-reg bc pc)
             ;; regs already hold real VALUES — push the value directly (the
             ;; old %word->val∘reg-get round-trip overflowed for boundary fixnums).
             (push (svref regs vs) (mvm-stack state)) (setf pc npc)))
          (#.+op-pop+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (unless (mvm-stack state) (error "MVM: stack underflow at PC ~D" (1- pc)))
             (setf (svref regs vd) (pop (mvm-stack state))) (setf pc npc)))
          (#.+op-set-nargs+
           (multiple-value-bind (n npc) (%ifetch-byte bc pc)
             (setf (mvm-nargs state) n) (setf pc npc)))
          ;; TAILCALL is CALL without the frame record: an in-module callee
          ;; jumps, and its RET returns to OUR caller; a runtime callee runs
          ;; (as from CALL), then this function returns.  The compiler emits a
          ;; TAILCALL only with nothing pushed (stack = this function's entry
          ;; stack), so the jump leaves the state a fresh CALL would.
          ((#.+op-call+ #.+op-tailcall+)
           ;; a runtime stub's target is not formed (a bignum on a 30-bit tower):
           ;; %MVM-RT-ENTRY reads its number from the bytes
           (multiple-value-bind (target npc)
               (if (%mvm-rt-target-p runtime-table bc pc) (values nil (+ pc 4)) (%ifetch-u32 bc pc))
             (if (null target)
                 ;; Runtime native call: funcall the real function inline with
                 ;; %word->val'd args (raw words -> real values, no marshalling),
                 ;; store %val->word of the result in VR, continue after the CALL.
                 (let* ((entry (%mvm-rt-entry runtime-table bc pc))
                        (name (car entry))
                        (fn (or (%mvm-rt-cell-fn-1 (cdr entry) name)
                                (%interp-undefined-call entry name)))
                        (nargs (mvm-nargs state)))
                   (if fn
                       (let ((args
                              ;; regs hold real VALUES — pass them directly (the
                              ;; old %word->val∘reg-get round-trip overflowed for
                              ;; a boundary-fixnum arg/result).  %mvm-collect-call-
                              ;; args reads args 0..3 from V0..V3 and args 4+ from
                              ;; the mvm-stack (overflow), wrapping any escaping
                              ;; mvm-eval lambda value (a #x52 closure-over-offset or
                              ;; a bare in-module offset) in a re-entrant
                              ;; trampoline so a NATIVE higher-order callee
                              ;; (mapcar/reduce/…) can funcall it.  Pre-fix this
                              ;; read regs[0..nargs-1] only, so a >4-arg native
                              ;; call got garbage for its 5th+ arg.
                              (%mvm-collect-call-args state regs nargs
                                                      bc ftab runtime-table
                                                      lambda-offsets
                                                      (%mvm-rt-cell-store-p-1 (cdr entry) name))))
                         ;; PROPAGATE SECONDARY VALUES across the bridge.  Native
                         ;; multi-valued fns (floor/truncate/round/rem returning a
                         ;; quotient AND remainder) write their secondaries to the
                         ;; REAL MV slots, which mvm-eval never reads — mvm-eval reads the
                         ;; SIMULATED MV slots (the mvm-memory hash, where compile-
                         ;; values / multiple-value-bind store via op-store and read
                         ;; via op-load).  So capture ALL return values here and
                         ;; mirror them into the simulated slots using the SAME word
                         ;; encoding op-store uses for :u64 (the WORD = %val->word of
                         ;; the value): mem-write count to +mv-count-addr+ and each
                         ;; secondary's word to +mv-values-addr+ + i*8.  The primary
                         ;; still goes in VR (single-value calls write count=1, so the
                         ;; non-MV path is unchanged).  Constants are interp-local
                         ;; (the compiler loads after interp, so its +mv-*-addr+
                         ;; defconstants aren't in scope here) — use the raw addrs.
                         (let* ((vals (multiple-value-list (apply fn args)))
                                (nvals (length vals)))
                           (setf (svref regs +vreg-vr+) (car vals))
                           ;; count slot (#x10000090) holds the WORD of the fixnum
                           ;; count — match a normal (setf (mem-ref ... :u64) n),
                           ;; which stores (reg-get) = %val->word of the fixnum.
                           (mem-write-value state (%conv-addr #x10000090) nvals 3)
                           ;; secondaries (value 1+) -> #x10000098 + i*8, stored
                           ;; as VALUES (op-store's path).  The old %val->word
                           ;; SHL overflowed for |v| >= 2^61, so (floor 1 mnf)'s
                           ;; remainder -4611686018427387903 came back as 1.
                           (let ((i 0))
                             (dolist (v (cdr vals))
                               (mem-write-value state (+ (%conv-addr #x10000098) (* i 8)) v 3)
                               (incf i)))))
                       ;; Unresolved runtime name: signal UNDEFINED-FUNCTION
                       ;; (CL semantics — `(eval '(no-such-fn))` must signal).
                       ;; The old silent `(reg-set VR +mvm-nil+)` made every
                       ;; undefined call quietly evaluate to NIL under mvm-eval,
                       ;; so error-expecting ANSI tests failed and value tests
                       ;; got NILs (WS3 flip).  The signal lands in this
                       ;; DO-instruction's outer handler-case: routed to an
                       ;; in-module handler frame when one is active, else
                       ;; re-signalled out of mvm-interpret to the caller.
                       ;; CELL-ERROR-NAME is the SYMBOL (upstream
                       ;; CELL-ERROR-NAME.2): NAME is the runtime-table key,
                       ;; "PKG::SYM" or a bare name.
                       (error (quote undefined-function)
                              :name (%runtime-fn-name-symbol name)))
                   (setf pc npc)
                   (when (eql opcode +op-tailcall+)
                     ;; ... and return, as +OP-RET+
                     (if (mvm-call-stack state)
                         (let ((frame (pop (mvm-call-stack state))))
                           (setf pc (first frame))
                           (setf (mvm-stack state) (second frame))
                           (setf (svref regs +vreg-vfp+) (third frame))
                           (when (fourth frame)
                             (%regs-restore-callee regs (fourth frame))))
                         (progn (setq %halted t) (setf (mvm-halted state) t)))))
                 ;; In-module call: push return frame, jump to the bytecode.
                 ;; SAVE VFP (the caller's frame array) in the frame: the
                 ;; callee's frame-enter overwrites VFP with a fresh array and
                 ;; nothing restored it, so after the callee RET the caller
                 ;; read its OWN locals through the callee's frame → a local
                 ;; re-read after a call returned NIL (the accumulator
                 ;; `(funcall f) (funcall f)` lost f on the 2nd read).  op-ret
                 ;; restores VFP from the frame.
                 (progn
                   ;; CALLEE-SAVED REGISTERS (2026-09-18): native code preserves
                   ;; V4-V8 (x19-x23) and the local registers V9/V10 (x6/x7)
                   ;; through the callee's prologue/epilogue, and the compiler's
                   ;; register promotion relies on that (a promoted local is
                   ;; live across calls).  Snapshot V4..V10 into the frame and
                   ;; restore them at RET so the interpreter is faithful to the
                   ;; ISA (found by the promotion probe: recursion clobbered the
                   ;; caller's promoted locals under MODUS_NO_JIT).
                   ;; A TAILCALL pushes nothing: the callee's RET pops OUR
                   ;; caller's record, which restores what that caller saved.
                   (unless (eql opcode +op-tailcall+)
                     (push (list npc (mvm-stack state) (svref regs +vreg-vfp+)
                                 (%regs-save-callee regs))
                           (mvm-call-stack state)))
                   (setf pc (if (< target (length ftab)) (aref ftab target) target))))))
          (#.+op-obj-set+
           (multiple-value-bind (vobj npc) (%ifetch-reg bc pc)
             (multiple-value-bind (idx npc2) (%ifetch-byte bc npc)
               (multiple-value-bind (vs npc3) (%ifetch-reg bc npc2)
                 (let ((obj (svref regs vobj))
                       (v (svref regs vs)))
                   ;; A slot store is an ESCAPE, like an argument to a native
                   ;; call: the object may be read by native code, which can
                   ;; only funcall a native closure.  So an in-module lambda
                   ;; closure goes in as its (cached, so EQ-stable) trampoline.
                   ;; The inlined structure writer -- (setf (desk-keyboard-fn d)
                   ;; (lambda ...)) used to be a CALL of the native setter, whose
                   ;; argument the bridge wrapped -- stored the interpreter
                   ;; closure raw, and glass's native %FOCUS then jumped through
                   ;; its bytecode offset (opening Notes on the Zero).  Stores
                   ;; INTO a closure are how one is built (slot 0 the offset,
                   ;; slot 1 the environment) and are left alone.
                   (unless (or (integerp v) (consp v) (null v)
                               (and obj (not (consp obj)) (not (integerp obj))
                                    (= (obj-subtag obj) #x52)))
                     (setq v (%mvm-wrap-escaping-result v bc ftab runtime-table
                                                        lambda-offsets)))
                   (%obj-elt-set obj idx v))
                 (setf pc npc3)))))
          (#.+op-bne+
           (multiple-value-bind (off npc) (%ifetch-s32 bc pc)
             (setf pc (if (/= (mvm-flags state) 0) (+ npc off) npc))))
          (#.+op-cmp+
           (multiple-value-bind (va npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vb npc2) (%ifetch-reg bc npc)
               ;; Compare the register VALUES directly.  The old
               ;; `(reg-get regs vX)` = `%val->word` (SHL 1) OVERFLOWS the
               ;; 64-bit register for a fixnum VALUE near 2^62 (V<<1 sets
               ;; the top word bit → the SHL's V<<2 wraps negative), so
               ;; `(< BIG-POSITIVE 0)` wrongly returned :lt.  Two big
               ;; fixnums compared to EACH OTHER happened to survive
               ;; (both wrap the same way, order preserved), but a big
               ;; fixnum vs a small constant did not — breaking the
               ;; sign test in compile-mod's floor adjustment (the mvm-eval
               ;; mod bug).  Two fixnums compare as their words do; anything
               ;; else goes to %MVM-WORD-ORDER, which compares the words.
               (let ((a (svref regs va)) (b (svref regs vb)))
                 (setf (mvm-flags state)
                       (if (and (typep a 'fixnum) (typep b 'fixnum))
                           (cond ((= a b) 0) ((< a b) -1) (t 1))
                           (%mvm-word-order a b))))
               (setf pc npc2))))
          ;; CMP-IMM / TEST-IMM: the immediate is a sign-extended WORD.  The
          ;; compiler emits CMP-IMM with a fixnum's word (2k), whose VALUE k is
          ;; compared with a fixnum register, or with a CHARACTER's word,
          ;; compared for equality with the register's word (as :CMP does).
          ;; A register that is no fixnum may hold a raw byte (a special read's
          ;; count of its bindings, on an armed main): see %MVM-WORD-ORDER.
          (#.+op-cmp-imm+
           (multiple-value-bind (va npc) (%ifetch-reg bc pc)
             ;; the immediate read SIGNED, not as an unsigned u32 put through
             ;; %IMM32-SIGNED: on a 30-bit tower #x80000000 is a bignum, so every
             ;; CMP-IMM compared against one (and a negative immediate was a
             ;; bignum subtraction) -- most of an interpreted loop on a 68000
             (multiple-value-bind (w npc2) (%ifetch-s32 bc npc)
               (let* ((a (svref regs va)) (b (ash w -1)))
                 (setf (mvm-flags state)
                       (cond ((oddp w) (if (= (%mvm-word a) w) 0 1))
                             ((typep a 'fixnum) (cond ((= a b) 0) ((< a b) -1) (t 1)))
                             (t (%mvm-word-order a b)))))
               (setf pc npc2))))
          (#.+op-li+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             ;; Peek the high 32 bits to choose the load path WITHOUT forming the
             ;; full word.  |word| < 2^62 (the normal case: small fixnums, the
             ;; tag-check mask `1`, char/pointer immediates) goes through the
             ;; reg-set / %word->val path, which keeps the value<->word round-trip
             ;; exact so the WORD-domain ops (:or/:test/:and via reg-get) see the
             ;; right bits.  |word| >= 2^62 means a boundary fixnum literal whose
             ;; word overflows the in-image fixnum range — fetch-li-value returns
             ;; %word->val(word) DIRECTLY (overflow-free), stored as the value.
             ;; The NIL / T IMMEDIATES are recognised from their WIRE BYTES and
             ;; stored as VALUES, before either arithmetic path can touch them.
             ;;
             ;; mvm-li encodes its operand verbatim, and compile-t emits
             ;; `(:li dest +t-value+)', so a T literal arrives here as the raw
             ;; word #xDEAD1009 (and compiler.lisp's %MCGC-COLLECT path emits
             ;; #xDEAD0001 the same way).  Both have hi = 0, so the split test
             ;; below — which reads the HIGH word only and is really a "does
             ;; |word| reach 2^62" question, i.e. a 62-bit-tower test — sends
             ;; them down the reg-set branch, where %word->val is an unguarded
             ;; :sar on what is a BIGNUM at this width.  The T literal came back
             ;; corrupted: still non-NIL, so `(if t …)' and every truthiness
             ;; test kept working, but `(eq (eval t) t)' was FALSE.  Silent, and
             ;; it would break any `(eq x t)' in eval'd code.
             ;;
             ;; Discriminating on bytes 3,2 = DE,AD costs one aref and one
             ;; compare on the hot path and short-circuits immediately for
             ;; ordinary literals; no #xDEADxxxx word is a legitimate fixnum
             ;; immediate.  A no-op on the 64-bit targets, where reg-set already
             ;; yields exactly T / NIL for these two words.
             ;; HI-SIGNED (bytes 4..7 as a signed 32-bit number) by Horner's
             ;; rule from the SIGNED top byte, as %IFETCH-LI-VALUE does.  It was
             ;; (logior ... (ash b7 24)) then (>= hi #x80000000) / (- hi
             ;; #x100000000): on a 30-bit tower all three are bignums -- the
             ;; compare against #x80000000 on EVERY LI, the shift and subtract
             ;; on every negative literal.  Measured on a 68000 Mac, that was
             ;; most of an interpreted loop.
             (let* ((hi-signed (let ((b7 (aref bc (+ npc 7))))
                                 (+ (* (+ (* (+ (* (if (>= b7 128) (- b7 256) b7) 256)
                                                (aref bc (+ npc 6)))
                                             256)
                                          (aref bc (+ npc 5)))
                                       256)
                                    (aref bc (+ npc 4)))))
                    (deadp (and (= (+ (* (aref bc (+ npc 3)) 256) (aref bc (+ npc 2))) nil-hi16)
                                (= hi-signed 0))))
               (cond
                 ((and deadp (= (aref bc (+ npc 1)) +mvm-nil-b1+)
                       (= (aref bc npc) +mvm-nil-b0+))
                  (reg-set-nil regs vd) (setf pc (+ npc 8)))
                 ((and deadp (= (aref bc (+ npc 1)) +mvm-t-b1+)
                       (= (aref bc npc) +mvm-t-low-byte+))
                  (reg-set-t regs vd) (setf pc (+ npc 8)))
                 ;; |W| >= 2^+fixnum-bits+: the word is not a fixnum VALUE, so
                 ;; reg-set's %word->val would wrap it.  TOP is W>>24 (hi and
                 ;; byte 3 only), so the test stays in fixnums at every width.
                 ;; On the 62-bit tower this is exactly the old
                 ;; `hi-signed outside [-2^30, 2^30)' test; on the 30-bit one
                 ;; it catches every literal with |value| >= 2^29, which the
                 ;; old test sent down the wrapping path.
                 ((let ((top (+ (* hi-signed 256) (aref bc (+ npc 3))))
                        (lim (ash 1 (- +fixnum-bits+ 24))))
                    ;; The bounds are the edge of what one shift converts; a
                    ;; word on or past them takes the exact way below.
                    (or (>= top lim) (<= top (- lim))))
                  ;; An ODD wide word is no fixnum's: floor(W/2) would drop bit 0
                  ;; and every later op would see W - 1, where native code loads
                  ;; W.  Build the register whose bits are W, exactly, as the
                  ;; word ops do.  No front end emits one today (measured over the
                  ;; x64 and i386 builds and runtime compiles: the odd LI words are
                  ;; tags, chars and markers, all narrow, and T, caught above), so
                  ;; this costs only the even boundary literal one byte test.
                  (if (oddp (aref bc npc))
                      (multiple-value-bind (w npc2) (%ifetch-u64 bc npc)
                        (setf (svref regs vd) (%mvm-word->val (%mvm-wrap-word w)))
                        (setf pc npc2))
                      (multiple-value-bind (val npc2) (%ifetch-li-value bc npc)
                        (setf (svref regs vd) val) (setf pc npc2))))
                 (t
                  (multiple-value-bind (imm npc2) (%ifetch-u64 bc npc)
                    (reg-set regs vd imm) (setf pc npc2)))))))
          ;; LI-CONST: load constant-pool[idx] — the mvm-eval QUOTE pool.  The
          ;; compiler (compile-quote under *mvm-eval-runtime-p*) registered the
          ;; ORIGINAL quoted object in the global *e2-const-pool* and emitted
          ;; the pool INDEX as the imm64; loading the object back preserves
          ;; QUOTE identity exactly (CLHS: quote returns its object), matching
          ;; the tree-walker.  The pool is a global hash (GC root via the
          ;; special), so the bytecode stays position/GC-independent.
          (#.+op-li-const+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (idx npc2) (%ifetch-u64 bc npc)
               ;; (A worker's own literals live in ITS pool, which may exist
               ;; while the shared one does not: %E2-CONST-REF reads both.)
               (reg-set regs vd (%val->word (%e2-const-ref idx)))
               (setf pc npc2))))
          (#.+op-beq+
           (multiple-value-bind (off npc) (%ifetch-s32 bc pc)
             (setf pc (if (= (mvm-flags state) 0) (+ npc off) npc))))
          (#.+op-bnull+
           (multiple-value-bind (vs npc) (%ifetch-reg bc pc)
             (multiple-value-bind (off npc2) (%ifetch-s32 bc npc)
               (setf pc (if (reg-nil-p regs vs) (+ npc2 off) npc2)))))
          (#.+op-set-mv-count+
           (multiple-value-bind (n npc) (%ifetch-byte bc pc)
             (setf (mvm-mv-count state) n)
             ;; ALSO write the SIMULATED MV-count slot (#x10000090).  In
             ;; native code op-set-mv-count and the mem-ref MV-count slot are
             ;; ONE real memory location; the interp modeled them separately
             ;; (state field vs memory hash), so a function epilogue's
             ;; set-mv-count=1 reset never reached the slot that
             ;; multiple-value-bind / the mvm-eval MV return path read — a stale
             ;; count from an inner (values …) leaked past a single-value
             ;; return.  Word encoding matches op-store / the bridge mirror.
             (mem-write state (%conv-addr #x10000090) (%val->word n) 3)
             (setf pc npc)))
          (#.+op-trap+
           ;; TRAP code:u16 multiplexes several compiler pseudo-ops:
           ;;   code  < #x100  : FRAME-ENTER  (code = param count) — allocate frame
           ;;   #x100..#x1FF   : FRAME-ALLOC  (extend stack for locals)
           ;;   #x200..#x2FF   : FRAME-FREE   (pop locals)
           ;;   #x0310         : RDTSC
           ;; The interpreter's frame is a single over-allocated array set up at
           ;; FRAME-ENTER, so FRAME-ALLOC/FRAME-FREE are no-ops.  (The earlier bug:
           ;; treating FRAME-ALLOC as FRAME-ENTER re-allocated a fresh frame mid-
           ;; function, wiping VFP and any spilled locals -> stack-load read 0.)
           (multiple-value-bind (code npc) (%ifetch-u16 bc pc)
             (cond
               ((= code #x0310)
                ;; RDTSC: THE MACHINE'S counter -- this interpreter is itself
                ;; native image code, so (rdtsc) here is the port's own trap.  It
                ;; used to return a fake 0, so runtime-evaluated timing (TIME,
                ;; trace, GC pause stats) silently measured nothing.
                (setf (svref regs +vreg-vr+) (rdtsc))   ; a VALUE, not a word: no reg-set
                (setf pc npc))
               ((= code #x0311)
                ;; CNTFRQ: the same counter's rate, from the port (0 where the
                ;; platform cannot say -- x64's TSC -- which callers handle).
                (setf (svref regs +vreg-vr+) (cntfrq))
                (setf pc npc))
               ;; --- handler-case / catch / throw setjmp-longjmp ---
               ;; SETJMP (#x0510): push a jmp-buf recording the resume-PC (npc,
               ;; the instruction right after this trap, where the compiled
               ;; handler-case does `mov dest,VR; bnnull dest,handler`) plus a
               ;; snapshot of the dynamic interp state.  VR := 0 (NIL marker)
               ;; so the BNNULL falls through to the body (the native "setjmp
               ;; returned 0 = normal entry" path).
               ((= code #x0510)
                (when *nlx-trace*
                  (format t "~%[NLX setjmp st=~D depth->~D pc=~D]" (mvm-serial state) (+ 1 (length (mvm-handlers state))) npc))
                ;; The record and its cons are the interpreter's own, never
                ;; shared: inside a locked section, make them in this thread's
                ;; region, not the lock arena (net/hosted-sync.lisp
                ;; %RT-OWN-ALLOC-BEGIN; a no-op elsewhere).
                (let ((own (%rt-own-alloc-begin)))
                  (push (make-mvm-jmpbuf
                         :pc npc
                         :stack (mvm-stack state)
                         :call-stack (mvm-call-stack state)
                         :vfp (svref regs +vreg-vfp+)
                         :nargs (mvm-nargs state)
                         :cenv (mvm-cenv state)
                         :mv-count (mvm-mv-count state))
                        (mvm-handlers state))
                  (%rt-own-alloc-end own))
                (reg-set-nil regs +vreg-vr+)
                (setf pc npc))
               ;; LONGJMP (#x0511): pop the nearest jmp-buf, restore its dynamic
               ;; state, jump pc back to the setjmp's resume-PC, and set VR to a
               ;; non-NIL marker so the BNNULL there takes the HANDLER path
               ;; (mirroring the native "setjmp returned non-zero").  With no
               ;; handler active this is an unbalanced longjmp — signal so the
               ;; outer mvm-eval-forms handler reports it (matches native: a longjmp
               ;; with a zeroed jmp-buf slot is undefined / a crash).
               ((= code #x0511)
                (when *nlx-trace*
                  (format t "~%[NLX longjmp st=~D depth=~D pc=~D]" (mvm-serial state) (length (mvm-handlers state)) pc))
                (let ((rpc (%mvm-longjmp-restore state)))
                  (if rpc
                      (progn (setf regs (mvm-regs state)) (setf pc rpc))
                      ;; No jmp-buf left in THIS state.  If a condition is in
                      ;; flight, re-signal THE ORIGINAL OBJECT so it keeps its
                      ;; identity across the nested-interpret boundary — the
                      ;; enclosing state's bridge catches it and dispatches it
                      ;; against ITS handler frames.  Signalling a fresh
                      ;; SIMPLE-ERROR here (what this did before) destroyed the
                      ;; condition at the boundary: a library that signals
                      ;; `(error 'not-found …)' several frames deep reached the
                      ;; caller's `(handler-case … (lib-error () …))' as an
                      ;; unrelated SIMPLE-ERROR, so the clause never matched and
                      ;; the error escaped to the toplevel LOAD swallow.
                      ;; %interp-inflight-condition is image-side (cl-conditions)
                      ;; and absent host-side, hence the symbol-function probe.
                      ;; A THROW or cross-unit RETURN-FROM in flight crosses
                      ;; the boundary as a throw, never as a condition: a
                      ;; HANDLER-BIND handler runs in a NESTED state with no
                      ;; frames of its own, so its (return-from b) landed here,
                      ;; and re-signalling (the stale condition, or a fresh
                      ;; SIMPLE-ERROR) let the first (error () ...) clause in
                      ;; between swallow the exit, leaving *CATCH-ACTIVE* set.
                      ;; %INTERP-RETHROW returns only when no throw is in flight.
                      (progn
                        (let ((rt (and (fboundp '%interp-rethrow)
                                       (symbol-function '%interp-rethrow))))
                          (when rt (funcall rt)))
                        (let* ((f (and (fboundp '%interp-inflight-condition)
                                       (symbol-function '%interp-inflight-condition)))
                               (c (and f (funcall f))))
                          (if c
                              (%interp-propagate c)
                              (error "MVM LONGJMP (TRAP #x0511) with no active handler-case")))))))
               ;; CLEAR-HANDLER (#x0512): the body completed normally — pop the
               ;; jmp-buf so a later error doesn't unwind to this (now exited)
               ;; frame.  Pure pop; PC just advances.
               ((= code #x0512)
                (when *nlx-trace*
                  (format t "~%[NLX clear st=~D depth=~D]" (mvm-serial state) (length (mvm-handlers state))))
                (when (mvm-handlers state)
                  (pop (mvm-handlers state)))
                (setf pc npc))
               ;; OVERFLOW-ARG COPY (#x0530): the &rest / &key prologue's
               ;; counterpart of the native trap that copies args 4..nargs-1
               ;; from the caller's stack into the callee's local frame slots
               ;; 4..nargs-1, so the rest-prologue cond ladder can stack-load
               ;; them by the same index it uses for args 0..3.  On native this
               ;; is the x64 trap 0x0530; in the interpreter the overflow args
               ;; live on the mvm-stack (top = arg4, next = arg5, …, exactly as
               ;; %mvm-collect-call-args reads them) and the local frame is the
               ;; VFP simple-vector.  Without this, a &rest/&key lambda CALLED
               ;; WITH >4 ARGS built its rest list from un-spilled (zero/stale)
               ;; frame slots 4+, so the 5th+ keyword/value was lost — the WS3
               ;; mvm-eval lambda &key cluster (lambda.33/35/36/44-49: any >4-arg
               ;; &key call returned NIL / spurious "unknown keyword" for the
               ;; args past the register window).  The copy is non-destructive
               ;; (the caller's post-call POP cleanup still drains the stack).
               ((= code #x0530)
                (let* ((nargs (mvm-nargs state))
                       (vfp (svref regs +vreg-vfp+))
                       ;; Cap at 120 total args (CALL-ARGUMENTS-LIMIT; was 64) — matches
                       ;; emit-rest-prologue's overflow-copy bound and the native
                       ;; traps.  The ≤32 case is handled by the unrolled ladder;
                       ;; 33..64 by emit-rest-prologue's variable-index :aref loop,
                       ;; which reads exactly the frame slots this copy populates.
                       ;; 121: +apply-spread-max+ positional + the tail-list
                       ;; word of a +rest-tail-nargs+ (254) call
                       (top (if (> nargs 121) 121 nargs))
                       (s (mvm-stack state))
                       (i 4))
                  (loop
                    (when (or (>= i top) (null s)) (return))
                    ;; mvm-stack top = arg4; walk down for arg5, arg6, …
                    (%obj-elt-set vfp i (car s))
                    (setq s (cdr s))
                    (setq i (1+ i))))
                (setf pc npc))
               ;; EXIT (#x0500): compile-sys-exit's trap, exit code in V0.  It
               ;; fell into the FRAME-ALLOC no-op arm below, so a direct
               ;; (sys-exit N) in evaluated code -- every --script test's
               ;; verdict line -- did nothing and the process exited 0 at EOF.
               ;; Here it is compiled native code, so this call really exits.
               ;; WS4 JIT primitives — %MMAP-EXEC-PAGE (#x0531), %JIT-CALL
               ;; (#x0532), %JIT-ICACHE-FLUSH (#x0533).  The compiler inlines
               ;; these as TRAPs, so an INTERPRETED call site has no defun to
               ;; reach; without these arms the code fell through to the
               ;; FRAME-ENTER arm below (params = code & #xFF = 49), which
               ;; allocated a frame and left V0 UNTOUCHED — the primitive
               ;; echoed its argument.  Measured 2026-09-28: hosted x64
               ;; (%mmap-exec-page 4096) => 4096 under MODUS_NO_JIT=1, and on
               ;; the Zero 2 W an interpreted rh-init "mapped" 6291456 (its
               ;; byte count) and filled 2 MB of the kernel image.  Each arm
               ;; calls an AOT wrapper whose body IS the native trap for this
               ;; target, so the interpreter gets exactly the native answer.
               ;; Registers hold VALUES; the wrappers take and return values.
               ((= code #x0531)
                (setf (svref regs +vreg-v0+) (%mmap-exec-page-1 (svref regs +vreg-v0+)))
                (setf pc npc))
               ((= code #x0532)
                (setf (svref regs +vreg-vr+) (%jit-call-1 (svref regs +vreg-v0+)))
                (setf pc npc))
               ;; The bare Mac's raw counters (%TIMEBASE-RAW #x0312, %CYCLE-COUNTER
               ;; #x0313): an interpreted call site reaches the native trap through
               ;; net/ppcmac-threads.lisp's AOT wrappers; on any other image they
               ;; are not there and the answer is 0.  Without these arms the trap
               ;; left VR as it was (an earlier RDTSC's value came back).
               ((= code #x0312)
                (setf (svref regs +vreg-vr+)
                      (if (fboundp '%timebase-raw-1) (funcall '%timebase-raw-1) 0))
                (setf pc npc))
               ((= code #x0313)
                (setf (svref regs +vreg-vr+)
                      (if (fboundp '%cycle-counter-1) (funcall '%cycle-counter-1) 0))
                (setf pc npc))
               ((= code #x0533)
                (setf (svref regs +vreg-v0+)
                      (%jit-icache-flush-1 (svref regs +vreg-v0+) (svref regs +vreg-v1+)))
                (setf pc npc))
               ((= code #x0500)
                (sys-exit (svref regs +vreg-v0+)))
               ;; %MMAP-SHARED-PAGE / %JIT-FREE-PAGE natively (see their wrappers), BEFORE the FRAME-ALLOC
               ;; range below, as the syscall traps are
               ((= code #x0504)
                (setf (svref regs +vreg-v0+) (%mmap-shared-page-1 (svref regs +vreg-v0+)))
                (setf pc npc))
               ((= code #x0534)
                (setf (svref regs +vreg-v0+)
                      (%jit-free-page-1 (svref regs +vreg-v0+) (svref regs +vreg-v1+)))
                (setf pc npc))
               ;; BEFORE the FRAME-ALLOC range below: #x0502 / #x0503 / #x050B
               ;; are inside [#x100, +FRAME-ENTER-SIZED+), and placed after it
               ;; these arms never ran -- an interpreted (syscall6 39 ...)
               ;; returned 39, a perf_event_open "returned" fd 298.
               ;; SYSCALL3 / SYSCALL3-RAW / SYSCALL6: run the same primitive
               ;; natively.  A register holds the OBJECT whose bits are the
               ;; operand word, which is exactly what the native call passes,
               ;; so tagged and raw operands both arrive intact, and the result
               ;; object goes back into V0 as compile-syscall* expects.
               ;; These were silently skipped like the frame traps above: a
               ;; syscall in interpreted code did NOTHING and "returned" its
               ;; own number (V0), on every architecture.
               ((= code #x0502)
                (setf (svref regs +vreg-v0+)
                      (syscall3 (svref regs +vreg-v0+) (svref regs +vreg-v1+)
                                (svref regs +vreg-v2+) (svref regs +vreg-v3+)))
                (setf pc npc))
               ((= code #x0503)
                (setf (svref regs +vreg-v0+)
                      (syscall3-raw (svref regs +vreg-v0+) (svref regs +vreg-v1+)
                                    (svref regs +vreg-v2+) (svref regs +vreg-v3+)))
                (setf pc npc))
               ((= code #x050B)
                (setf (svref regs +vreg-v0+)
                      (syscall6 (svref regs +vreg-v0+) (svref regs +vreg-v1+)
                                (svref regs +vreg-v2+) (svref regs +vreg-v3+)
                                (svref regs (+ +vreg-v0+ 4)) (svref regs (+ +vreg-v0+ 5))
                                (svref regs (+ +vreg-v0+ 6))))
                (setf pc npc))
               ((and (>= code #x100) (< code +frame-enter-sized+))
                ;; FRAME-ALLOC / FRAME-FREE: no-op (frame is over-allocated).
                (setf pc npc))
               ;; Anything else (serial / MMIO / IRQ / exit / mmap / JIT /
               ;; thread traps) is not implemented here: say so, loudly.
               ((not (frame-enter-code-p code))
                (error "MVM trap #x~X is not implemented in the interpreter" code))
               (t
                ;; FRAME-ENTER: allocate a generously-sized frame so all locals
                ;; that later FRAME-ALLOCs would add still fit.  The compiler
                ;; allows up to *let-binding-limit* = 120 binding slots per
                ;; frame (check-frame-overflow) plus temp spills; the previous
                ;; +64 over-allocation was BELOW that bound, so an eval'd
                ;; 100-binding LET (ANSI let.14 / let*.14) stack-stored past
                ;; the 64-slot array and errored.  +160 covers the compiler's
                ;; own limit with headroom.
                (let* ((params (frame-enter-nparams code))
                       ;; A sized frame-enter may name more than params+160;
                       ;; in-image stores are unchecked, so never go below it.
                       (frame-size (max (+ params 160) (frame-enter-slots code)))
                       (frame (make-array frame-size :initial-element 0)))
                  ;; OVERFLOW-ARG COPY for FIXED-ARITY functions with >4
                  ;; params: mirror of the native x64 frame-enter trap, which
                  ;; copies caller-stack args ([RBP+16+k*8]) into frame slots
                  ;; 4..params-1.  In the interpreter the caller left args 4+
                  ;; on the mvm-stack (top = arg4 — compile-call pushes
                  ;; overflow args before the reg-arg push/pop shuffle), and
                  ;; the fresh frame is all-zero, so WITHOUT this copy every
                  ;; 5th+ parameter of an mvm-eval function read as 0 — the asdf
                  ;; gauntlet's define-package TYPE-ERROR cluster
                  ;; (ensure-inherited/ensure-symbol take 8 args; check-type
                  ;; on a zeroed hash-table param signalled).  Non-destructive
                  ;; walk (the caller's post-call POPs still drain the stack).
                  ;; Copy params-4 entries UNCONDITIONALLY (bounded only by
                  ;; stack depth) — exactly the native trap's semantics.  Do
                  ;; NOT bound by nargs: compile-call PADS under-supplied
                  ;; direct calls to param-count with NILs (pushing params-4
                  ;; entries while :set-nargs reports the true pre-pad
                  ;; count), and the static-rest sentinel path (nargs=255)
                  ;; also pushes exactly params-4 entries (the packed rest
                  ;; list included) — an nargs bound would miss both.
                  (when (> params 4)
                    (let ((s (mvm-stack state))
                          (i 4))
                      (loop
                        (when (or (>= i params) (null s)) (return))
                        (%obj-elt-set frame i (car s))
                        (setq s (cdr s))
                        (setq i (1+ i)))))
                  (reg-set regs +vreg-vfp+ (%val->word frame)))
                (setf pc npc)))))
          (#.+op-ret+
           (if (mvm-call-stack state)
               (let ((frame (pop (mvm-call-stack state))))
                 ;; frame = (return-pc saved-stack saved-vfp).  Restore the
                 ;; caller's PC, operand stack AND frame pointer — the last
                 ;; so a local re-read in the caller after this call sees the
                 ;; caller's frame, not the (now-dead) callee's.
                 (setf pc (first frame))
                 (setf (mvm-stack state) (second frame))
                 (setf (svref regs +vreg-vfp+) (third frame))
                 ;; restore the callee-saved range V4..V13 (see op-call)
                 (when (fourth frame)
                   (%regs-restore-callee regs (fourth frame))))
               (progn (setq %halted t) (setf (mvm-halted state) t))))
          (#.+op-test-imm+
           (multiple-value-bind (va npc) (%ifetch-reg bc pc)
             (multiple-value-bind (w npc2) (%ifetch-s32 bc npc)  ; signed: see CMP-IMM
               (let ((r (logand (%mvm-word (svref regs va)) w)))
                 (setf (mvm-flags state)
                       (cond ((zerop r) 0) ((< r 0) -1) (t 1))))
               (setf pc npc2))))
          (#.+op-blt+
           (multiple-value-bind (off npc) (%ifetch-s32 bc pc)
             (setf pc (if (< (mvm-flags state) 0) (+ npc off) npc))))
          (#.+op-obj-tag+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               ;; Read the register VALUE directly.  The old
               ;; `(%word->val (reg-get regs vs))` is `%val->word` (SHL 1)
               ;; then `%word->val` (SAR 1) — a round-trip that OVERFLOWS
               ;; the 64-bit register for a fixnum VALUE near 2^62 (V<<1
               ;; already sets the top word bit, so the SHL's V<<2 wraps),
               ;; yielding a garbage `obj`.  That mis-classified a ~2^62
               ;; fixnum as an OBJECT → (bignump BIG-FIXNUM) spuriously T
               ;; → (truncate/mod BIG BIG) routed to the slow bignum path
               ;; and returned garbage (the mvm-eval gcd/mod bug).  The slot
               ;; already holds the VALUE, so use it directly.
               (let ((obj (svref regs vs)))
                 (reg-set regs vd
                       ;; A BIGNUM is `integerp' = T but is a tag-9 OBJECT, not a
                       ;; fixnum — reporting +tag-fixnum+ for it made (bignump
                       ;; <bignum>) = NIL under mvm-eval, so %integer-truncate's
                       ;; (not (bignump a)) treated a ~2^62 bignum as a fixnum and
                       ;; ran inline :div on its heap POINTER → garbage varying
                       ;; per run (gcd.4 / test 13621 0xDEAD0004 wild call).
                       ;; Exclude bignums so they route to +tag-object+.
                       (tag-fixnum (cond ((consp obj) +tag-cons+)
                                         ((and (integerp obj) (not (bignump obj)))
                                          +tag-fixnum+)
                                         (t +tag-object+)))))  ; native object / bignum
               (setf pc npc2))))
          (#.+op-array-len+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vobj npc2) (%ifetch-reg bc npc)
               (let ((obj (svref regs vobj)))
                 (setf (svref regs vd) (%obj-elt-len obj)))
               (setf pc npc2))))
          (#.+op-bge+
           (multiple-value-bind (off npc) (%ifetch-s32 bc pc)
             (setf pc (if (>= (mvm-flags state) 0) (+ npc off) npc))))
          (#.+op-or+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 (setf (svref regs vd)
                       (%mvm-bitop-words 1 (svref regs va) (svref regs vb)))
                 (setf pc npc3)))))
          (#.+op-obj-subtag+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               ;; native subtag extraction via the obj-subtag primop.
               ;;
               ;; Two callable representations cross this opcode and they need
               ;; DIFFERENT subtags so funcall's dispatch routes them correctly:
               ;;   - a native CLOSURE object (subtag #x52), built by
               ;;     compile-make-closure / %make-closure for a CAPTURING
               ;;     lambda — funcall must take the set-cenv + call-indirect
               ;;     closure path, which is gated on subtag #x52.
               ;;   - a bare native FUNCTION (a raw fn-addr resolved by
               ;;     op-FN-ADDR for #'NAME / a captureless lambda) — NOT a
               ;;     tagged object, so the raw obj-subtag primop reads garbage;
               ;;     report #x51 so funcall skips sym/closure/array and falls
               ;;     through to CALL-INDIRECT's bridge.
               ;; The earlier `(if (functionp obj) #x51 …)` collapsed BOTH to
               ;; #x51 because native functionp is true for a #x52 closure too,
               ;; so every CAPTURING lambda fell out of the closure path → the
               ;; funcall returned NIL (WS4 oracle).  Fix: prefer the real
               ;; obj-subtag for genuine OBJECTS (tag = object); only the
               ;; non-object callable (raw fn-addr) gets the #x51 fallback.
               ;; Read the VALUE directly (see op-obj-tag): the
               ;; `(%word->val (reg-get regs vs))` round-trip overflows for
               ;; a fixnum VALUE near 2^62.  A non-object value falls
               ;; through obj-subtag's non-tag-9 bail below, so passing the
               ;; VALUE straight through is correct for objects AND fixnums.
               (let* ((obj (svref regs vs))
                      (raw-st (obj-subtag obj))
                      (st (cond
                            ;; Genuine non-callable heap object: a clean
                            ;; low-subtag (< #x50) is a real vector/array/
                            ;; struct/hash/bignum/ratio/float/etc. — return it
                            ;; directly, BEFORE the functionp fallback below.
                            ;; Without this a u8 vector (subtag #x11) whose heap
                            ;; address happens to satisfy functionp's legacy
                            ;; code-range check would be reported as #x51
                            ;; (native-fn) → arrayp/vectorp/typep all break.
                            ;; Callable subtags (#x50 symbol / #x51 fn / #x52
                            ;; closure / #x53 keyword) still fall through to the
                            ;; dispatch-aware arms.  raw-st = 0 means obj-subtag
                            ;; bailed (non-object) → fall through to functionp.
                            ((and (> raw-st 0) (< raw-st #x50))
                             raw-st)
                            ;; A CLOSURE object reads a clean #x52 from the
                            ;; obj-subtag primop.  Keep #x52 ONLY for an
                            ;; IN-MODULE closure — slot 0 is a recorded lambda
                            ;; bytecode offset — so funcall takes the fast
                            ;; set-cenv + call-indirect path (the CAPTURING
                            ;; lambda case; checked BEFORE the functionp arm
                            ;; because native functionp is true for #x52 too).
                            ;; A NATIVE #x52 closure (an mvm-eval TRAMPOLINE from
                            ;; a persisted defun, or any build-time closure)
                            ;; carries a NATIVE CODE ADDRESS in slot 0 — the
                            ;; compiled closure path would obj-ref it and
                            ;; op-call-ind would jump to it as a bytecode pc
                            ;; (garbage — the run is silently abandoned).
                            ;; Report #x51 so the dispatch falls through to
                            ;; CALL-INDIRECT's functionp bridge with the
                            ;; closure OBJECT, which native funcall/apply
                            ;; handle correctly — (funcall #'persisted-defun),
                            ;; (funcall (symbol-function 'f)), uiop's
                            ;; (funcall detect) in detect-os.
                            ((= raw-st #x52)
                             (if (%mvm-module-fn-offset-p
                                   (%obj-elt-ref obj 0) lambda-offsets)
                                 #x52
                                 #x51))
                            ;; A bare native FUNCTION (raw fn-addr from #'NAME /
                            ;; captureless lambda) is NOT a tagged object, so
                            ;; obj-subtag's read above is garbage — report #x51
                            ;; so funcall falls through to CALL-INDIRECT's
                            ;; native bridge (funcall/apply/mapcar #'NAME).
                            ((functionp obj) #x51)
                            (t raw-st))))
                 (reg-set regs vd (tag-fixnum st)))
               (setf pc npc2))))
          (#.+op-get-nargs+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (reg-set regs vd (tag-fixnum (mvm-nargs state))) (setf pc npc)))
          (#.+op-gc-check+ nil)
          (#.+op-cons+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 ;; The cell is stored into REGS, a simple-vector the collector
                 ;; traces — no retention list needed.  See the mvm-state HEAP
                 ;; slot comment for why the old push was not just redundant but
                 ;; ineffective for the case it was written to cover.
                 (setf (svref regs vd) (cons (svref regs va) (svref regs vb)))
                 (setf pc npc3)))))
          ;; Registers hold RAW WORDS.  Reinterpret to a real value with
          ;; %word->val, do the NATIVE list op on the real (shared-heap) object,
          ;; and %val->word the result back to a raw word.  So a cons the
          ;; interpreter builds IS a real native cons holding real values —
          ;; directly usable by native runtime functions, no marshalling.
          ;; (mvm-boolean already returns the raw word of t/nil, so consp/atom
          ;; store it directly.)  GC-SAFE: reg-get/reg-set keep regs slots holding
          ;; real VALUES, so the moving collector traces+updates held pointers
          ;; (validated by the list-build-under-early-GC stress test).
          (#.+op-car+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (let ((v (svref regs vs)))
                 (setf (svref regs vd)
                       (cond ((consp v) (car v))
                             ((null v) nil)
                             (t (error 'mvm-type-error :operation "CAR"
                                       :expected "cons or nil" :got v)))))
               (setf pc npc2))))
          (#.+op-cdr+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (let ((v (svref regs vs)))
                 (setf (svref regs vd)
                       (cond ((consp v) (cdr v))
                             ((null v) nil)
                             (t (error 'mvm-type-error :operation "CDR"
                                       :expected "cons or nil" :got v)))))
               (setf pc npc2))))
          ;; SHR / SAR ARE WORD-LEVEL, exactly as the native translators
          ;; implement them.  They shift the TAGGED WORD, not the fixnum value.
          ;;
          ;; This used to untag, shift the VALUE, and re-tag.  That round trip
          ;; discards bit 0, so it was LOSSY in precisely the case the compiler
          ;; relies on: `(:sar Vd Vd +fixnum-shift+)` is the UNTAG idiom (see
          ;; compile-make-array-raw, compile-make-string-array, and ~7 further
          ;; sites that emit `:shr Vd Vd +fixnum-shift+`).  A tagged fixnum's
          ;; word is 2n — always even — so a word-level shift recovers n
          ;; EXACTLY for every n, odd or even; the old value-level form yielded
          ;; 2*(n>>1), i.e. n-1 for odd n.  That was the residual left by the
          ;; alloc-array/alloc-string fix: (make-array 1001) built 1000.
          ;;
          ;; The obvious objection — "won't word-level shifts break (ash v k)?"
          ;; — does not hold, and it is why this was not fixed sooner.  Reading
          ;; the shift in isolation says yes: 2v>>1 = v is an ODD word for odd
          ;; v, an invalid tagged fixnum.  But compile-ash does not stop there:
          ;; its right-shift path emits `:sar` AND THEN MASKS the low tag bit
          ;; with -2, restoring a valid word.  Measured, native and interpreted
          ;; agree and are correct: (ash 9 -1) = 4 both ways.  The sequence is
          ;; what has to be read, not the opcode.
          ;;
          ;; The general principle: the interpreter is a REFERENCE
          ;; implementation of this ISA.  Being "more correct" than the
          ;; translators is itself a divergence — it silently papers over
          ;; compiler bugs while introducing its own.  Faithfulness first;
          ;; if a faithful interpreter exposes a wrong answer, that is a
          ;; compiler bug to fix at the source.
          (#.+op-shr+ ; logical shift right — word-level
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (amt npc3) (%ifetch-byte bc npc2)
                 (let ((a (svref regs vs)))
                   (if (and (%mvm-narrow-fixnum-p a) (>= a 0) (>= amt 1))
                       (reg-set regs vd (ash a (- 1 amt)))
                       ;; A negative word is shifted as the UNSIGNED machine
                       ;; word -- 32 bits on the 30-bit tower, not a fixed 64.
                       (let ((w (%mvm-word a)))
                         (%mvm-put-word regs vd
                                        (%mvm-wrap-word
                                         (ash (if (>= w 0)
                                                  w
                                                  (logand w (1- (ash 1 (+ +fixnum-bits+ 2)))))
                                              (- amt)))))))
                 (setf pc npc3)))))
          (#.+op-add-checked+
           ;; High-level `+`: promote on overflow via GENERIC-ADD.
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 (setf (svref regs vd)
                       (generic-add (svref regs va) (svref regs vb)))
                 (setf pc npc3)))))
          (#.+op-load+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vaddr npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (width npc3) (%ifetch-byte bc npc2)
                 ;; +WIDTH-TLS-BIT+: a slot of THIS computation's window, at
                 ;; the address native code reaches through its segment base
                 ;; (%INTERP-TLS-ADDR).  It used to be masked off -- "one
                 ;; thread" -- so interpreted code on a worker or a coroutine
                 ;; read MAIN's window.  See mvm/mvm.lisp.
                 (let ((addr (%interp-tls-addr (reg-get regs vaddr) width)))
                  (setf width (logand width 3))
                   ;; compile-mem-ref already untags the address (:shr addr 1),
                   ;; so the reg holds the raw address VALUE.  reg-get's %val->word
                   ;; restores the full address word; do NOT untag again (that
                   ;; extra halving collapsed adjacent 8-byte slots to 2-byte
                   ;; physical spacing, corrupting the MV-VALUES region — every
                   ;; secondary's high 32 bits got the next slot's value).
                   ;;
                   ;; MEM-READ-VALUE deposits the VALUE whose word is the loaded
                   ;; bits — the register-domain equivalent of the native
                   ;; MOVZX/MOV — so no re-tagging happens here.  compile-mem-ref
                   ;; emits the `:shl 1` re-tag itself for u8/u16/u32, exactly as
                   ;; the translators run it.
                   (setf (svref regs vd) (mem-read-value state addr width)))
                 (setf pc npc3)))))
          (#.+op-store+
           (multiple-value-bind (vaddr npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (width npc3) (%ifetch-byte bc npc2)
                 (let ((addr (%interp-tls-addr (reg-get regs vaddr) width)) (val (reg-get regs vs)))
                  (setf width (logand width 3))   ; +WIDTH-TLS-BIT+: see op-load
                   ;; See op-load: the address is already untagged by compile-
                   ;; mem-ref's :shr; reg-get restores its word — do NOT untag
                   ;; again (the extra halving collapsed MV slot spacing 4x).
                   ;;
                   ;; The VALUE is not untagged here either, and that is the
                   ;; second half of task #272.  A `(when (< width 3) …
                   ;; untag-fixnum)` used to sit here, so a u8/u16/u32 store went
                   ;; through TWO untags: compile-setf already emits
                   ;; `:sar dest dest 1` ahead of the `:store`, and the
                   ;; translators then do a plain `MOV [addr],r8` / `STRB` with
                   ;; no shift of their own.  Halving again wrote v/2.  Read the
                   ;; emitted SEQUENCE, not the opcode name: :store is a bare
                   ;; machine store at EVERY width.
                   (mem-write-value state addr (svref regs vs) width))
                 (setf pc npc3)))))
          (#.+op-bnnull+
           (multiple-value-bind (vs npc) (%ifetch-reg bc pc)
             (multiple-value-bind (off npc2) (%ifetch-s32 bc npc)
               (setf pc (if (not (reg-nil-p regs vs)) (+ npc2 off) npc2)))))
          (#.+op-sub-checked+
           ;; High-level `-`: promote on overflow via GENERIC-SUBTRACT.
           ;; Mirror of op-add-checked.  Unlike raw op-sub (which reproduces
           ;; native :sub's LOAD-BEARING int64 wrap for bignum limb borrow
           ;; detection), this promoting variant returns the TRUE difference,
           ;; overflowing a fixnum into a bignum — so `(- 0 mnf)` = 2^62 does
           ;; not wrap back to mnf.  generic-subtract dispatches fixnum /
           ;; bignum / ratio / float and never re-enters this handler because
           ;; its bignum-core limb subtracters use raw %fixnum-- (not `-`).
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 (setf (svref regs vd)
                       (generic-subtract (svref regs va) (svref regs vb)))
                 (setf pc npc3)))))
          (#.+op-call-ind+
           (multiple-value-bind (vs npc) (%ifetch-reg bc pc)
             ;; Read the raw stored VALUE (svref), not reg-get: a FN-ADDR to an
             ;; out-of-module name stores a real native function OBJECT directly
             ;; in the slot (the alloc-obj store convention), and reg-get's
             ;; %val->word would SHL-1 that object into garbage.  An in-module
             ;; FN-ADDR stores the bytecode OFFSET as a tagged fixnum value.
             (let ((target (svref regs vs)))
               (cond
                 ;; In-module bytecode offset (a plain integer): jump to it.
                 ;; MUST be checked BEFORE the functionp branch: a closure's
                 ;; fn-slot (and a captureless lambda's li-func) stores the
                 ;; closure/lambda's in-module bytecode OFFSET as a small
                 ;; integer, and functionp's code-range heuristic returns T
                 ;; for such a small integer — so the old functionp-first
                 ;; order routed every in-module closure call into the native
                 ;; bridge `(apply <offset> args)` → SIGSEGV (the offset is
                 ;; not a real function).  A genuine resolved native function
                 ;; OBJECT (the #'NAME bridge target) is NOT integerp, so it
                 ;; correctly falls through to the functionp branch below.
                 ;; Save VFP in the frame (see op-CALL) so a local re-read in
                 ;; the caller after this call survives the callee's frame.
                 ((integerp target)
                  (push (list npc (mvm-stack state) (svref regs +vreg-vfp+)
                              (%regs-save-callee regs))   ; callee-saved V4..V13, see op-call
                        (mvm-call-stack state))
                  (setf pc target))
                 ;; Higher-order mvm-eval bridge: a resolved native function object
                 ;; (#'+ , #'1+ , #'< , a %*-FN wrapper, etc.).  funcall/apply/
                 ;; mapcar all route through here.  Pull nargs args (V0..) from
                 ;; the register file exactly as op-CALL's runtime bridge does and
                 ;; store the primary result in VR; do NOT push a return frame
                 ;; (the call completes natively, control returns inline).
                 ((functionp target)
                  (let* ((nargs (mvm-nargs state))
                         ;; Read args 0..3 from V0..V3 and args 4+ from the
                         ;; mvm-stack overflow (see op-CALL's bridge + %mvm-
                         ;; collect-call-args).  Wraps any escaping mvm-eval lambda
                         ;; arg in a trampoline so a native HOF reached via
                         ;; funcall/apply (e.g. (apply #'mapcar (list lambda
                         ;; list))) can funcall it.  Pre-fix this read
                         ;; regs[0..nargs-1] only → garbage for the 5th+ arg.
                         (args (%mvm-collect-call-args state regs nargs
                                                       bc ftab runtime-table
                                                       lambda-offsets)))
                    ;; PROPAGATE SECONDARY VALUES across the funcall/apply
                    ;; bridge — identical to op-CALL's runtime-native branch.
                    ;; A native (or cross-module registered) multi-valued fn
                    ;; reached via (funcall #'FN …) / (apply #'FN …) writes its
                    ;; secondaries only into its OWN return list; mvm-eval's
                    ;; multiple-value-bind/-list read the SIMULATED MV slots
                    ;; (mem #x10000090 count + #x10000098+ extras via op-load).
                    ;; Without mirroring here, (funcall #'FN …) truncated to the
                    ;; primary value — the chipz %inflate `(values consumed
                    ;; produced)` returned through %decompress/null-vector's
                    ;; `(funcall fun …)` lost `produced` (garbage 2nd value).
                    ;; Capture ALL values, put primary in VR, mirror the count
                    ;; and secondaries into the simulated slots (same WORD
                    ;; encoding op-store uses for :u64).
                    (let* ((vals (multiple-value-list (apply target args)))
                           (nvals (length vals)))
                      (setf (svref regs +vreg-vr+) (car vals))
                      (mem-write state (%conv-addr #x10000090) (%val->word nvals) 3)
                      (let ((i 0))
                        (dolist (v (cdr vals))
                          (mem-write-value state (+ (%conv-addr #x10000098) (* i 8))
                                           v 3)
                          (incf i))))
                    (setf pc npc)))
                 (t
                  (error "MVM: CALL-IND with non-callable target ~S" target))))))
          (#.+op-fn-addr+
           ;; (fn-addr Vd target:imm32) — load a callable for #'NAME / (function
           ;; NAME) / a captureless lambda.  The target is either:
           ;;   - a RUNTIME stub offset (>= runtime-call-base): #'NAME of a
           ;;     native function.  Resolve the name to the REAL native function
           ;;     OBJECT and store it directly in the slot (the alloc-obj store
           ;;     convention: reg-set∘%val->word = identity), so CALL-INDIRECT's
           ;;     functionp branch bridge-calls it.  This is the higher-order
           ;;     mvm-eval path (funcall/apply/mapcar #'NAME).
           ;;   - an in-module bytecode OFFSET: a captureless lambda or a defun
           ;;     compiled in THIS thunk.  Store the offset as a plain fixnum
           ;;     value so CALL-INDIRECT's integer branch jumps to the bytecode.
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (target npc2)
                 (if (%mvm-rt-target-p runtime-table bc npc) (values nil (+ npc 4)) (%ifetch-u32 bc npc))
               (if (null target)
                   (let* ((entry (%mvm-rt-entry runtime-table bc npc))
                          (name (car entry))
                          (fn (and name (%mvm-rt-cell-fn-1 (cdr entry) name))))
                     (if (functionp fn)
                         (reg-set regs vd (%val->word fn))
                         (reg-set-nil regs vd)))
                   (setf (svref regs vd) target))
               (setf pc npc2))))
          ;; ADD/SUB: tag-preserving since (a<<1)+(b<<1) = (a+b)<<1
          (#.+op-add+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 ;; RAW WRAPPING add (see %mvm-wrap-tagword-add): reproduce
                 ;; native :add's int64 wrap of the tagged words WITHOUT the
                 ;; reg-get/%val->word round-trip, which overflowed for a
                 ;; fixnum VALUE near 2^62 and collapsed the sum by 2^62
                 ;; (the mvm-eval `(+ -3 4611686018427387900)` -> -7 bug).  The
                 ;; wrap is load-bearing for bignum-add limb carry detection.
                 (setf (svref regs vd)
                       (%mvm-wrap-tagword-add (svref regs va) (svref regs vb)))
                 (setf pc npc3)))))
          (#.+op-sub+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 ;; RAW WRAPPING sub — mirror of op-add (see
                 ;; %mvm-wrap-tagword-sub); reproduces native :sub's int64 wrap
                 ;; of the tagged difference without the overflowing round-trip.
                 (setf (svref regs vd)
                       (%mvm-wrap-tagword-sub (svref regs va) (svref regs vb)))
                 (setf pc npc3)))))
          ;; --- the rest, as they were ---

          ;; --- NOP / BREAK / TRAP ---

          ;; --- Data Movement ---

          ;; LI-TADDR: an address in the image's own layout, loaded as a
          ;; FIXNUM -- i.e. the integer ADDR.  (The runtime compiler emits it
          ;; and LI-ADDR under a PC-relative layout; compiler.lisp
          ;; PCREL-LAYOUT-ADDR-P.)
          ;; Both carry the LINK-TIME address (mvm.lisp, LAYOUT ADDRESSES IN
          ;; BYTECODE): add this process's slide.  LI-ADDR is the raw word, so
          ;; its value is what LI makes of an even word: half of it.
          (#.+op-li-taddr+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (addr npc2) (%ifetch-u64 bc npc)
               (setf (svref regs vd) (+ addr (%layout-slide))) (setf pc npc2))))
          (#.+op-li-addr+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (addr npc2) (%ifetch-u64 bc npc)
               (setf (svref regs vd) (ash (+ addr (%layout-slide)) -1)) (setf pc npc2))))

          ;; --- Arithmetic (tagged fixnums: value << 1) ---

          (#.+op-mul+
           ;; RAW tagged multiply (wraps) — building block for %fixnum-*.
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 (let ((a (svref regs va)) (b (svref regs vb)))
                   (if (and (typep a 'fixnum) (typep b 'fixnum))
                       ;; the native raw multiply: wraps at the machine word,
                       ;; which is what :mul means (the exact product through
                       ;; REG-SET overflowed on the 30-bit tower)
                       (setf (svref regs vd) (%fixnum-* a b))
                       (%mvm-put-word regs vd
                                      (%mvm-wrap-word
                                       (* 2 (%mvm-untag-value a) (%mvm-untag-value b))))))
                 (setf pc npc3)))))

          (#.+op-mul-checked+
           ;; High-level `*`: promote on overflow via GENERIC-MULTIPLY.
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 (setf (svref regs vd)
                       (generic-multiply (svref regs va) (svref regs vb)))
                 (setf pc npc3)))))

          (#.+op-mul26lo+
           ;; low 26 bits of untag(a)*untag(b), tagged
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 (let ((product (* (%mvm-untag-value (svref regs va))
                                   (%mvm-untag-value (svref regs vb)))))
                   (reg-set regs vd (tag-fixnum (logand product #x3FFFFFF))))
                 (setf pc npc3)))))

          ;; ---- W32: native 32-bit words (docs/w32.md, spec 4.4) -------------
          ;; THE SEMANTIC ORACLE.  A W32 register here holds the Lisp INTEGER
          ;; in [0, 2^32) that the machine word means -- a bignum on a 30-bit
          ;; tower, which the collector traces like any value -- stored with
          ;; SVREF, not REG-SET (it is a value, not a tagged word).  Fixnum
          ;; results (ltu/lts/eq, hi16/lo16) are stored as fixnum values the
          ;; same way.  Every opcode is defined on those mathematical values;
          ;; the translators implement the same thing on the machine word.
          (#.+op-w32-add+ (setf pc (%w32-step-rrr regs bc pc #.+op-w32-add+)))
          (#.+op-w32-sub+ (setf pc (%w32-step-rrr regs bc pc #.+op-w32-sub+)))
          (#.+op-w32-mul+ (setf pc (%w32-step-rrr regs bc pc #.+op-w32-mul+)))
          (#.+op-w32-mulhu+ (setf pc (%w32-step-rrr regs bc pc #.+op-w32-mulhu+)))
          (#.+op-w32-and+ (setf pc (%w32-step-rrr regs bc pc #.+op-w32-and+)))
          (#.+op-w32-or+ (setf pc (%w32-step-rrr regs bc pc #.+op-w32-or+)))
          (#.+op-w32-xor+ (setf pc (%w32-step-rrr regs bc pc #.+op-w32-xor+)))
          (#.+op-w32-ltu+ (setf pc (%w32-step-rrr regs bc pc #.+op-w32-ltu+)))
          (#.+op-w32-lts+ (setf pc (%w32-step-rrr regs bc pc #.+op-w32-lts+)))
          (#.+op-w32-eq+ (setf pc (%w32-step-rrr regs bc pc #.+op-w32-eq+)))
          (#.+op-w32-join+ (setf pc (%w32-step-rrr regs bc pc #.+op-w32-join+)))
          (#.+op-w32-not+ (setf pc (%w32-step-rr regs bc pc #.+op-w32-not+)))
          (#.+op-w32-from-fix+ (setf pc (%w32-step-rr regs bc pc #.+op-w32-from-fix+)))
          (#.+op-w32-hi16+ (setf pc (%w32-step-rr regs bc pc #.+op-w32-hi16+)))
          (#.+op-w32-lo16+ (setf pc (%w32-step-rr regs bc pc #.+op-w32-lo16+)))
          (#.+op-w32-shl+ (setf pc (%w32-step-ri regs bc pc #.+op-w32-shl+)))
          (#.+op-w32-shr+ (setf pc (%w32-step-ri regs bc pc #.+op-w32-shr+)))
          (#.+op-w32-sar+ (setf pc (%w32-step-ri regs bc pc #.+op-w32-sar+)))
          (#.+op-w32-rotl+ (setf pc (%w32-step-ri regs bc pc #.+op-w32-rotl+)))
          (#.+op-w32-li+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (imm npc2) (%ifetch-u32 bc npc)
               (setf (svref regs vd) imm)
               (setf pc npc2))))
          (#.+op-w32-load+
           ;; (w32-load Vd Vaddr off) -- Vaddr holds a RAW address, as :load's
           ;; does; 32 bits in CPU byte order (MEM-READ follows the target).
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vaddr npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (off npc3) (%ifetch-byte bc npc2)
                 (setf (svref regs vd)
                       (mem-read state (+ (reg-get regs vaddr) off) 2))
                 (setf pc npc3)))))
          (#.+op-w32-store+
           ;; (w32-store Vaddr Vs off)
           (multiple-value-bind (vaddr npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (off npc3) (%ifetch-byte bc npc2)
                 (mem-write state (+ (reg-get regs vaddr) off) (svref regs vs) 2)
                 (setf pc npc3)))))

          (#.+op-mul26hi+
           ;; bits 26+ of untag(a)*untag(b), tagged
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 (let ((product (* (%mvm-untag-value (svref regs va))
                                   (%mvm-untag-value (svref regs vb)))))
                   (reg-set regs vd (tag-fixnum (ash product -26))))
                 (setf pc npc3)))))

          (#.+op-mulsplit-lo+
           ;; bits [0,k) of the signed product untag(a)*untag(b) -- always a fixnum
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 (multiple-value-bind (k npc4) (%ifetch-byte bc npc3)
                   (setf (svref regs vd)
                         (ldb (byte k 0) (* (%mvm-untag-value (svref regs va))
                                            (%mvm-untag-value (svref regs vb)))))
                   (setf pc npc4))))))

          (#.+op-mulsplit-hi+
           ;; product >> k, arithmetic.  Wrapped to the machine word exactly as
           ;; the native SHRD/EXTR leaves it, so a caller that broke the
           ;; fits-a-fixnum contract sees the SAME value here as under the JIT.
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 (multiple-value-bind (k npc4) (%ifetch-byte bc npc3)
                   (%mvm-put-word regs vd
                                  (%mvm-wrap-word
                                   (* 2 (ash (* (%mvm-untag-value (svref regs va))
                                                (%mvm-untag-value (svref regs vb)))
                                             (- k)))))
                   (setf pc npc4))))))

          (#.+op-mul64lo+
           ;; low 64 bits of raw Va*Vb (no tag/untag)
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 (reg-set regs vd
                       (logand (* (reg-get regs va) (reg-get regs vb))
                               #xFFFFFFFFFFFFFFFF))
                 (setf pc npc3)))))

          (#.+op-mul64hi+
           ;; high 64 bits of raw Va*Vb (no tag/untag)
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 (reg-set regs vd
                       (ash (* (reg-get regs va) (reg-get regs vb)) -64))
                 (setf pc npc3)))))

          (#.+op-acc128+
           ;; mem128[Vaddr] += Vhi:Vlo (raw 128-bit accumulate)
           (multiple-value-bind (vaddr npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vlo npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vhi npc3) (%ifetch-reg bc npc2)
                 (let* ((addr (reg-get regs vaddr))
                        (cur-lo (mem-read state addr 3))
                        (cur-hi (mem-read state (+ addr 8) 3))
                        (sum-lo (+ cur-lo (reg-get regs vlo)))
                        (carry (if (> sum-lo #xFFFFFFFFFFFFFFFF) 1 0))
                        (new-lo (logand sum-lo #xFFFFFFFFFFFFFFFF))
                        (new-hi (logand (+ cur-hi (reg-get regs vhi) carry)
                                        #xFFFFFFFFFFFFFFFF)))
                   (mem-write state addr new-lo 3)
                   (mem-write state (+ addr 8) new-hi 3))
                 (setf pc npc3)))))

          (#.+op-div+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 ;; Operate on the register VALUES directly.  The old
                 ;; `(untag-fixnum (reg-get regs vX))` round-trip is
                 ;; `%val->word` (SHL 1) then `untag-fixnum` (SAR 1) —
                 ;; an identity ONLY while `%val->word`'s intermediate
                 ;; fits a fixnum.  For a fixnum VALUE V near 2^62 the
                 ;; native :shl produces V<<2 which overflows the 64-bit
                 ;; register (V<<1 already sets the top word bit), so the
                 ;; SAR reads garbage — `(truncate/mod BIG BIG)` returned
                 ;; a tiny wrong value under mvm-eval (native was correct).
                 ;; The slot already holds the fixnum VALUE, so use it
                 ;; directly and store the VALUE directly (no re-tag,
                 ;; which would re-overflow the quotient/remainder word).
                 (let ((a (svref regs va)) (b (svref regs vb)))
                   (when (and (integerp b) (zerop b))
                     (error (quote division-by-zero) :operation (quote truncate) :operands (list a b)))
                   (setf (svref regs vd) (truncate a b)))
                 (setf pc npc3)))))

          (#.+op-mod+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 ;; See op-div: use the register VALUES directly (the
                 ;; untag∘reg-get round-trip overflowed for ~2^62 fixnums).
                 ;; The native :mod translator is IDIV → RDX, i.e. the
                 ;; TRUNCATE remainder (`rem`, sign follows the dividend),
                 ;; NOT CL floor-`mod`.  %fixnum-truncate2 emits :mod to
                 ;; read that truncate remainder; compile-mod does the
                 ;; floor-mod sign adjustment in Lisp on top.  Match native
                 ;; with `rem` (the old host `mod` here silently disagreed
                 ;; for operands of opposite sign).
                 (let ((a (svref regs va)) (b (svref regs vb)))
                   (when (and (integerp b) (zerop b))
                     (error "MVM: modulus by zero at PC ~D" (1- pc)))
                   (setf (svref regs vd) (rem a b)))
                 (setf pc npc3)))))

          (#.+op-neg+ ; -(a<<1) = (-a)<<1
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (let ((a (svref regs vs)))
                 ;; A non-fixnum's word through the exact helpers, as INC/DEC:
                 ;; the reg-get / reg-set round trip shifts the word left one
                 ;; bit and back, so a word with |W| >= 2^62 lost its top bit
                 ;; and the result came out 2^63 off.
                 (if (typep a 'fixnum)
                     (setf (svref regs vd) (%fixnum-- 0 a))
                     (%mvm-put-word regs vd (%mvm-wrap-word (- (%mvm-word a))))))
               (setf pc npc2))))

          (#.+op-inc+ ; tagged +1 = raw +2 -- on the VALUE, wrapping like the word
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (let ((a (svref regs vd)))
               (if (typep a 'fixnum)
                   (setf (svref regs vd) (%fixnum-+ a 1))
                   (%mvm-put-word regs vd (%mvm-wrap-word (+ (%mvm-word a) 2)))))
             (setf pc npc)))

          (#.+op-dec+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (let ((a (svref regs vd)))
               (if (typep a 'fixnum)
                   (setf (svref regs vd) (%fixnum-- a 1))
                   (%mvm-put-word regs vd (%mvm-wrap-word (- (%mvm-word a) 2)))))
             (setf pc npc)))

          ;; --- Bitwise ---
          ;; IMMEDIATE FORMS (%IR-FOLD-IMMEDIATES): the immediate is an EVEN word W, so the LI it
          ;; replaces left exactly W/2 in its register; the same helpers on that value.
          (#.+op-add-imm+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (w npc3) (%ifetch-s32 bc npc2)
                 (setf (svref regs vd) (%mvm-wrap-tagword-add (svref regs va) (ash w -1)))
                 (setf pc npc3)))))
          ((#.+op-and-imm+ #.+op-or-imm+ #.+op-xor-imm+)
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (k npc3) (%ifetch-li-value bc npc2)   ; floor(W/2) = W/2
                 (setf (svref regs vd)
                       (%mvm-bitop-words (cond ((= opcode +op-and-imm+) 0) ((= opcode +op-or-imm+) 1) (t 2))
                                         (svref regs va) k))
                 (setf pc npc3)))))
          (#.+op-and+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 (setf (svref regs vd)
                       (%mvm-bitop-words 0 (svref regs va) (svref regs vb)))
                 (setf pc npc3)))))

          (#.+op-xor+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 (setf (svref regs vd)
                       (%mvm-bitop-words 2 (svref regs va) (svref regs vb)))
                 (setf pc npc3)))))

          ;; SHL IS WORD-LEVEL, exactly like SHR/SAR below and exactly like the
          ;; translators (x64 `SHL r64,imm`; aarch64 `LSL Xd,Xn,#imm`) — it
          ;; shifts the TAGGED WORD, it does not untag/shift/re-tag.
          ;;
          ;; This was the last value-level shift left behind by the #165
          ;; SHR/SAR fix, and it silently broke every `:sar`/`:shl` UNTAG-then-
          ;; RETAG pair the compiler emits — compile-mem-ref and compile-setf's
          ;; mem-ref path, and compile-val-to-word.  A word-level SAR followed by
          ;; a value-level SHL is not an identity: it is `(w>>1<<1)`, so an ODD
          ;; word came back one lower.  Measured on bare metal, that is exactly
          ;; the reported `(setf (mem-ref A :u8) 213)` ⇒ 212 (task #272), even
          ;; parity untouched; and `(%val->word <cons>)` handed back the cons
          ;; address minus 1.
          ;;
          ;; It is a strictly narrower change than it looks: for any EVEN word —
          ;; every tagged fixnum, which is every value the ash/tagging call sites
          ;; shift — `2*((w>>1)<<amt)` and `w<<amt` are the SAME integer, so the
          ;; result is bit-identical.  Only odd words (cons/char/object pointers,
          ;; the NIL and T immediates, and raw untagged intermediates) change,
          ;; and for those the old answer was simply wrong.
          (#.+op-shl+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (amt npc3) (%ifetch-byte bc npc2)
                 ;; Exact word, shifted, WRAPPED to the machine word like the
                 ;; hardware's SHL.  compile-ash detects left-shift overflow by
                 ;; shifting back and comparing, which only works if this wraps.
                 ;; Fast path: a fixnum whose shifted value stays below
                 ;; 2^(fixnum-bits - 1) is (ash v amt) exactly -- the word
                 ;; 2*(v << amt) cannot wrap -- with no bignum in sight.
                 ;; %FIXNUM-SHL-OR-NIL is that test and the shift in one call
                 ;; (the bound used to be its own (ash 1 ..) call per opcode).
                 (let* ((v (svref regs vs))
                        (r (and (%mvm-narrow-fixnum-p v) (< amt (- +fixnum-bits+ 1))
                                (%fixnum-shl-or-nil v amt))))
                   (if r
                       (setf (svref regs vd) r)
                       (%mvm-put-word regs vd
                                      (%mvm-wrap-word (ash (%mvm-word v) amt)))))
                 (setf pc npc3)))))

          (#.+op-sar+ ; arithmetic shift right — word-level
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (amt npc3) (%ifetch-byte bc npc2)
                 (let ((a (svref regs vs)))
                   ;; Fixnum VALUE a has word 2a; (2a)>>amt = a>>(amt-1),
                   ;; exact and in range — the reg-get round trip is not.
                   (if (and (%mvm-narrow-fixnum-p a) (>= amt 1))
                       (reg-set regs vd (ash a (- 1 amt)))
                       (%mvm-put-word regs vd (ash (%mvm-word a) (- amt)))))
                 (setf pc npc3)))))

          (#.+op-shlv+ ; shift left by register
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vc npc3) (%ifetch-reg bc npc2)
                 (%mvm-put-word regs vd
                                (%mvm-wrap-word
                                 (* 2 (ash (%mvm-untag-value (svref regs vs))
                                           (%mvm-untag-value (svref regs vc))))))
                 (setf pc npc3)))))

          (#.+op-sarv+ ; arithmetic shift right by register
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vc npc3) (%ifetch-reg bc npc2)
                 (setf (svref regs vd)
                       (ash (%mvm-untag-value (svref regs vs))
                            (- (%mvm-untag-value (svref regs vc)))))
                 (setf pc npc3)))))

          (#.+op-ldb+ ; bit field extract
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (pos npc3) (%ifetch-byte bc npc2)
                 (multiple-value-bind (size npc4) (%ifetch-byte bc npc3)
                   (setf (svref regs vd)
                         (ldb (byte size pos) (%mvm-untag-value (svref regs vs))))
                   (setf pc npc4))))))

          ;; --- Comparison ---

          (#.+op-test+
           (multiple-value-bind (va npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vb npc2) (%ifetch-reg bc npc)
               ;; Exact words: `TEST v <word 1>' is the fixnum tag test, and
               ;; REG-GET of a large fixnum wrapped, so the test lied.
               (let ((r (logand (%mvm-word (svref regs va)) (%mvm-word (svref regs vb)))))
                 (setf (mvm-flags state)
                       (cond ((zerop r) 0) ((< r 0) -1) (t 1))))
               (setf pc npc2))))

          ;; --- Branches (offsets relative to end of instruction) ---

          (#.+op-ble+
           (multiple-value-bind (off npc) (%ifetch-s32 bc pc)
             (setf pc (if (<= (mvm-flags state) 0) (+ npc off) npc))))

          (#.+op-bgt+
           (multiple-value-bind (off npc) (%ifetch-s32 bc pc)
             (setf pc (if (> (mvm-flags state) 0) (+ npc off) npc))))

          ;; --- List Operations ---
          ;; --- List ops, ALIGNED MODEL (unified representation) ---

          (#.+op-setcar+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (let ((cell (svref regs vd)))
                 (unless (consp cell)
                   (error 'mvm-type-error :operation "SETCAR" :expected "cons" :got cell))
                 (rplaca cell (%mvm-wrap-stored-car cell (svref regs vs) bc ftab runtime-table
                                                    lambda-offsets)))
               (setf pc npc2))))

          (#.+op-setcdr+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (let ((cell (svref regs vd)))
                 (unless (consp cell)
                   (error 'mvm-type-error :operation "SETCDR" :expected "cons" :got cell))
                 (rplacd cell (%mvm-wrap-stored-list (svref regs vs) bc ftab runtime-table
                                                     lambda-offsets)))
               (setf pc npc2))))

          (#.+op-consp+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               ;; VALUE directly: the (%word->val (reg-get ...)) round-trip
               ;; overflows for a fixnum near 2^62 → mis-typed as a cons.
               ;; reg-set-boolean, NOT (reg-set … (mvm-boolean …)): mvm-boolean
               ;; hands back the raw WORD of t/nil, and on a 30-bit tower those
               ;; words are BIGNUMS, so reg-set's %word->val :sar shifts a heap
               ;; pointer (Active Limitation 8) and CONSP returned garbage.
               (reg-set-boolean regs vd (consp (svref regs vs)))
               (setf pc npc2))))

          (#.+op-atom+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (reg-set-boolean regs vd (atom (svref regs vs)))
               (setf pc npc2))))

          ;; --- Object Operations ---
          (#.+op-alloc-obj+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (size npc2) (%ifetch-u16 bc npc)
               (multiple-value-bind (subtag npc3) (%ifetch-byte bc npc2)
                 (reg-set regs vd (%val->word (%alloc-native size subtag)))
                 (setf pc npc3)))))

          ;; Arrays / strings / objects — REAL native CL objects.  Allocate via
          ;; %alloc-native; slot access via the native %prim-aref/%prim-aset/
          ;; %prim-array-length (which run natively, not back through here).  So
          ;; these objects cross the native bridge to real CL functions.
          ;; ALLOC-ARRAY / ALLOC-STRING take an **UNTAGGED** element count.
          ;; That is the ISA contract the compiler emits for and the native
          ;; translators implement — translate-x64.lisp says so outright:
          ;;   "Vcount: UNTAGGED element count (compiler SAR'd it)"
          ;; compile-make-array-1d / compile-make-string-array either
          ;;   (:li Vd N)                      for a large constant, or
          ;;   (compile-form N) (:sar Vd Vd 1) for a variable,
          ;; so the register ALREADY holds the raw count.
          ;;
          ;; Applying %WORD->VAL here untagged it a SECOND time and silently
          ;; built an array of HALF the requested size.  Measured on hardware:
          ;;   (make-array 1000)                  -> 1000   (imm path, ok)
          ;;   (make-array 65536)                 -> 32768  (halved)
          ;;   (make-array 65537)                 -> TYPE-ERROR (odd raw count
          ;;                                          has bit0 set, so it read
          ;;                                          as a non-fixnum tag)
          ;;   (let ((n 1000)) (make-array n))    -> 500    (halved)
          ;; build-cli-common.lisp bakes lib/tar.lisp + install-tarball.lisp
          ;; specifically to route around this: %tar-slice's (make-array LEN)
          ;; truncated every >512-byte tar entry, and a runtime (load) of
          ;; sha1.lisp came back 7311 -> 3655 bytes.
          ;;
          ;; NOTE the residual: for a VARIABLE odd count this interpreter's
          ;; :sar is (tag-fixnum (ash (untag-fixnum w) -1)), which drops bit 0,
          ;; so an odd n still allocates n-1.  Fixing that means making the
          ;; untag lossless (a dedicated :untag op, or tagged alloc operands
          ;; like :alloc-u8 already uses) and touches native codegen, so it is
          ;; deliberately NOT bundled here.
          (#.+op-alloc-array+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vcount npc2) (%ifetch-reg bc npc)
               ;; ZERO-filled, exactly like the native arm (the GC allocators
               ;; zero-init every :alloc-array).  This used to fill with NIL,
               ;; so an interpreted (make-array n) -- or (make-array n
               ;; :element-type '(signed-byte 32)), which lowers to this op --
               ;; read NIL where the same bytecode JIT'd read 0.  reel's DEC
               ;; constructor builds its coefficient blocks and IDCT scratch
               ;; that way: every decode that ran even one of those defuns
               ;; interpreted (a core whose translation of it FAILED, MODUS_NO_JIT)
               ;; produced a wrong picture while jit-eager matched SBCL exactly.
               (reg-set regs vd (%val->word
                                 (make-array (reg-get regs vcount)
                                             :initial-element 0)))
               (setf pc npc2))))

          (#.+op-alloc-string+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (reg-set regs vd (%val->word
                                 (make-string (reg-get regs vs)
                                              :initial-element #\Space)))
               (setf pc npc2))))

          ;; Byte-packed (unsigned-byte 8) vector.  In the in-image
          ;; interpreter these are ordinary native u8 arrays; the packed
          ;; heap representation (subtag #x11) only matters in native code.
          ;; u8-ref/u8-set are plain element access via %obj-elt-ref/set.
          (#.+op-alloc-u8+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vcount npc2) (%ifetch-reg bc npc)
               (reg-set regs vd (%val->word
                                 (make-array (%word->val (reg-get regs vcount))
                                             :element-type '(unsigned-byte 8)
                                             :initial-element 0)))
               (setf pc npc2))))

          (#.+op-u8-ref+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vobj npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vidx npc3) (%ifetch-reg bc npc2)
                 (let ((obj (svref regs vobj))
                       (idx (svref regs vidx)))
                   (setf (svref regs vd) (%obj-elt-ref obj idx)))
                 (setf pc npc3)))))

          (#.+op-u8-set+
           (multiple-value-bind (vobj npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vidx npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vs npc3) (%ifetch-reg bc npc2)
                 (let ((obj (svref regs vobj))
                       (idx (svref regs vidx)))
                   (%obj-elt-set obj idx (svref regs vs)))
                 (setf pc npc3)))))

          ;; Packed single-float vector (subtag #x12): the interpreter defers
          ;; to the natively compiled runtime helpers (prelude) so the object
          ;; it produces is the real #x12 vector native code expects.
          (#.+op-alloc-f32+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vcount npc2) (%ifetch-reg bc npc)
               (reg-set regs vd (%val->word
                                 (%make-f32-vector (%word->val (reg-get regs vcount)))))
               (setf pc npc2))))

          (#.+op-f32-ref+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vobj npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vidx npc3) (%ifetch-reg bc npc2)
                 (setf (svref regs vd)
                       (%f32-bits-ref-rt (svref regs vobj) (svref regs vidx)))
                 (setf pc npc3)))))

          (#.+op-f32-set+
           (multiple-value-bind (vobj npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vidx npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vs npc3) (%ifetch-reg bc npc2)
                 (%f32-bits-set-rt (svref regs vobj) (svref regs vidx) (svref regs vs))
                 (setf pc npc3)))))

          (#.+op-f32-load+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vobj npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vidx npc3) (%ifetch-reg bc npc2)
                 (setf (svref regs vd)
                       (%f32-aref (svref regs vobj) (svref regs vidx)))
                 (setf pc npc3)))))

          (#.+op-f32-store+
           (multiple-value-bind (vobj npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vidx npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vs npc3) (%ifetch-reg bc npc2)
                 (%f32-aset (svref regs vobj) (svref regs vidx) (svref regs vs))
                 (setf pc npc3)))))

          (#.+op-fsqrt+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               ;; the Lisp Newton, NOT %SQRT-F (which is (%fsqrt ...)).
               (setf (svref regs vd) (%sqrt-f-newton (svref regs vs)))
               (setf pc npc2))))

          (#.+op-fround32+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               ;; interpreter arm — the Lisp reference, NOT %round-to-single
               ;; (which is (%fround32 …) and would re-enter this op).
               (setf (svref regs vd) (%round-to-single-lisp (svref regs vs)))
               (setf pc npc2))))

          ;; ---- Unboxed single-float FP register class (reference arm) ----
          ;; FP vregs live in fregs as host single-floats.  They are
          ;; only ever live inside a call-free expression tree, so one
          ;; global file is safe across nested interpreter entries.
          (#.+op-fp-unbox+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (setf (svref fregs fd) (coerce (svref regs vs) 'single-float))
               (setf pc npc2))))
          (#.+op-fp-box+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (fs npc2) (%ifetch-reg bc npc)
               (setf (svref regs vd) (svref fregs fs))
               (setf pc npc2))))
          (#.+op-fp-lane-load+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (varr npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vidx npc3) (%ifetch-reg bc npc2)
                 (setf (svref fregs fd)
                       (%f32-aref-rt (svref regs varr) (svref regs vidx)))
                 (setf pc npc3)))))
          (#.+op-fp-lane-store+
           (multiple-value-bind (varr npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vidx npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (fs npc3) (%ifetch-reg bc npc2)
                 (%f32-aset-rt (svref regs varr) (svref regs vidx) (svref fregs fs))
                 (setf pc npc3)))))
          ((#.+op-fp-add+ #.+op-fp-sub+ #.+op-fp-mul+ #.+op-fp-div+)
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (fa npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (fb npc3) (%ifetch-reg bc npc2)
                 (let ((a (svref fregs fa)) (b (svref fregs fb)))
                   (setf (svref fregs fd)
                         (coerce (cond ((= opcode #.+op-fp-add+) (+ a b))
                                       ((= opcode #.+op-fp-sub+) (- a b))
                                       ((= opcode #.+op-fp-mul+) (* a b))
                                       (t (/ a b)))
                                 'single-float)))
                 (setf pc npc3)))))

          ;; ---- Unboxed double-float FP register class (reference arm): an FP
          ;; slot holds a host double-float.
          (#.+op-fpd-unbox+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (setf (svref fregs fd) (coerce (svref regs vs) 'double-float))
               (setf pc npc2))))
          ((#.+op-fpd-lt+ #.+op-fpd-le+)
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (fa npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (fb npc3) (%ifetch-reg bc npc2)
                 ;; Through a CALL: an inline comparison's slow-path helper
                 ;; does not save live temps, and VD lived in one (it read back
                 ;; as a double's high bits and the store faulted).
                 (setf (svref regs vd)
                       (%interp-fpd-cmp (= opcode #.+op-fpd-lt+)
                                        (svref fregs fa) (svref fregs fb)))
                 (setf pc npc3)))))
          ;; ---- the FP-register ops a float tree was missing (reference arms):
          ;; an FP slot holds a host single- or double-float.
          (#.+op-fp-op1+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (fs npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (sub npc3) (%ifetch-byte bc npc2)
                 (let ((x (svref fregs fs)))
                   (setf (svref fregs fd)
                         (cond ((< sub 2) (abs x))                       ; fabs.s / fabs.d
                               ((= sub 2) (coerce x 'double-float))      ; fcvt d<-s
                               (t (coerce x 'single-float)))))           ; fcvt s<-d
                 (setf pc npc3)))))
          (#.+op-fp-op2+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (fa npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (fb npc3) (%ifetch-reg bc npc2)
                 (multiple-value-bind (sub npc4) (%ifetch-byte bc npc3)
                   (let ((a (svref fregs fa)) (b (svref fregs fb)))
                     (setf (svref fregs fd) (if (evenp sub)
                                                (if (> b a) b a)        ; fmax
                                                (if (< b a) b a))))     ; fmin
                   (setf pc npc4))))))
          (#.+op-fp-cmp+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (fa npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (fb npc3) (%ifetch-reg bc npc2)
                 (multiple-value-bind (sub npc4) (%ifetch-byte bc npc3)
                   ;; through the same CALL as fpd-lt (see there)
                   (setf (svref regs vd)
                         (%interp-fpd-cmp (= sub 0) (svref fregs fa) (svref fregs fb)))
                   (setf pc npc4))))))
          (#.+op-fp-toi+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (fs npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (sub npc3) (%ifetch-byte bc npc2)
                 (let ((x (svref fregs fs)) (k (logand sub 3)))
                   (setf (svref regs vd)
                         (values (cond ((= k 0) (round x)) ((= k 1) (truncate x))
                                       ((= k 2) (floor x)) (t (ceiling x))))))
                 (setf pc npc3)))))
          ((#.+op-fpd-li+ #.+op-fp-li+)
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (hi npc2) (%ifetch-u32 bc npc)
               (multiple-value-bind (lo npc3) (%ifetch-u32 bc npc2)
                 (let ((d (%dbl hi lo)))
                   (setf (svref fregs fd) (if (= opcode +op-fp-li+) (coerce d 'single-float) d)))
                 (setf pc npc3)))))
          ;; FP-SPILL / FP-RELOAD: the interpreter's frame holds objects, so
          ;; the float itself goes in the slot (the native form's tagged
          ;; halves exist for the collector; here the slot is a Lisp value).
          (#.+op-fp-spill+
           (multiple-value-bind (fs npc) (%ifetch-reg bc pc)
             (multiple-value-bind (slot npc2) (%ifetch-byte bc npc)
               (multiple-value-bind (kind npc3) (%ifetch-byte bc npc2)
                 (declare (ignore kind))
                 (%obj-elt-set (svref regs +vreg-vfp+) slot (svref fregs fs))
                 (setf pc npc3)))))
          (#.+op-fp-reload+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (slot npc2) (%ifetch-byte bc npc)
               (multiple-value-bind (kind npc3) (%ifetch-byte bc npc2)
                 (declare (ignore kind))
                 (setf (svref fregs fd) (%obj-elt-ref (svref regs +vreg-vfp+) slot))
                 (setf pc npc3)))))
          (#.+op-fpd-scale+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vk npc2) (%ifetch-reg bc npc)
               ;; times the double 2^k (exact: a power of two in the normal range)
               (setf (svref fregs fd) (* (svref fregs fd) (scale-float 1d0 (svref regs vk))))
               (setf pc npc2))))
          (#.+op-fpd-itof+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (setf (svref fregs fd) (coerce (svref regs vs) 'double-float))
               (setf pc npc2))))
          (#.+op-fpd-box+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (fs npc2) (%ifetch-reg bc npc)
               (setf (svref regs vd) (coerce (svref fregs fs) 'double-float))
               (setf pc npc2))))
          ;; packed double-float vector lanes (#x18): the prelude's :U32-half
          ;; reference (NOT %F64-AREF, which is the compiled lane op itself)
          (#.+op-fpd-lane-load+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (varr npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vidx npc3) (%ifetch-reg bc npc2)
                 (setf (svref fregs fd)
                       (%f64-aref-rt (svref regs varr) (svref regs vidx)))
                 (setf pc npc3)))))
          (#.+op-fpd-lane-store+
           (multiple-value-bind (varr npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vidx npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (fs npc3) (%ifetch-reg bc npc2)
                 (%f64-aset-rt (svref regs varr) (svref regs vidx) (svref fregs fs))
                 (setf pc npc3)))))
          ((#.+op-fpd-add+ #.+op-fpd-sub+ #.+op-fpd-mul+ #.+op-fpd-div+)
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (fa npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (fb npc3) (%ifetch-reg bc npc2)
                 (let ((a (svref fregs fa)) (b (svref fregs fb)))
                   (setf (svref fregs fd)
                         (coerce (cond ((= opcode #.+op-fpd-add+) (+ a b))
                                       ((= opcode #.+op-fpd-sub+) (- a b))
                                       ((= opcode #.+op-fpd-mul+) (* a b))
                                       (t (/ a b)))
                                 'double-float)))
                 (setf pc npc3)))))

          ;; ---- f32x4 vector class (reference arm): an FP slot holds a
          ;; 4-element host vector of single-floats.
          (#.+op-v4-lane-load+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (varr npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vidx npc3) (%ifetch-reg bc npc2)
                 (let ((a (svref regs varr)) (i (svref regs vidx)))
                   (setf (svref fregs fd)
                         (vector (%f32-aref-rt a i) (%f32-aref-rt a (+ i 1))
                                 (%f32-aref-rt a (+ i 2)) (%f32-aref-rt a (+ i 3)))))
                 (setf pc npc3)))))
          (#.+op-v4-lane-store+
           (multiple-value-bind (varr npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vidx npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (fs npc3) (%ifetch-reg bc npc2)
                 (let ((a (svref regs varr)) (i (svref regs vidx)) (v (svref fregs fs)))
                   (%f32-aset-rt a i (svref v 0)) (%f32-aset-rt a (+ i 1) (svref v 1))
                   (%f32-aset-rt a (+ i 2) (svref v 2)) (%f32-aset-rt a (+ i 3) (svref v 3)))
                 (setf pc npc3)))))
          (#.+op-v4-dup+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (fs npc2) (%ifetch-reg bc npc)
               (let ((x (svref fregs fs)))
                 (setf (svref fregs fd) (vector x x x x)))
               (setf pc npc2))))
          (#.+op-v4-dup-lane-load+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (varr npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vidx npc3) (%ifetch-reg bc npc2)
                 (let ((x (%f32-aref-rt (svref regs varr) (svref regs vidx))))
                   (setf (svref fregs fd) (vector x x x x)))
                 (setf pc npc3)))))
          ((#.+op-v4-add+ #.+op-v4-sub+ #.+op-v4-mul+ #.+op-v4-div+)
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (fa npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (fb npc3) (%ifetch-reg bc npc2)
                 (let ((a (svref fregs fa)) (b (svref fregs fb)) (r (make-array 4)))
                   (dotimes (k 4)
                     (setf (svref r k)
                           (coerce (cond ((= opcode #.+op-v4-add+) (+ (svref a k) (svref b k)))
                                         ((= opcode #.+op-v4-sub+) (- (svref a k) (svref b k)))
                                         ((= opcode #.+op-v4-mul+) (* (svref a k) (svref b k)))
                                         (t (/ (svref a k) (svref b k))))
                                   'single-float)))
                   (setf (svref fregs fd) r))
                 (setf pc npc3)))))

          (#.+op-fp-mov+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (fs npc2) (%ifetch-reg bc npc)
               (setf (svref fregs fd) (svref fregs fs))
               (setf pc npc2))))

          ;; ---- INTEGER LANE class (SIMD plan 2b, reference arm): an FP slot
          ;; holds a 16-byte u8 vector; each op reads it as the lane kind the
          ;; NEON instruction would (little-endian lanes).  These arms ARE the
          ;; semantics the native arms are checked against, so every wrap /
          ;; saturation / rounding rule is spelled out here (%vi-* helpers).
          (#.+op-vi-ld+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (varr npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vidx npc3) (%ifetch-reg bc npc2)
                 (multiple-value-bind (w npc4) (%ifetch-byte bc npc3)
                   (let ((a (svref regs varr)) (i (svref regs vidx)) (v (%vlane-new)))
                     (dotimes (k w) (setf (aref v k) (%u8-ref a (+ i k))))
                     (setf (svref fregs fd) v))
                   (setf pc npc4))))))
          (#.+op-vi-st+
           (multiple-value-bind (varr npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vidx npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (fs npc3) (%ifetch-reg bc npc2)
                 (multiple-value-bind (w npc4) (%ifetch-byte bc npc3)
                   (let ((a (svref regs varr)) (i (svref regs vidx)) (v (svref fregs fs)))
                     (dotimes (k w) (%u8-set a (+ i k) (aref v k))))
                   (setf pc npc4))))))
          (#.+op-vi-dup+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (kind npc3) (%ifetch-byte bc npc2)
                 (let ((x (svref regs vs)) (v (%vlane-new)))
                   (dotimes (k (floor 16 kind)) (%vlane-set v k kind x))
                   (setf (svref fregs fd) v))
                 (setf pc npc3)))))
          (#.+op-vi-un+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (fs npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (sub npc3) (%ifetch-byte bc npc2)
                 (let ((s (svref fregs fs)) (v (%vlane-new)))
                   ;; scvtf .4s: the result is an f32x4 register, which the
                   ;; interpreter holds as 4 single-floats (the v4 arms' form)
                   (when (= sub 12)
                     (setq v (make-array 4))
                     (dotimes (k 4) (setf (svref v k) (coerce (%vlane-get s k 4 t) 'single-float))))
                   (cond ((= sub 12))
                         ((= sub 0) (dotimes (k 8) (%vlane-set v k 2 (aref s k))))                       ; uxtl 8b->8h
                         ((= sub 1) (dotimes (k 8) (setf (aref v k) (%vlane-sat (%vlane-get s k 2 t) 0 255)))) ; sqxtun 8h->8b
                         ((= sub 2) (dotimes (k 4) (%vlane-set v k 4 (%vlane-get s k 2 t))))                 ; sxtl 4h->4s
                         ((= sub 3) (dotimes (k 4) (%vlane-set v k 2 (%vlane-get s k 4 t))))                 ; xtn 4s->4h
                         ((= sub 5) (dotimes (k 4) (%vlane-set v k 4 (%vlane-get s (+ k 4) 2 t))))           ; sxtl2 8h(hi)->4s
                         ((= sub 6) (dotimes (k 8) (%vlane-set v k 2 (aref s (+ k 8)))))                     ; uxtl2 16b(hi)->8h
                         ((= sub 7) (let ((d (svref fregs fd)))                                              ; xtn2 4s->8h(hi), low kept
                                      (dotimes (k 8) (setf (aref v k) (aref d k)))
                                      (dotimes (k 4) (%vlane-set v (+ k 4) 2 (%vlane-get s k 4 t)))))
                         ((= sub 8) (dotimes (k 4) (%vlane-set v k 2 (%vlane-sat (%vlane-get s k 4 t) -32768 32767)))) ; sqxtn
                         ((= sub 9) (let ((d (svref fregs fd)))                                              ; sqxtn2
                                      (dotimes (k 8) (setf (aref v k) (aref d k)))
                                      (dotimes (k 4) (%vlane-set v (+ k 4) 2 (%vlane-sat (%vlane-get s k 4 t) -32768 32767)))))
                         ((= sub 10) (dotimes (k 8) (%vlane-set v k 2 (%vlane-get s k 1 t))))          ; sxtl8 s8->s16
                         ((= sub 11) (dotimes (k 8) (%vlane-set v k 2 (abs (%vlane-get s k 2 t)))))       ; abs s16
                         (t (dotimes (k 16) (setf (aref v k) (aref s k)))))                            ; mov
                   (setf (svref fregs fd) v))
                 (setf pc npc3)))))
          (#.+op-vi-shift+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (fs npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (sub npc3) (%ifetch-byte bc npc2)
                 (multiple-value-bind (n npc4) (%ifetch-byte bc npc3)
                   (let ((s (svref fregs fs)) (v (%vlane-new)))
                     (cond ((= sub 0) (dotimes (k 8)                                                  ; sqrshrun 8h->8b #n
                                        (setf (aref v k) (%vlane-sat (ash (+ (%vlane-get s k 2 t) (ash 1 (- n 1))) (- n)) 0 255))))
                           ((= sub 1) (dotimes (k 8) (%vlane-set v k 2 (ash (%vlane-get s k 2 t) (- n)))))   ; sshr 8h
                           ((= sub 2) (dotimes (k 8) (%vlane-set v k 2 (ash (%vlane-get s k 2 t) n))))       ; shl 8h
                           ((= sub 3) (dotimes (k 16) (%vlane-set v k 1 (ash (%vlane-get s k 1 t) (- n)))))  ; sshr 16b
                           ((= sub 4) (dotimes (k 4) (%vlane-set v k 4 (ash (%vlane-get s k 4 t) (- n)))))   ; sshr 4s
                           (t (dotimes (k 4)                                                                   ; sqrshrn 4s->4h #n
                                (%vlane-set v k 2 (%vlane-sat (ash (+ (%vlane-get s k 4 t) (ash 1 (- n 1))) (- n)) -32768 32767)))))
                     (setf (svref fregs fd) v))
                   (setf pc npc4))))))
          (#.+op-vi-bin+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (fa npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (fb npc3) (%ifetch-reg bc npc2)
                 (multiple-value-bind (sub npc4) (%ifetch-byte bc npc3)
                   (setf (svref fregs fd) (%vlane-bin sub (svref fregs fd) (svref fregs fa) (svref fregs fb)))
                   (setf pc npc4))))))
          (#.+op-vi-movi+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (kind npc2) (%ifetch-byte bc npc)
               (multiple-value-bind (val npc3) (%ifetch-byte bc npc2)
                 (let ((v (%vlane-new))
                       (kind2 (if (= kind 3) 2 kind))                       ; kind 3 = MVNI .8H: lanes = ~val
                       (val2 (if (= kind 3) (logand (lognot val) 65535) val)))
                   (dotimes (k (floor 16 kind2)) (%vlane-set v k kind2 val2))
                   (setf (svref fregs fd) v))
                 (setf pc npc3)))))
          (#.+op-vi-umov+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (fs npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (kind npc3) (%ifetch-byte bc npc2)
                 (multiple-value-bind (lane npc4) (%ifetch-byte bc npc3)
                   (setf (svref regs vd) (%vlane-get (svref fregs fs) lane kind nil))
                   (setf pc npc4))))))
          (#.+op-vi-lane+
           (multiple-value-bind (fd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (fa npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (fb npc3) (%ifetch-reg bc npc2)
                 (multiple-value-bind (sub npc4) (%ifetch-byte bc npc3)
                   (multiple-value-bind (lane npc5) (%ifetch-byte bc npc4)
                     (setf (svref fregs fd)
                           (%vlane-lane sub (svref fregs fd) (svref fregs fa) (svref fregs fb) lane))
                     (setf pc npc5)))))))

          ;; ---- BULK MEMORY (reference arms; the native arms are checked against these) ----
          (#.+op-bulk-move+
           (multiple-value-bind (vd npc) (fetch-reg bc pc)
             (multiple-value-bind (vdi npc2) (fetch-reg bc npc)
               (multiple-value-bind (vs npc3) (fetch-reg bc npc2)
                 (multiple-value-bind (vsi npc4) (fetch-reg bc npc3)
                   (multiple-value-bind (vn npc5) (fetch-reg bc npc4)
                     (multiple-value-bind (kind npc6) (fetch-byte bc npc5)
                       (%interp-bulk-move (svref regs vd) (svref regs vdi) (svref regs vs)
                                          (svref regs vsi) (svref regs vn) kind)
                       (setf pc npc6))))))))
          (#.+op-kernel+
           (multiple-value-bind (vd npc) (fetch-reg bc pc)
             (multiple-value-bind (vs npc2) (fetch-reg bc npc)
               (multiple-value-bind (vi npc3) (fetch-reg bc npc2)
                 (multiple-value-bind (vv npc4) (fetch-reg bc npc3)
                   (multiple-value-bind (vn npc5) (fetch-reg bc npc4)
                     (multiple-value-bind (kind npc6) (fetch-byte bc npc5)
                       (setf (svref regs vd)
                             (%interp-kernel (svref regs vs) (svref regs vi) (svref regs vv)
                                             (svref regs vn) kind))
                       (setf pc npc6))))))))
          (#.+op-bulk-fill+
           (multiple-value-bind (va npc) (fetch-reg bc pc)
             (multiple-value-bind (vi npc2) (fetch-reg bc npc)
               (multiple-value-bind (vn npc3) (fetch-reg bc npc2)
                 (multiple-value-bind (vv npc4) (fetch-reg bc npc3)
                   (multiple-value-bind (kind npc5) (fetch-byte bc npc4)
                     (%interp-bulk-fill (svref regs va) (svref regs vi) (svref regs vn)
                                        (svref regs vv) kind)
                     (setf pc npc5)))))))

          (#.+op-aref+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vobj npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vidx npc3) (%ifetch-reg bc npc2)
                 ;; regs hold real VALUES — move them directly (svref).  The old
                 ;; `(%word->val (reg-get ...))` round-trip (value->word->value)
                 ;; overflowed the in-image fixnum range for boundary-magnitude
                 ;; element values (e.g. a small-bignum's lo limb 2^62-k).
                 (let ((obj (svref regs vobj))
                       (idx (svref regs vidx)))
                   (setf (svref regs vd) (%obj-elt-ref obj idx)))
                 (setf pc npc3)))))

          (#.+op-aset+
           (multiple-value-bind (vobj npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vidx npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vs npc3) (%ifetch-reg bc npc2)
                 (let ((obj (svref regs vobj))
                       (idx (svref regs vidx)))
                   (%obj-elt-set obj idx (svref regs vs)))
                 (setf pc npc3)))))

          ;; --- Raw Memory ---

          (#.+op-fence+ nil) ; memory barrier: no-op

          ;; --- IEEE float arithmetic ---
          ;; Operands are REAL native float objects stored directly in the
          ;; register file (op-alloc-obj stores via reg-set∘%val->word, a
          ;; round-trip identity), so read them with raw svref and delegate to
          ;; the native %float-* primops (SSE2 in this compiled interp); store
          ;; the result float the same way op-alloc-obj does.  Without these,
          ;; (/ 1.0 4.0) — which compiles to %float-div (the FDIV opcode), not a
          ;; GENERIC-DIV bridge call like + / * — errored in mvm-eval (WS4 oracle).
          (#.+op-fadd+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 (reg-set regs vd (%val->word (%float-add (svref regs va) (svref regs vb))))
                 (setf pc npc3)))))
          (#.+op-fsub+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 (reg-set regs vd (%val->word (%float-sub (svref regs va) (svref regs vb))))
                 (setf pc npc3)))))
          (#.+op-fmul+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 (reg-set regs vd (%val->word (%float-mul (svref regs va) (svref regs vb))))
                 (setf pc npc3)))))
          (#.+op-fdiv+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (va npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vb npc3) (%ifetch-reg bc npc2)
                 (reg-set regs vd (%val->word (%float-div (svref regs va) (svref regs vb))))
                 (setf pc npc3)))))
          (#.+op-itof+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (reg-set regs vd (%val->word (%float-from-int (svref regs vs))))
               (setf pc npc2))))
          (#.+op-ftoi+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               ;; %float-to-int returns an integer VALUE; %val->word so reg-set's
               ;; %word->val round-trips it (like the fixnum-arith opcodes).
               (reg-set regs vd (%val->word (%float-to-int (svref regs vs))))
               (setf pc npc2))))

          ;; --- Function Calling ---

          ;; --- GC / Allocation ---
          (#.+op-alloc-cons+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (reg-set regs vd (%val->word (cons nil nil)))  ; store the cons's raw word
             (setf pc npc))) ; no-op in interpreter
          (#.+op-mcgc-collect+ nil) ; no-op in interpreter (no page pool)

          ;; Size-aware gc-check.  Semantically the same no-op as :gc-check
          ;; here (the interpreter allocates through the host), but it carries
          ;; an imm32 operand that MUST be consumed — the interpreter
          ;; hand-decodes, so skipping the fetch would leave PC pointing into
          ;; the middle of the size field and execute it as opcodes.
          (#.+op-gc-check-n+
           (multiple-value-bind (_nbytes npc) (%ifetch-u32 bc pc)
             (declare (ignore _nbytes))
             (setf pc npc)))

          ;; Runtime-size check: reg + imm8 operands, both consumed, no-op
          ;; here for the same reason as :gc-check-n above.
          (#.+op-gc-check-r+
           (multiple-value-bind (_vcount npc) (%ifetch-reg bc pc)
             (declare (ignore _vcount))
             (multiple-value-bind (_kind npc2) (%ifetch-byte bc npc)
               (declare (ignore _kind))
               (setf pc npc2))))

          (#.+op-write-barrier+
           (multiple-value-bind (_vobj npc) (%ifetch-reg bc pc)
             (declare (ignore _vobj))
             (setf pc npc)))

          ;; --- Calling convention (nargs / closure-env / MV-count) ---
          ;; CENV is stored as a VALUE (svref, not reg-get/reg-set): the raw
          ;; WORD of a heap env (a fixnum-looking integer) is INVISIBLE to the
          ;; moving GC, and the set-cenv -> callee-get-cenv window ALLOCATES
          ;; (FRAME-ENTER's make-array).  A collection in that window moved the
          ;; env cons and left (mvm-cenv state) pointing at from-space — the
          ;; captured-var extraction then read the forwarding stamp / recycled
          ;; memory.  This was THE asdf-gauntlet heap-layout-dice class
          ;; (define-package TYPE-ERROR DATUM=NIL at forms 16/124/134/241,
          ;; "MVM: unknown opcode", reader desync): every mvm-eval closure call
          ;; that took a GC between caller set-cenv and callee get-cenv
          ;; resurrected a stale env.  Probe: 700K interpreted capturing-
          ;; closure calls under ~2.5KB/iter alloc pressure = bad=3 (word
          ;; domain) vs bad=0 (value domain); non-capturing control clean.
          (#.+op-set-cenv+
           (multiple-value-bind (vs npc) (%ifetch-reg bc pc)
             (setf (mvm-cenv state) (svref regs vs)) (setf pc npc)))
          (#.+op-get-cenv+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (setf (svref regs vd) (mvm-cenv state)) (setf pc npc)))

          ;; --- Actor / Concurrency ---
          ;; setjmp/longjmp emulation.  The operand register holds the
          ;; UNTAGGED save-area address; the native x64/aarch64 translators
          ;; do a real register+stack save keyed by that address.  In the
          ;; interpreter there is no real stack, so we emulate: key a saved
          ;; (resume-pc . register-file) snapshot by the address value in
          ;; mvm-memory, return tagged 0 into the operand reg on the initial
          ;; save, and tagged 1 (=2 raw) when resumed via restore-ctx.
          (#.+op-save-ctx+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (let ((addr (reg-get regs vd)))
               ;; Snapshot: (resume-pc result-reg . register-file).  npc is
               ;; the continuation (the instruction right after save-ctx that
               ;; restore-ctx resumes into); vd is the register that must
               ;; hold the save-context RESULT at that continuation, so we
               ;; record it and, on resume, land tagged-1 into THAT register
               ;; of the restored file (restore-ctx's own operand register is
               ;; a different vreg and must not be used for this).
               (setf (gethash addr (%mvm-ensure-memory state))
                     (list* npc vd (%regs-copy regs (make-array +num-vregs+))))
               ;; Initial-save result = tagged fixnum 0.
               (reg-set regs vd (tag-fixnum 0))
               (setf pc npc))))

          (#.+op-restore-ctx+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (let* ((addr (reg-get regs vd))
                    (saved (let ((m (mvm-memory state))) (and m (gethash addr m)))))
               (if (and (consp saved) (cddr saved))      ; not TYPEP: see %REGS-SAVE-CALLEE
                   (let ((resume-pc (car saved))
                         (result-reg (cadr saved))
                         (saved-regs (cddr saved)))
                     ;; Restore the saved register file, land the resume
                     ;; result (tagged fixnum 1) in save-context's result
                     ;; register, and jump to the save point.
                     (%regs-copy saved-regs regs)
                     (reg-set regs result-reg (tag-fixnum 1))
                     (setf pc resume-pc))
                   ;; No saved context (e.g. a hand-initialised area for a
                   ;; fresh stack) — fall through as a no-op.
                   (setf pc npc)))))

          (#.+op-yield+ nil) ; preemption: no-op
          (#.+op-safepoint+ (%interp-safepoint)) ; a YIELD that may park: the bare Mac preempts here

          ;; REAL memory and a REAL exchange -- see the MEM-READ-BYTE block
          ;; above.  This arm was the last opcode still keying
          ;; (MVM-MEMORY STATE), the per-STATE hash table task #272 removed
          ;; from LOAD/STORE for manufacturing false passes, and here the
          ;; false pass was worse than a lost write: %ATOMICS-ACQUIRE tests
          ;; `(zerop (xchg-mem a 1))', an unwritten hash answers 0 forever,
          ;; so EVERY thread took the lock and net/cooperative-atomics.lisp's
          ;; spinlock excluded nothing at all.  It is evaluated at boot from a
          ;; baked source string, so it runs HERE and not through a
          ;; translator.
          ;;
          ;; XCHG-MEM, not a load and a store.  A load/store pair would fix
          ;; the visibility and leave the operation non-atomic, which for a
          ;; spinlock is the same bug wearing a better disguise: two threads
          ;; both read 0 and both take it.  In the image this compiles to the
          ;; primop (translate-x64 emits LOCK XCHG), because MVM-INTERPRET is
          ;; itself compiled by the MVM compiler; on the bootstrapping host
          ;; SBCL has no such function and no bootstrap path reaches this
          ;; opcode.
          (#.+op-atomic-xchg+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (vaddr npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (vs npc3) (%ifetch-reg bc npc2)
                 (let ((old (xchg-mem (reg-get regs vaddr) (reg-get regs vs))))
                   (reg-set regs vd old))
                 (setf pc npc3)))))

          ;; --- I/O and System ---
          (#.+op-io-read+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (port npc2) (%ifetch-u16 bc npc)
               (multiple-value-bind (_w npc3) (%ifetch-byte bc npc2)
                 (declare (ignore _w))
                 (reg-set regs vd (let ((h (mvm-io-ports state))) (if h (gethash port h 0) 0)))
                 (setf pc npc3)))))

          (#.+op-io-write+
           (multiple-value-bind (port npc) (%ifetch-u16 bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (multiple-value-bind (_w npc3) (%ifetch-byte bc npc2)
                 (declare (ignore _w))
                 (let ((val (reg-get regs vs)))
                   (case port
                     (0 (if (integerp val)     ; debug print
                            (format *standard-output* "~D" (untag-fixnum val))
                            (format *standard-output* "~S" val)))
                     (1 (write-char (code-char  ; char output
                                     (if (integerp val) (untag-fixnum val) 0))
                                    *standard-output*))
                     (2 (if (integerp val)     ; print + newline
                            (format *standard-output* "~D~%" (untag-fixnum val))
                            (format *standard-output* "~S~%" val)))
                     (otherwise (setf (gethash port (%mvm-ensure-io-ports state)) val))))
                 (setf pc npc3)))))

          (#.+op-halt+ (progn (setq %halted t) (setf (mvm-halted state) t)))
          (#.+op-cli+  (setf (mvm-interrupts-enabled state) nil))
          (#.+op-sti+  (setf (mvm-interrupts-enabled state) t))

          (#.+op-percpu-ref+
           (multiple-value-bind (vd npc) (%ifetch-reg bc pc)
             (multiple-value-bind (offset npc2) (%ifetch-u16 bc npc)
               (reg-set regs vd (let ((h (mvm-percpu state))) (if h (gethash offset h 0) 0)))
               (setf pc npc2))))

          (#.+op-percpu-set+
           (multiple-value-bind (offset npc) (%ifetch-u16 bc pc)
             (multiple-value-bind (vs npc2) (%ifetch-reg bc npc)
               (setf (gethash offset (%mvm-ensure-percpu state)) (reg-get regs vs))
               (setf pc npc2))))

          (otherwise
           (error "MVM: unknown opcode #x~2,'0X at PC ~D" opcode (1- pc))))
          ;; A bridged native `error`/`throw` (op-call into the runtime `error`
          ;; / `%signal-condition` fn) signals a real host CL condition here.
          ;; If a handler-case frame is active, capture the condition and
          ;; convert it to a LONGJMP (done below, after the unwind); otherwise
          ;; re-signal so mvm-eval-forms' outer handler reports :interp-err (an
          ;; uncaught error / unmatched throw, matching native semantics).
          (error (c)
            (when *nlx-trace*
              (format t "~%[NLX bridge st=~D depth=~D pc=~D cnd=~A rpt=~A]"
                      (mvm-serial state) (length (mvm-handlers state)) pc (type-of c)
                      (handler-case (format nil "~A" c) (t (e2) "?"))))
            (if (mvm-handlers state)
                (setf %lj c)
                (%interp-propagate c)))
          ;; NON-ERROR conditions arrive here too: CLHS `error` accepts ANY
          ;; condition designator, and asdf's report-invalid-form does
          ;; `(apply 'error 'invalid-source-registry …)` — a WARNING
          ;; subtype.  In-image, such a condition longjmps natively but
          ;; matched NO clause here, so it fell PAST every bytecode
          ;; handler-case frame (the interpreted program's own T-clauses
          ;; never saw it) straight into the toplevel load swallow —
          ;; the uncatchable find-system silent death.  Bridge it exactly
          ;; like the error clause.  (In-image, `warn`/`signal` never
          ;; longjmp, so only error-of-a-non-error-condition lands here.)
          (condition (c)
            (if (mvm-handlers state)
                (setf %lj c)
                (%interp-propagate c)))
          ;; HARDWARE FAULT (task #236).  The boot SIGSEGV/SIGBUS/SIGFPE/SIGILL
          ;; stub recovers a fault by longjmp WITHOUT setting *CURRENT-CONDITION*
          ;; (it runs in signal context and cannot allocate).  The landing frame
          ;; for interpreted code is THIS handler-case; its compiled dispatch
          ;; tests (typep *CURRENT-CONDITION* 'ERROR) / 'CONDITION, so with a NIL
          ;; *CURRENT-CONDITION* neither clause above matched, the dispatch tail
          ;; re-longjmped, and the fault flew past every bytecode handler-case
          ;; frame to the toplevel LOAD swallow (`UNHANDLED-ESCAPE ... NIL').
          ;; With a non-NIL *CURRENT-CONDITION* it was worse-but-quieter: the
          ;; fault was reported as that STALE condition.  Give it an honest
          ;; condition and bridge it exactly like the two clauses above.
          ;; HOST-NEUTRAL BY CONSTRUCTION: on SBCL every signalled object is a
          ;; CONDITION, so the clause above always matches first and this arm is
          ;; unreachable at build time (C is never NIL there).
          (t (c)
            (let ((fc (or c (%interp-fault-condition))))
              (if (mvm-handlers state)
                  (setf %lj fc)
                  (%interp-propagate fc)))))
        (when %lj
          (let ((rpc (%mvm-longjmp-restore state)))
            (when rpc
              (setf regs (mvm-regs state))
              (setf pc rpc)))))

      (reg-set regs +vreg-vpc+ pc))))

;;; ============================================================
;;; Helper: Run a Function by Index
;;; ============================================================

(defun mvm-run-function (bytecode function-table function-index &rest args)
  "Set up V0-V3 from ARGS (untagged integers), call function, return untagged VR."
  (let* ((buf (make-mvm-buffer))
         (nargs (min (length args) 4)))
    (loop for i below nargs for arg in args
          do (mvm-li buf i (tag-fixnum arg)))
    (loop for i from nargs below 4 do (mvm-li buf i 0))
    (mvm-call buf function-index)
    (mvm-halt buf)
    (let* ((prefix (mvm-buffer-used-bytes buf))
           (plen (length prefix))
           (combined (make-array (+ plen (length bytecode))
                                 :element-type '(unsigned-byte 8)))
           (adj-ftab (when function-table
                       (let ((ft (make-array (length function-table))))
                         (dotimes (i (length function-table) ft)
                           (setf (aref ft i) (+ (aref function-table i) plen)))))))
      (replace combined prefix)
      (replace combined bytecode :start1 plen)
      (let ((result (mvm-interpret combined :entry-point 0
                                            :function-table adj-ftab)))
        (if (integerp result) (untag-fixnum result) result)))))

;;; ============================================================
;;; Self-Test
;;; ============================================================

(defun mvm-interp-test ()
  "Run basic MVM interpreter tests.  Returns T if all pass."
  (let ((pass 0) (fail 0))
    (labels
        ((check (name expected actual)
           (if (eql expected actual)
               (progn (incf pass) (format t "  PASS: ~A~%" name))
               (progn (incf fail)
                      (format t "  FAIL: ~A  expected ~S, got ~S~%"
                              name expected actual))))
         (run2 (name expected emit-fn)
           (let ((buf (make-mvm-buffer)))
             (funcall emit-fn buf) (mvm-halt buf)
             (check name expected (mvm-interpret (mvm-buffer-used-bytes buf))))))

      (format t "~%MVM Interpreter Tests~%======================~%")

      ;; Arithmetic
      (run2 "ADD 10+20=30" (tag-fixnum 30)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum 10))
              (mvm-li b +vreg-v1+ (tag-fixnum 20))
              (mvm-add b +vreg-vr+ +vreg-v0+ +vreg-v1+)))
      (run2 "SUB 50-17=33" (tag-fixnum 33)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum 50))
              (mvm-li b +vreg-v1+ (tag-fixnum 17))
              (mvm-sub b +vreg-vr+ +vreg-v0+ +vreg-v1+)))
      (run2 "MUL 6*7=42" (tag-fixnum 42)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum 6))
              (mvm-li b +vreg-v1+ (tag-fixnum 7))
              (mvm-mul b +vreg-vr+ +vreg-v0+ +vreg-v1+)))
      (run2 "DIV 100/7=14" (tag-fixnum 14)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum 100))
              (mvm-li b +vreg-v1+ (tag-fixnum 7))
              (mvm-div b +vreg-vr+ +vreg-v0+ +vreg-v1+)))
      (run2 "MOD 17%5=2" (tag-fixnum 2)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum 17))
              (mvm-li b +vreg-v1+ (tag-fixnum 5))
              (mvm-mod b +vreg-vr+ +vreg-v0+ +vreg-v1+)))
      (run2 "NEG 42=-42" (tag-fixnum -42)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum 42))
              (mvm-neg b +vreg-vr+ +vreg-v0+)))
      (run2 "INC x3=3" (tag-fixnum 3)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum 0))
              (mvm-inc b +vreg-v0+) (mvm-inc b +vreg-v0+) (mvm-inc b +vreg-v0+)
              (mvm-mov b +vreg-vr+ +vreg-v0+)))
      (run2 "DEC x3 from 10=7" (tag-fixnum 7)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum 10))
              (mvm-dec b +vreg-v0+) (mvm-dec b +vreg-v0+) (mvm-dec b +vreg-v0+)
              (mvm-mov b +vreg-vr+ +vreg-v0+)))

      ;; Bitwise
      (run2 "AND #xFF&#x0F=#x0F" (tag-fixnum #x0F)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum #xFF))
              (mvm-li b +vreg-v1+ (tag-fixnum #x0F))
              (mvm-and b +vreg-vr+ +vreg-v0+ +vreg-v1+)))
      (run2 "OR #xF0|#x0F=#xFF" (tag-fixnum #xFF)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum #xF0))
              (mvm-li b +vreg-v1+ (tag-fixnum #x0F))
              (mvm-or b +vreg-vr+ +vreg-v0+ +vreg-v1+)))
      (run2 "XOR #xFF^#xFF=0" (tag-fixnum 0)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum #xFF))
              (mvm-li b +vreg-v1+ (tag-fixnum #xFF))
              (mvm-xor b +vreg-vr+ +vreg-v0+ +vreg-v1+)))
      (run2 "SHL 1<<10=1024" (tag-fixnum 1024)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum 1))
              (mvm-shl b +vreg-vr+ +vreg-v0+ 10)))
      (run2 "SAR 1024>>3=128" (tag-fixnum 128)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum 1024))
              (mvm-sar b +vreg-vr+ +vreg-v0+ 3)))
      (run2 "LDB #xABCD pos=4 size=8=#xBC" (tag-fixnum #xBC)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum #xABCD))
              (mvm-ldb b +vreg-vr+ +vreg-v0+ 4 8)))

      ;; Data movement
      (run2 "PUSH/POP preserves 42" (tag-fixnum 42)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum 42))
              (mvm-push b +vreg-v0+) (mvm-li b +vreg-v0+ (tag-fixnum 0))
              (mvm-pop b +vreg-vr+)))

      ;; Branches
      (run2 "Loop to 5" (tag-fixnum 5)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum 0))
              (mvm-li b +vreg-v1+ (tag-fixnum 5))
              (mvm-inc b +vreg-v0+) (mvm-cmp b +vreg-v0+ +vreg-v1+)
              (mvm-blt b -8) (mvm-mov b +vreg-vr+ +vreg-v0+)))
      (run2 "BR forward" (tag-fixnum 0)
            (lambda (b) (mvm-li b +vreg-vr+ (tag-fixnum 0))
              (mvm-br b 10) (mvm-li b +vreg-vr+ (tag-fixnum 999))))
      (run2 "BNULL branch on nil" (tag-fixnum 42)
            (lambda (b) (mvm-li b +vreg-v0+ 0) (mvm-li b +vreg-v1+ (tag-fixnum 42))
              (mvm-bnull b +vreg-v0+ 10) (mvm-li b +vreg-v1+ (tag-fixnum 99))
              (mvm-mov b +vreg-vr+ +vreg-v1+)))

      ;; List operations
      (run2 "CONS/CAR/CDR: car+cdr=30" (tag-fixnum 30)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum 10))
              (mvm-li b +vreg-v1+ (tag-fixnum 20))
              (mvm-cons b +vreg-v2+ +vreg-v0+ +vreg-v1+)
              (mvm-car b +vreg-v3+ +vreg-v2+) (mvm-cdr b +vreg-v4+ +vreg-v2+)
              (mvm-add b +vreg-vr+ +vreg-v3+ +vreg-v4+)))
      (run2 "CONSP of cons=T" +mvm-t+
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum 10))
              (mvm-li b +vreg-v1+ (tag-fixnum 20))
              (mvm-cons b +vreg-v2+ +vreg-v0+ +vreg-v1+)
              (mvm-consp b +vreg-vr+ +vreg-v2+)))
      (run2 "SETCAR: car=99" (tag-fixnum 99)
            (lambda (b) (mvm-li b +vreg-v0+ (tag-fixnum 1))
              (mvm-li b +vreg-v1+ (tag-fixnum 2))
              (mvm-cons b +vreg-v2+ +vreg-v0+ +vreg-v1+)
              (mvm-li b +vreg-v3+ (tag-fixnum 99))
              (mvm-setcar b +vreg-v2+ +vreg-v3+)
              (mvm-car b +vreg-vr+ +vreg-v2+)))

      ;; Object operations
      (run2 "OBJ alloc/set/ref=99" (tag-fixnum 99)
            (lambda (b) (mvm-alloc-obj b +vreg-v0+ 3 #x42)
              (mvm-li b +vreg-v1+ (tag-fixnum 99))
              (mvm-obj-set b +vreg-v0+ 0 +vreg-v1+)
              (mvm-obj-ref b +vreg-vr+ +vreg-v0+ 0)))
      (run2 "OBJ-SUBTAG=#xAB" (tag-fixnum #xAB)
            (lambda (b) (mvm-alloc-obj b +vreg-v0+ 2 #xAB)
              (mvm-obj-subtag b +vreg-vr+ +vreg-v0+)))

      ;; Function CALL/RET
      (let ((fb (make-mvm-buffer)) (mb (make-mvm-buffer)))
        (mvm-add fb +vreg-vr+ +vreg-v0+ +vreg-v1+) (mvm-ret fb)
        (let* ((fv (mvm-buffer-used-bytes fb)) (fl (length fv)) (ft (vector 0)))
          (mvm-li mb +vreg-v0+ (tag-fixnum 3))
          (mvm-li mb +vreg-v1+ (tag-fixnum 4))
          (mvm-call mb 0) (mvm-halt mb)
          (let* ((mv (mvm-buffer-used-bytes mb))
                 (c (make-array (+ fl (length mv)) :element-type '(unsigned-byte 8))))
            (replace c fv) (replace c mv :start1 fl)
            (check "CALL/RET: add(3,4)=7" (tag-fixnum 7)
                   (mvm-interpret c :entry-point fl :function-table ft)))))

      ;; mvm-run-function helper
      (let ((buf (make-mvm-buffer)))
        (mvm-mul buf +vreg-vr+ +vreg-v0+ +vreg-v1+) (mvm-ret buf)
        (check "mvm-run-function: mul(6,7)=42" 42
               (mvm-run-function (mvm-buffer-used-bytes buf) (vector 0) 0 6 7)))

      ;; Tail call: iterative V1+V0
      (let ((buf (make-mvm-buffer)))
        (mvm-li buf +vreg-v4+ (tag-fixnum 0))
        (mvm-cmp buf +vreg-v0+ +vreg-v4+)
        (mvm-bne buf 4) (mvm-mov buf +vreg-vr+ +vreg-v1+) (mvm-ret buf)
        (mvm-dec buf +vreg-v0+) (mvm-inc buf +vreg-v1+) (mvm-tailcall buf 0)
        (let* ((fv (mvm-buffer-used-bytes buf)) (fl (length fv))
               (ft (vector 0)) (mb (make-mvm-buffer)))
          (mvm-li mb +vreg-v0+ (tag-fixnum 5))
          (mvm-li mb +vreg-v1+ (tag-fixnum 10))
          (mvm-call mb 0) (mvm-halt mb)
          (let* ((mv (mvm-buffer-used-bytes mb))
                 (c (make-array (+ fl (length mv)) :element-type '(unsigned-byte 8))))
            (replace c fv) (replace c mv :start1 fl)
            (check "TAILCALL: add(5,10)=15" (tag-fixnum 15)
                   (mvm-interpret c :entry-point fl :function-table ft)))))

      ;; I/O write (visual check)
      (let ((buf (make-mvm-buffer)))
        (mvm-li buf +vreg-v0+ (tag-fixnum 12345))
        (mvm-io-write buf 0 +vreg-v0+ 0)
        (mvm-li buf +vreg-vr+ (tag-fixnum 0)) (mvm-halt buf)
        (format t "  I/O port 0 output: ")
        (mvm-interpret (mvm-buffer-used-bytes buf))
        (format t "~%")
        (check "IO-WRITE port 0" t t))

      (format t "~%Results: ~D passed, ~D failed~%" pass fail)
      (zerop fail))))
