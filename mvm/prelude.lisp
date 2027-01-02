;;;; prelude.lisp - Library functions for MVM self-compilation
;;;;
;;;; These are MVM-compilable implementations of Common Lisp library
;;;; functions used by the MVM compiler, translators, and cross-compilation
;;;; pipeline. They are loaded as source and compiled by MVM, providing
;;;; runtime definitions for self-hosting.
;;;;
;;;; All functions here must use only features MVM can compile:
;;;; - defun with positional args only (no &key, &optional, &rest)
;;;; - let, let*, if, cond, loop, setq, progn, when, unless
;;;; - car, cdr, cons, consp, null, not, eq, atom
;;;; - Arithmetic, comparisons, logand, logior, logxor, ash
;;;; - %serial-byte, mem-ref


(in-package :modus.runtime)

;;; ============================================================
;;; List Utilities
;;; ============================================================

;;; Entry checks for the standard list functions.  In image code CONSP is the
;;; raw tag test, and a package, stream, readtable, random state or method is
;;; a tagged cons (see %RT-CONSP), so without these MAPCON looped on one and
;;; SORT reordered its insides in place.  The test is %CL-LISTP, which the
;;; compiler expands inline in a branch (%COMPILE-CONSP-BRANCH), and these are
;;; inlined and first in the prelude so every caller sees them: a call per
;;; check cost ~10 ns, +45% on MEMBER of a five-element list.
(declaim (inline %check-list %require-sequence))
(defun %cl-listp (x) (if (%cl-listp x) t nil))   ; a value, not a test
(defun %tagged-object-p (x)
  "A package, stream, readtable, hash table ... : a cons underneath, but not a list."
  (and (consp x) (not (%cl-listp x))))
(defun %check-list-fail (x)
  (error 'type-error :datum x :expected-type 'list))
(defun %check-list (x)
  (if (%cl-listp x) x (%check-list-fail x)))
(defun %check-lists (xs)
  (loop (when (null xs) (return nil)) (%check-list (car xs)) (setq xs (cdr xs))))
;; A sequence argument: a list (by %CL-LISTP), string or array.  CLHS requires FIND/POSITION/SORT/... to type-error on anything
;; else, including a package or stream, which LISTP in image code accepts.
;; (Inline: see the DECLAIM above.)
(defun %require-sequence-fail (seq)
  (error 'type-error :datum seq :expected-type 'sequence))
(defun %require-sequence (seq)
  (if (%cl-listp seq)
      seq
      (if (or (stringp seq) (arrayp seq))
          seq
          (%require-sequence-fail seq))))
(defun %require-sequences (seqs)
  (loop (when (null seqs) (return nil)) (%require-sequence (car seqs)) (setq seqs (cdr seqs))))

;;; ============================================================
;;; Function-cell wrappers for primitive ops
;;; ============================================================
;;; eql, eq, =, etc. are inline opcodes — they have no callable function
;;; entry, so #'eql is a NIL/garbage pointer. Tests that pass `:test #'eql`
;;; or `:test-not 'eql` get silently wrong answers. compile-function-ref
;;; rewrites #'eql etc. to these wrappers.
(defun %eql-fn (a b) (eql a b))
(defun %eq-fn (a b) (eq a b))
(defun %equal-fn (a b) (equal a b))
(defun %lt-fn (a b) (< a b))
(defun %gt-fn (a b) (> a b))
(defun %le-fn (a b) (<= a b))
(defun %ge-fn (a b) (>= a b))
(defun %eq-num-fn (a b) (= a b))
(defun %ne-num-fn (a b) (/= a b))

(defun nth (n list)
  "Return the Nth element of LIST (0-indexed). Signals TYPE-ERROR if N
   is not a non-negative fixnum (matches the ANSI requirement that N
   be of type unsigned-byte)."
  (when (or (not (fixnump n)) (< n 0))
    (%signal-type-error n 'unsigned-byte))
  (let ((i 0)
        (cur list))
    (loop
      (when (null cur) (return nil))
      (when (= i n) (return (car cur)))
      (setq i (+ i 1))
      (setq cur (cdr cur)))))

(defun last (list &rest n-arg)
  "Return the last N cons cells of LIST. N defaults to 1.
   Signals TYPE-ERROR if N is not a non-negative fixnum,
   or if LIST is neither a list nor NIL,
   or if more than one optional argument is supplied."
  ;; ANSI: (last list &optional (n 1)). Extra args → program-error.
  (when (and n-arg (cdr n-arg))
    (%program-error "last: too many arguments"))
  (when (and list (not (consp list)))
    (error 'type-error :datum list :expected-type 'list))
  (let ((n (if n-arg (car n-arg) 1)))
    ;; Any non-negative INTEGER: a bignum N is the whole list (LAST.11/.12).
    (when (or (not (integerp n)) (< n 0))
      (%signal-type-error n 'unsigned-byte))
    (if (null list)
        nil
        (let ((len 0) (cur list))
          ;; Count length
          (loop
            (when (atom cur) (return nil))
            (setq len (+ len 1))
            (setq cur (cdr cur)))
          ;; Skip to (len - n)th element
          (if (<= len n)
              list
              (let ((skip (- len n))
                    (cur list))
                (loop
                  (when (= skip 0) (return cur))
                  (setq skip (- skip 1))
                  (setq cur (cdr cur)))))))))

(defun append2 (list1 list2)
  "Append two lists non-destructively."
  (if (null list1)
      list2
      (cons (car list1) (append2 (cdr list1) list2))))

(defun append (&rest lists)
  "Append any number of lists."
  (if (null lists) nil
    (if (null (cdr lists)) (car lists)
      (let ((result (append2 (car lists) (cadr lists)))
            (rest (cddr lists)))
        (loop
          (when (null rest) (return result))
          (setq result (append2 result (car rest)))
          (setq rest (cdr rest)))))))

(defun nconc2 (list1 list2)
  "Destructively append LIST2 to the end of LIST1."
  (if (null list1)
      list2
      (let ((tail (last list1)))
        (set-cdr tail list2)
        list1)))

(defun nconc (&rest lists)
  "Destructively concatenate any number of lists."
  (if (null lists) nil
    (let ((result (car lists))
          (rest (cdr lists)))
      (loop
        (when (null rest) (return result))
        (setq result (nconc2 result (car rest)))
        (setq rest (cdr rest))))))

(defun copy-list (list)
  "Return a shallow copy of LIST."
  (if (null list)
      nil
      (let ((result (cons (car list) nil))
            (tail nil)
            (cur (cdr list)))
        (setq tail result)
        (loop
          ;; A dotted list keeps its final atom (upstream COPY-LIST.2/.3).
          (when (atom cur)
            (when cur (set-cdr tail cur))
            (return result))
          (let ((new-cell (cons (car cur) nil)))
            (set-cdr tail new-cell)
            (setq tail new-cell)
            (setq cur (cdr cur)))))))

;;; ============================================================
;;; Search and Membership
;;; ============================================================

;; What the compiler makes of MEMBER and ASSOC with no keyword, or :TEST alone
;; (%LIST-SEARCH-REWRITE): no &REST list, no keywords parsed.  TEST NIL is EQL.
(defun %member-eql (item list)
  (%check-list list)
  (let ((cur list))
    (if (or (fixnump item) (symbolp item) (characterp item))
        (loop (when (null cur) (return nil))
          (when (eq item (car cur)) (return cur))
          (setq cur (cdr cur)))
        (loop (when (null cur) (return nil))
          (when (eql item (car cur)) (return cur))
          (setq cur (cdr cur))))))
(defun %assoc-bad-pair (pair)
  (error 'type-error :datum pair :expected-type 'list))
(defun %assoc-eql (key alist)
  (let ((cur alist))
    (loop (when (null cur) (return nil))
      (let ((pair (car cur)))
        (cond ((null pair) nil)
              ((not (consp pair)) (%assoc-bad-pair pair))
              ((eql key (car pair)) (return pair))))
      (setq cur (cdr cur)))))
;; CHAR= as TEST: two characters here, anything else its own to refuse (the image's inline
;; CHAR= takes a code for a character).
(declaim (inline %char-test))
(defun %char-test (test a b)
  (if (and (characterp a) (characterp b)) (eq a b) (funcall test a b)))
;; The usual tests have a loop each that calls them directly: through the function object, a
;; test like CHAR= (a lambda list with &REST) was 30 ns an element.
;; Function objects only: these run before there is a symbol table for a quoted name to be in, and
;; the compiler makes :TEST 'EQUAL #'EQUAL.
(defun %member-test (item list test)
  (macrolet ((walk (&rest call)
               `(loop (when (null cur) (return nil))
                  (when (,@call item (car cur)) (return cur))
                  (setq cur (cdr cur)))))
    (let ((cur (%check-list list)))
      (cond
        ((or (null test) (eq test (function eql))) (%member-eql item list))
        ((eq test (function equal)) (walk equal))
        ((eq test (function eq)) (walk eq))
        ((eq test (function string=)) (walk string=))
        ((eq test (function char=)) (walk %char-test test))
        (t (walk funcall test))))))
(defun %assoc-test (key alist test)
  (macrolet ((walk (&rest call)
               `(loop (when (null cur) (return nil))
                  (let ((pair (car cur)))
                    (cond ((null pair) nil)
                          ((not (consp pair)) (%assoc-bad-pair pair))
                          ((,@call key (car pair)) (return pair))))
                  (setq cur (cdr cur)))))
    (let ((cur alist))
      (cond
        ((or (null test) (eq test (function eql))) (%assoc-eql key alist))
        ((eq test (function equal)) (walk equal))
        ((eq test (function eq)) (walk eq))
        ((eq test (function string=)) (walk string=))
        ((eq test (function char=)) (walk %char-test test))
        (t (walk funcall test))))))

(defun member (item list &rest options)
  "Return the tail of LIST starting from the first element EQL to ITEM.
   Signals TYPE-ERROR if LIST is not a list.
   Honors ANSI &key TEST/TEST-NOT/KEY.
   Per CLHS 3.4.1.4.1, leftmost keyword wins on duplicates."
  (%check-list list)
  (when (and (not (null list)) (not (consp list)))
    (%signal-type-error list 'list))
  (%subst-check-kwargs options)
  (let ((test nil) (test-not nil) (key nil)
        (test-set nil) (tn-set nil) (key-set nil)
        (a options))
    (loop (when (null a) (return))
      (cond ((eq (car a) :test)
             (unless test-set (setq test (cadr a)) (setq test-set t))
             (setq a (cddr a)))
            ((eq (car a) :test-not)
             (unless tn-set (setq test-not (cadr a)) (setq tn-set t))
             (setq a (cddr a)))
            ((eq (car a) :key)
             (unless key-set (setq key (cadr a)) (setq key-set t))
             (setq a (cddr a)))
            (t (setq a (cdr a)))))
    (let ((cur list))
      (loop
        (when (null cur) (return nil))
        (let* ((v (if key (funcall key (car cur)) (car cur)))
               (matched
                (cond
                  (test (funcall test item v))
                  (test-not (not (funcall test-not item v)))
                  (t (eql item v)))))
          (when matched (return cur)))
        (setq cur (cdr cur))))))

(defun member-string (item list)
  "Return the tail of LIST starting from the first element STRING-EQUAL to ITEM."
  (let ((cur list))
    (loop
      (when (null cur) (return nil))
      (when (string-equal (car cur) item) (return cur))
      (setq cur (cdr cur)))))

(defun assoc (key alist &rest options)
  "Find the first pair in ALIST whose car matches KEY. Honors :TEST,
   :TEST-NOT, :KEY. Default test is inline `eql`.
   Per CLHS 3.4.1.4.1, leftmost keyword wins on duplicates."
  (%subst-check-kwargs options)
  (let ((test nil) (test-not nil) (key-fn nil)
        (test-set nil) (tn-set nil) (key-set nil)
        (a options))
    (loop (when (null a) (return))
      (cond ((eq (car a) :test)
             (unless test-set (setq test (cadr a)) (setq test-set t))
             (setq a (cddr a)))
            ((eq (car a) :key)
             (unless key-set (setq key-fn (cadr a)) (setq key-set t))
             (setq a (cddr a)))
            ((eq (car a) :test-not)
             (unless tn-set (setq test-not (cadr a)) (setq tn-set t))
             (setq a (cddr a)))
            (t (setq a (cdr a)))))
    (when (and test-not (not test))
      (let ((f test-not))
        (setq test (lambda (x y) (not (funcall f x y))))))
    (let ((cur alist))
      (loop
        (when (null cur) (return nil))
        (let ((pair (car cur)))
          (cond ((null pair) nil)        ; skip NIL alist entries (SBCL-compat)
                ((not (consp pair)) (error 'type-error :datum pair :expected-type 'list))
                (t (let ((c (if key-fn (funcall key-fn (car pair)) (car pair))))
                     (when (if test (funcall test key c) (eql key c))
                       (return pair))))))
        (setq cur (cdr cur))))))

(defun assoc-string (key alist)
  "Find the first pair in ALIST whose car is STRING-EQUAL to KEY."
  (let ((cur alist))
    (loop
      (when (null cur) (return nil))
      (let ((pair (car cur)))
        (when (consp pair)
          (when (string-equal (car pair) key) (return pair)))
        (setq cur (cdr cur))))))

(defun find-in-list (item list)
  "Find ITEM in LIST using EQL."
  (let ((cur list))
    (loop
      (when (null cur) (return nil))
      (when (eql (car cur) item) (return (car cur)))
      (setq cur (cdr cur)))))

(defun position-in-list (item list)
  "Return the index of ITEM in LIST (EQL test), or nil."
  (let ((cur list)
        (idx 0))
    (loop
      (when (null cur) (return nil))
      (when (eql (car cur) item) (return idx))
      (setq idx (+ idx 1))
      (setq cur (cdr cur)))))

;;; ============================================================
;;; Higher-Order Functions
;;; ============================================================

(defun mapcar1 (fn list)
  "Apply FN to each element of LIST, collecting results."
  (let ((result nil)
        (cur list))
    (loop
      (when (null cur) (return (nreverse result)))
      (setq result (cons (funcall fn (car cur)) result))
      (setq cur (cdr cur)))))

(defun mapcar (fn list &rest more-lists)
  "Apply FN to each element of LIST (and MORE-LISTS if provided).
   Fast paths for 1/2/3 lists avoid apply-of-rest fragility."
  (%check-list list) (%check-lists more-lists)
  (cond
    ((null more-lists) (mapcar1 fn list))
    ((null (cdr more-lists))
     (let ((c1 list) (c2 (car more-lists)) (result nil))
       (loop
         (when (or (null c1) (null c2)) (return (nreverse result)))
         (setq result (cons (funcall fn (car c1) (car c2)) result))
         (setq c1 (cdr c1)) (setq c2 (cdr c2)))))
    ((null (cddr more-lists))
     (let ((c1 list) (c2 (car more-lists)) (c3 (cadr more-lists)) (result nil))
       (loop
         (when (or (null c1) (null c2) (null c3)) (return (nreverse result)))
         (setq result (cons (funcall fn (car c1) (car c2) (car c3)) result))
         (setq c1 (cdr c1)) (setq c2 (cdr c2)) (setq c3 (cdr c3)))))
    (t (let ((result nil)
             (lists (cons list more-lists)))
         (loop
           (when (some #'null lists) (return (nreverse result)))
           (setq result (cons (apply fn (mapcar1 #'car lists)) result))
           (setq lists (mapcar1 #'cdr lists)))))))

;;; ============================================================
;;; Length and Counting
;;; ============================================================

(defun list-length (list)
  "Return the length of LIST, or NIL for circular lists.
   Uses tortoise-and-hare cycle detection.
   Signals a type-error if LIST is not a proper list (i.e., dotted or
   non-list).  Per ANSI CLHS list-length:
     - proper list → length
     - circular     → NIL
     - improper     → type-error"
  (when (and list (not (consp list)))
    (%signal-type-error list 'list))
  (let ((n 0)
        (fast list)
        (slow list))
    (loop
      ;; Fast pointer moves 2 steps; bail with type-error on dotted tail.
      (when (null fast) (return n))
      ;; %UCDR: FAST has just been seen to be a cons, and SLOW walks where it has been
      (when (not (consp fast)) (%signal-type-error fast 'list))
      (setq fast (%ucdr fast))
      (when (null fast) (return (+ n 1)))
      (when (not (consp fast)) (%signal-type-error fast 'list))
      (setq fast (%ucdr fast))
      (setq n (+ n 2))
      ;; Slow pointer moves 1 step
      (setq slow (%ucdr slow))
      ;; If they meet, it's circular
      (when (eq fast slow) (return nil)))))

;;; ARRAYP AND THE MARKED VECTORS.  A struct, CLOS instance, class, class
;;; proxy, generic function, method combination, complex number and condition
;;; are all #x32 vectors underneath with a marker symbol in a fixed slot.  CLHS
;;; 4.2.2 makes ARRAY disjoint from every one of those types, so the compiled
;;; ARRAYP (COMPILE-ARRAYP) asks %MARKED-VECTOR-P of every #x32 vector it
;;; accepts.  %RAW-ARRAYP is the old answer, for runtime code that walks these
;;; objects as the vectors they are.
(defun %marked-vector-p (v)
  "True iff V, a non-cons, is one of the runtime's marked #x32 objects."
  (and (eq (obj-subtag v) #x32)
       (let ((n (%prim-array-length v)))
         (and (> n 0)
              (let ((s (%word-aref v 0)))
                (or (and (= n 3) (eq (%word-aref v 2) '%condition-marker))
                    (and s (not (fixnump s)) (not (consp s)) (symbolp s)
                         (or (eq s '%clos-instance) (eq s '%struct-instance)
                             (eq s '%complex-marker) (eq s '%clos-class)
                             (eq s '%class-proxy) (eq s '%generic-function)
                             (eq s '%method-combination)
                             (eq s '%method-combination-long)))))))))

(defun %raw-arrayp (x)
  "ARRAYP as it was before marked objects were excluded: any vector shape."
  (if (consp x) nil (%prim-arrayp x)))

(defun length (seq)
  "Return the length of SEQ (list or array).  A native MDA #x34 answers its
   fill pointer if it has one, else the product of its dimensions."
  (cond
    ((null seq) 0)
    ;; A simple string or a byte vector: the header count, before the
    ;; MDA and not-a-sequence tests (76 ns -> a load).
    ((%prim-simple-string-p seq) (array-length seq))
    ((%prim-u8-vector-p seq) (array-length seq))
    ;; A simple vector that is not a struct / instance / condition / complex
    ;; underneath (those are not sequences): its header count.  It went
    ;; through SYMBOLP, CHARACTERP, NUMBERP and FUNCTIONP first.
    ;; (Its first element settles nearly all: a marked object's is a symbol, or it has three slots.)
    ((%prim-simple-vector-p seq)
     (let ((n (%prim-array-length seq)))
       (if (and (not (eq n 3))
                (or (eq n 0) (fixnump (%word-aref seq 0)) (consp (%word-aref seq 0))))
           n
           (if (%marked-vector-p seq) (%signal-type-error seq 'sequence) n))))
    ;; ... and a packed single-float (#x12), (unsigned-byte 32) (#x17), narrow-string (#x13) or 32-bit string (#x15)
    ;; vector: its header count too.  They fell to the not-a-sequence tests at the bottom -- FUNCTIONP
    ;; among them -- on every LENGTH of a float tensor's data (REPLACE asks it of every row mill copies).
    ((and (eql (%lowtag seq) 9) (not (eq seq t))
          (let ((st (obj-subtag seq))) (or (eq st #x12) (eq st #x17) (eq st #x13) (eq st #x15))))
     (array-length seq))
    ;; a package / stream / hash table is a cons underneath, not a sequence
    ((%tagged-object-p seq) (%signal-type-error seq 'sequence))
    ((consp seq) (list-length seq))
    ;; Native MDA (subtag #x34) — fp first, else walk dims.  Cannot use
    ;; (array-length (%mda-data seq)) — for displaced MDAs, data slot
    ;; holds the displaced-to target which may be larger.
    ((%mda-p seq)
     (let ((fp (%mda-fp seq)))
       (cond
         (fp fp)
         (t (let ((dims (%mda-dims seq)) (total 1))
              (loop (when (null dims) (return total))
                (setq total (* total (car dims)))
                (setq dims (cdr dims))))))))
    ;; Not a sequence: TYPE-ERROR (CLHS).  ARRAY-LENGTH of any other object
    ;; read its header count -- (length :foo) answered 1.
    ((or (symbolp seq) (characterp seq) (numberp seq) (functionp seq))
     (%signal-type-error seq 'sequence))
    ;; a struct / instance / condition is a vector only underneath
    ((%marked-vector-p seq) (%signal-type-error seq 'sequence))
    (t (array-length seq))))

;;; ============================================================
;;; Array Utilities
;;; ============================================================

;;; ------------------------------------------------------------------
;;; Bulk element copy — the slot-to-slot fast path.
;;;
;;; The sequence copiers (set-subseq, replace, copy-seq, subseq,
;;; concatenate) were all written as per-element loops over the PUBLIC
;;; accessors, e.g. `(setf (elt dst i) (elt src i))'.  On a string that is
;;; brutal: `elt' is a full generic dispatch, and because public string
;;; access is CL-conformant it lifts each stored CHAR CODE into a
;;; CHARACTER via code-char, only for the setter to drive it straight back
;;; down to a code.  Two dispatched calls plus a pointless code→char→code
;;; round trip, per character.
;;;
;;; Measured on x64 before this existed (2000 iterations x 4096 chars,
;;; externally wall-clock timed because GET-INTERNAL-REAL-TIME is a call
;;; counter, not a clock — see the timer task):
;;;   set-subseq 1003 ms   concatenate 895 ms   copy-seq 503 ms
;;;   replace/subseq 397 ms          SBCL: all at memcpy speed, ~0 ms
;;; i.e. ~122 ns PER CHARACTER for set-subseq.
;;;
;;; Strings store char CODES in ordinary word slots, so a string→string
;;; copy is just slot→slot: the entire code→char→code round trip is
;;; provably redundant.  %BULK-COPY does the loop over %word-aref /
;;; %word-aset, which are inline intrinsics (obj-ref / obj-set) rather
;;; than calls, and hoists every type test OUT of the loop.
(defun %bulk-copy-ok-p (dst src)
  "True when DST and SRC are both plain word-slot arrays holding the SAME
   element representation, so raw slot-to-slot copying is exact.

   Deliberately conservative — every rejected case falls back to the
   generic element loop, which is slow but correct:
     • conses are lists, not word-slot arrays;
     • %mda-p objects keep their elements in a separate %mda-data store;
     • subtag #x11 is a byte-packed u8 vector, which needs %u8-ref /
       %u8-set — %word-aref would read a whole word across 8 elements;
     • a string slot holds a char CODE while a general-vector slot holds a
       TAGGED value, so copying words between the two kinds would store
       codes where characters belong.  Require the kinds to match.
   Note this makes no assumption about WHICH subtag strings use — if
   strings ever become byte-packed (the base-string task), the #x11 test
   rejects them here and correctness is preserved without a change."
  (and (not (consp dst)) (not (consp src))
       (not (%mda-p dst)) (not (%mda-p src))
       (not (eq (obj-subtag dst) #x11))
       (not (eq (obj-subtag src) #x11))
       (not (eq (obj-subtag dst) #x12))
       (not (eq (obj-subtag src) #x12))
       ;; packed (unsigned-byte 32) vectors (#x17): 4-byte lanes, not words
       (not (eq (obj-subtag dst) #x17))
       (not (eq (obj-subtag src) #x17))
       ;; packed double vectors (#x18): raw IEEE bits, not Lisp words
       (not (eq (obj-subtag dst) #x18))
       (not (eq (obj-subtag src) #x18))
       ;; narrow strings (#x13) are byte-packed too
       (not (eq (obj-subtag dst) #x13))
       (not (eq (obj-subtag src) #x13))
       ;; ...and 32-bit strings (#x15) a u32 per character
       (not (eq (obj-subtag dst) #x15))
       (not (eq (obj-subtag src) #x15))
       (if (%prim-stringp dst)
           (%prim-stringp src)
           (not (%prim-stringp src)))))

;;; PACKED (UNSIGNED-BYTE 32) VECTORS (compiler.lisp +SUBTAG-U32-VECTOR+, #x17): 4 bytes an
;;; element.  %U32-VECTORS-P says whether this build makes them -- its collectors size #x17
;;; -- and the builds that do override it to T (build-generic-cli, the Pi board).
(declaim (overridable %u32-vectors-p))
(defun %u32-vectors-p () nil)

;;; PACKED DOUBLE-FLOAT VECTORS (compiler.lisp +SUBTAG-F64-VECTOR+, #x18): one raw IEEE754
;;; binary64 per element at 16 + 8I, no pointers -- sized as a word vector, a LEAF to every
;;; collector.  %F64-VECTORS-P says whether this build makes them: its collectors know #x18
;;; and its translators have :FPD-LANE-LOAD / -STORE (x64, aarch64).  Those builds override
;;; it to T (build-generic-cli, build-aarch64-cli).
(declaim (overridable %f64-vectors-p))
(defun %f64-vectors-p () nil)

;;; NARROW STRINGS (compiler.lisp +SUBTAG-BASE-STRING+, #x13): a byte per
;;; character.  %NARROW-STRINGS-P says whether this build makes them; the
;;; collectors of the 64-bit targets size #x13 as bytes, and those builds
;;; override it to T (last definition wins).  Everything READS both kinds
;;; regardless.
(declaim (overridable %narrow-strings-p))
(defun %narrow-strings-p () nil)
;; ... and whether its fresh mutable strings are 32-bit (#x15): with narrow
;; strings, unless a build says no (the 68k: compiler.lisp *STRING32-P*).
(declaim (overridable %string32-strings-p))
(defun %string32-strings-p () (%narrow-strings-p))
;; ... and whether EVERY fresh string is narrow (compiler.lisp *BASE-STRINGS-ONLY*):
;; the Mac's, whose text is 8-bit.
(declaim (overridable %base-strings-only-p))
(defun %base-strings-only-p () nil)

;; What the image's own compiler emits whether or not its JIT has started (the JIT's
;; co-init sets compiler.lisp *TLS-WINDOW* / *HC-FAULT-FIXUP*, which an image that never
;; starts it does not see): the thread-local width bit, and HANDLER-CASE's fault fix-up
;; call.  On on every x64 image (build-generic-cli, build-cl-repl-common), so one x64
;; pea layer is for all of them.
(declaim (overridable %image-tls-width-p))
(defun %image-tls-width-p () nil)
(declaim (overridable %image-hc-fault-fixup-p))
(defun %image-hc-fault-fixup-p () nil)

(defun %base-string-set (s i code)
  "Store character CODE at I of narrow string S: a code that does not fit a
   byte is refused, never truncated (as %ASET-SLOW's narrow arm)."
  (if (and (fixnump code) (>= code 0) (< code 256))
      (%u8-set s i code)
      (error "~S cannot be stored in a narrow (base) string" code)))

(defun %array-size-limit ()
  "One past the largest count a variable-size allocation takes, and so one past the
   largest array dimension and total size: the header's count field, 2^56 on a
   64-bit word and 2^24 on a 32-bit one (compiler.lisp, ALLOCATION COUNTS)."
  (if (> +fixnum-bits+ 32) (ash 1 56) (ash 1 24)))

(defun %alloc-count-check (n)
  "The slow side of every variable-size allocation's count check (compiler.lisp,
   ALLOCATION COUNTS): N failed the one-TEST fast check.  N itself when it is still
   a count the allocators take -- a fixnum 0 <= N < 2^56 on a 64-bit word (the
   header's count field), which is past the fast check's 2^30 -- else a TYPE-ERROR
   whose datum is N.  Returns 0, an empty allocation, if the error returns."
  (let ((lim (%array-size-limit)))
    (if (and (fixnump n) (>= n 0) (< n lim))
        n
        (progn
          (error 'type-error :datum n :expected-type (list 'integer 0 (- lim 1)))
          0))))

(defun %make-base-string (n)
  "A fresh narrow string of N zero bytes: a byte vector whose header's subtag
   is rewritten #x11 -> #x13.  Nothing allocates between the two, so no
   collection sees the byte vector it briefly was.  Not by address on a 32-bit
   word: arithmetic on one at or above 2^29 leaves the inline path for the generic
   function, whose GC check then collects -- S was often the very allocation that
   crossed the limit -- and the header written was the old copy's: one string a
   collection stayed a byte vector on hosted i386.  There the header is the word
   before the bytes, and its low byte is stored by index."
  (let ((s (%alloc-u8 n)))
    (if (> +fixnum-bits+ 32)
        (let ((raw (- (%val->word s) +tag-object+)))
          (setf (mem-ref raw :u32) (logior (ash n 8) #x13)))
        (%u8-set-unchecked s (if (eql +target-big-endian+ 1) -1 -4) #x13))
    s))

(defun %narrow-copy (s)
  "S as a narrow string, when this build has them, S is a plain wide string
   (#x31) and every code fits a byte: a copy at an eighth of the size.  Else S
   itself.  For strings CL leaves immutable or that are internal -- symbol and
   package names, the JIT's name keys -- never a caller's mutable string."
  (if (and (%narrow-strings-p) (not (consp s))
           (or (%prim-simple-string-p s) (%prim-string32-p s)))
      (let ((n (array-length s)) (i 0) (ok t))
        (loop
          (when (or (not ok) (>= i n)) (return nil))
          (let ((c (%prim-aref s i)))
            (unless (and (fixnump c) (< c 256)) (setq ok nil)))
          (setq i (+ i 1)))
        (if ok
            (let ((b (%make-base-string n)) (j 0))
              (loop
                (when (>= j n) (return b))
                (%u8-set b j (%prim-aref s j))
                (setq j (+ j 1))))
            s))
      s))

(defun %c32-aref (s i)
  "%PRIM-AREF's 32-bit string arm, out of line (compiler.lisp COMPILE-PRIM-AREF)."
  (%c32-ref s i))

(defun %c32-aset (s i code)
  "%PRIM-ASET's 32-bit string arm: store CODE (a character is lowered to its code)."
  (%c32-set s i (if (fixnump code) code (char-code code))))

(declaim (overridable %make-u32-vector))   ; riscv64: a byte vector's data starts at 8, a lane at 16
(defun %make-u32-vector (n)
  "A fresh packed (unsigned-byte 32) vector (#x17) of N elements, all 0: a byte vector of
   4N whose header is rewritten to (N << 8) | #x17, as %MAKE-STRING32 does for #x15.  What
   MAKE-ARRAY makes for a simple vector of an element type that upgrades to
   (UNSIGNED-BYTE 32), in a build that makes them (%U32-VECTORS-P).  Nothing
   allocates in between."
  (let* ((s (%alloc-u8 (* 4 n)))
         (raw (- (%val->word s) +tag-object+)))
    (setf (mem-ref raw :u32) (logand (logior (ash n 8) #x17) #xFFFFFFFF))
    (setf (mem-ref (+ raw 4) :u32) (ash n -24))
    s))

;;; ---- Packed double-float vectors (#x18) ----
;;; The compiled accessors are %F64-LOAD / %F64-STORE (compiler.lisp COMPILE-F64-LOAD):
;;; one lane load or store and a box or unbox, no Lisp call.  The -RT pair below is the
;;; same lane through :U32 halves -- the interpreter's reference arm for the lane opcodes,
;;; and what a build without them compiles %F64-LOAD to.  Little-endian lanes: only the
;;; 64-bit little-endian targets (x64, aarch64) turn packing on.

(declaim (overridable %make-f64-vector))   ; riscv64: a byte vector's data starts at 8, a lane at 16
(defun %make-f64-vector (n)
  "A fresh packed double-float vector (#x18) of N elements, all +0.0d0: a byte vector of
   8N (zero-filled) whose header is rewritten to (N << 8) | #x18, as %MAKE-U32-VECTOR does
   for #x17.  Same size either way (16 + 8N), and nothing allocates in between."
  (let* ((s (%alloc-u8 (* 8 n)))
         (raw (- (%val->word s) +tag-object+)))
    (setf (mem-ref raw :u32) (logand (logior (ash n 8) #x18) #xFFFFFFFF))
    (setf (mem-ref (+ raw 4) :u32) (ash n -24))
    s))

(defun %f64-boxed-double-p (x)
  "X is a boxed DOUBLE-FLOAT (#x60; LONG-FLOAT #x66 is the same IEEE double): what a
   packed double vector may hold.  Checked without CL-TYPES (prelude is first)."
  (and (eql (%lowtag x) +tag-object+) (not (eq x t))
       (let ((st (obj-subtag x))) (or (eq st #x60) (eq st #x66)))))

(defun %f64-lane-check (a i)
  (unless (and (fixnump i) (>= i 0) (< i (%prim-array-length a)))
    (%aref-index-error a i)))

(defun %f64-aref-rt (a i)
  "Lane I of packed double vector A as a fresh double, through :U32 halves.  Nothing
   allocates between the address and the two loads."
  (%f64-lane-check a i)
  (let* ((raw (+ (- (%val->word a) +tag-object+) 16 (* 8 i)))
         (lo (mem-ref raw :u32))
         (hi (mem-ref (+ raw 4) :u32)))
    (%float-set-bits (%make-float2) hi lo)))

(defun %f64-aset-rt (a i x)
  "Store the boxed float X's IEEE double bits into lane I of A (no type check: the
   callers' job).  The halves are read before the address is computed."
  (%f64-lane-check a i)
  (let ((hi (%float-hi32 x)) (lo (%float-lo32 x)))
    (let ((raw (+ (- (%val->word a) +tag-object+) 16 (* 8 i))))
      (setf (mem-ref raw :u32) lo)
      (setf (mem-ref (+ raw 4) :u32) hi)))
  x)

(defun %f64-aref (a i)
  "%PRIM-AREF's / AREF's packed double arm, out of line: the lane, boxed."
  (%f64-load a i))

(defun %f64-aset (a i x)
  "%PRIM-ASET's / ASET's packed double arm: store X, which must be a DOUBLE-FLOAT (as
   SBCL: a single-float or an integer is a TYPE-ERROR, not converted).  Returns X."
  (if (%f64-boxed-double-p x)
      (progn (%f64-store a i x) x)
      (error 'type-error :datum x :expected-type 'double-float)))

(defun %f64-bare-p (x)
  "True for a plain packed double-float vector (subtag #x18): no header, no wrapper."
  (and x (not (consp x)) (not (%mda-p x)) (eq (obj-subtag x) #x18)))

(defun %bulk-copy-f64-ok-p (dst src)
  "Both plain packed double vectors: copy 8-byte lanes as raw bits (%BULK-COPY-OK-P
   excludes #x18 -- its slots are not Lisp words, and a word move's per-element
   shared-store guard would read IEEE bits as pointers)."
  (and (%f64-bare-p dst) (%f64-bare-p src)))

(defun %f64-copy-lane (dst di src si)
  (let* ((s (+ (- (%val->word src) +tag-object+) 16 (* 8 si)))
         (lo (mem-ref s :u32)) (hi (mem-ref (+ s 4) :u32))
         (d (+ (- (%val->word dst) +tag-object+) 16 (* 8 di))))
    (setf (mem-ref d :u32) lo)
    (setf (mem-ref (+ d 4) :u32) hi)))

(declaim (overridable %bulk-copy-f64))
(defun %bulk-copy-f64 (dst dstart src sstart n)
  "Lane copy SRC[sstart...] -> DST[dstart...], memmove semantics like %BULK-COPY-U32.  A
   lane at a time (as two :U32 halves, never a raw word in a Lisp register); the aarch64
   and x64 images replace this with one BULK-MOVE of 8N bytes."
  (declare (type fixnum dstart sstart n))
  (if (and (eq dst src) (> dstart sstart))
      (let ((i (- n 1)))
        (declare (type fixnum i))
        (loop (when (< i 0) (return dst))
          (%f64-copy-lane dst (+ dstart i) src (+ sstart i))
          (setq i (- i 1))))
      (let ((i 0))
        (declare (type fixnum i))
        (loop (when (>= i n) (return dst))
          (%f64-copy-lane dst (+ dstart i) src (+ sstart i))
          (setq i (+ i 1))))))

(declaim (overridable %fill-f64))
(defun %fill-f64 (seq start end item)
  "SEQ[START..END) := ITEM, a boxed double, SEQ a plain packed double vector, END within
   it.  The first lane, then copies of it; the aarch64 and x64 images replace the copies
   with doubling BULK-MOVEs (native-bulk-u32.lisp)."
  (when (< start end)
    (%f64-aset-rt seq start item)
    (let ((i (+ start 1)))
      (loop (when (>= i end) (return nil))
        (%f64-copy-lane seq i seq start)
        (setq i (+ i 1)))))
  seq)

(defun %u32-fixnum-p (x)
  "Is X a fixnum and an (unsigned-byte 32)?  By shifts: on a 32-bit image 4294967295 is a bignum,
   and comparing with it was 2 us on a G4, half of a FILL of one pixel."
  (and (fixnump x) (>= x 0) (eql 0 (ash (ash x -16) -16))))

(defun %u32-aset (v i x)
  "%PRIM-ASET's packed (unsigned-byte 32) arm: store X, which must be such an integer."
  (if (%u32-fixnum-p x)
      (%c32-set v i x)
      (error 'type-error :datum x :expected-type '(unsigned-byte 32))))

(defun %make-string32 (n)
  "A fresh 32-bit string (#x15) of N characters, all code 0: a byte vector of 4N
   whose header is rewritten to (N << 8) | #x15 -- both halves, since the byte
   count's header can reach past 32 bits where the character count's does not.
   What %MAKE-STRING-ARRAY makes in a narrow-strings build (compiler.lisp
   COMPILE-MAKE-STRING-ARRAY).  Nothing allocates in between."
  (let* ((s (%alloc-u8 (* 4 n)))
         (raw (- (%val->word s) +tag-object+)))
    (setf (mem-ref raw :u32) (logand (logior (ash n 8) #x15) #xFFFFFFFF))
    (setf (mem-ref (+ raw 4) :u32) (ash n -24))
    s))

(defun %fresh-string (s)
  "A fresh copy of the pooled string literal S, what an AOT literal evaluates to
   in a *NARROW-LITERALS-P* build (compiler.lisp): narrow when S is."
  (if (%prim-base-string-p s)
      (let* ((n (array-length s)) (b (%make-base-string n)) (j 0))
        (loop
          (when (>= j n) (return b))
          (%u8-set b j (%u8-ref s j))
          (setq j (+ j 1))))
      (copy-seq s)))

(defun %u8-bare-p (x)
  "True for a plain byte-packed (subtag #x11) u8 vector: not a cons and no
   %mda-p header."
  (and x (not (consp x)) (not (%mda-p x)) (eq (obj-subtag x) #x11)))

(defun %bulk-copy-u8-ok-p (dst src)
  "Both plain u8 vectors: copy bytes with %u8-ref / %u8-set (the word
   copier's #x11 exclusion, done right instead of falling to the generic
   element loop — a bordered 320x180 frame copy took 16 ms that way)."
  (and (%u8-bare-p dst) (%u8-bare-p src)))

(declaim (overridable %bulk-copy-u8))
(defun %bulk-copy-u8 (dst dstart src sstart n)
  "Byte copy SRC[sstart…] → DST[dstart…], memmove semantics like %bulk-copy:
   a same-object copy that moves UP runs from the top.  A byte at a time; the
   aarch64, x64 and ppc32 images replace this with one BULK-MOVE (native-bulk.lisp).
   It used to go eight bytes a step through :u64 MEM-REF, which a 32-bit
   target splits wrongly -- i386 corrupted every byte REPLACE of 8 or more."
  (declare (type fixnum dstart sstart n))
  (if (and (eq dst src) (> dstart sstart))
      (let ((i (- n 1)))
        (declare (type fixnum i))
        (loop
          (when (< i 0) (return dst))
          (%u8-set dst (+ dstart i) (%u8-ref src (+ sstart i)))
          (setq i (- i 1))))
      (let ((i 0))
        (declare (type fixnum i))
        (loop
          (when (>= i n) (return dst))
          (%u8-set dst (+ dstart i) (%u8-ref src (+ sstart i)))
          (setq i (+ i 1))))))

(declaim (overridable %bulk-copy))
(defun %bulk-copy (dst dstart src sstart n)
  "Copy N elements SRC[sstart…] → DST[dstart…] by raw word slots.
   Caller must have checked %bulk-copy-ok-p and the bounds.

   memmove semantics, not memcpy: when the two are the SAME object and
   the destination starts after the source, a forward loop would overwrite
   source elements before reading them, so copy descending in that case.
   CLHS requires this — REPLACE on one sequence with overlapping ranges
   must behave as if it copied through a temporary."
  (if (and (eq dst src) (> dstart sstart))
      (let ((i (- n 1)))
        (loop
          (when (< i 0) (return dst))
          (%word-aset dst (+ dstart i) (%word-aref src (+ sstart i)))
          (setq i (- i 1))))
      (let ((i 0))
        (loop
          (when (>= i n) (return dst))
          (%word-aset dst (+ dstart i) (%word-aref src (+ sstart i)))
          (setq i (+ i 1))))))

(declaim (overridable %fill-u8))
(defun %fill-u8 (seq start end item)
  "SEQ[START..END) := the low byte of ITEM, SEQ a plain u8 vector, END within it.
   A byte at a time; the aarch64, x64 and ppc32 images replace this with one BULK-FILL
   (native-bulk.lisp).  (The zero fill's eight-bytes-a-step :u64 path is gone
   with it: a 32-bit target splits that store wrongly.)"
  (let ((i start))
    (loop (when (>= i end) (return seq))
      (%u8-set seq i item)
      (setq i (+ i 1)))))

(defun %u32-bare-p (x)
  "True for a plain packed (unsigned-byte 32) vector (subtag #x17): no header, no wrapper."
  (and x (not (consp x)) (not (%mda-p x)) (eq (obj-subtag x) #x17)))

(defun %f32-bare-p (x)
  "True for a plain packed SINGLE-FLOAT vector (subtag #x12): no header, no wrapper.  Copy its lanes with
   %BULK-COPY-F32."
  (and x (not (consp x)) (not (%mda-p x)) (eq (obj-subtag x) #x12)))

(defun %bulk-copy-u32-ok-p (dst src)
  "Both plain packed u32 vectors: copy 4-byte lanes (%BULK-COPY-OK-P excludes #x17 -- its
   slots are not words)."
  (and (%u32-bare-p dst) (%u32-bare-p src)))

(defun %widen-codes (dst di src si end)
  "SRC[SI, END), a narrow string, into the 32-bit string DST from DI: bounds the caller checked."
  (declare (type fixnum di si end) (optimize (speed 3) (safety 0)))
  (loop (when (>= si end) (return nil))
    (%c32-set dst di (%u8-ref src si))
    (setq si (+ si 1))
    (setq di (+ di 1))))

(defun %string-bulk-copy (dst dstart src sstart n)
  "Copy N characters between two plain packed strings and answer T, or answer
   NIL having copied nothing: 32-bit (#x15) or narrow (#x13) into 32-bit, narrow
   into narrow.  Every other pair -- a wide string, a header, a 32-bit source
   whose codes may not fit a byte -- is the caller's.  %BULK-COPY-OK-P answers
   NIL for both kinds (their characters are not words), so in a build that makes
   them every SUBSEQ, REPLACE, COPY-SEQ and CONCATENATE of a string went through
   a generic AREF and ASET per character.  Memmove semantics, as %BULK-COPY-U8.
   Caller must have checked the bounds."
  (declare (type fixnum dstart sstart n))
  (cond ((%prim-string32-p dst)
         (cond ((%prim-string32-p src)
                (if (and (< n 16) (not (eq dst src)))
                    (let ((i 0))
                      (declare (type fixnum i))
                      (loop (when (>= i n) (return nil))
                        (%c32-set dst (+ dstart i) (%c32-ref src (+ sstart i)))
                        (setq i (+ i 1))))
                    (%bulk-copy-u32 dst dstart src sstart n))
                t)
               ((%prim-base-string-p src)
                (%widen-codes dst dstart src sstart (+ sstart n))
                t)
               (t nil)))
        ((and (%prim-base-string-p dst) (%prim-base-string-p src))
         (%bulk-copy-u8 dst dstart src sstart n)
         t)
        (t nil)))

(declaim (overridable %bulk-copy-u32))
(defun %bulk-copy-u32 (dst dstart src sstart n)
  "Lane copy SRC[sstart...] -> DST[dstart...], memmove semantics like %BULK-COPY-U8.  A lane at a
   time; the aarch64, x64 and ppc32 images replace this with one BULK-MOVE of 4N bytes."
  (declare (type fixnum dstart sstart n))
  (if (and (eq dst src) (> dstart sstart))
      (let ((i (- n 1)))
        (declare (type fixnum i))
        (loop (when (< i 0) (return dst))
          (%c32-set dst (+ dstart i) (%c32-ref src (+ sstart i)))
          (setq i (- i 1))))
      (let ((i 0))
        (declare (type fixnum i))
        (loop (when (>= i n) (return dst))
          (%c32-set dst (+ dstart i) (%c32-ref src (+ sstart i)))
          (setq i (+ i 1))))))

(declaim (overridable %bulk-copy-f32))
(defun %bulk-copy-f32 (dst dstart src sstart n)
  "Lane copy between packed SINGLE-FLOAT vectors (#x12), memmove semantics.  Through
   %F32-BITS-REF / -SET, which know each target's layout -- %C32-REF / -SET address the
   x64 one (data at byte 16, a 2I index), so the u32 lane loop wrote garbage into an f32
   vector on i386, arm32, riscv32 and riscv64 (COPY-SEQ.23).  The aarch64 and x64 images
   replace this with one BULK-MOVE (native-bulk-u32.lisp)."
  (declare (type fixnum dstart sstart n))
  (if (and (eq dst src) (> dstart sstart))
      (let ((i (- n 1)))
        (declare (type fixnum i))
        (loop (when (< i 0) (return dst))
          (%f32-bits-set dst (+ dstart i) (%f32-bits-ref src (+ sstart i)))
          (setq i (- i 1))))
      (let ((i 0))
        (declare (type fixnum i))
        (loop (when (>= i n) (return dst))
          (%f32-bits-set dst (+ dstart i) (%f32-bits-ref src (+ sstart i)))
          (setq i (+ i 1))))))

(declaim (overridable %fill-u32))
(defun %fill-u32 (seq start end item)
  "SEQ[START..END) := ITEM (0..2^32-1), SEQ a plain packed u32 vector, END within it.  A lane
   at a time; the aarch64, x64 and ppc32 images replace this with BULK-MOVEs (native-bulk.lisp)."
  (let ((i start))
    (loop (when (>= i end) (return seq))
      (%c32-set seq i item)
      (setq i (+ i 1)))))

(declaim (overridable %fill-words))
(declaim (overridable %fill-f32))
(defun %fill-f32 (seq start end item)
  "Lanes [START, END) of the packed single-float vector SEQ set to ITEM.  A lane at a time; the aarch64 and x64
   images replace this with one store and log2 N doubling moves (native-bulk.lisp)."
  (let ((i start))
    (loop (when (>= i end) (return seq))
      (setf (aref seq i) item)
      (setq i (+ i 1)))))

(defun %fill-words (seq start end item)
  "SEQ[START..END) := ITEM in raw word slots (%BULK-COPY-OK-P SEQ SEQ, END within
   it).  The aarch64, x64 and ppc32 images replace this with one BULK-FILL."
  (let ((i start))
    (loop (when (>= i end) (return seq))
      (%word-aset seq i item)
      (setq i (+ i 1)))))

;;; ============================================================
;;; String Utilities
;;; ============================================================

(defun %flat-string (s)
  "A plain #x31 copy of string S (S may be an MDA string), char codes
   normalised — for raw %PRIM-AREF loops that must not see a header."
  (let* ((len (array-length s)) (flat (%make-string-array len)) (i 0))
    (loop
      (when (>= i len) (return flat))
      (%prim-aset flat i (%ensure-char-code (aref s i)))
      (setq i (+ i 1)))))

;;; ============================================================
;;; Equality
;;; ============================================================

(defun string-equal (a b &rest args)
  "Case-insensitive string compare (ANSI semantics: chars match if
   they would compare CHAR-EQUAL, i.e. case-folded for ASCII letters).
   STRING= is the case-sensitive variant.  Most callers in
   cl-packages.lisp / make-condition initarg matching want this case-
   insensitive form so cross-file keyword identity works.

   Honors :START1/:END1/:START2/:END2 — internal 2-arg callers still
   work (args is NIL, bounds default to full strings)."
  (let* ((s1 0) (e1 nil) (s2 0) (e2 nil) (o args) (allow-other nil))
    ;; Pre-scan for :allow-other-keys — LEFTMOST-wins (CLHS 3.4.1.4): the
    ;; value of the FIRST occurrence governs, so stop at the first one.
    ;; string-equal.error.6 passes ":allow-other-keys nil :allow-other-keys
    ;; t :foo bar" and expects a program-error (leading nil => :foo illegal).
    (let ((scan args))
      (loop (when (or (null scan) (null (cdr scan))) (return))
        (when (eq (car scan) :allow-other-keys)
          (when (cadr scan) (setq allow-other t))
          (return))
        (setq scan (cddr scan))))
    (loop (when (null o) (return))
      (when (null (cdr o))
        (error 'simple-program-error :format-control "odd-length keyword argument list"))
      (let ((k (car o)))
        (cond ((eq k :start1) (setq s1 (cadr o)))
              ((eq k :end1)   (setq e1 (cadr o)))
              ((eq k :start2) (setq s2 (cadr o)))
              ((eq k :end2)   (setq e2 (cadr o)))
              ((eq k :allow-other-keys) nil)
              (allow-other nil)
              (t (error 'simple-program-error :format-control "string-equal: unknown keyword argument"))))
      (setq o (cddr o)))
    ;; CLHS: STRING-EQUAL takes STRING DESIGNATORS, not strings -- a character,
    ;; a symbol (NIL included), or a string.  These used to go straight into
    ;; ARRAY-LENGTH, so (string-equal "0.0.1" nil) faulted instead of returning
    ;; NIL.  Coerce first; STRING is the identity on real strings, so the
    ;; common path is unchanged.
    (let* ((a (string a))
           (b (string b))
           (len-a (array-length a))
           (len-b (array-length b))
           (ee1 (or e1 len-a))
           (ee2 (or e2 len-b))
           (slen1 (- ee1 s1))
           (slen2 (- ee2 s2)))
      (if (= slen1 slen2)
          (let ((i 0)
                (raw (and (%prim-stringp a) (not (%mda-p a))
                          (%prim-stringp b) (not (%mda-p b)))))
            (loop
              (when (= i slen1) (return t))
              ;; AREF on a string now yields a CHARACTER; normalize to a
              ;; raw code for the case-fold + numeric compare.  RAW = both
              ;; are plain #x31 strings, so read the codes straight from the
              ;; slots (no AREF dispatch / code-char boxing / call per char).
              (let ((ca (%ensure-char-code (if raw (%prim-aref a (+ s1 i)) (aref a (+ s1 i)))))
                    (cb (%ensure-char-code (if raw (%prim-aref b (+ s2 i)) (aref b (+ s2 i))))))
                (setq ca (%code-fold ca))
                (setq cb (%code-fold cb))
                (unless (= ca cb) (return nil)))
              (setq i (+ i 1))))
          nil))))

(defun %svref-slow (a i)
  "SVREF of anything but a plain simple vector: the generic AREF -- except a packed
   double-float vector, which is not a SIMPLE-VECTOR and is refused, as SBCL does."
  (if (%f64-bare-p a)
      (error 'type-error :datum a :expected-type 'simple-vector)
      (aref a i)))

(declaim (optimize (safety 0)))     ; the index is below both lengths
(defun %simple-string= (a b)
  "Two plain #x31 strings with the same characters: lengths, then the code
   words.  (STRING= parses keywords and string designators first.)"
  (declare (optimize (speed 3)))      ; locals in registers (%PROMOTE-LOCALS-P)
  (let* ((n (array-length a)) (i n) (stop (logand n 3)))
    (declare (type (unsigned-byte 56) n i stop))
    ;; FROM THE END, four characters an iteration.  Keys that differ mostly differ late -- names numbered at the
    ;; end, paths under one directory -- and an EQUAL table compares a probed key of the same length in full
    ;; before it finds that out: mill's tensor names share their first 46 characters.  A match costs the same.
    (and (= n (array-length b))
         (progn
           (loop
             (when (<= i stop) (return nil))
             (setq i (- i 4))
             (unless (and (eq (%word-aref a (+ i 3)) (%word-aref b (+ i 3)))
                          (eq (%word-aref a (+ i 2)) (%word-aref b (+ i 2)))
                          (eq (%word-aref a (+ i 1)) (%word-aref b (+ i 1)))
                          (eq (%word-aref a i) (%word-aref b i)))
               (return-from %simple-string= nil)))
           (loop
             (when (eq i 0) (return t))
             (setq i (- i 1))
             (unless (eq (%word-aref a i) (%word-aref b i)) (return nil)))))))
(declaim (optimize (safety 1)))

(declaim (optimize (safety 0)))     ; the index is below both lengths
(defun %base-string= (a b)
  "Two plain narrow (#x13, a byte per character) strings with the same characters: lengths, then the bytes.
   Narrow strings are what the reader, FORMAT and symbol names make; they took STRING='s general path -- its
   keyword parse, then a dispatched %PRIM-AREF per character on both sides: 137 ns for two 59-character names,
   where SBCL takes 3, and every EQUAL table keyed by such names (mill's tensor table) paid it per probe."
  (declare (optimize (speed 3)))      ; locals in registers (%PROMOTE-LOCALS-P)
  (let* ((n (array-length a)) (i n) (stop (logand n 3)))
    (declare (type (unsigned-byte 56) n i stop))
    ;; FROM THE END, four characters an iteration.  Keys that differ mostly differ late -- names numbered at the
    ;; end, paths under one directory -- and an EQUAL table compares a probed key of the same length in full
    ;; before it finds that out: mill's tensor names share their first 46 characters.  A match costs the same.
    (and (= n (array-length b))
         (progn
           (loop
             (when (<= i stop) (return nil))
             (setq i (- i 4))
             (unless (and (eq (%u8-ref a (+ i 3)) (%u8-ref b (+ i 3)))
                          (eq (%u8-ref a (+ i 2)) (%u8-ref b (+ i 2)))
                          (eq (%u8-ref a (+ i 1)) (%u8-ref b (+ i 1)))
                          (eq (%u8-ref a i) (%u8-ref b i)))
               (return-from %base-string= nil)))
           (loop
             (when (eq i 0) (return t))
             (setq i (- i 1))
             (unless (eq (%u8-ref a i) (%u8-ref b i)) (return nil)))))))
(declaim (optimize (safety 1)))

(declaim (optimize (safety 0)))     ; the index is below both lengths
(defun %string32= (a b)
  "A plain 32-bit (#x15) string and a plain 32-bit or narrow (#x13) one with the
   same characters: lengths, then the codes, from the end as %SIMPLE-STRING=.
   Where fresh strings are 32-bit, a name just built against a stored one is
   this pair; it took STRING='s general path, 600 ns for 40 characters."
  (declare (optimize (speed 3)))
  (let* ((n (array-length a)) (i n) (stop (logand n 3)))
    (declare (type (unsigned-byte 56) n i stop))
    (and (= n (array-length b))
         (if (%prim-string32-p b)
             (progn
               (loop
                 (when (<= i stop) (return nil))
                 (setq i (- i 4))
                 (unless (and (eq (%c32-ref a (+ i 3)) (%c32-ref b (+ i 3)))
                              (eq (%c32-ref a (+ i 2)) (%c32-ref b (+ i 2)))
                              (eq (%c32-ref a (+ i 1)) (%c32-ref b (+ i 1)))
                              (eq (%c32-ref a i) (%c32-ref b i)))
                   (return-from %string32= nil)))
               (loop
                 (when (eq i 0) (return t))
                 (setq i (- i 1))
                 (unless (eq (%c32-ref a i) (%c32-ref b i)) (return nil))))
             (loop
               (when (eq i 0) (return t))
               (setq i (- i 1))
               (unless (eq (%c32-ref a i) (%u8-ref b i)) (return nil)))))))
(declaim (optimize (safety 1)))

(defun %plain-string-p (x)
  "X is a string of any kind, itself and not an array header over one."
  (or (%prim-base-string-p x) (%prim-string32-p x) (%prim-simple-string-p x)))

(defun equal (a b)
  "Structural equality: EQL for atoms, recursive for conses,
   case-SENSITIVE element-wise for strings.  ANSI: EQUAL on strings
   is case-sensitive; STRING-EQUAL is the case-insensitive variant.
   EQ, then a CONS before anything else: EQL's inline number tests (both operands' subtags) ran
   first at every level, and the CDR was a recursive call -- (:F32 . 64) against an EQUAL
   table's entry took three calls and ~150 instructions.  The CDR is walked in a loop."
  (loop
    (cond
      ((eq a b) (return t))
      ((consp a)
       (if (and (consp b) (equal (car a) (car b)))
           (setq a (cdr a) b (cdr b))
           (return nil)))
      (t
       (return
         (if (eql a b)
             t
             ;; A NUMBER, SYMBOL OR CHARACTER is EQUAL only to what it is EQL to, and EQL just said
             ;; no: NIL here, not after every string predicate and %EQUAL-OTHER's bit-vector and
             ;; pathname tests.
             (if (or (fixnump a) (symbolp a) (characterp a) (numberp a))
                 nil
                 (if (and (%prim-simple-string-p a) (%prim-simple-string-p b))
                     (%simple-string= a b)
                     (cond
                       ((and (%prim-base-string-p a) (%prim-base-string-p b))
                        (%base-string= a b))
                       ((and (%prim-string32-p a) (or (%prim-string32-p b) (%prim-base-string-p b)))
                        (%string32= a b))
                       ((and (%prim-string32-p b) (%prim-base-string-p a))
                        (%string32= b a))
                       ((stringp a)
                        (if (stringp b) (string= a b) nil))
                       (t (%equal-other a b)))))))))))

(defun %equal-other (a b)
  "EQUAL's remaining CLHS cases, off the cons/string fast path: BIT VECTORS
   compare element-wise (respecting fill pointers) -- (equal #*01 (copy-seq
   #*01)) was NIL -- and PATHNAMES compare by namestring."
  (cond
    ((bit-vector-p a)
     (and (bit-vector-p b)
          (let ((n (length a)))
            (and (= n (length b))
                 (let ((i 0) (ok t))
                   (loop
                     (when (or (not ok) (>= i n)) (return ok))
                     (unless (eql (aref a i) (aref b i)) (setq ok nil))
                     (setq i (+ i 1))))))))
    ((pathnamep a)
     (and (pathnamep b) (string= (namestring a) (namestring b))))
    (t nil)))

;;; ============================================================
;;; Sort (insertion sort — simple, O(n²), stable)
;;; ============================================================

(defun sort-list (list pred)
  "Sort LIST using PRED as comparison function. Destructive, stable."
  (if (null list)
      nil
      (if (null (cdr list))
          list
          (let ((sorted nil)
                (cur list))
            (loop
              (when (null cur) (return sorted))
              (let ((item (car cur))
                    (next (cdr cur)))
                ;; Insert item into sorted list
                (if (null sorted)
                    (progn
                      (setq sorted (cons item nil)))
                    (if (funcall pred item (car sorted))
                        ;; Insert at front
                        (setq sorted (cons item sorted))
                        ;; Find insertion point
                        (let ((prev sorted)
                              (scan (cdr sorted))
                              (inserted nil))
                          (loop
                            (when inserted (return nil))
                            (when (null scan)
                              (set-cdr prev (cons item nil))
                              (setq inserted t))
                            (unless inserted
                              (when (funcall pred item (car scan))
                                (set-cdr prev (cons item scan))
                                (setq inserted t))
                              (unless inserted
                                (setq prev scan)
                                (setq scan (cdr scan))))))))
                (setq cur next)))))))

;;; ============================================================
;;; Apply (limited: call with list of args, up to 4 args)
;;; ============================================================

;; APPLY lives in cl-printer.lisp.  It used to be defined here too —
;; the bare-metal compiler's "last defun wins" rule meant the printer
;; version silently overrode this one and extending this body did
;; nothing.  Removed 2026-06-01; see [[reference_apply_cl_printer_override]].
;; If you want to extend the ladder or add a `%spread-call` primitive,
;; edit the cl-printer copy.

;;; ============================================================
;;; Format stub (for self-compilation — writes string to serial)
;;; ============================================================

(declaim (overridable write-string-serial))
(defun write-string-serial (str)
  "Write a string to serial output, character by character."
  (let ((len (array-length str))
        (i 0))
    (loop
      (when (= i len) (return nil))
      ;; write-char-serial wants a raw char-CODE; read the byte directly via
      ;; %prim-aref (public AREF now lifts string elements to characters).
      (write-char-serial (%prim-aref str i))
      (setq i (+ i 1)))))

(defun print-dec (n)
  "Print an integer in decimal to serial output."
  (if (< n 0)
      (progn
        (write-char-serial 45)  ;; #\-
        (print-dec (- 0 n)))
      (if (= n 0)
          (write-char-serial 48)  ;; #\0
          (let ((digits nil))
            (let ((tmp n))
              (loop
                (when (= tmp 0) (return nil))
                (setq digits (cons (+ 48 (mod tmp 10)) digits))
                (setq tmp (truncate tmp 10))))
            (let ((cur digits))
              (loop
                (when (null cur) (return nil))
                (write-char-serial (car cur))
                (setq cur (cdr cur))))))))

(defun print-hex (n)
  "Print an integer in hexadecimal to serial output."
  (if (= n 0)
      (write-char-serial 48)  ;; #\0
      (let ((digits nil)
            (tmp n))
        (loop
          (when (= tmp 0) (return nil))
          (let ((digit (logand tmp 15)))
            (if (< digit 10)
                (setq digits (cons (+ 48 digit) digits))
                (setq digits (cons (+ 55 digit) digits))))
          (setq tmp (ash tmp -4)))
        (let ((cur digits))
          (loop
            (when (null cur) (return nil))
            (write-char-serial (car cur))
            (setq cur (cdr cur)))))))

;;; ============================================================
;;; Multiple Values Support
;;; ============================================================
;;;
;;; MV-COUNT at 0x600010: number of values (tagged fixnum)
;;; MV-VALUES at 0x600020: up to 20 extra values (8 bytes each)
;;; Primary value is returned normally; extra values stored here.
;;; Any non-values form implicitly sets MV-COUNT to 1.

(defun %mv-to-list (primary)
  "Collect multiple values into a list. PRIMARY is the first value.
   (The compiler's own loop: a MEM-REF here of +MV-COUNT-ADDR+, a name, is not
   seen to be in the per-thread window, and read the main thread's slots.)"
  (multiple-value-list primary :%stored))

;;; ============================================================
;;; Boxed IEEE float slot accessors (#201)
;;; ============================================================
;;;
;;; A boxed float (subtag #x60 double, #x64/#x65/#x66 single/short/long) has
;;; FOUR slots, each holding one 16-bit chunk of the IEEE-754 double:
;;;
;;;   slot 0 = bits 63..48    slot 1 = bits 47..32
;;;   slot 2 = bits 31..16    slot 3 = bits 15..0
;;;
;;; Each chunk is 0..65535, so the stored MACHINE WORD (chunk << 1, the fixnum
;;; tag) is 0..131070 — always positive, always low-bit-0, so the conservative
;;; collector reads the slot as a fixnum and never follows the float's raw bit
;;; pattern as a pointer.  Unlike the old 2 x 32-bit layout, chunk << 1 fits a
;;; 32-bit machine word, so the layout is width-neutral (x64 / aarch64 / i386).
;;; See docs/i386-float-blocker.md and mvm/float-slot-overrides.lisp.
;;;
;;; EVERY reader of a float's IEEE bits goes through these three functions.
;;; AREF on a float slot yields the chunk, NOT a 32-bit half — do not open-code
;;; (aref f 0) as "hi32" anywhere.

(defun %float-hi32 (f)
  "High 32 IEEE bits of boxed float F, UNSIGNED (0..2^32-1)."
  (logior (ash (%prim-aref f 0) 16) (%prim-aref f 1)))

(defun %float-lo32 (f)
  "Low 32 IEEE bits of boxed float F, UNSIGNED (0..2^32-1)."
  (logior (ash (%prim-aref f 2) 16) (%prim-aref f 3)))

;;; ---- Packed single-float vectors (subtag #x12) ------------------------
;;; The lanes hold raw IEEE32 bits; Modus's single-float VALUE is still the
;;; boxed 4-slot object with an IEEE64 payload (numeric tower N1), so every
;;; aref widens 32→64 and every aset narrows 64→32 with round-to-nearest-even
;;; (the double payload of a single-float need not be exactly representable
;;; after arithmetic).  These stay until floats are unboxed (docs/simd-plan.md).

(defun %make-f32-vector (n)
  "Allocate a packed single-float vector of N lanes, zero-filled (= 0.0f0)."
  (%alloc-f32 n))

;; 30-bit towers: a lane's IEEE32 bits are 0..2^32-1, which is not always a
;; fixnum, so %F32-BITS-REF/-SET compile to these (COMPILE-F32-REF).  The lanes
;; are plain little-endian bytes after the header, exactly where %U8-REF looks.
;; %U8-REF-UNCHECKED because the vector's length counts LANES, not bytes; the
;; lane index is checked here instead, with the error the compiled check signals.
;; A lane is in the CPU's byte order, since the native :F32-LOAD / :F32-STORE
;; arms read and write it (68k / ppc32 are big-endian).
(defun %f32-lane-check (a i)
  (unless (and (fixnump i) (>= i 0) (< i (%prim-array-length a)))
    (%aref-index-error a i)))
(defun %f32-lane-byte (i k)
  "Byte offset of bits 8K..8K+7 of lane I."
  (+ (* 4 i) (if (eql +target-big-endian+ 1) (- 3 k) k)))
(defun %f32-bits-ref-narrow (a i)
  (%f32-lane-check a i)
  (logior (%u8-ref-unchecked a (%f32-lane-byte i 0))
          (ash (%u8-ref-unchecked a (%f32-lane-byte i 1)) 8)
          (ash (%u8-ref-unchecked a (%f32-lane-byte i 2)) 16)
          (ash (%u8-ref-unchecked a (%f32-lane-byte i 3)) 24)))
(defun %f32-bits-set-narrow (a i bits)
  (%f32-lane-check a i)
  (%u8-set-unchecked a (%f32-lane-byte i 0) (logand bits 255))
  (%u8-set-unchecked a (%f32-lane-byte i 1) (logand (ash bits -8) 255))
  (%u8-set-unchecked a (%f32-lane-byte i 2) (logand (ash bits -16) 255))
  (%u8-set-unchecked a (%f32-lane-byte i 3) (logand (ash bits -24) 255))
  bits)

(defun %f32-bits-ref-rt (a i) (%f32-bits-ref a i))
(defun %f32-bits-set-rt (a i bits) (%f32-bits-set a i bits))

(defun %bits->single (b)
  "IEEE32 bit pattern B (0..2^32-1) → a fresh boxed single-float.  Through a one-lane packed
   vector and the lane load the target compiles natively (FCVT on aarch64, CVTSS2SD on x64, the
   soft-float routine elsewhere): the field-by-field Lisp conversion below -- a dozen shifts on
   untyped integers, half of them overflow-checked calls -- was 60% of loading a Zipformer model,
   one call per weight.  An infinity or NaN keeps the Lisp path, which preserves a signalling
   NaN's payload where the hardware conversion would quiet it."
  (if (= (logand b #x7F800000) #x7F800000)
      (%bits->single-lisp b)
      (let ((v (%make-f32-vector 1)))
        (%f32-bits-set v 0 b)
        (%f32-load v 0))))

(defun %bits->single-lisp (b)
  "IEEE32 bit pattern B (0..2^32-1) → a fresh boxed single-float, field by field (the reference)."
  (let* ((s (ash b -31))
         (e8 (logand (ash b -23) 255))
         (m23 (logand b 8388607))
         (hi 0) (lo 0))
    (cond
      ((= e8 0)
       (if (= m23 0)
           (setq hi (ash s 31) lo 0)                    ; ±0.0
           ;; subnormal single → normal double: shift the mantissa up
           (let ((e -126) (m m23))
             (loop (when (>= m 8388608) (return nil))
                   (setq m (ash m 1)) (setq e (- e 1)))
             (let* ((mant52 (ash (logand m 8388607) 29))
                    (exp11 (+ e 1023)))
               (setq hi (logior (ash s 31) (ash exp11 20) (ash mant52 -32))
                     lo (logand mant52 4294967295))))))
      ((= e8 255)                                       ; inf / nan
       (let ((mant52 (ash m23 29)))
         (setq hi (logior (ash s 31) (ash 2047 20) (ash mant52 -32))
               lo (logand mant52 4294967295))))
      (t
       (let* ((mant52 (ash m23 29))
              (exp11 (+ (- e8 127) 1023)))
         (setq hi (logior (ash s 31) (ash exp11 20) (ash mant52 -32))
               lo (logand mant52 4294967295)))))
    (%float-set-bits (%make-single2) hi lo)))

(defun %single->bits (f)
  "Boxed float F (any float subtag) → the nearest IEEE32 bit pattern,
   round-to-nearest-even; overflow → ±infinity."
  (let* ((hi (%float-hi32 f)) (lo (%float-lo32 f))
         (s (ash hi -31))
         (exp11 (logand (ash hi -20) 2047))
         (mant52 (logior (ash (logand hi 1048575) 32) lo)))
    (cond
      ((= exp11 2047)                                   ; inf / nan
       (logior (ash s 31) (ash 255 23) (if (= mant52 0) 0 4194304)))
      ((and (= exp11 0) (= mant52 0)) (ash s 31))       ; ±0.0
      (t
       (let* ((e (if (= exp11 0) -1022 (- exp11 1023))) ; unbiased
              (full (if (= exp11 0) mant52 (logior mant52 4503599627370496))))
         ;; normalize a double subnormal (cannot reach single's range anyway)
         (cond
           ((> e 127) (logior (ash s 31) (ash 255 23)))
           ((< e -150) (ash s 31))                       ; below single subnormals
           (t
            ;; drop DROP low bits of FULL (53 significant bits) to a 24-bit
            ;; significand; single subnormals drop more.
            (let* ((drop (if (< e -126) (+ 29 (- -126 e)) 29))
                   (q (ash full (- drop)))
                   (rem (logand full (- (ash 1 drop) 1)))
                   (half (ash 1 (- drop 1))))
              (when (or (> rem half) (and (= rem half) (oddp q)))
                (setq q (+ q 1)))
              (cond
                ((< e -126)                             ; subnormal result
                 (if (>= q 8388608)
                     (logior (ash s 31) (ash 1 23))     ; rounded up to the smallest normal
                     (logior (ash s 31) q)))
                (t
                 (when (>= q 16777216) (setq q (ash q -1) e (+ e 1)))
                 (if (> e 127)
                     (logior (ash s 31) (ash 255 23))
                     (logior (ash s 31) (ash (+ e 127) 23) (logand q 8388607)))))))))))))

;; Element access uses the NATIVE fcvt conversion opcodes (:f32-load /
;; :f32-store — cvtss2sd/cvtsd2ss on x64, fcvt on aarch64); the bit-level
;; Lisp conversions above (%bits->single / %single->bits) remain the
;; interpreter arm and the reference the probe cross-checks against.
(defun %f32-aref (a i) (%f32-load a i))
(defun %f32-aset (a i x)
  "Store float X into lane I of the packed vector A; returns X.  The float test
   is the boxed-float subtag check written in place (#x60, #x64..#x66, as
   FLOATP-IMPL): FLOATP is defined after this file and was two calls per store."
  (%f32-store a i (if (and (not (fixnump x)) (not (consp x)) x
                           (let ((st (obj-subtag x)))
                             (or (= st #x60) (and (>= st #x64) (<= st #x66)))))
                      x
                      (float x 1.0f0)))
  x)
;;; ---- f32x4 vectors (SIMD plan, layer 2a) -----------------------------
;;; The VALUE form of a 4-lane vector is a packed single-float vector of
;;; length 4.  These are the runtime (boxed, correct-everywhere) definitions;
;;; the compiler inlines the same names into the FP-register vector ops when
;;; they appear in a call-free tree over declared arrays.
(defun %f32v-ref (a i)
  "Lanes A[i..i+3] as a fresh 4-lane vector (unaligned)."
  (let ((v (%make-f32-vector 4)))
    (%f32-aset v 0 (%f32-aref a i)) (%f32-aset v 1 (%f32-aref a (+ i 1)))
    (%f32-aset v 2 (%f32-aref a (+ i 2))) (%f32-aset v 3 (%f32-aref a (+ i 3)))
    v))
(defun %f32v-set (a i v)
  "Store the 4 lanes of V at A[i..i+3]; returns V."
  (%f32-aset a i (%f32-aref v 0)) (%f32-aset a (+ i 1) (%f32-aref v 1))
  (%f32-aset a (+ i 2) (%f32-aref v 2)) (%f32-aset a (+ i 3) (%f32-aref v 3))
  v)
(defun %f32v-broadcast (x)
  (let ((v (%make-f32-vector 4)))
    (%f32-aset v 0 x) (%f32-aset v 1 x) (%f32-aset v 2 x) (%f32-aset v 3 x) v))
(defun %f32v-broadcast-ref (a i) (%f32v-broadcast (%f32-aref a i)))
(defun %f32v-map2 (f v w)
  (let ((r (%make-f32-vector 4)))
    (%f32-aset r 0 (funcall f (%f32-aref v 0) (%f32-aref w 0)))
    (%f32-aset r 1 (funcall f (%f32-aref v 1) (%f32-aref w 1)))
    (%f32-aset r 2 (funcall f (%f32-aref v 2) (%f32-aref w 2)))
    (%f32-aset r 3 (funcall f (%f32-aref v 3) (%f32-aref w 3)))
    r))
(defun %f32v+ (v w) (%f32v-map2 #'+ v w))
(defun %f32v- (v w) (%f32v-map2 #'- v w))
(defun %f32v* (v w) (%f32v-map2 #'* v w))
(defun %f32v/ (v w) (%f32v-map2 #'/ v w))

(defun %f32-aref-rt (a i) (%bits->single (%f32-bits-ref a i)))
(defun %f32-aset-rt (a i x)
  (%f32-bits-set a i (%single->bits (if (floatp x) x (float x 1.0f0)))) x)

(defun %float-set-bits (f hi lo)
  "Store the 32-bit halves HI/LO into boxed float F as four 16-bit chunks.
   HI/LO may be signed (the arithmetic path stores hi32 sign-extended) or
   unsigned; both are masked to 32 bits first.  Returns F."
  (let ((h (logand hi 4294967295))
        (l (logand lo 4294967295)))
    (%prim-aset f 0 (ash h -16))
    (%prim-aset f 1 (logand h 65535))
    (%prim-aset f 2 (ash l -16))
    (%prim-aset f 3 (logand l 65535))
    f))

;;; ============================================================
;;; Object Printer
;;; ============================================================

;; Caller sets this before write-object to bound output on potentially
;; cyclic / huge structures. Each element of a cons/array consumes one.
;; At 0 we print "..." once and stop. Set to big positive to not bound.
(defvar *write-object-budget* 0)

(defun %write-bignum-dec (n)
  "Write integer N (a bignum) in decimal to the serial console."
  (let ((chunks nil) (m (if (< n 0) (- n) n)))
    (when (< n 0) (write-char-serial 45))
    (loop
      (multiple-value-bind (q r) (floor m 1000000000000000000)
        (setq chunks (cons r chunks))
        (setq m q)
        (when (= m 0) (return nil))))
    (print-dec (car chunks))
    (dolist (c (cdr chunks))
      (let ((d 100000000000000000))           ; zero-pad to 18 digits
        (loop
          (when (or (<= d 1) (>= c d)) (return nil))
          (write-char-serial 48)
          (setq d (floor d 10))))
      (print-dec c))))

(defun write-object (obj)
  "Print a Lisp object to serial output (prin1-style).
   Bounded by *write-object-budget* if positive.
   Atomic types (fixnum, NIL, T) are always printed — they can't be cyclic
   and consumers like rt-run-test rely on them printing unconditionally."
  (cond
    ;; Atomic, bounded-size types: print unconditionally without touching budget.
    ((fixnump obj) (print-dec obj))
    ((null obj)    (write-char-serial 78) (write-char-serial 73) (write-char-serial 76))
    ((eq obj t)    (write-char-serial 84))
    ;; Budget-exhausted sentinel.
    ((= *write-object-budget* 0)
     ;; First time budget hits zero: emit "..." sentinel and flip to -1
     ;; so subsequent calls produce no output.
     (setq *write-object-budget* -1)
     (write-char-serial 46) (write-char-serial 46) (write-char-serial 46))
    ((< *write-object-budget* 0)
     nil)
    (t
     (setq *write-object-budget* (- *write-object-budget* 1))
     (cond
       ((null obj)
        (write-char-serial 78) (write-char-serial 73) (write-char-serial 76))
       ((eq obj t)
        (write-char-serial 84))
       ((fixnump obj)
        (print-dec obj))
       ((consp obj)
        (write-char-serial 40)
        (write-object (car obj))
        (let ((tail (cdr obj)))
          (loop
            (cond
              ((null tail) (return nil))
              ((<= *write-object-budget* 0)
               ;; Budget exhausted mid-list: emit ellipsis once and stop.
               (write-char-serial 32) (write-char-serial 46)
               (write-char-serial 46) (write-char-serial 46)
               (return nil))
              ((consp tail)
               ;; Each list element consumes one unit of budget so cons-of-fixnum
               ;; lists (which print fixnums unconditionally without decrementing)
               ;; are still bounded.
               (setq *write-object-budget* (- *write-object-budget* 1))
               (write-char-serial 32)
               (write-object (car tail))
               (setq tail (cdr tail)))
              (t
               (write-char-serial 32)
               (write-char-serial 46)
               (write-char-serial 32)
               (write-object tail)
               (return nil)))))
        (write-char-serial 41))
       ((stringp obj)
        (write-char-serial 34)
        (write-string-serial obj)
        (write-char-serial 34))
       ((symbolp obj)
        ;; Prefer the symbol's actual name when recoverable.  3-slot CL
        ;; symbols carry the name string at slot 2; 1-slot native syms
        ;; only carry a hash, fall back to the #<S<hash>> shape.
        (let ((nm (handler-case (symbol-name obj) (t (c) nil))))
          (cond
            ((and (stringp nm) (> (array-length nm) 0))
             (write-string-serial nm))
            (t
             (write-char-serial 35) (write-char-serial 60) (write-char-serial 83)
             (print-dec (aref obj 0))
             (write-char-serial 62)))))
       ((and (not (fixnump obj)) (not (consp obj)) (not (null obj))
             (= (obj-subtag obj) #x32))
        (write-char-serial 35) (write-char-serial 40)
        (let ((len (array-length obj)) (i 0))
          (loop
            (when (= i len) (return nil))
            (when (<= *write-object-budget* 0)
              (write-char-serial 32) (write-char-serial 46)
              (write-char-serial 46) (write-char-serial 46)
              (return nil))
            (when (> i 0)
              ;; Same per-element charge as the cons case — fixnums don't
              ;; consume budget on their own, so the array itself must.
              (setq *write-object-budget* (- *write-object-budget* 1))
              (write-char-serial 32))
            (write-object (aref obj i))
            (setq i (+ i 1))))
        (write-char-serial 41))
       ((and (not (fixnump obj)) (not (consp obj)) (not (null obj))
             (= (obj-subtag obj) #x30))
        ;; Bignum, in decimal: 18-digit chunks by FLOOR, most significant
        ;; first, the later ones zero-padded.  It printed as #<?48> (48 = #x30,
        ;; the bignum subtag), so every bignum at the bare REPL looked like a
        ;; corrupt object -- which is how a real one (a lost limb array) hid.
        (%write-bignum-dec obj))
       ((characterp obj)
        ;; #\X (print the literal character after a #\ prefix)
        (write-char-serial 35) (write-char-serial 92)
        (write-char-serial (char-code obj)))
       ((and (not (fixnump obj)) (not (consp obj)) (not (null obj))
             (let ((st (obj-subtag obj))) (or (= st #x60) (and (>= st #x64) (<= st #x66)))))
        ;; Boxed IEEE float (any of #x60..#x63: double/single/short/long;
        ;; numeric tower N1) — print integer-part.fractional-part by
        ;; decoding mantissa/exponent.  Approximation: split via
        ;; %ieee-float-to-rat, scale to ~1e9, emit integer.fractional.
        (let* ((rat (%ieee-float-to-rat obj))
               (num (if (ratiop rat) (aref rat 0) rat))
               (den (if (ratiop rat) (aref rat 1) 1))
               (sign (if (< num 0) -1 1))
               (abs-num (if (< num 0) (- 0 num) num))
               (whole (truncate abs-num den))
               (frac-num (- abs-num (* whole den)))
               (frac (truncate (* frac-num 1000000) den)))
          (when (= sign -1) (write-char-serial 45))     ; -
          (print-dec whole)
          (write-char-serial 46)                         ; .
          ;; pad frac with leading zeros to 6 digits
          (let ((pad 100000))
            (loop
              (when (or (= pad 1) (>= frac pad)) (return nil))
              (write-char-serial 48)   ; 0
              (setq pad (truncate pad 10))))
          (print-dec frac)))
       (t
        ;; Emit a type-hinting sentinel that includes the subtag as a
        ;; decimal. "#<?123>" is still a distinctive "unknown type"
        ;; token but lets us tell different unprintable types apart
        ;; in test output.
        ;;
        ;; AND SAY SO WHEN THE HEADER IS A FORWARDING POINTER.  The Cheney
        ;; collector leaves `new_addr | 0x0F' in a moved object's header word
        ;; and OBJ-SUBTAG is that word's LOW BYTE, so a low nibble of #xF is
        ;; not a subtag at all — it is the tail of a forwarding pointer, and
        ;; the value being printed is a STALE reference to an object the
        ;; collector has already moved.  No subtag runtime/tags.lisp defines
        ;; has low nibble #xF, so the test is exact and not a heuristic.  The
        ;; distinction matters: "#<?111>" reads as an unprintable type and
        ;; sends you to the printer, "#<?F111>" reads as a missed GC root and
        ;; sends you to the collector.
        (write-char-serial 35) (write-char-serial 60) (write-char-serial 63)
        (when (and (not (fixnump obj)) (not (consp obj)) (not (null obj)))
          (let ((st (obj-subtag obj)))
            (when (= (logand st 15) 15)
              (write-char-serial 70))          ; F — stale forwarding header
            (print-dec st)))
        (write-char-serial 62))))))

(defun princ-object (obj)
  "Print a Lisp object to serial output (princ-style, no escapes)."
  (cond
    ((null obj)
     (write-char-serial 78)    ; N
     (write-char-serial 73)    ; I
     (write-char-serial 76))   ; L
    ((eq obj t)
     (write-char-serial 84))   ; T
    ((fixnump obj)
     (print-dec obj))
    ((consp obj)
     (write-object obj))       ; same as write-object for cons
    ((stringp obj)
     (write-string-serial obj)) ; no quotes for princ
    (t
     (write-object obj))))

;;; ============================================================
;;; Format
;;; ============================================================

;;; ============================================================
;;; Hash Tables (cons-cell alist, no arrays needed)
;;; ============================================================
;;;
;;; Structure: wrapper cons cell whose car is an alist of
;;; (key . value) pairs and whose cdr is metadata.
;;;
;;;   ht   = (cons alist meta)
;;;   meta = nil                      (legacy: equal test, no metadata)
;;;        | (cons %ht-tag (cons test (cons rsize (cons rthresh size))))
;;;
;;; %HT-TAG is an object marker (compiler *OBJECT-MARKER-CODES*; it was the
;;; fixnum 442386510) that lets HASH-TABLE-P tell a real hash table from a cons
;;; no Lisp datum can be mistaken for.
;;; TEST is one of the symbols EQ EQL EQUAL EQUALP.
;;; O(n) lookup — sufficient for the small tables ANSI exercises.

(defun make-hash-table (&rest options)
  "Create a hash table.  Honoring OPTIONS (`&key TEST SIZE
   REHASH-SIZE REHASH-THRESHOLD`) is delegated to make-hash-table-args.
   The no-arg path builds a %HT-TAG-tagged table (alist still in the CAR,
   so internal callers that car/set-car the alist are unaffected) so
   HASH-TABLE-P can distinguish a real hash-table from an arbitrary cons.
   The TEST slot is NIL (not the symbol EQL) — INIT-SYMBOL-TABLE calls this
   at the very first instruction of boot, before the symbol intern table
   exists, so quoting 'EQL here would intern into an uninitialised table
   and fault.  HASH-TABLE-TEST maps a NIL test slot to EQL.

   The no-arg path now carries the SAME proper 5-list metadata tail as
   make-hash-table-args — (test rsize rthresh size bucket-holder) with
   test = NIL — so legacy tables ALSO graduate to the O(1) 256-bucket
   index once they cross %HT-BUCKET-THRESHOLD entries.  The holder's
   STRCMP? is T because the NIL-test comparator is %EQUAL-FN (strings
   compare by content), exactly like an explicit EQUAL table.  This is
   what fixes the asdf-gauntlet `wedge': the symbol intern table,
   *SYM-NAME-TABLE* (7.5k entries), *SYMBOL-FUNCTION-TABLE* (2.7k) and
   friends are all 0-arg tables, and their O(n) linear gethash walks
   made mvm-eval compiles of uiop forms take minutes each (quadratic
   blowup that presented as a deterministic rc=124 hang).  No symbol is
   quoted here — conses/fixnums/NIL/T only — so the boot-order
   constraint above still holds."
  (if (null options)
      (cons nil
            (cons (%ht-tag)
                  (cons nil                       ; test (NIL → %equal-fn)
                        (cons 2                   ; rehash-size
                              (cons 1             ; rehash-threshold
                                    (cons 16      ; size
                                          (cons (cons nil (cons 0 t)) ; bucket-holder (vec count . strcmp?)
                                                nil)))))))
      (make-hash-table-args options)))

(defun %ht-keytest (ht)
  "Return the key-comparator FUNCTION for HT's stored :TEST.

   Reads the raw test slot of the metadata directly (NOT via
   HASH-TABLE-TEST) and dispatches.  This is on the GETHASH/PUTHASH hot
   path and runs DURING %INTERN-SYMBOL-PKG at the very first instruction
   of boot — so the NIL-test fast path (every 0-arg / legacy table, incl.
   the symbol intern table itself) must return EQL WITHOUT quoting any
   symbol.  Quoting 'EQL here would call %INTERN-SYMBOL-PKG → GETHASH →
   %HT-KEYTEST → ... infinite recursion → stack overflow at boot.
   Symbol comparison (which interns 'EQ/'EQUAL/'EQUALP) is reached only
   for explicit-:TEST tables, all created after the symbol table exists.

   The NIL fast path returns %EQUAL-FN — NOT %EQL-FN — to exactly match
   the historical hardcoded-EQUAL behavior of every 0-arg / legacy table.
   Several internal 0-arg tables key on STRINGS (e.g. *MACRO-FUNCTION-
   TABLE* via %MACRO-SYM-KEY, the SFT name strings) and would MISS under
   EQL.  This is strictly no worse than the pre-fix behavior, and only
   explicit-:TEST tables get the newly-correct EQ/EQL/EQUALP dispatch."
  (let ((m (%ht-meta ht)))
    (let ((tn (if m (car m) nil)))
      (cond ((null tn)        (function %equal-fn)) ; 0-arg / legacy: EQUAL
            ((eq tn 'eq)      (function %eq-fn))
            ((eq tn 'eql)     (function %eql-fn))
            ((eq tn 'equalp)  (function equalp))
            ((eq tn 'equal)   (function %equal-fn))
            ;; A custom test (see %HT-CANONICALIZE-TEST): the function itself.
            ((functionp tn)   tn)
            ((and (symbolp tn) (fboundp tn)) (symbol-function tn))
            (t                (function %equal-fn))))))

(declaim (overridable %publish-fence))
(defun %publish-fence ()
  "Order this thread's earlier stores before the next one.  A no-op here; the
   hosted threaded runtime (net/hosted-sync.lisp) redefines it to a barrier
   once threads are armed.  Called by the table writers just before the store
   that PUBLISHES new structure — a pair on the alist, a bucket chain, a
   rebuilt index — so a reader on another core that follows the new pointer
   (%HT-GET-RO, %GV-CELL, which take no lock) sees the object's fields filled
   in.  AArch64 may otherwise make the pointer visible first."
  0)

;;; THE DICT INDEX'S FIXNUM SLOT.  The fold %HT-HASH uses (k ^ k>>8 ^ k>>16) leaves runs of
;;; consecutive keys in consecutive slots, and the dict index probes LINEARLY: keys that come
;;; as runs with gaps between them (block numbers: an inode table, a file's extents) put each
;;; run inside the clusters the others made, and every insert walked a cluster -- 131k such
;;; keys took 224 s on the x64 CLI (SBCL 0.2 s), fs-ext4's shrink stalled for hours.  At 64
;;; bits the key, folded to 32, goes through two xorshift-multiply rounds (every product
;;; below 2^59, a fixnum).  The bucket paths keep the fold: their chains do not cluster.
;;; EVERY dict placing and probing of a fixnum key comes here.
;;; At 30 bits %HTD-SPREAD does it: 73 times the low 22 bits, in shifts (every sum below
;;; 2^29), so neighbours land 73 slots apart.  Strings need it there too -- the 30-bit string
;;; hash is h*31 + c with no last mix, one-character names had consecutive slots, and reading
;;; 4096 consecutive characters as symbols took 11 ms a 256 at first and 95 at the end (i386).
(declaim (inline %htd-spread))
(defun %htd-spread (h mask)
  (let ((x (logand h #x3FFFFF)))
    (logand (+ x (+ (ash x 3) (ash x 6))) mask)))

(declaim (inline %htd-fixnum-slot))
(defun %htd-fixnum-slot (key mask)
  (let ((k (if (< key 0) (- key) key)))
    (if (> +fixnum-bits+ 32)
        (let* ((x (logand (logxor k (ash k -32)) #xFFFFFFFF))
               (x (logand (* (logxor x (ash x -16)) #x45D9F3B) #xFFFFFFFF))
               (x (logand (* (logxor x (ash x -16)) #x45D9F3B) #xFFFFFFFF)))
          (logand (logxor x (ash x -16)) mask))
        (%htd-spread (logxor k (logxor (ash k -8) (ash k -16))) mask))))

(defun %htd-hash (key strcmp? mask)
  "The dict index slot for KEY: %HTD-FIXNUM-SLOT's for a fixnum (but in an EQUALP table),
   else %HT-HASH's, spread unless it is a string's or a symbol's at 64 bits (see above)."
  (if (and (fixnump key) (not (and strcmp? (not (eq strcmp? t)) (eq strcmp? :equalp))))
      (%htd-fixnum-slot key mask)
      (if (> +fixnum-bits+ 32)
          (if (and (not (and strcmp? (not (eq strcmp? t))))
                   (or (symbolp key) (stringp key) (characterp key)))
              (%ht-hash key strcmp? mask)
              ;; a list's, a number's and every EQUALP hash end in h*31 + c: like names had
              ;; neighbouring slots, one run of them, and 2000 short names took 58 us a lookup
              (let ((h (%ht-hash key strcmp? #x3FFFFF)))
                (if (eq h (%ht-nohash)) h (%htd-fixnum-slot h mask))))
          (let ((h (%ht-hash key strcmp? #x3FFFFF)))
            (if (eq h (%ht-nohash)) h (%htd-spread h mask))))))

(defun %ht-get-ro (key ht)
  "The value stored under the FIXNUM KEY in hash table HT, or NIL — WITHOUT the
   runtime lock and WITHOUT writing anything.

   WHY A READER NEEDS NO LOCK.  Every change a writer (under the lock) makes
   to a table is one store that publishes a finished object: PUTHASH pushes a
   new pair onto the alist with one SET-CAR and a new chain head into a bucket
   with one vector store; %HT-REBUILD-INDEX builds the whole new index and
   installs it with one store to the holder; an update is one SET-CDR.  A
   reader racing any of them sees the old state or the new, never a half-built
   one, and each writer calls %PUBLISH-FENCE first so the new object's fields
   are visible before the pointer to it.  Losing a race just misses an entry
   inserted at the same instant, which is what the lock would have ordered
   anyway; callers that act on a miss retry under the lock.

   WHAT IT DOES NOT DO: build the bucket index (GETHASH does, lazily — a
   write), allocate (so no collection can move the table under it: threads
   park only at allocations), or compare anything but fixnums by EQ (exact for
   immediates, whatever the table's test).  Values must be non-NIL to be seen
   as present — true of the symbol and keyword tables it serves."
  (if (not (consp ht))
      nil
      (let* ((c (cdr ht))
             (holder (if (and (consp c) (eq (car c) (%ht-tag)))
                         (car (cdr (cdr (cdr (cdr (cdr c))))))
                         nil))
             (vec (if holder (car holder) nil))
             (r nil))
        (when (consp vec)
          ;; compact dict: one probe, no allocation, no address keys (fixnums)
          (let ((n (%htd-probe vec key nil (%htd-hash key nil (%htd-mask vec)))))
            (return-from %ht-get-ro
              (if (fixnump n) (%word-aref (cdr vec) (+ 3 (+ n n))) nil))))
        (if (and vec (not (eq vec -424242001)))
            (let ((cur (%word-aref vec (%ht-hash key nil (- (%prim-array-length vec) 1)))))
              (loop
                (when (null cur) (return r))
                (let ((e (car cur)))
                  (when (eq (car e) key) (setq r (cdr e)) (return r)))
                (setq cur (cdr cur))))
            (let ((cur (car ht)))
              (loop
                (when (null cur) (return r))
                (let ((pair (car cur)))
                  (when (eq (car pair) key) (setq r (cdr pair)) (return r)))
                (setq cur (cdr cur))))))))

;;; A READ THAT BUILDS THE INDEX.  GETHASH (and %GETHASH-PAIR) build a table's
;;; index lazily, on the first lookup after the table crosses the threshold --
;;; a WRITE, done by a reader.  On a worker thread whose table is shared (made
;;; on main: CLOS's *GF-FIND-MEMO*, a package's symbol table), the new index is
;;; the worker's own object stored into shared memory, which the shared-store
;;; guard refuses: every later generic-function call on that thread that missed
;;; its dispatch cache failed.  So a worker builds it the way a writer does,
;;; inside the runtime lock, where it allocates from the lock arena (shared
;;; address space) -- and first looks again, since another thread may have
;;; built it while this one waited.  Main, a process with no threads, and a
;;; worker reading its OWN table build as before: that index must be the
;;; worker's own object too, or the worker's next PUTHASH would store its keys
;;; into a shared vector -- the same refusal, one step later.
(defun %ht-read-build-index (ht holder)
  (if (or (eql (mem-ref #x10000DB8 :u32) 0) (eql (%dynb-block) 0)
          (%own-region-object-p ht))
      (%ht-rebuild-index ht holder (cdr (cdr holder)))
      (progn
        (%rt-enter)
        (unwind-protect
             (let ((v (car holder)))
               (if (null v) (%ht-rebuild-index ht holder (cdr (cdr holder))) v))
          (%rt-leave)))))

;;; SAFETY 0 for GETHASH alone (as cl-eval.lisp's bignum kernel): every index
;;; it reads is bounded by construction -- a bucket number masked to the vector,
;;; a dict slot masked to its index, an entry number checked against the
;;; capacity -- and the per-access bounds check was most of a dict probe.
;;; Restored right after.
(declaim (optimize (safety 0)))

;;; COLD TABLES.  A table can keep entries somewhere other than itself -- the
;;; bare Mac's saved core moves the function table's image entries to disk
;;; (mvm/mac68k-cold.lisp) -- and a miss in such a table asks %HT-COLD-MISS,
;;; which answers (VALUE) or NIL.  NIL here (every other image): one global
;;; read on a miss.
(defvar *%ht-cold-tables* nil)
(declaim (overridable %ht-cold-miss))
(defun %ht-cold-miss (key ht) key ht nil)
(declaim (overridable %cold-fn-name))
(defun %cold-fn-name (fn)
  "The function table name of FN when its entry went cold, or NIL (cl-eval's %FUNCTION-NAME asks)."
  fn nil)
(declaim (overridable %ht-cold-forget))
(defun %ht-cold-forget (key ht)
  "KEY was taken out of HT: a cold copy of its entry must not answer a later miss."
  key ht nil)

;;; THE HASH TABLES' SMALL HELPERS, INLINE.  Every GETHASH / PUTHASH / REMHASH went through a dozen of these as
;;; calls -- the holder's slots, the address index's cell, region and epoch, the dict index's width, mask and
;;; slots -- three to eight nanoseconds each: an EQ table's GETHASH was 92 ns and a PUTHASH of a new key 237,
;;; where SBCL takes 11 and 7.  Declared INLINE (honoured by the image build, *AOT-INLINE*) and defined here,
;;; ahead of their callers, which is what an inline expansion needs.
(declaim (inline %ht-vec-set %ht-h-set-vec %ht-tag %ht-nohash %ht-h-vec %ht-h-count %ht-h-strcmp %ht-h-set-count %ht-bucket-holder %ht-addr-cell %ht-addr-ok-p %ht-addr-epoch %ht-addr-hash %ht-eq-object-key-p %htd-w %htd-slots %htd-slot %htd-set-slot %htd-mask))

(defun %ht-vec-set (vec i val)
  "Var-index ASET forced to dest=frame-slot (CLAUDE.md var-index ASET bug)."
  (let ((dummy (aset vec i val))) dummy))

(defun %ht-h-set-vec   (h v) (set-car h v))

(defun %ht-tag () (%marker :hash-table))   ; an object marker (compiler *OBJECT-MARKER-CODES*)

(defun %marker (key)
  "Object marker KEY as a value, for code that calls rather than compiles
   (%MARKER :KEY) -- which the compiler turns into one LI."
  (cond ((eq key :package) (%marker :package))
        ((eq key :stream) (%marker :stream))
        ((eq key :readtable) (%marker :readtable))
        ((eq key :random-state) (%marker :random-state))
        ((eq key :method) (%marker :method))
        ((eq key :hash-table) (%marker :hash-table))
        (t (error 'type-error :datum key
                  :expected-type '(member :package :stream :readtable :random-state
                                   :method :hash-table)))))

(defun %ht-nohash ()
  "Fixnum sentinel for `key/table is not structurally hashable'.
   Was the keyword :NOHASH — but a keyword literal compiles to a runtime
   %INTERN-KEYWORD call per evaluation, which (a) is a gethash on the
   keyword table on the gethash hot path itself, and (b) faults in
   builds that never call INIT-KEYWORD-TABLE (build-mvm) once legacy
   0-arg tables carry a bucket-holder.  A fixnum compares by EQ in one
   instruction and needs no table."
  -424242001)

(defun %ht-h-vec    (h) (car h))

(defun %ht-h-count  (h) (car (cdr h)))

(defun %ht-h-strcmp (h) (cdr (cdr h)))

(defun %ht-h-set-count (h n) (set-car (cdr h) n))

(defun %ht-bucket-holder (ht)
  "Return the (vec-or-flag count . strcmp?) bucket-holder cons for HT, or NIL
   for something that is not a tagged table.  HOT PATH: this runs on every
   GETHASH/PUTHASH.  Both MAKE-HASH-TABLE paths build the proper 5-list meta
   (test rsize rthresh size holder), so after the tag check the holder is a
   fixed cdr-walk with no per-link CONSP probes (the probing version alone was
   12% of the in-image profile of a library load)."
  (let ((c (cdr ht)))
    (if (and (consp c) (eq (car c) (%ht-tag)))
        (car (cdr (cdr (cdr (cdr (cdr c))))))
        nil)))

(defun %ht-addr-cell (ht)
  "The (EPOCH) cell of a MAKE-HASH-TABLE-ARGS table, or NIL for any other."
  (let ((r (cdr (cdr (cdr (cdr (cdr (cdr (cdr ht)))))))))
    (if (consp r) (car r) nil)))

(defun %ht-addr-ok-p ()
  "True on the thread whose active region is region 0 (see ADDRESS INDEX): (EQL (%GC-REGION) region 0's block),
   read here -- %GC-REGION-CELL's word, %GC-REGION's two halves, 0 for region 0 -- without the two calls, which
   were a tenth of a PUTHASH / REMHASH loop."
  (let* ((cell (if (= (mem-ref #x10000FF8 :u32) 0)
                   (%conv-addr #x10000F08)
                   (+ (%conv-addr #x10000F08) (* (percpu-ref 16) 8))))
         (lo (mem-ref cell :u32))
         (hi (mem-ref (+ cell 4) :u32)))
    (or (and (= hi 0) (= lo 0))
        (= (+ (* (* hi 65536) 65536) lo) (%conv-addr #x10000040)))))

(defun %ht-addr-epoch ()
  "Region 0's collection count mixed with its from-space base: changes at every
   collection, and when a restored core put the heap somewhere else.  Where the
   collector works in place (layout key :IGC, PowerPC) nothing moves but when the
   heap is slid together: the count of that (translate-ppc.lisp +PPC-IGC-SLIDES+)."
  (%layout-if :igc
   (mem-ref #x10000E98 :u32)
   (let ((rcb (%conv-addr #x10000040)))
     (logxor (mem-ref (+ rcb #x20) :u32) (mem-ref rcb :u32)))))

(defun %ht-addr-hash (key mask)
  (let ((k (ash (%val->word key) -4)))       ; objects are 16-byte aligned
    (logand (logxor k (logxor (ash k -8) (ash k -16))) mask)))

(defun %ht-eq-object-key-p (key strcmp?)
  "KEY is one an EQ or EQL table (STRCMP? NIL) holds by its address: what %HT-HASH answers :NOHASH for there and
   %HT-ADDR-KEY-P takes -- not a fixnum, character, NIL, T, symbol or number."
  (and (null strcmp?) (not (fixnump key)) key (not (eq key t)) (not (characterp key))
       (not (symbolp key)) (not (numberp key))))

(defun %htd-w (entries)
  "Bytes per index slot for ENTRIES' capacity."
  (if (< (%prim-array-length entries) 131070) 2 4))

(defun %htd-slots (idx w)
  (if (eq w 2) (ash (%prim-array-length idx) -1) (ash (%prim-array-length idx) -2)))

(defun %htd-slot (idx i w)
  (if (eq w 2)
      (let ((b (+ i i)))
        (+ (%u8-ref idx b) (ash (%u8-ref idx (+ b 1)) 8)))
      (let ((b (* i 4)))
        (+ (%u8-ref idx b) (ash (%u8-ref idx (+ b 1)) 8)
           (ash (%u8-ref idx (+ b 2)) 16) (ash (%u8-ref idx (+ b 3)) 24)))))

(defun %htd-set-slot (idx i w v)
  (if (eq w 2)
      (let ((b (+ i i)))
        (%u8-set idx (+ b 1) (logand (ash v -8) 255))
        (%u8-set idx b (logand v 255)))
      (let ((b (* i 4)))
        (%u8-set idx (+ b 3) (logand (ash v -24) 255))
        (%u8-set idx (+ b 2) (logand (ash v -16) 255))
        (%u8-set idx (+ b 1) (logand (ash v -8) 255))
        (%u8-set idx b (logand v 255))))
  v)

(defun %htd-mask (dict)
  (let ((idx (car dict)))
    (- (%htd-slots idx (%htd-w (cdr dict))) 1)))

(defun gethash (key ht &optional default)
  "Look up KEY in hash table HT.  Returns (values value present-p);
   if not present, value is DEFAULT (nil if not supplied) and
   present-p is NIL.  We compute the (value present-p) pair as a cons
   inside the search loop and call `values' once at the tail — calling
   `values' inside `return' was losing the second value (loop+return
   appears to clobber MV-count on its way out).

   HOT PATH: the holder is read with plain CAR/CDR and the :NOHASH sentinel
   is compared as its literal fixnum (-424242001, see %HT-NOHASH) — every
   helper call here showed up as its own line in the in-image profile."
  (let ((found-pair nil)
        (dict-hit nil) (dict-val nil)
        (use-linear t)
        (holder (let ((c (cdr ht)))          ; %ht-bucket-holder, inlined
                  (if (and (consp c) (eq (car c) (%ht-tag)))
                      (car (cdr (cdr (cdr (cdr (cdr c))))))
                      nil))))
    (when holder
      (let ((vec (car holder)))
        (when (null vec)
          ;; still small: build the index once the table crosses the threshold
          ;; -- 32 entries, or 8 for a STRING key: scanning compares each
          ;; same-length name with STRING=, and a package's small symbol
          ;; tables are these (a FIND-SYMBOL miss in CL-USER, for every symbol
          ;; printed with a package prefix, was a third of cl-bench FPRINT)
          (when (let ((n (car (cdr holder))))
                  (or (>= n 32) (and (>= n 8) (stringp key))))
            (setq vec (%ht-read-build-index ht holder))))
        (when (consp vec)
          ;; COMPACT DICT (see %HTD-FIND)
          (setq use-linear nil)
          (if (and (fixnump key) (not (and (cdr (cdr holder)) (not (eq (cdr (cdr holder)) t)) (eq (cdr (cdr holder)) :equalp)))
                   (< (%prim-array-length (cdr vec)) 131070))
              ;; FIXNUM FAST PATH, inline like the bucket path's: %HTD-PROBE
              ;; for a 2-byte index and an EQ key, without the calls
              (let* ((idx (car vec)) (e (cdr vec))
                     (mask (- (ash (%prim-array-length idx) -1) 1))
                     (cap (ash (- (%prim-array-length e) 2) -1))
                     (i (%htd-fixnum-slot key mask)))
                (loop
                  (let* ((b (+ i i))
                         (sl (+ (%u8-ref idx b) (ash (%u8-ref idx (+ b 1)) 8))))
                    (when (eq sl 0) (return nil))
                    (let ((n (- sl 1)))
                      (when (and (< n cap) (eq (%word-aref e (+ 2 (+ n n))) key))
                        (setq dict-hit t)
                        (setq dict-val (%word-aref e (+ 3 (+ n n))))
                        (return nil))))
                  (setq i (logand (+ i 1) mask))))
              (let ((n (if (and (> +fixnum-bits+ 32) (eq (cdr (cdr holder)) t)
                                (%prim-stringp key) (not (%mda-p key))
                                (< (%prim-array-length (cdr vec)) 131070))
                           (%htd-string-find vec key (%string-hash key))
                           (let ((q (%htd-eq-object-find ht vec key (cdr (cdr holder)))))
                             (if (eq q t) (%htd-find ht vec key (cdr (cdr holder))) q)))))
                (when (fixnump n)
                  (if (eq n -424242001)
                      (setq use-linear t)       ; a key the alist holds (above)
                      (progn
                        (setq dict-hit t)
                        (setq dict-val (%word-aref (cdr vec) (+ 3 (+ n n))))))))))
        (when (and vec (not (consp vec)) (not (eq vec -424242001)))
          (if (and (fixnump key) (not (and (cdr (cdr holder)) (not (eq (cdr (cdr holder)) t)) (eq (cdr (cdr holder)) :equalp))))
              ;; FIXNUM FAST PATH, fully inline (same mix as %ht-hash): this is
              ;; every SYMBOL-VALUE / SET-SYMBOL-VALUE of a special, every
              ;; keyword literal and every name-hash keyed compiler table.
              (let* ((k (if (< key 0) (- key) key))
                     (h (logand (logxor k (logxor (ash k -8) (ash k -16)))
                                (- (%prim-array-length vec) 1)))
                     (cur (%word-aref vec h)))
                (setq use-linear nil)
                (loop
                  (when (null cur) (return nil))
                  (let ((e (car cur)))
                    (when (eq (car e) key) (setq found-pair e) (return nil)))
                  (setq cur (cdr cur))))
              ;; O(1) bucket path.  A :NOHASH key falls through to the linear
              ;; path -- unless it is an object key of an EQ/EQL table and the
              ;; ADDRESS INDEX can serve it on this thread.
              (let ((r (%ht-bucket-find vec key (cdr (cdr holder)))))
                (if (eq r -424242001)
                    (when (and (null (cdr (cdr holder))) (%ht-addr-key-p key))
                      (let ((v2 (%ht-addr-vec ht holder)))
                        (when v2
                          (setq use-linear nil)
                          (setq found-pair (%ht-bucket-find v2 key nil t)))))
                    (progn
                      (setq use-linear nil)
                      (setq found-pair r))))))))
    (when use-linear
      ;; Linear alist path (legacy / small / nohash table / :nohash key).
      (setq found-pair (%ht-linear-find ht key)))
    (when (and *%ht-cold-tables* (null found-pair) (not dict-hit))
      (let ((r (%ht-cold-miss key ht)))
        (when r (setq dict-hit t) (setq dict-val (car r)))))
    ;; ONE VALUES call, at the tail (see the docstring)
    (values (cond (found-pair (cdr found-pair)) (dict-hit dict-val) (t default))
            (if (or found-pair dict-hit) t nil))))

(defun %htd-string-find (dict key hash)
  "%HTD-FIND for a plain string KEY, whose %STRING-HASH is HASH, in an EQUAL table's dict with
   two-byte slots: entry number or NIL.  A 32-bit key meets narrow names and the other way round
   -- FORMAT makes the one, the reader the other -- so each pair has its comparison."
  (declare (optimize (speed 3)))
  (let* ((idx (car dict)) (e (cdr dict))
         (mask (- (ash (%prim-array-length idx) -1) 1))
         (cap (ash (- (%prim-array-length e) 2) -1))
         (i (logand hash mask))
         (len (%prim-array-length key))
         (narrow (%prim-base-string-p key))
         (wide (%prim-string32-p key)))
    (declare (type (unsigned-byte 56) mask cap i len))
    (loop
      (let* ((b (+ i i))
             (sl (+ (%u8-ref idx b) (ash (%u8-ref idx (+ b 1)) 8))))
        (when (eq sl 0) (return nil))
        (let ((m (- sl 1)))
          (when (< m cap)
            (let ((k (%word-aref e (+ 2 (+ m m)))))
              (when (cond ((eq k key) t)
                          ((%prim-base-string-p k)
                           (and (eq (%prim-array-length k) len)
                                (cond (narrow (%base-string= k key))
                                      (wide (%string32= key k))
                                      (t (string= k key)))))
                          ((%prim-string32-p k)
                           (and (eq (%prim-array-length k) len)
                                (if (or narrow wide) (%string32= k key) (string= k key))))
                          (t (and (stringp k) (string= k key))))
                (return m))))))
      (setq i (logand (+ i 1) mask)))))

(defun %gethash-string (key ht)
  "(GETHASH KEY HT) for a simple string KEY in an EQUAL table: the same hash
   (%STRING-HASH, masked) and the same probe of the table's compact dict as
   %HTD-PROBE, STRING= on the stored keys -- without GETHASH's way there
   through the object-key test, %HT-HASH's type dispatch and %HTD-PROBE's
   setup, 128 ns for a five-character name (SBCL ~20).  Package symbol
   tables are such tables and are asked once per symbol a reader reads,
   up to three times (external, internal, a used package's external).
   Anything else -- a table not yet indexed, an index too big for two-byte
   slots, a non-simple string, a 32-bit target's other hash, a miss when
   cold tables exist -- is GETHASH's."
  (%gethash-string-h key ht (if (and (%prim-stringp key) (not (%mda-p key))) (%string-hash key) 0)))

(defun %gethash-string-h (key ht hash)
  "%GETHASH-STRING, given HASH, KEY's %STRING-HASH: a reader asks several tables
   for one name.  Lengths are compared before characters: in a table at most
   half full most probed keys are another name, usually of another length."
  (declare (optimize (speed 3)))      ; aarch64: locals in registers (%PROMOTE-LOCALS-P)
  (let ((holder (let ((c (cdr ht)))
                  (if (and (consp c) (eq (car c) (%ht-tag)))
                      (car (cdr (cdr (cdr (cdr (cdr c))))))
                      nil))))
    (if (and holder
             (> +fixnum-bits+ 32)
             (eq (cdr (cdr holder)) t)
             (consp (car holder))
             (%prim-stringp key) (not (%mda-p key))
             (< (%prim-array-length (cdr (car holder))) 131070))
        (let* ((dict (car holder))
               (idx (car dict)) (e (cdr dict))
               (mask (- (ash (%prim-array-length idx) -1) 1))
               (cap (ash (- (%prim-array-length e) 2) -1))
               (i (logand hash mask))
               (len (%prim-array-length key))
               (narrow (%prim-base-string-p key))
               (n nil))
          (loop
            (let* ((b (+ i i))
                   (sl (+ (%u8-ref idx b) (ash (%u8-ref idx (+ b 1)) 8))))
              (when (eq sl 0) (return nil))
              (let ((m (- sl 1)))
                (when (< m cap)
                  (let ((k (%word-aref e (+ 2 (+ m m)))))
                    (when (if (and narrow (%prim-base-string-p k))
                              (and (eq (%prim-array-length k) len) (%base-string= k key))
                              (and (stringp k) (string= k key)))
                      (setq n m)
                      (return nil))))))
            (setq i (logand (+ i 1) mask)))
          (cond (n (values (%word-aref e (+ 3 (+ n n))) t))
                (*%ht-cold-tables* (gethash key ht))
                (t (values nil nil))))
        (gethash key ht))))

(declaim (optimize (safety 1)))

(defun %ht-linear-find (ht key)
  "The (KEY . VALUE) pair of HT's alist whose key matches KEY under HT's test,
   or NIL.  A fixnum, character or symbol key under EQ, EQL or EQUAL matches
   exactly the EQ keys, so that scan compares inline: the small tables (under
   the 32-entry index threshold) -- CLOS's per-class memos among them -- paid
   a FUNCALL of the test per entry.  (A symbol is EQ-exact under all four
   tests; a fixnum or character not under EQUALP, so those need the test to
   be one of the other three -- by object, and anything else funcalls.)"
  (let ((cmp (%ht-keytest ht)) (cur (car ht)))
    (if (and (or (eq cmp (function %eq-fn)) (eq cmp (function %eql-fn))
                 (eq cmp (function %equal-fn)) (eq cmp (function equalp)))
             (or (symbolp key)
                 (and (or (fixnump key) (characterp key))
                      (not (eq cmp (function equalp))))))
        (loop
          (when (null cur) (return nil))
          (let ((pair (car cur)))
            (when (eq (car pair) key) (return pair)))
          (setq cur (cdr cur)))
        (if (and (stringp key) (eq cmp (function %equal-fn)))
            ;; A STRING KEY OF AN EQUAL TABLE: EQUAL of two strings is STRING=, and
            ;; a length that differs settles it without the call.  A package's
            ;; small symbol tables are these: a FIND-SYMBOL miss in CL-USER
            ;; funcalled EQUAL on every name in it, for every symbol printed.
            ;; (a raw wide string's length is its object's: LENGTH's generic
            ;; dispatch was a tenth of the scan)
            (let ((n (if (%prim-simple-string-p key) (%prim-array-length key) (length key))))
              (loop
                (when (null cur) (return nil))
                (let* ((pair (car cur)) (k (car pair)))
                  (when (and (stringp k)
                             (= (if (%prim-simple-string-p k) (%prim-array-length k) (length k)) n)
                             (string= k key))
                    (return pair)))
                (setq cur (cdr cur))))
            (let ((custom (%ht-custom ht)))
              (when custom              ; only the entries that hash as KEY does
                (setq cur (gethash (funcall (car custom) key) (cdr custom))))
              (loop
                (when (null cur) (return nil))
                (let ((pair (car cur)))
                  (when (funcall cmp (car pair) key) (return pair)))
                (setq cur (cdr cur))))))))

;;; A TEST AND A HASH FUNCTION OF THE PROGRAM'S OWN (SBCL's :HASH-FUNCTION and
;;; DEFINE-HASH-TABLE-TEST).  Such a table keeps the plain alist, holder :NOHASH, and beside it
;;; an EQL table from a hash value to the list of the alist's pairs whose keys have it.  Only
;;; the scanning paths, where these tables always end up, know of it.  They called the test on
;;; every entry: 45150 calls to find 300 keys among 300, and 22 s of cortez's boot.

(defun %ht-custom (ht)
  "(HASH-FUNCTION . INDEX) of a table with a hash function of the program's own, or NIL."
  (let* ((m (%ht-meta ht)) (holder (and m (car (cdr (cdr (cdr (cdr m))))))))
    (and holder (eq (car holder) (%ht-nohash))
         (car (cdr (cdr (cdr (cdr (cdr (cdr (cdr m)))))))))))

(defun %ht-custom-put (ht custom key value)
  "PUTHASH's work for such a table."
  (let* ((h (funcall (car custom) key)) (index (cdr custom)) (chain (gethash h index))
         (cmp (%ht-keytest ht)) (cur chain))
    (loop
      (when (null cur) (return nil))
      (when (funcall cmp (car (car cur)) key) (return nil))
      (setq cur (cdr cur)))
    (if cur
        (progn (%publish-fence) (set-cdr (car cur) value))
        (let* ((pair (cons key value)) (head (cons pair (car ht))) (holder (%ht-bucket-holder ht)))
          (%publish-fence)
          (set-car ht head)
          (puthash h index (cons pair chain))
          (%ht-h-set-count holder (+ (%ht-h-count holder) 1))))
    value))

(defun %ht-custom-chain-swap (index h old new)
  "In INDEX's list for hash H, NEW takes pair OLD's place; NEW NIL drops it."
  (let ((acc nil) (cur (gethash h index)))
    (loop
      (when (null cur) (return nil))
      (cond ((not (eq (car cur) old)) (setq acc (cons (car cur) acc)))
            (new (setq acc (cons new acc))))
      (setq cur (cdr cur)))
    (if acc (puthash h index acc) (remhash h index))))

(defun %ht-custom-rem (ht custom key)
  "REMHASH's work for such a table.  The newest entry moves into the removed one's pair, as in
   REMHASH's indexed path, so the alist is not walked."
  (let* ((h (funcall (car custom) key)) (index (cdr custom)) (cur (gethash h index))
         (cmp (%ht-keytest ht)) (entries (car ht)) (head (car entries)))
    (loop
      (when (null cur) (return nil))
      (when (funcall cmp (car (car cur)) key) (return nil))
      (setq cur (cdr cur)))
    (when cur
      (let ((pair (car cur)) (holder (%ht-bucket-holder ht)))
        (%ht-custom-chain-swap index h pair nil)
        (unless (eq pair head)
          (%ht-custom-chain-swap index (funcall (car custom) (car head)) head pair)
          (%publish-fence)
          (set-car pair (car head))
          (set-cdr pair (cdr head)))
        (set-car ht (cdr entries))
        (%ht-h-set-count holder (- (%ht-h-count holder) 1))
        t))))

;;; PAIRS OF A COMPACT DICT.  A table whose (KEY . VALUE) pairs are held outside
;;; it -- the symbol-function table: the JIT bridge's and the interpreter's call
;;; cells keep a name's pair -- used to be PINNED to its alist and classic
;;; buckets, three conses an entry, so that each entry HAD a pair.  Only the
;;; names something caches need one.  So such a table stays a compact dict, and
;;; %GETHASH-PAIR makes a key's pair the first time it is asked for, keeping it
;;; in the table's SIDE (an EQUAL table, key -> pair) in *%HT-PAIR-SIDES*:
;;; PUTHASH of a key with a pair sets the pair's value, REMHASH clears it (so a
;;; cache holding it resolves the name again, as REMHASH on a pinned table did)
;;; and forgets it, CLRHASH does that for every pair.  A pair handed out while
;;; the table was a small alist is the alist's own cons, entered in the side
;;; too, so it stays current when the table becomes a dict.
(defvar *%ht-pair-sides* nil "((TABLE . SIDE) ...): the tables that have handed out pairs.")

(declaim (inline %ht-has-pair-side-p))
(defun %ht-has-pair-side-p (ht)
  "HT has handed out pairs (is on *%HT-PAIR-SIDES*).  PUTHASH and REMHASH ask on every call once any table has:
   ASSOC with its :TEST parsed its keywords each time."
  (let ((c *%ht-pair-sides*))
    (loop
      (when (null c) (return nil))
      (when (eq (car (car c)) ht) (return t))
      (setq c (cdr c)))))

(defun %ht-pair-side (ht create)
  (let ((c *%ht-pair-sides*))
    (loop
      (when (null c) (return nil))
      (when (eq (car (car c)) ht) (return-from %ht-pair-side (cdr (car c))))
      (setq c (cdr c))))
  (when create
    (let ((side (make-hash-table)))   ; NIL test: EQUAL, and no symbol quoted
      (setq *%ht-pair-sides* (cons (cons ht side) *%ht-pair-sides*))
      side)))

;;; A WORKER MAKES A SHARED TABLE'S PAIR UNDER THE RUNTIME LOCK, as
;;; %HT-READ-BUILD-INDEX builds a shared table's index.  The pair, the side
;;; table and the *%HT-PAIR-SIDES* entry all end up reachable from a table every
;;; thread reads; made on a worker outside the lock they were the worker's own
;;; objects.  On x86-64 the shared-store guard refused the side PUTHASH, so every
;;; SB-THREAD:MAKE-THREAD body died before its first form -- its first call
;;; through the symbol-function table asked for a pair (it came in with the dict
;;; pairs, daa29493, and no test started a thread on x86-64 after it).  Inside
;;; the lock the allocations come from the lock arena;
;;; look again there, since another thread may have made the pair meanwhile.
;;; Main, a process with no threads, and a worker's own table are unchanged.
(defun %ht-dict-pair-1 (key ht v)
  (let ((side (%ht-pair-side ht t)))
    (or (gethash key side)
        (let ((p (cons key v)))
          (puthash key side p)
          p))))

(defun %ht-dict-pair-shared-key (key)
  "KEY, or under the runtime lock a copy of it when it is a string of THIS
   worker's own: the JIT bridge looks a package-qualified callee up again by
   its bare name, a SUBSEQ the worker just made, and that key goes into the
   pair and the side -- shared objects.  Measured: the first thread's first
   such call refused the side's index build (%HTD-FROM-ALIST)."
  (if (and (stringp key) (%own-region-object-p key)) (copy-seq key) key))

(defun %ht-dict-pair (key ht)
  "KEY's pair in dict table HT, made and entered in its side on first use; NIL
   when KEY is absent."
  (multiple-value-bind (v present) (gethash key ht)
    (when present
      (if (or (eql (mem-ref #x10000DB8 :u32) 0) (eql (%dynb-block) 0)
              (%own-region-object-p ht))
          (%ht-dict-pair-1 key ht v)
          (progn
            (%rt-enter)
            (unwind-protect (%ht-dict-pair-1 (%ht-dict-pair-shared-key key) ht v)
              (%rt-leave)))))))

(defun %ht-pair-set (ht key value)
  "PUTHASH's step: KEY's handed-out pair, if any, now holds VALUE."
  (let ((side (%ht-pair-side ht nil)))
    (when side
      (let ((p (gethash key side)))
        (when p (set-cdr p value))))))

(defun %ht-pair-forget (ht key)
  "REMHASH's step: KEY's handed-out pair, if any, is cleared and forgotten."
  (let ((side (%ht-pair-side ht nil)))
    (when side
      (let ((p (gethash key side)))
        (when p (set-cdr p nil) (remhash key side))))))

(defun %ht-pair-clear (ht)
  "CLRHASH's step: every handed-out pair of HT is cleared and forgotten."
  (let ((side (%ht-pair-side ht nil)))
    (when side
      (maphash (lambda (k p) k (set-cdr p nil)) side)
      (clrhash side))))

(defun %gethash-pair (key ht)
  "The (KEY . VALUE) cons that holds KEY in HT, or NIL.  PUTHASH on a present
   key updates that cons IN PLACE and the bucket index shares it, so a holder
   of the cons sees every later PUTHASH of KEY (not a REMHASH).  The search is
   GETHASH's, copied rather than shared so GETHASH keeps its zero-call hot
   path -- keep the two in step."
  (let ((found-pair nil)
        (use-linear t)
        (holder (let ((c (cdr ht)))          ; %ht-bucket-holder, inlined
                  (if (and (consp c) (eq (car c) (%ht-tag)))
                      (car (cdr (cdr (cdr (cdr (cdr c))))))
                      nil))))
    (when holder
      (let ((vec (car holder)))
        (when (null vec)
          ;; still small: build the index once the table crosses the threshold
          ;; -- 32 entries, or 8 for a STRING key: scanning compares each
          ;; same-length name with STRING=, and a package's small symbol
          ;; tables are these (a FIND-SYMBOL miss in CL-USER, for every symbol
          ;; printed with a package prefix, was a third of cl-bench FPRINT)
          (when (let ((n (car (cdr holder))))
                  (or (>= n 32) (and (>= n 8) (stringp key))))
            (setq vec (%ht-read-build-index ht holder))))
        (when (consp vec)
          ;; A compact dict keeps its keys and values packed, with no conses:
          ;; the pair is made on demand and kept in the table's PAIR SIDE
          ;; (*%HT-PAIR-SIDES*), which PUTHASH and REMHASH keep in step.
          (return-from %gethash-pair (%ht-dict-pair key ht)))
        (when (and vec (not (eq vec -424242001)))
          (if (and (fixnump key) (not (and (cdr (cdr holder)) (not (eq (cdr (cdr holder)) t)) (eq (cdr (cdr holder)) :equalp))))
              ;; FIXNUM FAST PATH, fully inline (same mix as %ht-hash): this is
              ;; every SYMBOL-VALUE / SET-SYMBOL-VALUE of a special, every
              ;; keyword literal and every name-hash keyed compiler table.
              (let* ((k (if (< key 0) (- key) key))
                     (h (logand (logxor k (logxor (ash k -8) (ash k -16)))
                                (- (%prim-array-length vec) 1)))
                     (cur (%word-aref vec h)))
                (setq use-linear nil)
                (loop
                  (when (null cur) (return nil))
                  (let ((e (car cur)))
                    (when (eq (car e) key) (setq found-pair e) (return nil)))
                  (setq cur (cdr cur))))
              ;; O(1) bucket path.  A :NOHASH key falls through to the linear
              ;; path -- unless it is an object key of an EQ/EQL table and the
              ;; ADDRESS INDEX can serve it on this thread.
              (let ((r (%ht-bucket-find vec key (cdr (cdr holder)))))
                (if (eq r -424242001)
                    (when (and (null (cdr (cdr holder))) (%ht-addr-key-p key))
                      (let ((v2 (%ht-addr-vec ht holder)))
                        (when v2
                          (setq use-linear nil)
                          (setq found-pair (%ht-bucket-find v2 key nil t)))))
                    (progn
                      (setq use-linear nil)
                      (setq found-pair r))))))))
    (when use-linear
      ;; Linear alist path (legacy / small / nohash table / :nohash key).
      (setq found-pair (%ht-linear-find ht key)))
    ;; a small table's own alist cons: entered in the side, so it stays the
    ;; key's pair when the table becomes a dict (a pinned table never does)
    (when (and found-pair (not (%ht-pinned-p ht)))
      (let ((side (%ht-pair-side ht t)))
        (unless (gethash key side) (puthash key side found-pair))))
    found-pair))

(defun puthash (key ht value)
  "Set KEY to VALUE in hash table HT. Returns VALUE.
   A large table is a compact dict (see %HTD-FIND); a small or pinned one keeps
   the authoritative CAR alist and (pinned) the O(1) bucket index, + the
   holder's entry count."
  ;; a pair handed out for KEY (%GETHASH-PAIR, *%HT-PAIR-SIDES*) sees VALUE
  ;; only a table that has handed out pairs has a side: look for HT in the list here, not in two calls
  (when (and *%ht-pair-sides* (%ht-has-pair-side-p ht))
    (%ht-pair-set ht key value))
  (let* ((holder (%ht-bucket-holder ht))
         (vec (and holder (%ht-active-vec-h ht holder))))
    (when (consp vec)
      (let* ((strcmp? (%ht-h-strcmp holder)) (n (%htd-find ht vec key strcmp?)))
        (cond
          ;; a key the dict cannot hold: on the table's alist (see above)
          ((eq n (%ht-nohash))
           (let ((pair (%ht-linear-find ht key)))
             (if pair
                 (progn (%publish-fence) (set-cdr pair value))
                 (let ((new-head (cons (cons key value) (car ht))))
                   (%publish-fence)
                   (set-car ht new-head)
                   (%ht-h-set-count holder (+ (%ht-h-count holder) 1)))))
           (return-from puthash value))
          (n (%publish-fence)
             (%ht-vec-set (cdr vec) (+ 3 (+ n n)) value)
             (return-from puthash value))
          (t (return-from puthash
               ;; an object key: %HTD-FIND found its miss by address, which only such a key reaches
               (%htd-add ht holder key value strcmp? (%ht-eq-object-key-p key strcmp?))))))))
  (let* ((holder (let ((c (cdr ht)))          ; %ht-bucket-holder, inlined
                   (if (and (consp c) (eq (car c) (%ht-tag)))
                       (car (cdr (cdr (cdr (cdr (cdr c))))))
                       nil)))
         (vec (and holder (%ht-active-vec-h ht holder)))
         (strcmp? (and vec (%ht-h-strcmp holder)))
         (addr? nil)
         (existing (and vec
                        (if (and (fixnump key) (not (and strcmp? (not (eq strcmp? t)) (eq strcmp? :equalp))))
                            ;; fixnum fast path (mirrors GETHASH)
                            (let* ((k (if (< key 0) (- key) key))
                                   (h (logand (logxor k (logxor (ash k -8) (ash k -16)))
                                              (- (%prim-array-length vec) 1)))
                                   (cur (%word-aref vec h))
                                   (r nil))
                              (loop
                                (when (null cur) (return nil))
                                (let ((e (car cur)))
                                  (when (eq (car e) key) (setq r e) (return nil)))
                                (setq cur (cdr cur)))
                              r)
                            (%ht-bucket-find vec key strcmp?)))))
    ;; An object key of an EQ/EQL table: the ADDRESS INDEX, when it can serve.
    (when (and vec (eq existing (%ht-nohash)) (null strcmp?) (%ht-addr-key-p key))
      (let ((v2 (%ht-addr-vec ht holder)))
        (when v2
          (setq vec v2 addr? t existing (%ht-bucket-find v2 key nil t)))))
    (cond
      ;; ---- Bucket path: key IS bucketable and already present → update. ----
      ((and vec existing (not (eq existing (%ht-nohash))))
       (%publish-fence)
       (set-cdr existing value)               ; update shared pair in place
       value)
      ;; ---- Bucket path: key IS bucketable and absent → add + index. ----
      ((and vec (null existing))
       (let* ((epoch (and addr? (car (%ht-addr-cell ht))))
              (new-pair (cons key value))
              (new-head (cons new-pair (car ht))))
         (%publish-fence)
         (set-car ht new-head)
         (%ht-h-set-count holder (+ (%ht-h-count holder) 1))
         ;; Keep chains short: once the table holds more than 2 entries per
         ;; bucket, rebuild the index at the next power of two (the rebuild
         ;; walks the alist, which already contains NEW-PAIR).
         (cond
           ((and (> (%ht-h-count holder) (* 2 (%prim-array-length vec)))
                 (< (%prim-array-length vec) (%ht-max-buckets)))
            (%ht-rebuild-index ht holder strcmp?))
           ;; the two conses above may have collected region 0: the key's
           ;; address is no longer the one the index was built for
           ((and addr? (not (eql epoch (%ht-addr-epoch))))
            (%ht-addr-stale ht))
           (t (%ht-bucket-put vec key new-pair strcmp? addr?)))
         value))
      ;; ---- Linear alist path (legacy / small / nohash table, OR a :NOHASH
      ;;      key under an active bucket).  Also bumps the holder count so a
      ;;      small explicit-:TEST table can later flip to the bucket index. ----
      ((and holder (eq (car holder) (%ht-nohash)) (%ht-custom ht))
       (%ht-custom-put ht (%ht-custom ht) key value))
      (t
       (let ((pair (%ht-linear-find ht key)))
         (if pair
             (progn
               (%publish-fence)
               (set-cdr pair value)
               value)
             (let* ((new-pair (cons key value))
                    (new-head (cons new-pair (car ht))))
               (%publish-fence)
               (set-car ht new-head)
               (when holder (%ht-h-set-count holder (+ (%ht-h-count holder) 1)))
               ;; an object key the address index now lacks
               (when vec (%ht-addr-stale ht))
               value)))))))

(defvar *%ht-pinned-pairs* nil
  "Hash tables whose (key . value) PAIRS are cached outside the table -- the
   symbol-function table: the JIT bridge and the interpreter's call cells keep
   a name's pair, relying on PUTHASH updating it in place.  REMHASH never
   reuses such a table's pair for another entry (its O(1) path does exactly
   that) and clears the removed pair's value, so a cache holding it resolves
   the name again.")

(defun remhash (key ht)
  "Remove KEY from hash table HT. Returns T if removed, NIL otherwise.
   Keeps the bucket index (if any) and the holder count in sync."
  ;; WITH A BUCKET INDEX the pair is found there: an absent key answers NIL
  ;; without touching the alist, and a present one is unlinked by its IDENTITY
  ;; (one EQ per link) instead of calling the table's test on every entry --
  ;; cl-bench's HTABLE-SET+REMOVE removed the oldest of 16k string keys, 16k
  ;; STRING= calls deep, 3800x SBCL.
  ;; a pair handed out for KEY (%GETHASH-PAIR) is cleared and forgotten
  (when (and *%ht-pair-sides* (%ht-has-pair-side-p ht))
    (%ht-pair-forget ht key))
  (let* ((holder (%ht-bucket-holder ht))
         (vec (and holder (%ht-active-vec-h ht holder))))
    (when (consp vec)
      ;; compact dict, O(1): the key slot becomes the marker, then the value goes
      (let* ((strcmp? (%ht-h-strcmp holder)) (n (%htd-find ht vec key strcmp?)))
        (if (and n (not (eq n (%ht-nohash))))
            (let ((e (cdr vec)))
              (when (%ht-eq-object-key-p key strcmp?)       ; held by address: one fewer object key
                (%ht-vec-set e 1 (- (%word-aref e 1) 1)))
              (%ht-vec-set e (+ 2 (+ n n)) e)
              (%ht-vec-set e (+ 3 (+ n n)) nil)
              (%ht-h-set-count holder (- (%ht-h-count holder) 1))
              (return-from remhash t))
            (if (eq n (%ht-nohash))
                ;; a key the alist holds (see above)
                (let ((pair (%ht-linear-find ht key)))
                  (if (null pair)
                      (return-from remhash nil)
                      (let ((entries (car ht)))
                        (if (eq (car entries) pair)
                            (set-car ht (cdr entries))
                            (let ((prev entries) (cur (cdr entries)))
                              (loop
                                (when (null cur) (return nil))
                                (when (eq (car cur) pair) (set-cdr prev (cdr cur)) (return nil))
                                (setq prev cur)
                                (setq cur (cdr cur)))))
                        (%ht-h-set-count holder (- (%ht-h-count holder) 1))
                        (return-from remhash t))))
                (return-from remhash nil)))))
    (when vec
      (let* ((strcmp? (%ht-h-strcmp holder))
             (pair (%ht-bucket-find vec key strcmp?))
             (addr? nil))
        ;; an object key of an EQ/EQL table: the ADDRESS INDEX, when it can serve
        (when (and (eq pair (%ht-nohash)) (null strcmp?) (%ht-addr-key-p key))
          (let ((v2 (%ht-addr-vec ht holder)))
            (when v2 (setq vec v2 addr? t pair (%ht-bucket-find v2 key nil t)))))
        (cond
          ((null pair) (return-from remhash nil))
          ((consp pair)
           (let* ((entries (car ht))
                  (head (car entries))
                  ;; the NEWEST entry's bucket cell, when it is in this index
                  (e0 (and (not (eq head pair))
                           (%ht-bucket-cell vec (car head) strcmp? addr?))))
             (cond
               ((eq head pair) (set-car ht (cdr entries)))
               ((and (consp e0) (eq (car e0) head)
                     (not (%ht-pinned-p ht)))
                ;; O(1): the newest entry moves into PAIR's cell and the head
                ;; cell is dropped.  Unlinking PAIR itself meant walking the
                ;; alist to it -- linear in the table: cl-bench HTABLE-SET+
                ;; REMOVE removes keys prefilled 16k entries deep, 74x SBCL,
                ;; 70 us a REMHASH at 32k entries.  Every walker still sees
                ;; each live entry once: the moved one was the head, already
                ;; behind an iteration that is removing its current entry.
                ;; A bucket chain holds the alist pairs themselves: take
                ;; PAIR out of KEY's chain first (that may rebuild the chain
                ;; HEAD is in, so find HEAD's cell again after), then PAIR
                ;; takes HEAD's contents and HEAD's chain cell points at it.
                (%ht-bucket-rem vec key strcmp? addr?)
                (setq e0 (%ht-bucket-cell vec (car head) strcmp? addr?))
                (%publish-fence)
                (set-car pair (car head))
                (set-cdr pair (cdr head))
                (when (and (consp e0) (eq (car e0) head)) (set-car e0 pair))
                (set-car ht (cdr entries)))
               (t
                (let ((prev entries) (cur (cdr entries)))
                  (loop
                    (when (null cur) (return nil))
                    (when (eq (car cur) pair)
                      (set-cdr prev (cdr cur))
                      (return nil))
                    (setq prev cur)
                    (setq cur (cdr cur)))))))
           (%ht-bucket-rem vec key strcmp? addr?)
           (%ht-h-set-count holder (- (%ht-h-count holder) 1))
           (when (%ht-pinned-p ht)
             (set-cdr pair nil))
           (return-from remhash t))))))
  (let ((custom (%ht-custom ht)))
    (when custom (return-from remhash (%ht-custom-rem ht custom key))))
  (let* ((entries (car ht))
         (cmp (%ht-keytest ht))
         (holder (%ht-bucket-holder ht))
         (vec (and holder (%ht-active-vec-h ht holder)))
         (removed nil))
    (cond
      ((null entries) (setq removed nil))
      ((funcall cmp (car (car entries)) key)
       (set-car ht (cdr entries))
       (setq removed t))
      (t
       (let ((prev entries) (cur (cdr entries)))
         (loop
           (when (null cur) (return nil))
           (when (funcall cmp (car (car cur)) key)
             (set-cdr prev (cdr cur))
             (setq removed t)
             (return t))
           (setq prev cur)
           (setq cur (cdr cur))))))
    (when removed
      (when vec (%ht-bucket-rem vec key (%ht-h-strcmp holder)))
      (when holder (%ht-h-set-count holder (- (%ht-h-count holder) 1)))
      ;; an object key may still sit in the address index
      (when vec (%ht-addr-stale ht)))
    removed))

(defun %ht-alist-oldest-first (alist)
  "A fresh copy of ALIST's spine (a table's alist is newest first) in insertion
   order; the (KEY . VALUE) conses are the table's own."
  (let ((acc nil) (cur alist))
    (loop
      (when (null cur) (return acc))
      (setq acc (cons (car cur) acc))
      (setq cur (cdr cur)))))

;;; ITERATION ORDER IS INSERTION ORDER, as on SBCL.  CLHS leaves it unspecified,
;;; but portable code relies on SBCL's: a JSON object built in a hash table
;;; serialises its keys in the order they were stored (cl-deposits' proofs, whose
;;; byte-exact JSON is a shared test vector, came out with their keys reversed).
;;; MAPHASH, %MAPHASH-IMPL, %HT-PAIRS (LOOP's HASH-KEYS / HASH-VALUES and the
;;; inline MAPHASH) and WITH-HASH-TABLE-ITERATOR all walk oldest first: a compact
;;; dict's packed entries in order, then the keys it keeps on its alist.

(defun maphash (fn ht)
  "Call FN with each key-value pair in HT, oldest first (insertion order)."
  (let* ((holder (%ht-bucket-holder ht))
         (d (and holder (%ht-h-vec holder))))
    (if (consp d)
        (let* ((e (cdr d)) (used (%word-aref e 0)) (j 0)
               (rest (%ht-alist-oldest-first (car ht))))
          (declare (type fixnum used j))
          (loop
            (when (>= j used) (return nil))
            (let ((k (%word-aref e (+ 2 (+ j j)))))
              (unless (eq k e)
                (funcall fn k (%word-aref e (+ 3 (+ j j))))))
            (setq j (+ j 1)))
          (loop
            (when (null rest) (return nil))
            (let ((pair (car rest))) (funcall fn (car pair) (cdr pair)))
            (setq rest (cdr rest))))
        (let ((cur (%ht-alist-oldest-first (car ht))))
          (loop
            (when (null cur) (return nil))
            (let ((pair (car cur)))
              (funcall fn (car pair) (cdr pair)))
            (setq cur (cdr cur)))))))

;;; -------- ANSI hash-table accessors (added 2026-04-27) --------
;;;
;;; The legacy MAKE-HASH-TABLE above creates (cons nil nil) — equal-keyed,
;;; no recorded test/size/threshold.  These accessors return ANSI-required
;;; defaults for legacy tables; for tables created via the metadata-aware
;;; path (cl-eval.lisp's make-hash-table-args, exposed at runtime as the
;;; CL `MAKE-HASH-TABLE`), they pull the real values from the cdr.


(defun %ht-meta (ht)
  "Return the (test rsize rthresh size) tail-cons, or NIL for legacy."
  (let ((c (cdr ht)))
    (if (and (consp c) (eql (car c) (%ht-tag)))
        (cdr c)
        nil)))

(defun hash-table-p (ht)
  "True iff HT is a hash-table created by MAKE-HASH-TABLE.
   Requires the (cons alist (cons %ht-tag meta)) shape — every table
   MAKE-HASH-TABLE now produces (incl. the 0-arg path) is tagged, so an
   arbitrary cons such as (cons X nil) or a 1-element list no longer
   false-positives."
  (and (consp ht)
       (let ((c (cdr ht)))
         (and (consp c) (eql (car c) (%ht-tag))))))

;;; CL's view of CONSP / LISTP / ATOM, for code compiled at RUNTIME (library and
;;; user code; see COMPILE-CONSP).  A hash table is a cons underneath, which
;;; the image's own code relies on; CLHS makes HASH-TABLE and LIST disjoint,
;;; and portable code dispatches on it -- jzon's object parser took a table for
;;; a list and every JSON object failed with a TYPE-ERROR.
(defun %prim-simple-string-p (x) (%prim-simple-string-p x))
(defun %lowtag (x) (%lowtag x))   ; compiled inline (compiler.lisp)   ; compiled inline (compiler.lisp)
(defun %prim-u8-vector-p (x) (%prim-u8-vector-p x))   ; compiled inline (compiler.lisp)
(defun %prim-simple-vector-p (x) (%prim-simple-vector-p x))   ; compiled inline (compiler.lisp)
(defun %raw-consp (x) (consp x))   ; image code: CONSP is the raw tag test
;;; CL's CONSP for runtime-compiled code: not a hash table, nor a package,
;;; stream, readtable, random state or method (an object marker in the CAR:
;;; compiler *OBJECT-MARKER-CODES*).  Keep in step with %RT-CONSP-EXPANSION.
(defun %rt-consp (x)
  (and (consp x) (not (hash-table-p x))
       (let ((a (car x)))
         (not (or (eq a (%marker :package)) (eq a (%marker :stream))
                  (eq a (%marker :readtable)) (eq a (%marker :random-state))
                  (eq a (%marker :method)))))))
(defun %rt-listp (x) (or (null x) (%rt-consp x)))
(defun %rt-atom (x) (not (%rt-consp x)))

(defun %check-hash-table (x)
  (if (hash-table-p x) x (error 'type-error :datum x :expected-type 'hash-table)))

(defun hash-table-test (ht)
  "Return the test designator for HT — one of EQ EQL EQUAL EQUALP.
   0-arg tables carry a NIL test slot (see MAKE-HASH-TABLE) and report
   EQL (the ANSI default)."
  (let ((m (%ht-meta (%check-hash-table ht))))
    (if (and m (car m)) (car m) 'eql)))

(defun hash-table-rehash-size (ht)
  "Return the rehash-size of HT (default 2)."
  (let ((m (%ht-meta (%check-hash-table ht))))
    (if (and m (consp (cdr m))) (car (cdr m)) 2)))

(defun hash-table-rehash-threshold (ht)
  "Return the rehash-threshold of HT (default 1)."
  (let ((m (%ht-meta (%check-hash-table ht))))
    (if (and m (consp (cdr m)) (consp (cddr m))) (car (cddr m)) 1)))

(defun hash-table-size (ht)
  "Return the declared size of HT (default 16).
   Tolerates both the legacy improper meta tail (test rsize rthresh . SIZE)
   and the new proper 5-list (test rsize rthresh SIZE bucket-holder)."
  (let ((m (%ht-meta (%check-hash-table ht))))
    (if (and m (consp (cdr m)) (consp (cddr m)))
        (let ((sz-cell (cddr (cdr m))))   ; (cdddr m)
          (if (consp sz-cell)
              (car sz-cell)               ; proper 5-list: 4th element
              sz-cell))                   ; legacy improper: the tail itself
        16)))

;;; -------- O(1) bucket index over the alist (large equal/eq/eql tables) ----
;;; Modus's hash table keeps its authoritative alist in the CAR so that
;;; maphash / hash-table-count / the several internal callers that car/set-car
;;; the alist directly keep working unchanged.  For TABLES CREATED WITH AN
;;; EXPLICIT :TEST (never direct-car'd internally) we additionally maintain a
;;; 256-bucket name->pair index in the metadata's bucket-holder, built lazily
;;; once the table crosses %HT-BUCKET-THRESHOLD entries.  This turns the
;;; O(n) gethash/puthash alist scan into ~O(1) — the ASDF `ensure-package`
;;; define-package wall was ~10s per 1000-key equal table (O(n^2) probing).
;;; Small tables (the overwhelming majority, incl. every boot-time table)
;;; stay on the pure-alist path: the bucket-holder is only present on
;;; explicit-:TEST tables, and only activated past the threshold.


(defun %ht-bucket-threshold () 32)

;;; Bucket-holder layout: (vec-or-flag count . strcmp?).
;;;   car  = vector | nil (small/unbuilt) | :nohash (bucketing disabled)
;;;   cadr = entry count (fixnum)
;;;   cddr = STRCMP? — T iff string keys compare by CONTENT (EQUAL tables);
;;;          NIL otherwise (EQ/EQL → string keys are identity, so NOT bucketed).
;;; Storing the precomputed STRCMP? boolean (not the test symbol) lets the hot
;;; path avoid a per-op (eq test 'equal) symbol compare and a HASH-TABLE-TEST
;;; meta walk — that overhead is what erased the bucket win.


;;; THE STRING HASH (EQUAL tables, SXHASH): four FNV-1a lanes over the characters in turn -- character I goes to
;;; lane I mod 4 -- then the lanes and the length folded into one and avalanched.  One FNV-1a chain is a multiply
;;; waiting on the multiply before it, six cycles a character however it is compiled: 115 ns for a 59-character
;;; name, where SBCL's SXHASH takes 35.  Four chains run side by side and the loop's own cost is paid once per
;;; four characters.  Only character CODES enter, so equal strings hash equally in every representation (narrow
;;; #x13, wide #x31, 32-bit #x15), as an EQUAL table needs; every value is 32 bits, every product below 2^58.
;;; FNV's low bits hear only the low bits of what went in, and the bucket index IS the low bits: the final XOR of
;;; the high half down is what makes them depend on all of it.

(declaim (optimize (safety 0)))     ; every index is below the length
(defun %string-hash (key)
  "The 32-bit hash of plain string KEY's characters (see above)."
  (declare (optimize (speed 3)))
  ;; the character FIRST in each LOGXOR: the lane, a variable, then loads beside it; the
  ;; other way round the lane was pushed and popped around the character's load
  (let* ((len (array-length key)) (end (- len (logand len 3))) (i 0)
         (a 2166136261) (b 3735928559) (c 1103515245) (d 2654435769))
    (declare (type (unsigned-byte 56) len end i)
             (type (unsigned-byte 32) a b c d))
    (if (%prim-base-string-p key)
        (progn
          (loop
            (when (>= i end) (return nil))
            (setq a (logand (* (logxor (the (unsigned-byte 32) (%u8-ref key i)) a) 16777619) #xFFFFFFFF))
            (setq b (logand (* (logxor (the (unsigned-byte 32) (%u8-ref key (+ i 1))) b) 16777619) #xFFFFFFFF))
            (setq c (logand (* (logxor (the (unsigned-byte 32) (%u8-ref key (+ i 2))) c) 16777619) #xFFFFFFFF))
            (setq d (logand (* (logxor (the (unsigned-byte 32) (%u8-ref key (+ i 3))) d) 16777619) #xFFFFFFFF))
            (setq i (+ i 4)))
          (loop
            (when (>= i len) (return nil))
            (setq a (logand (* (logxor (the (unsigned-byte 32) (%u8-ref key i)) a) 16777619) #xFFFFFFFF))
            (setq i (+ i 1))))
        (if (%prim-string32-p key)
            (progn
              (loop
                (when (>= i end) (return nil))
                (setq a (logand (* (logxor (the (unsigned-byte 32) (%c32-ref key i)) a) 16777619) #xFFFFFFFF))
                (setq b (logand (* (logxor (the (unsigned-byte 32) (%c32-ref key (+ i 1))) b) 16777619) #xFFFFFFFF))
                (setq c (logand (* (logxor (the (unsigned-byte 32) (%c32-ref key (+ i 2))) c) 16777619) #xFFFFFFFF))
                (setq d (logand (* (logxor (the (unsigned-byte 32) (%c32-ref key (+ i 3))) d) 16777619) #xFFFFFFFF))
                (setq i (+ i 4)))
              (loop
                (when (>= i len) (return nil))
                (setq a (logand (* (logxor (the (unsigned-byte 32) (%c32-ref key i)) a) 16777619) #xFFFFFFFF))
                (setq i (+ i 1))))
            (progn
              (loop
                (when (>= i end) (return nil))
                (setq a (logand (* (logxor (the (unsigned-byte 32) (%word-aref key i)) a) 16777619) #xFFFFFFFF))
                (setq b (logand (* (logxor (the (unsigned-byte 32) (%word-aref key (+ i 1))) b) 16777619) #xFFFFFFFF))
                (setq c (logand (* (logxor (the (unsigned-byte 32) (%word-aref key (+ i 2))) c) 16777619) #xFFFFFFFF))
                (setq d (logand (* (logxor (the (unsigned-byte 32) (%word-aref key (+ i 3))) d) 16777619) #xFFFFFFFF))
                (setq i (+ i 4)))
              (loop
                (when (>= i len) (return nil))
                (setq a (logand (* (logxor (the (unsigned-byte 32) (%word-aref key i)) a) 16777619) #xFFFFFFFF))
                (setq i (+ i 1))))))
    (setq a (logand (* (logxor a b) 16777619) #xFFFFFFFF))
    (setq a (logand (* (logxor a c) 16777619) #xFFFFFFFF))
    (setq a (logand (* (logxor a d) 16777619) #xFFFFFFFF))
    (setq a (logand (* (logxor a (logand len #xFFFFFFFF)) 16777619) #xFFFFFFFF))
    (setq a (logxor a (ash a -16)))
    (setq a (logand (* a 16777619) #xFFFFFFFF))
    (logxor a (ash a -15))))
(declaim (optimize (safety 1)))

(defun %ht-hash (key strcmp? mask)
  "Cheap bucket index for KEY, or :NOHASH for a key we can't index by structure.
   STRINGS are only bucketed when STRCMP? (EQUAL tables, content compare); under
   EQ/EQL distinct string objects with equal contents are DISTINCT keys, so
   string keys are :NOHASH there (correct linear fallback).  Fixnums / chars /
   symbols / nil / t index identically under all tests (immediates / interned).
   String hash is CASE-SENSITIVE.  MASK = bucket-count minus one (the
   bucket vector is a power of two in length and GROWS with the table)."
  (cond
    ;; STRCMP? is NIL (EQ/EQL), T (EQUAL) or :EQUALP, and every test of it in
    ;; this file rules out NIL and T BEFORE it evaluates the keyword: in an
    ;; image without static keywords (modus-sh) `:equalp' is a call to
    ;; %INTERN-KEYWORD, whose own table lookup comes back here -- the
    ;; recursion that overflowed modus-sh's stack at boot from 65bc8ab2 on.
    ((and strcmp? (not (eq strcmp? t)) (eq strcmp? :equalp)) (logand (%ht-equalp-hash key 0) mask))
    ;; FIXNUM FIRST: every special-variable read and write probes the globals
    ;; table with one (%GV-CELL), and it used to pass two string tests to get
    ;; here.  The mix is the one documented at the fixnum clause below.
    ((fixnump key)
     (let ((k (if (< key 0) (- key) key)))
       (logand (logxor k (logxor (ash k -8) (ash k -16))) mask)))
    ;; A string that is not a RAW string -- an adjustable / fill-pointer /
    ;; displaced one, whose object is an array header -- is hashed by its
    ;; contents through a simple copy.  The branch below reads RAW slots
    ;; 0..LENGTH-1 with %PRIM-AREF, which on a header runs past its few slots
    ;; into whatever follows: ANSI's universe (SIMPLE-BASE-STRING 32) wrapper
    ;; faulted in GENERIC-MULTIPLY once the eval cache began hashing list keys
    ;; that contain one (THE.8/9, ELT.ERROR.5).  Equal contents, equal hash.
    ((and strcmp? (stringp key) (not (and (%prim-stringp key) (not (%mda-p key)))))
     (let ((c (copy-seq key)))
       (if (and (%prim-stringp c) (not (%mda-p c)))
           (%ht-hash c t mask)
           (%ht-nohash))))
    ((stringp key)
     (if strcmp?
         ;; THE STRING HASH MUST STAY IN FIXNUMS AT THE TARGET'S WIDTH, like the
         ;; fixnum branch below.  FNV-1a's offset basis 2166136261 and prime
         ;; 16777619 are fixnums at 62 bits and BIGNUMS at 30: on a 32-bit port
         ;; every EQUAL-table string key went through bignum arithmetic, and on
         ;; RV32 the "bucket index" came back as a heap object -- the first
         ;; hosted RV32 CL image faulted in %HT-BUCKET-FIND before printing a
         ;; byte.  So at 30 bits it is h = (h*31 + c) mod 2^22, written as
         ;; ((h << 5) - h + c) with NO multiply: a 30-bit build sends any `*'
         ;; whose operands might overflow to GENERIC-MULTIPLY (see
         ;; emit-arith-pair), and h*31 per character through the bignum path
         ;; exhausted the heap.  Every intermediate here is below 2^28.  The
         ;; 64-bit path is FNV-1a exactly as before.
         (if (> +fixnum-bits+ 32)
             (logand (%string-hash key) mask)
             (let ((h 1162397) (len (array-length key)) (i 0))   ; #x11BC9D
               (loop
                 (when (>= i len) (return nil))
                 (setq h (logand (+ (- (ash h 5) h) (%prim-aref key i)) #x3FFFFF))
                 (setq i (+ i 1)))
               (logand h mask)))
         (%ht-nohash)))
    ;; MIX the fixnum, do not truncate it.  `(logand key 255)' keeps only the
    ;; low 8 bits, and the single biggest user of a fixnum-keyed EQL table is
    ;; the INTERPRETER's memory model, whose keys are ADDRESSES — whose low
    ;; 3-4 bits are always zero by alignment.  Truncation therefore mapped
    ;; every address into 32 of the 256 buckets (16 when 16-byte aligned) and
    ;; every access linearly scanned a chain 8-16x too long.  Measured on the
    ;; x64 CLI, 8000 keys x 200 probes, varying ONLY the key spacing:
    ;;     stride  1 (256 buckets used) -> 1 s
    ;;     stride  8 ( 32 buckets used) -> 4 s
    ;;     stride 16 ( 16 buckets used) -> 8 s
    ;; i.e. time scales inversely with the bucket count actually reached.
    ;;
    ;; Folding the high bits down mixes the alignment zeros away while staying
    ;; branch-free and allocation-free (all intermediates stay fixnums, so no
    ;; bignum path and nothing to collect).  Must agree between %ht-bucket-find
    ;; and %ht-bucket-put — both call THIS function, so they cannot diverge.
    ;; (That clause is now the FIRST one, above.)
    ((characterp key) (logand (char-code key) mask))
    ((null key) 17)
    ((eq key t) 19)
    ((%cl-sym-p key) (logand (%cl-sym-hash key) mask))
    ((%native-mvm-sym-p key) (logand (%native-mvm-sym-hash key) mask))
    ;; A KEYWORD (a #x53 object, interned by its name hash, which is slot 0) by that hash.  It
    ;; was neither predicate above's: :NOHASH -- the linear path for a keyword key of any table,
    ;; and inside a list key the constant 11, so (:F32 . 6144) and (:I64 . 6144) collided, after
    ;; a PATHNAMEP of each keyword.
    ((and (not (consp key)) (= (obj-subtag key) #x53)) (logand (%word-aref key 0) mask))
    ;; A LIST key in an EQUAL table hashes by structure.  Without this every
    ;; cons key was :NOHASH, and one of them sent the whole table down the
    ;; linear path for good: 4000 (list i j) inserts took 0.9 s (SBCL 1 ms).
    ;; EQ/EQL tables keep identity semantics, so conses stay :NOHASH there.
    ((and strcmp? (consp key)) (logand (%ht-cons-hash key 0) mask))
    ;; A PATHNAME key in an EQUAL table hashes by its namestring, which is what
    ;; EQUAL compares (%EQUAL-OTHER).  :NOHASH sent the table down the linear path
    ;; for good, each probe a NAMESTRING pair per entry: 3000 pathname keys took
    ;; 41 s, and cortez's per-file tables made a corpus load crawl.
    ((and strcmp? (pathnamep key)) (%ht-hash (namestring key) strcmp? mask))
    ;; A FLOAT, A BIGNUM, A RATIO, A COMPLEX by its value, under every test, and a BIT VECTOR of an
    ;; EQUAL table by its bits.  They were :NOHASH, so one such key had the whole table scanned for
    ;; good: 8 to 33 us a lookup among 300.  (An EQ table may so find a number that is EQL.)
    ((numberp key) (logand (%ht-equalp-real-hash (if (realp key) key (realpart key))) mask))
    ((and strcmp? (bit-vector-p key)) (logand (%ht-equalp-vec-hash key 0) mask))
    (t (%ht-nohash))))

(defun %ht-equal-key-p (key)
  "A key, not a string, that an EQUAL table compares with EQUAL: what %HT-HASH hashes by its contents."
  (or (consp key) (pathnamep key) (bit-vector-p key)))

(defun %ht-same-key (k key)
  "K is the key KEY, one compared by identity or, a number, by EQL."
  (or (eq k key) (and (not (fixnump key)) (numberp key) (eql k key))))

;;; Structural hash for cons keys of EQUAL tables.  It must give EQUAL keys
;;; equal hashes and terminate on anything: at most 32 elements of a list and 3
;;; levels of nesting are read, the rest is a constant.  All arithmetic stays
;;; below 2^27 (fixnums on a 30-bit port too, as the string hash).  Conses that
;;; are OTHER objects underneath -- hash tables -- hash to a
;;; constant: EQUAL treats them by identity in CL and their contents change
;;; while they are keys, so a hash of their structure would go stale.
(defun %ht-mix (h v) (logand (+ (- (ash h 5) h) v) #x3FFFFF))

(defun %ht-equalp-hash (x depth)
  "Hash for EQUALP tables: EQUALP keys hash alike.  Reals by FLOOR (= reals
   have equal floors: 1, 1.0 and 3/3 collide as they must); characters and
   string elements case-folded; any vector -- a string included, since
   (equalp \"ab\" #(#\\a #\\b)) -- by length and its first 32 and last 32
   elements; a list by its first 32 elements, 3 levels deep.  Everything EQUALP can see
   into otherwise (structures, hash tables, multi-dimensional arrays) hashes
   to a constant: correct, merely less spread.  Below 2^27 throughout."
  (cond
    ((fixnump x) (%ht-equalp-real-hash x))
    ((characterp x) (char-code (char-upcase x)))
    ((null x) 17)
    ((eq x t) 19)
    ((stringp x) (%ht-equalp-vec-hash x depth))
    ((and (consp x) (not (%ht-opaque-cons-p x)))
     (if (< depth 3)
         (let ((h 7) (n 0) (c x))
           (loop
             (cond ((not (consp c))
                    (return (%ht-mix h (if (null c) 0 (%ht-equalp-hash c (+ depth 1))))))
                   ((>= n 32) (return (%ht-mix h 23))))
             (setq h (%ht-mix h (%ht-equalp-hash (car c) (+ depth 1))))
             (setq c (cdr c) n (+ n 1))))
         29))
    ((consp x) 31)
    ((realp x) (%ht-equalp-real-hash x))
    ;; A complex is = to a real when its imaginary part is zero, and = numbers
    ;; have = real parts.
    ((numberp x) (%ht-equalp-real-hash (realpart x)))
    ((%cl-sym-p x) (logand (%cl-sym-hash x) #x3FFFFF))
    ((%native-mvm-sym-p x) (logand (%native-mvm-sym-hash x) #x3FFFFF))
    ((and (not (consp x)) (= (obj-subtag x) #x53)) (logand (%word-aref x 0) #x3FFFFF))   ; a keyword (%HT-HASH)
    ;; Bit vectors too: #*101 is EQUALP to #(1 0 1).
    ((vectorp x) (%ht-equalp-vec-hash x depth))
    (t 41)))

(defun %ht-equalp-real-hash (x)
  "= reals hash alike.  A finite real hashes by F = FLOOR(x * 2^20), folded as
   |F| xor |F|>>20: exact scaling for floats and ratios, so 1/2, 0.5 and
   0.5d0 collide, while fractional floats still spread (a plain FLOOR put
   every key in [0,1) in one bucket -- cl-bench MIXBAG's vectors differ only
   in such a float).  Integers take the same formula without the scaling
   (%HT-EQP-INT-HASH); floats past 2^52 are integral and go there too.
   Infinities and NaN (= to nothing) hash to a constant."
  (cond
    ((fixnump x) (%ht-eqp-int-hash x))
    ((integerp x) (%ht-eqp-int-hash x))
    ((and (not (consp x)) (or (eq (obj-subtag x) #x60) (eq (obj-subtag x) #x64)))
     (%ht-float-real-hash x))
    ((and (floatp x) (or (/= x x) (and (/= x 0) (= x (* x 2))))) 47)
    ((and (floatp x) (>= (abs x) 4503599627370496.0)) (%ht-eqp-int-hash (floor x)))
    (t (let* ((f (floor (* x 1048576))) (a (if (< f 0) (- f) f)))
         (logand (logxor a (ash a -20)) #x3FFFFF)))))

;;; The same hash for a double or single float (both box an IEEE64 payload in
;;; four 16-bit slots), computed from the bits: x = M * 2^K, M the 53-bit
;;; significand.  The generic path ran six boxed float operations (NaN and
;;; infinity tests, ABS, * 2^20, FLOOR) a key -- most of cl-bench
;;; HTABLE-MIXBAG.  Only the bits the fold reads are formed: the low 22 of an
;;; integral value, the low 42 of F.
(defun %ht-float-real-hash (x)
  (let* ((hi (%float-hi32 x)) (lo (%float-lo32 x))
         (e (logand (ash hi -20) #x7FF))
         (neg (>= hi #x80000000)))
    (cond
      ((= e #x7FF) 47)                                   ; infinity, NaN
      ((= e 0)                                           ; zero, subnormal: F is 0 or -1
       (if (and neg (or (/= (logand hi #xFFFFF) 0) (/= lo 0))) 1 0))
      (t
       (let ((m (logior (ash (logior (logand hi #xFFFFF) #x100000) 32) lo))
             (k (- e 1075)))
         (if (>= k 0)
             ;; integral: %HT-EQP-INT-HASH of M * 2^K
             (if (>= k 22)
                 0
                 (let ((a (ash (logand m (- (ash 1 (- 22 k)) 1)) k)))
                   (logxor (ash (logand a 3) 20) a)))
             (let* ((s (+ k 20))
                    (a (cond ((>= s 0) (ash (logand m (- (ash 1 (- 42 s)) 1)) s))
                             ((<= s -53) (if neg 1 0))
                             (t (let ((q (ash m s)))
                                  (if (and neg (/= (logand m (- (ash 1 (- s)) 1)) 0))
                                      (+ q 1)
                                      q))))))
               (logand (logxor a (ash a -20)) #x3FFFFF))))))))

(defun %ht-eqp-int-hash (x)
  "%HT-EQUALP-REAL-HASH's fold for an integer X, i.e. of F = X * 2^20, with no
   bignum: (|X| mod 4) << 20 xor the low 22 bits of |X|."
  (let ((a (if (< x 0) (- x) x)))
    (logxor (ash (logand a 3) 20) (logand a #x3FFFFF))))

(defun %ht-equalp-char-hash (c)
  "%HT-EQUALP-HASH of the character of code C."
  (if (< c 128)
      (if (and (>= c 97) (<= c 122)) (- c 32) c)
      (char-code (char-upcase (code-char c)))))

(defun %ht-equalp-vec-hash (v depth)
  "Of V's length and its first 32 and last 32 elements: of the first 8 alone, names that begin alike
   (SYMBOL-NAME-1, SYMBOL-NAME-2 ...) all had one hash, and a lookup among 1000 took 138 us."
  (let* ((n (length v)) (h (%ht-mix 11 (logand n #xFFFF))) (i 0))
    (cond
      ((>= depth 3) h)
      ((or (%prim-base-string-p v) (%prim-string32-p v))
       (loop
         (when (>= i n) (return h))
         (setq h (%ht-mix h (%ht-equalp-char-hash (%ensure-char-code (%prim-aref v i)))))
         (setq i (if (and (= i 31) (> n 64)) (- n 32) (+ i 1)))))
      (t
       (loop
         (when (>= i n) (return h))
         (setq h (%ht-mix h (%ht-equalp-hash (aref v i) (+ depth 1))))
         (setq i (if (and (= i 31) (> n 64)) (- n 32) (+ i 1))))))))

(defun %ht-opaque-cons-p (x)
  "True for a cons whose tail the hash must not walk: a hash table
   underneath, (alist %HT-TAG . meta), or a dotted tail that has no
   structural hash.  Treating such a dotted pair as opaque only costs spread."
  (let ((d (cdr x)))
    (or (and (consp d) (eql (car d) (%ht-tag)))
        (stringp d)
        (and d (not (consp d)) (eq (%ht-hash d t #x3FFFFF) (%ht-nohash))))))

(defun %ht-cons-hash (x depth)
  (let ((h 7) (n 0))
    (loop
      (cond ((not (consp x)) (return (%ht-mix h (%ht-elt-hash x depth))))
            ((or (>= n 32) (%ht-opaque-cons-p x)) (return (%ht-mix h 23))))
      (setq h (%ht-mix h (%ht-elt-hash (car x) depth)))
      (setq x (cdr x) n (+ n 1)))))

(defun %ht-elt-hash (e depth)
  (if (and (consp e) (not (stringp e)))
      (if (< depth 3) (%ht-cons-hash e (+ depth 1)) 31)
      (let ((v (%ht-hash e t #x3FFFFF)))
        (if (eq v (%ht-nohash)) 11 v))))


(defun %ht-max-buckets ()
  "The most buckets an index grows to.  65536 held chains to ~2 entries up to
   128k entries, and a million-key table walked chains of 15: cl-bench
   HTABLE-FIXNUM (2^20 fixnum keys) took 620 ns a GETHASH, 13x SBCL.  4M
   buckets is a 32 MB vector, reached only by a table of 2M entries."
  4194304)

(defun %ht-new-bucket-vec (n)
  "N NIL-filled buckets (alloc-array zero-inits to fixnum 0, NOT NIL)."
  (let ((vec (make-array n)) (i 0))
    (loop
      (when (>= i n) (return vec))
      (%ht-vec-set vec i nil)
      (setq i (+ i 1)))))

;;; -------- ADDRESS INDEX: object keys of EQ / EQL tables ---------------------
;;; An EQ/EQL table compares a cons, string, vector, structure, instance or
;;; function key by IDENTITY, and identity has no structure to hash, so such a
;;; key used to be :NOHASH -- and one of them made %HT-REBUILD-INDEX disable the
;;; whole table's index for good.  Every lookup then scanned the alist: *PRINT-
;;; CIRCLE* keeps an EQ table of every cons it prints, so printing a big tree
;;; was quadratic (cl-bench FPRINT/PRETTY, 20x SBCL, %EQ-FN 22% of the profile).
;;;
;;; These keys hash by ADDRESS.  A copying collector moves them, so the index
;;; is valid only as of one collection: the table's cell (%HT-ADDR-CELL) holds
;;; the epoch (%HT-ADDR-EPOCH) its object keys were indexed at, or NIL.  A
;;; lookup of an object key whose cell is stale rebuilds the index first; a
;;; change that leaves the index wrong for object keys (an insert or removal on
;;; the linear path, a collection during an insert) clears the cell.  Stale
;;; entries cannot answer wrongly in between: a bucket entry holds the key
;;; object itself, which the collector updates, and matches by EQ.
;;;
;;; ONLY IN REGION 0, ON ITS OWN MUTATOR (%HT-ADDR-OK-P).  Region 0's count is
;;; the epoch, and the keys of a table a thread may write are its own region's
;;; objects (the shared-store guard), so a region-0 table's object keys move
;;; exactly when region 0 collects.  A worker, or a locked section (whose
;;; allocation slice is not region 0), takes the linear path -- correct, merely
;;; as slow as before.  So does every image whose %GC-REGION is unresolved.
;;; Numbers stay :NOHASH: EQL compares them by value.

;;; W32 BOXING HELPERS (docs/w32.md, M3).  The compiler's W32 expression
;;; rewrite (%W32-REWRITE, compiler.lisp) turns a 32-bit integer expression into
;;; (let* (... (h (%w32-hi-of x)) (l (%w32-lo-of x)) ...) (%w32-box HI LO)) around
;;; raw W32 arithmetic: these run BEFORE any raw word exists or AFTER the last one
;;; is dead, so they may allocate.  Plain generic arithmetic, correct for any
;;; integer (a bignum on a 30-bit tower, a negative value as two's complement).
;;; Nothing here can itself be rewritten: the arguments are undeclared, so the
;;; rewrite cannot prove them integers.
(defun %w32-hi-of (x)
  "Bits 31..16 of X mod 2^32, as a fixnum 0..65535."
  (logand (ash x -16) #xFFFF))
(defun %w32-lo-of (x)
  "Bits 15..0 of X, as a fixnum 0..65535."
  (logand x #xFFFF))
(defun %w32-box (hi lo)
  "The integer HI * 2^16 + LO, HI and LO fixnums 0..65535: a bignum when it is
   not a fixnum on this tower."
  (+ (* hi 65536) lo))

(defun %target-big-endian-p ()
  "T on a big-endian target (68k, PowerPC).  For code compiled without the
   constant preamble (runtime-cl-macros.lisp), which cannot name the folded
   +TARGET-BIG-ENDIAN+ itself.  Here, first in every blob, so no caller is a
   forward reference."
  (eql +target-big-endian+ 1))


(defun %ht-synchronized-p (ht)
  "True when HT was made with :SYNCHRONIZED true (MAKE-HASH-TABLE-ARGS's 8th
   metadata element); NIL for every other table."
  (let ((r (cdr (cdr (cdr (cdr (cdr (cdr (cdr (cdr ht))))))))))
    (if (consp r) (car r) nil)))


(defun %ht-addr-key-p (key)
  "True for a key an EQ/EQL table compares by identity but %HT-HASH cannot
   hash: any heap object but a number (and the caller has already found that
   %HT-HASH answered :NOHASH, so it is not a fixnum, character, symbol, NIL or T)."
  (not (numberp key)))


(defun %ht-key-hash (key strcmp? mask addr?)
  "%HT-HASH, and when ADDR? (the caller vouched that the address index is
   current) an EQ/EQL object key's address hash."
  (let ((h (%ht-hash key strcmp? mask)))
    (if (and addr? (eq h (%ht-nohash)) (null strcmp?) (%ht-addr-key-p key))
        (%ht-addr-hash key mask)
        h)))

(defun %ht-addr-vec (ht holder)
  "The bucket vector, current for object keys, or NIL: only on region 0's own
   thread, for a table with an address cell, rebuilding the index once when a
   collection has moved its keys since it was built."
  (let ((cell (%ht-addr-cell ht)))
    (when (and cell (%ht-addr-ok-p))
      (unless (eql (car cell) (%ht-addr-epoch))
        (%ht-rebuild-index ht holder nil))
      (let ((v (%ht-h-vec holder)))
        (and v (not (eq v (%ht-nohash)))
             (eql (car cell) (%ht-addr-epoch))
             v)))))

(defun %ht-addr-stale (ht)
  "The index no longer covers HT's object keys: the next lookup rebuilds it."
  (let ((cell (%ht-addr-cell ht)))
    (when cell (set-car cell nil))))

(defun %ht-bucket-find (vec key strcmp? &optional addr?)
  "Find KEY's entry in VEC's bucket -- the alist PAIR itself; returns that PAIR,
   NIL (absent), or :NOHASH (key not bucketable -> caller must use the linear
   alist path).  Bucket entries store the SAME pair cons that lives in the
   table's CAR alist.  HOT PATH: the bucket is read with the leaf %WORD-AREF
   (the generic AREF's multi-dim/string dispatch was 6% of a library-load
   profile by itself), and identity keys compare with EQ -- every bucketable
   non-string key (fixnum, char, NIL, T, symbol) is an immediate or an interned
   object, so EQ is exact there; bignums/floats never reach a bucket."
  (let ((h (%ht-key-hash key strcmp? (- (%prim-array-length vec) 1) addr?)))
    (if (eq h (%ht-nohash))
        (%ht-nohash)
        (let ((cur (%word-aref vec h)))
          (cond
            ((and strcmp? (not (eq strcmp? t)) (eq strcmp? :equalp))
             (loop
               (when (null cur) (return nil))
               (let ((e (car cur)))
                 (when (equalp (car e) key) (return e)))
               (setq cur (cdr cur))))
            ((and strcmp? (stringp key))
             ;; string-content path
             (loop
               (when (null cur) (return nil))
               (let ((e (car cur)))
                 (when (let ((ek (car e))) (and (stringp ek) (string= ek key)))
                   (return e)))
               (setq cur (cdr cur))))
            ((and strcmp? (%ht-equal-key-p key))
             ;; a list or pathname key of an EQUAL table, as %HT-HASH hashes it; under
             ;; EQ/EQL a cons is an identity key (the ADDRESS INDEX)
             (loop
               (when (null cur) (return nil))
               (let ((e (car cur)))
                 (when (equal (car e) key) (return e)))
               (setq cur (cdr cur))))
            (t
             ;; identity path
             (loop
               (when (null cur) (return nil))
               (let ((e (car cur)))
                 (when (%ht-same-key (car e) key) (return e)))
               (setq cur (cdr cur)))))))))

(defun %ht-bucket-cell (vec key strcmp? &optional addr?)
  "The cons of VEC's bucket chain whose CAR is KEY's pair, or NIL (absent or
   unbucketable).  Matches as %HT-BUCKET-FIND does."
  (let ((h (%ht-key-hash key strcmp? (- (%prim-array-length vec) 1) addr?)))
    (if (eq h (%ht-nohash))
        nil
        (let ((cur (%word-aref vec h)))
          (loop
            (when (null cur) (return nil))
            (let* ((e (car cur)) (ek (car e)))
              (when (cond ((and strcmp? (not (eq strcmp? t)) (eq strcmp? :equalp)) (equalp ek key))
                          ((and strcmp? (stringp key)) (and (stringp ek) (string= ek key)))
                          ((and strcmp? (%ht-equal-key-p key)) (equal ek key))
                          (t (%ht-same-key ek key)))
                (return cur)))
            (setq cur (cdr cur)))))))

(defun %ht-bucket-put (vec key pair strcmp? &optional addr?)
  "Index PAIR (the alist cons) under KEY in VEC.  Caller guarantees KEY isn't
   already present (gethash/puthash check first).  No-op for :NOHASH keys."
  (let ((h (%ht-key-hash key strcmp? (- (%prim-array-length vec) 1) addr?)))
    (unless (eq h (%ht-nohash))
      (let* ((old (%word-aref vec h))
             (new-head (cons pair old)))
        (%publish-fence)
        (%ht-vec-set vec h new-head))))
  pair)

(defun %ht-bucket-rem (vec key strcmp? &optional addr?)
  "Remove KEY's entry from VEC's bucket."
  (let ((h (%ht-key-hash key strcmp? (- (%prim-array-length vec) 1) addr?)))
    (unless (eq h (%ht-nohash))
      (let ((result nil) (cur (%word-aref vec h)))
        (loop
          (when (null cur) (return nil))
          (let ((ek (car (car cur))))
            (unless (cond ((and strcmp? (not (eq strcmp? t)) (eq strcmp? :equalp)) (equalp ek key))
                          ((and strcmp? (stringp key))
                           (and (stringp ek) (string= ek key)))
                          ((and strcmp? (%ht-equal-key-p key)) (equal ek key))
                          (t (eql ek key)))
              (setq result (cons (car cur) result))))
          (setq cur (cdr cur)))
        (%ht-vec-set vec h (nreverse result))))))

(declaim (overridable %rt-reserve))
(defun %rt-reserve (bytes)
  "Room for BYTES of allocation in the current locked section.  A no-op here;
   the hosted threaded runtime (net/hosted-sync.lisp) redefines it to refill
   the lock-arena slice a locked section allocates from."
  bytes
  0)

(declaim (overridable %rt-own-alloc-begin))
(defun %rt-own-alloc-begin ()
  "Allocate from this thread's OWN region until %RT-OWN-ALLOC-END, even inside
   a locked section.  Returns the token %RT-OWN-ALLOC-END takes.  A no-op
   here; the hosted threaded runtime (net/hosted-sync.lisp) redefines it."
  0)

(declaim (overridable %rt-own-alloc-end))
(defun %rt-own-alloc-end (token)
  "Undo %RT-OWN-ALLOC-BEGIN.  A no-op here, like it."
  token
  0)

(defun %ht-rebuild-index (ht holder strcmp?)
  "Build (or RE-build, larger) the bucket index from HT's current alist and
   store it in HOLDER's car.  The bucket count is a power of two sized so the
   average chain stays at or under 2 entries (min 256, max %HT-MAX-BUCKETS): a fixed
   256 buckets over the 7.5k-entry symbol tables meant 30-entry chains on
   every GETHASH.  If any key isn't structurally hashable, mark :NOHASH and
   bail (the table permanently falls back to the linear alist scan)."
  (unless (%ht-pinned-p ht)
    ;; every table but a pinned one becomes a compact dict (see %HTD-FIND)
    (return-from %ht-rebuild-index
      (let ((d (%htd-from-alist ht holder strcmp?)))
        (when (eq d (%ht-nohash)) (%ht-h-set-vec holder (%ht-nohash)))
        d)))
  (let ((cnt (%ht-h-count holder)) (n 256))
    (loop
      (when (or (>= n (* 2 cnt)) (>= n (%ht-max-buckets))) (return nil))
      (setq n (* n 2)))
    ;; The rebuild is one allocation burst: the bucket vector and one cons
    ;; an entry.  Under the runtime lock that must fit the lock-arena slice
    ;; (%RT-RESERVE, net/hosted-sync.lisp).
    (%rt-reserve (+ (* n 8) (* cnt 16) 256))
    (let* ((vec (%ht-new-bucket-vec n)) (cur (car ht)) (ok t)
           ;; object keys (ADDRESS INDEX): indexed when this thread may, else
           ;; left to the linear path, with the cell saying the index lacks them
           (cell (and (null strcmp?) (%ht-addr-cell ht)))
           (addr? (and cell (%ht-addr-ok-p)))
           (epoch (and addr? (%ht-addr-epoch)))
           (skipped nil))
      (loop
        (when (null cur) (return nil))
        (let* ((pair (car cur)) (k (car pair)))
          (if (eq (%ht-hash k strcmp? 255) (%ht-nohash))
              (cond ((not (and cell (%ht-addr-key-p k))) (setq ok nil) (return nil))
                    (addr? (%ht-bucket-put vec k pair strcmp? t))
                    (t (setq skipped t)))
              (%ht-bucket-put vec k pair strcmp?)))
        (setq cur (cdr cur)))
      (if ok
          (progn (%publish-fence) (%ht-h-set-vec holder vec)
                 ;; current only if no collection moved a key while we hashed
                 (when cell
                   (set-car cell (if (and addr? (not skipped) (eql epoch (%ht-addr-epoch)))
                                     epoch
                                     nil)))
                 vec)
          (progn (%ht-h-set-vec holder (%ht-nohash)) (%ht-nohash))))))

(defun %ht-active-vec-h (ht holder)
  "Return the active bucket vector for HT (HOLDER already fetched), building it
   lazily once the table crosses the threshold.  Returns NIL when HT should use
   the alist path (still-small table, or a :NOHASH-disabled table)."
  (let ((v (%ht-h-vec holder)))
    (cond
      ((eq v (%ht-nohash)) nil)                 ; permanently disabled
      (v v)                                ; already built
      ((>= (%ht-h-count holder) (%ht-bucket-threshold))
       (let ((r (%ht-rebuild-index ht holder (%ht-h-strcmp holder))))
         (if (eq r (%ht-nohash)) nil r)))
      (t nil))))

;;; -------- COMPACT DICT: the index of every large table but a pinned one -----
;;; A bucketed table kept its authoritative alist plus a bucket chain: three
;;; conses (48 bytes) an entry -- on a Zero network core ~91k entries, 4.4 MB,
;;; most of the heap's conses.  Past %HT-BUCKET-THRESHOLD a table now becomes a
;;; DICT, the holder's car:
;;;
;;;   dict    = (index . entries)
;;;   entries = simple vector, 2 + 2*CAP: [0] = entry slots used, [1] = how many
;;;             live keys are OBJECT keys (below), then key/value pairs in
;;;             INSERTION ORDER.  A free or removed key slot holds the ENTRIES
;;;             vector itself, which no key is ever EQ to (and which a re-placed
;;;             index, below, shares).
;;;   index   = u8 vector of 2-byte slots (4-byte past 65534 entries), open
;;;             addressing, linear probe, <= 3/4 full: 0 = empty, else entry
;;;             number + 1.  A removed entry keeps its slot (its key is the
;;;             marker, so it never matches); the next rebuild drops it.
;;;
;;; ~24 bytes an entry, no conses, insertion order kept (MAPHASH yields newest
;;; first, as the alist did).  The table's alist (car) holds only the keys a
;;; dict cannot: one %HT-HASH cannot hash that is not an object key -- a bignum
;;; or float of an EQL table, a vector of an EQUAL one -- found by the linear
;;; path, as main's bucket index left them, so they do not make the rest linear.
;;;
;;; OBJECT KEYS of an EQ/EQL table (the ADDRESS INDEX, see %HT-ADDR-CELL) are
;;; placed by address.  The table's address cell says the epoch the index was
;;; placed at; after a collection the next object-key operation re-places a
;;; FRESH index from the entries (which the collector updated), so object
;;; keys stay O(1) -- print-circle tables, FPRINT.  Off region 0's thread an
;;; object key is found by an EQ scan of the entries and left for the next
;;; re-placing.
;;;
;;; PINNED tables (*%HT-PINNED-PAIRS*: the symbol-function table, the globals
;;; table), whose (K . V) pairs are held outside the table, keep the alist and
;;; the classic bucket vector instead.
;;;
;;; Readers without the lock (%HT-GET-RO, any thread's GETHASH) stay safe: an
;;; insert writes the entry, fences, then fills the slot; a rebuild, and the
;;; re-placing after a collection, publish a whole new dict with one store.  Slot bytes are written one at a time, so a racing
;;; reader may see a partial entry number: it is bounds-checked and lands on a
;;; marker or a non-matching key, i.e. a miss, which the lock would have ordered
;;; anyway.

(defun %ht-pinned-p (ht)
  "Are HT's pairs held outside it?  *%HT-PINNED-PAIRS*, and the globals table:
   %GV-CELL hands out its pairs and the compiler quotes them into code.  (Not
   on the list: it is made inside SET-SYMBOL-VALUE, under the runtime lock,
   where setting a special would re-enter it.)"
  (if (or (eq ht (%globals-table))
          (member ht *%ht-pinned-pairs* :test (function eq)))
      t nil))





(defun %htd-make (cap)
  "An empty dict with room for CAP entries."
  (let ((slots 64))
    ;; AT MOST HALF FULL.  The index is probed linearly, and every slot a probe passes in an EQUAL
    ;; table is a %HTD-KEY= call -- EQUAL, STRING= -- on a key that does not match.  At 3/4 full a
    ;; hit passed ~2.5 slots and a miss ~8.5; at 1/2, ~1.5 and ~2.5.  Two index bytes more an entry.
    (loop (when (>= slots (* cap 2)) (return nil)) (setq slots (+ slots slots)))
    ;; one allocation burst; under the runtime lock it must fit the lock-arena
    ;; slice (%RT-RESERVE, as %HT-REBUILD-INDEX)
    (%rt-reserve (+ (* 8 (+ 2 (* 2 cap))) (* 4 slots) 256))
    (let* ((n (+ 2 (* 2 cap)))
           (entries (make-array n))
           (idx (%alloc-u8 (* (%htd-w entries) slots)))
           (i 2))
      (%ht-vec-set entries 0 0)
      (%ht-vec-set entries 1 0)
      (loop
        (when (>= i n) (return nil))
        (%ht-vec-set entries i entries)
        (%ht-vec-set entries (+ i 1) nil)
        (setq i (+ i 2)))
      (cons idx entries))))

(defun %htd-key= (k key strcmp?)
  "KEY matches stored key K, as %HT-BUCKET-FIND matches."
  (cond ((and strcmp? (not (eq strcmp? t)) (eq strcmp? :equalp)) (equalp k key))
        ((and strcmp? (stringp key)) (and (stringp k) (string= k key)))
        ((and strcmp? (%ht-equal-key-p key)) (equal k key))
        (t (%ht-same-key k key))))

(defun %htd-obj-key-p (ht key strcmp?)
  "Is KEY, which %HT-HASH cannot hash, an object key HT's address index takes?"
  (and (null strcmp?) (%ht-addr-cell ht) (%ht-addr-key-p key)))

;;; SAFETY 0 for the probe and placing loops (see GETHASH): slot numbers are
;;; masked to the index, entry numbers checked against the capacity.
(declaim (optimize (safety 0)))

(defun %htd-probe (dict key strcmp? h)
  "Entry number of KEY in DICT probing from slot H, or NIL."
  (let* ((idx (car dict)) (entries (cdr dict))
         (elen (%prim-array-length entries))
         (w (if (< elen 131070) 2 4))
         (mask (- (if (eq w 2)
                      (ash (%prim-array-length idx) -1)
                      (ash (%prim-array-length idx) -2))
                  1))
         (cap (ash (- elen 2) -1))
         ;; EQ unless EQUALP (1 is EQUALP to 1.0), string content, a list or a pathname
         ;; (the long test, not (eq strcmp? :equalp): see 8afced8b, the DDC)
         (ident (and (not (and strcmp? (not (eq strcmp? t)) (eq strcmp? :equalp)))
                     (or (fixnump key) (symbolp key)
                         (not (or (numberp key)
                                  (and strcmp? (or (stringp key) (%ht-equal-key-p key))))))))
         (strings (and (eq strcmp? t) (stringp key)))
         (i h))
    (loop
      (let ((s (if (eq w 2)
                   (let ((b (+ i i)))
                     (+ (%u8-ref idx b) (ash (%u8-ref idx (+ b 1)) 8)))
                   (%htd-slot idx i w))))
        (when (eq s 0) (return nil))
        (let ((n (- s 1)))
          (when (< n cap)
            (let ((k (%word-aref entries (+ 2 (+ n n)))))
              (when (cond (ident (eq k key))
                          ;; string content (EQUAL tables): STRING= without
                          ;; the general comparison's dispatch
                          ((and strings (stringp k)) (string= k key))
                          (strings nil)
                          (t (and (not (eq k entries)) (%htd-key= k key strcmp?))))
                (return n))))))
      (setq i (logand (+ i 1) mask)))))


(defun %htd-scan (dict key)
  "Entry number of object KEY in DICT by an EQ scan of its entries, or NIL."
  (let* ((e (cdr dict)) (used (%word-aref e 0)) (j 0))
    (loop
      (when (>= j used) (return nil))
      (when (eq (%word-aref e (+ 2 (+ j j))) key) (return j))
      (setq j (+ j 1)))))

(defun %htd-place-at (dict n h)
  "Enter entry N in DICT's index, probing from slot H."
  ;; A 2-byte index (every dict under 65535 entries) inline: through %HTD-W / %HTD-MASK / %HTD-SLOT /
  ;; %HTD-SET-SLOT it was five calls and more a placement, and every PUTHASH of a new key places one.
  (when (< (%prim-array-length (cdr dict)) 131070)
    (let* ((idx (car dict)) (mask (- (ash (%prim-array-length idx) -1) 1)) (i h) (v (+ n 1)))
      (declare (type (unsigned-byte 56) mask i v))
      (loop
        (let ((b (+ i i)))
          (when (and (eq (%u8-ref idx b) 0) (eq (%u8-ref idx (+ b 1)) 0))
            (%u8-set idx (+ b 1) (logand (ash v -8) 255))
            (%u8-set idx b (logand v 255))
            (return-from %htd-place-at nil)))
        (setq i (logand (+ i 1) mask)))))
  (let* ((idx (car dict)) (w (%htd-w (cdr dict))) (mask (%htd-mask dict)) (i h))
    (loop
      (when (eq (%htd-slot idx i w) 0)
        (%htd-set-slot idx i w (+ n 1))
        (return nil))
      (setq i (logand (+ i 1) mask)))))

(declaim (optimize (safety 1)))

(defun %htd-place-all (ht dict strcmp?)
  "Enter every live entry of DICT in its (empty) index.  Object keys go by
   address when this thread may, and the address cell then says they are
   current; otherwise they are left out and the cell says stale.  Allocates
   nothing, so no collection moves a key while it is hashed."
  (let* ((idx (car dict)) (e (cdr dict)) (used (%word-aref e 0))
         (mask (%htd-mask dict))
         (cell (and (null strcmp?) (%ht-addr-cell ht)))
         (addr? (and cell (%ht-addr-ok-p)))
         (skipped nil) (j 0))
    (loop
      (when (>= j used) (return nil))
      (let ((k (%word-aref e (+ 2 (+ j j)))))
        (unless (eq k e)
          (let ((h (%htd-hash k strcmp? mask)))
            (if (eq h (%ht-nohash))
                (if addr?
                    (%htd-place-at dict j (%ht-addr-hash k mask))
                    (setq skipped t))
                (%htd-place-at dict j h)))))
      (setq j (+ j 1)))
    (when cell
      (set-car cell (if (and addr? (not skipped)) (%ht-addr-epoch) nil)))
    dict))

(defun %htd-addr-current (ht dict strcmp?)
  "DICT, or the dict that replaces it, current for object keys on this (region
   0's) thread: when a collection moved keys since the index was placed, a
   fresh index over the SAME entries is placed and published with one store to
   the holder.  Clearing the old index in place instead left any other
   thread's probe of that table an empty index for a moment -- a false miss."
  (let ((cell (%ht-addr-cell ht)))
    (cond
      ((eql (car cell) (%ht-addr-epoch)) dict)
      ((eq (%word-aref (cdr dict) 1) 0)
       (set-car cell (%ht-addr-epoch))     ; no object keys: nothing to move
       dict)
      (t
       ;; the allocation may collect: the epoch is read by %HTD-PLACE-ALL,
       ;; which allocates nothing, after it
       (let ((new (cons (%alloc-u8 (%prim-array-length (car dict))) (cdr dict))))
         (%htd-place-all ht new strcmp?)
         (%publish-fence)
         (%ht-h-set-vec (%ht-bucket-holder ht) new)
         new)))))


(defun %htd-eq-object-find (ht dict key strcmp?)
  "%HTD-FIND for the commonest key of an EQ or EQL table -- an object compared by identity (a vector, a cons, a
   structure, a string) -- in ONE call: entry number, NIL when it is absent, or T when this cannot say (another
   kind of key, another test, an address index not current on this thread) and %HTD-FIND must.  %HTD-FIND asked
   %HT-HASH first (a dozen type tests to answer :NOHASH), then %HTD-OBJ-KEY-P, %HT-ADDR-OK-P, the epoch, the
   address hash: ten calls, 92 ns a GETHASH (SBCL: 11).  A collection during the probe (its loop has a
   safepoint) moves the key: a miss then is re-asked of %HTD-FIND.  SPEED 3, the probe's numbers declared: an
   index slot is two bytes, an entry number below the capacity, so no shift or compare needs its generic path."
  (declare (optimize (speed 3) (safety 0)))
  (if (and (%ht-eq-object-key-p key strcmp?) (< (%prim-array-length (cdr dict)) 131070))
      (let ((cell (%ht-addr-cell ht)))
        (if (and cell (%ht-addr-ok-p))
            (let ((epoch (%ht-addr-epoch)))
              (if (eql (car cell) epoch)
                  (let* ((idx (car dict)) (e (cdr dict))
                         (mask (- (ash (%prim-array-length idx) -1) 1))
                         (cap (ash (- (%prim-array-length e) 2) -1))
                         (k (ash (%val->word key) -4))
                         (i (logand (logxor k (logxor (ash k -8) (ash k -16))) mask))
                         (found nil))
                    (declare (type (unsigned-byte 56) mask cap i k))
                    (loop
                      (let* ((b (+ i i))
                             (sl (+ (%u8-ref idx b) (ash (%u8-ref idx (+ b 1)) 8))))
                        (when (eq sl 0) (return nil))
                        (let ((n (- sl 1)))
                          (when (and (< n cap) (eq (%word-aref e (+ 2 (+ n n))) key))
                            (setq found n)
                            (return nil))))
                      (setq i (logand (+ i 1) mask)))
                    (cond (found found)
                          ((eql (%ht-addr-epoch) epoch) nil)
                          (t t)))
                  t))
            t))
      t))

(defun %htd-find (ht dict key strcmp?)
  "Entry number of KEY in DICT, NIL if absent, or %HT-NOHASH for a key the dict
   cannot hold (the caller turns the table back into an alist)."
  (let ((q (%htd-eq-object-find ht dict key strcmp?)))     ; an object key, in one call
    (unless (eq q t) (return-from %htd-find q)))
  ;; a string with an array header (a fill pointer) is hashed and compared as a plain copy of it, made once
  (when (and strcmp? (stringp key) (not (and (%prim-stringp key) (not (%mda-p key)))))
    (setq key (copy-seq key)))
  (let ((h (%htd-hash key strcmp? (%htd-mask dict))))
    (cond
      ((not (eq h (%ht-nohash))) (%htd-probe dict key strcmp? h))
      ((not (%htd-obj-key-p ht key strcmp?)) h)
      ((%ht-addr-ok-p)
       (setq dict (%htd-addr-current ht dict strcmp?))
       (if (eql (car (%ht-addr-cell ht)) (%ht-addr-epoch))
           (%htd-probe dict key nil (%ht-addr-hash key (%htd-mask dict)))
           (%htd-scan dict key)))
      (t (%htd-scan dict key)))))

(defun %htd-rebuild (ht holder dict cap strcmp?)
  "A new dict of capacity CAP holding DICT's live entries in order, published
   in HOLDER.  Returns it."
  (let* ((new (%htd-make cap)) (ne (cdr new))
         (oi (car dict)) (oe (cdr dict)) (used (%word-aref oe 0))
         (j 0) (m 0))
    (loop
      (when (>= j used) (return nil))
      (let ((k (%word-aref oe (+ 2 (+ j j)))))
        (unless (eq k oe)
          (%ht-vec-set ne (+ 2 (+ m m)) k)
          (%ht-vec-set ne (+ 3 (+ m m)) (%word-aref oe (+ 3 (+ j j))))
          (setq m (+ m 1))))
      (setq j (+ j 1)))
    (%ht-vec-set ne 0 m)
    (%ht-vec-set ne 1 (%word-aref oe 1))
    (%htd-place-all ht new strcmp?)
    (%publish-fence)
    (%ht-h-set-vec holder new)
    new))

(defun %htd-reuse-dead (ht holder key value strcmp? obj?)
  "Put absent KEY -> VALUE into the first REMOVED entry on KEY's probe path, if one comes before an empty slot:
   T when it did.  REMHASH leaves an entry dead (its key slot the entries vector) and its index slot in place, so
   a table that loses and gains keys only appended -- filled, rebuilt into a new dict, allocated -- and every
   collection that caused made every EQ table's address index stale.  SBCL reuses the slot; so does this: the
   dead entry's index slot is on KEY's path, so KEY is found there, and any other key's probe compares it and
   goes on as before.  The value goes in before the key (as an append's), so a reader sees the dead marker or
   the whole entry.  An object key only by an address index current on this thread; a 2-byte index only."
  (declare (optimize (speed 3) (safety 0)))
  (let* ((dict (%ht-h-vec holder)) (idx (car dict)) (e (cdr dict)))
    ;; only when the dict holds a removed entry (more used than live): else the append's own hash would be
    ;; the second one a new string key paid
    (when (and (< (%prim-array-length e) 131070) (> (%word-aref e 0) (%ht-h-count holder)))
      (let* ((mask (- (ash (%prim-array-length idx) -1) 1))
             (cap (ash (- (%prim-array-length e) 2) -1))
             (h (if obj?
                    (and (%ht-addr-ok-p) (eql (car (%ht-addr-cell ht)) (%ht-addr-epoch))
                         (%ht-addr-hash key mask))
                    (let ((hh (%htd-hash key strcmp? mask)))
                      (and (not (eq hh (%ht-nohash))) hh)))))
        (when h
          (let ((i h))
            (declare (type (unsigned-byte 56) i mask cap))
            (loop
              (let* ((b (+ i i))
                     (sl (+ (%u8-ref idx b) (ash (%u8-ref idx (+ b 1)) 8))))
                (when (eq sl 0) (return nil))
                (let ((n (- sl 1)))
                  (when (and (< n cap) (eq (%word-aref e (+ 2 (+ n n))) e))
                    (%ht-vec-set e (+ 3 (+ n n)) value)
                    (when obj? (%ht-vec-set e 1 (+ (%word-aref e 1) 1)))
                    (%publish-fence)
                    (%ht-vec-set e (+ 2 (+ n n)) key)
                    (%ht-h-set-count holder (+ (%ht-h-count holder) 1))
                    (return t))))
              (setq i (logand (+ i 1) mask)))))))))

(defun %htd-add (ht holder key value strcmp? obj?)
  "Append KEY -> VALUE (absent; OBJ? when an object key) to HOLDER's dict,
   growing it when full."
  (when (%htd-reuse-dead ht holder key value strcmp? obj?)
    (return-from %htd-add value))
  (let* ((dict (%ht-h-vec holder)) (entries (cdr dict))
         (used (%word-aref entries 0))
         (cap (ash (- (%prim-array-length entries) 2) -1)))
    (when (>= used cap)
      (let ((live (%ht-h-count holder)))
        ;; the room the pruned live set needs, doubled
        (setq dict (%htd-rebuild ht holder dict (if (< live 8) 16 (* 2 (+ live 1))) strcmp?))
        (setq entries (cdr dict))
        (setq used (%word-aref entries 0))))
    (%ht-vec-set entries (+ 3 (+ used used)) value)
    (%ht-vec-set entries (+ 2 (+ used used)) key)
    (when obj? (%ht-vec-set entries 1 (+ (%word-aref entries 1) 1)))
    (%publish-fence)
    (if obj?
        ;; by address when the index is current here, else left for re-placing
        (if (and (%ht-addr-ok-p) (eql (car (%ht-addr-cell ht)) (%ht-addr-epoch)))
            (%htd-place-at dict used (%ht-addr-hash key (%htd-mask dict)))
            (%ht-addr-stale ht))
        (%htd-place-at dict used
                       (%htd-hash key strcmp? (%htd-mask dict))))
    (%ht-vec-set entries 0 (+ used 1))
    (%ht-h-set-count holder (+ (%ht-h-count holder) 1))
    value))

(defun %htd-from-alist (ht holder strcmp?)
  "Turn HT's alist into a dict in HOLDER.  Keys a dict cannot hold stay on the
   alist (see above); the rest leave it."
  (let ((cur (car ht)) (n 0) (objs 0) (rev nil) (keep nil))
    (loop
      (when (null cur) (return nil))
      (let ((k (car (car cur))))
        (if (and (eq (%ht-hash k strcmp? 255) (%ht-nohash))
                 (not (%htd-obj-key-p ht k strcmp?)))
            (setq keep (cons (car cur) keep))
            (progn
              (when (eq (%ht-hash k strcmp? 255) (%ht-nohash)) (setq objs (+ objs 1)))
              (setq rev (cons (car cur) rev))          ; oldest first
              (setq n (+ n 1)))))
      (setq cur (cdr cur)))
    (let* ((d (%htd-make (if (< n 8) 16 (* 2 n)))) (e (cdr d)) (m 0))
      (loop
        (when (null rev) (return nil))
        (let ((pair (car rev)))
          (%ht-vec-set e (+ 2 (+ m m)) (car pair))
          (%ht-vec-set e (+ 3 (+ m m)) (cdr pair)))
        (setq m (+ m 1))
        (setq rev (cdr rev)))
      (%ht-vec-set e 0 m)
      (%ht-vec-set e 1 objs)
      (%htd-place-all ht d strcmp?)
      (%ht-h-set-count holder (+ m (length keep)))
      (%publish-fence)
      (%ht-h-set-vec holder d)
      (set-car ht (nreverse keep))             ; newest first, as before
      d)))

(defun %htd-to-alist (ht holder state)
  "Turn HT's dict back into its alist (newest first), and set HOLDER's car to
   STATE (NIL: small again; %HT-NOHASH: linear for good)."
  (let* ((d (%ht-h-vec holder)) (idx (car d)) (e (cdr d))
         (used (%word-aref e 0)) (j 0) (alist nil) (n (length (car ht))))
    (loop
      (when (>= j used) (return nil))
      (let ((k (%word-aref e (+ 2 (+ j j)))))
        (unless (eq k e)
          (setq alist (cons (cons k (%word-aref e (+ 3 (+ j j)))) alist))
          (setq n (+ n 1))))
      (setq j (+ j 1)))
    (set-car ht (append (car ht) alist))
    (%ht-h-set-count holder n)
    (%publish-fence)
    (%ht-h-set-vec holder state)
    (%ht-addr-stale ht)
    alist))

(defun %ht-dict-entries (ht)
  "HT's packed entry vector when it is a dict (word 0 the count used, then key, value
   pairs from word 2; a removed entry's key is the vector itself), else NIL: the
   MAPHASH expansion walks it in place."
  (let ((holder (%ht-bucket-holder ht)))
    (and holder (consp (%ht-h-vec holder)) (cdr (%ht-h-vec holder)))))

(defun %ht-pairs (ht)
  "HT's entries as a fresh alist of (K . V), oldest first (insertion order, see
   MAPHASH): a dict's packed entries, then the keys on the table's alist.  For
   walkers; PUTHASH does not reach a dict's fresh pairs."
  (let ((holder (%ht-bucket-holder ht)))
    (if (and holder (consp (%ht-h-vec holder)))
        (let* ((d (%ht-h-vec holder)) (e (cdr d))
               (j (- (%word-aref e 0) 1)) (acc (%ht-alist-oldest-first (car ht))))
          ;; ACC starts as the alist's keys oldest first (the alist is newest first);
          ;; the dict's entries go in front of them from the last back, so the result
          ;; is oldest first with no second copy of the spine
          (loop
            (when (< j 0) (return nil))
            (let ((k (%word-aref e (+ 2 (+ j j)))))
              (unless (eq k e)
                (setq acc (cons (cons k (%word-aref e (+ 3 (+ j j)))) acc))))
            (setq j (- j 1)))
          acc)
        (%ht-alist-oldest-first (car ht)))))

;;; AN ITERATOR over a table's entries, MAPHASH's walk a step at a time: LOOP's HASH-KEYS and
;;; HASH-VALUES and WITH-HASH-TABLE-ITERATOR.  They copied the whole table into a list first, 2 us
;;; for forty entries, though many a loop returns at the first one it wants.
(defun %ht-iter (ht)
  "An iterator at HT's oldest entry: #(PAIR ENTRIES INDEX USED REST), REST the keys on the alist."
  (let* ((e (%ht-dict-entries ht)) (it (make-array 5)))
    (%ht-vec-set it 0 (cons nil nil))
    (%ht-vec-set it 1 e)
    (%ht-vec-set it 2 0)
    (%ht-vec-set it 3 (if e (%word-aref e 0) 0))
    (%ht-vec-set it 4 (%ht-alist-oldest-first (car ht)))
    it))

(defun %ht-iter-step (it)
  "Where the next entry is: the index of its key in the entry vector (word 1 of IT), its value the
   word after; or, of the keys on the alist, the (KEY . VALUE) itself.  NIL when there is none.
   What LOOP steps by: %HT-ITER-NEXT stores both into a cons for its caller to read back."
  (let ((e (%word-aref it 1)) (j (%word-aref it 2)) (n (%word-aref it 3)))
    (declare (type fixnum j n))
    (loop
      (when (>= j n)
        (%ht-vec-set it 2 j)
        (let ((rest (%word-aref it 4)))
          (when (null rest) (return nil))
          (%ht-vec-set it 4 (cdr rest))
          (return (car rest))))
      (let ((i (+ 2 (+ j j))))
        (declare (type fixnum i))
        (setq j (+ j 1))
        (unless (eq (%word-aref e i) e)
          (%ht-vec-set it 2 j)
          (return i))))))

(defun %ht-iter-next (it)
  "The next entry as (KEY . VALUE), or NIL.  The cons may be the iterator's own, good until the
   next call; a removed entry's key is the entry vector."
  (let ((e (%word-aref it 1)) (j (%word-aref it 2)) (n (%word-aref it 3)))
    (declare (type fixnum j n))
    (loop
      (when (>= j n)
        (%ht-vec-set it 2 j)
        (let ((rest (%word-aref it 4)))
          (when (null rest) (return nil))
          (%ht-vec-set it 4 (cdr rest))
          (return (car rest))))
      (let ((k (%word-aref e (+ 2 (+ j j)))))
        (if (eq k e)
            (setq j (+ j 1))
            (let ((p (%word-aref it 0)))
              (set-car p k)
              (set-cdr p (%word-aref e (+ 3 (+ j j))))
              (%ht-vec-set it 2 (+ j 1))
              (return p)))))))

(defun hash-table-count (ht)
  "Return the number of entries in HT."
  (let ((holder (%ht-bucket-holder ht)))
    (when (and holder (consp (%ht-h-vec holder)))
      (return-from hash-table-count (%ht-h-count holder))))
  (let ((cur (car ht)) (n 0))
    (loop
      (when (null cur) (return n))
      (setq n (+ n 1))
      (setq cur (cdr cur)))))

(defun clrhash (ht)
  "Remove all entries from HT.  Returns HT.  Also resets the bucket index
   holder (vec -> nil, count -> 0) so a re-filled table re-indexes lazily."
  (when *%ht-pair-sides* (%ht-pair-clear ht))
  (set-car ht nil)
  (let ((custom (%ht-custom ht))) (when custom (clrhash (cdr custom))))
  (let ((holder (%ht-bucket-holder ht)))
    (when holder
      ;; Zero the count and reset the vec so a re-filled table re-indexes
      ;; lazily — but KEEP a :NOHASH-disabled table disabled (EQUALP tables,
      ;; and any table that earlier saw a non-bucketable key).  STRCMP? in
      ;; (cddr holder) is preserved.
      (unless (eq (%ht-h-vec holder) (%ht-nohash))
        (%ht-h-set-vec holder nil))
      (%ht-h-set-count holder 0)))
  (%ht-addr-stale ht)
  ht)

;;; --- Metadata-aware constructor.  Kept as a separate name so the
;;; --- 0-arg make-hash-table above (called from many internal init
;;; --- sites) keeps its fixed arity — adding &rest there can interact
;;; --- badly with funcall-of-let-allocated-lambda (CLAUDE.md known bug).

(defun %ht-canonicalize-test (v)
  "Map :TEST argument V to one of EQ / EQL / EQUAL / EQUALP. Default EQL.

   Symbol path: native MVM symbols (subtag #x50, single hash slot)
   carry only their FNV-1a name-hash; SYMBOL-NAME returns \"\" for them
   so we have to compare the hash directly.  CL-symbols (cons-tagged)
   go through SYMBOL-NAME → STRING= as a fallback.

   Function path: when the source said #'EQ etc, compile-function-ref
   already rewrote that to the address of the corresponding %FOO-FN
   wrapper, and #'EQUALP loads the address of EQUALP itself.  EQL the
   FN-ADDR fixnums for an exact match."
  (cond
    ((null v) 'eql)
    ((%native-mvm-sym-p v)
     (let ((h (%native-mvm-sym-hash v)))
       (cond ((eql h 104921875) 'eq)  ; EQ
             ((eql h 366437383) 'eql)  ; EQL
             ((eql h 322164795) 'equal)  ; EQUAL
             ((eql h 127106355) 'equalp)  ; EQUALP
             (t 'eql))))
    ((symbolp v)
     (let ((n (symbol-name v)))
       (cond ((string= n "EQ") 'eq)
             ((string= n "EQL") 'eql)
             ((string= n "EQUAL") 'equal)
             ((string= n "EQUALP") 'equalp)
             ;; A test of the program's own (SBCL's :TEST extension): kept, and
             ;; called.  It used to become EQL, so (make-hash-table :test 'ci=)
             ;; quietly made an EQL table and every lookup by an equal key missed.
             ((fboundp v) v)
             (t 'eql))))
    ((eql v (function %eq-fn))    'eq)
    ((eql v (function %eql-fn))   'eql)
    ((eql v (function %equal-fn)) 'equal)
    ((eql v (function equalp))    'equalp)
    ((functionp v) v)
    (t 'eql)))

(defun %ht-standard-test-p (test)
  "T for EQ, EQL, EQUAL and EQUALP -- the tests the bucket and address indexes
   know how to hash for.  Any other test is the program's own: its table is
   indexed by the hash function given for it (%HT-CUSTOM), or, with none, every
   lookup is the linear scan calling the test."
  (or (eq test 'eq) (eq test 'eql) (eq test 'equal) (eq test 'equalp)))

(defvar *%ht-custom-tests* nil
  "((NAME . HASH-FUNCTION) ...), from DEFINE-HASH-TABLE-TEST.")

(defun define-hash-table-test (name hash-function)
  "SBCL's SB-EXT:DEFINE-HASH-TABLE-TEST, as a function: let NAME, a symbol fbound
   to an equivalence predicate, be a hash table's :TEST, its keys hashed by
   HASH-FUNCTION (%HT-CUSTOM).  Returns NAME."
  (unless (and (symbolp name) (fboundp name))
    (error "define-hash-table-test: ~S is not a symbol naming a function." name))
  (unless (or (functionp hash-function) (and (symbolp hash-function) (fboundp hash-function)))
    (error "define-hash-table-test: ~S is not a function." hash-function))
  (unless (%ht-standard-test-p name)
    (setq *%ht-custom-tests*
          (cons (cons name hash-function)
                (remove name *%ht-custom-tests* :key (function car) :test (function eq)))))
  name)

(defun %ht-custom-hash-for (test)
  "The hash function DEFINE-HASH-TABLE-TEST was given for TEST, a symbol or its function."
  (let ((cur *%ht-custom-tests*))
    (loop
      (when (null cur) (return nil))
      (let ((name (car (car cur))))
        (when (or (eq name test)
                  (and (functionp test) (fboundp name) (eq (symbol-function name) test)))
          (return (cdr (car cur)))))
      (setq cur (cdr cur)))))

(defun %check-key-args (args allowed)
  "Signal PROGRAM-ERROR unless ARGS is a keyword argument list a lambda list
   with the &KEY names ALLOWED takes (CLHS 3.4.1.4, 3.5.1.6): even length, and
   every key one of ALLOWED or :ALLOW-OTHER-KEYS, unless the leftmost
   :ALLOW-OTHER-KEYS is true.  For functions that parse their keywords from
   &REST themselves."
  (let ((scan args) (aok-seen nil) (aok nil))
    (loop
      (when (null scan) (return nil))
      (when (null (cdr scan)) (%signal-program-error) (return nil))
      (when (and (eq (car scan) :allow-other-keys) (not aok-seen))
        (setq aok-seen t)
        (when (cadr scan) (setq aok t)))
      (setq scan (cddr scan)))
    (unless aok
      (let ((scan args))
        (loop
          (when (null scan) (return nil))
          (unless (or (eq (car scan) :allow-other-keys) (member (car scan) allowed))
            (%signal-program-error)
            (return nil))
          (setq scan (cddr scan))))))
  nil)

(defun make-hash-table-args (options)
  "Internal worker: parse OPTIONS plist (`(:test eq :size 100 ...)`) and
   build a metadata-bearing hash-table.  Defaults: test=eql, rsize=2,
   rthresh=1, size=16."
  ;; :WEAKNESS, :SYNCHRONIZED and :HASH-FUNCTION are SBCL's, which libraries
  ;; pass; an odd list or another key used to be ignored without a word.
  (%check-key-args options '(:test :size :rehash-size :rehash-threshold
                             :weakness :synchronized :hash-function))
  (let ((test 'eql) (rsize 2) (rthresh 1) (size 16) (sync nil) (hashf nil) (cur options))
    (loop
      (when (null cur) (return nil))
      (when (null (cdr cur)) (return nil))
      (let ((k (car cur)) (v (cadr cur)))
        (cond
          ((eq k :test)             (setq test (%ht-canonicalize-test v)))
          ((eq k :size)             (setq size v))
          ((eq k :rehash-size)      (setq rsize v))
          ((eq k :rehash-threshold) (setq rthresh v))
          ((eq k :hash-function)    (setq hashf v))
          ((eq k :synchronized)     (setq sync (if v t nil)))))
      (setq cur (cddr cur)))
    ;; Metadata is a PROPER 5-list: (test rsize rthresh size bucket-holder).
    ;; bucket-holder = (vec-or-flag count . strcmp?) — a mutable cell that
    ;; gethash/puthash/remhash use to maintain an O(1) bucket index once the
    ;; table grows past %HT-BUCKET-THRESHOLD entries.  car nil = no index yet
    ;; (still small); car :NOHASH = bucketing disabled (EQUALP, or a key we
    ;; can't structure-hash was inserted); car <vector> = active index.  cddr
    ;; STRCMP? (precomputed: T for EQUAL tables) lets the hot path decide
    ;; string-by-content vs identity WITHOUT a per-op HASH-TABLE-TEST meta walk
    ;; or symbol compare — that overhead is what erased the bucket win.
    ;; The 0-arg / legacy MAKE-HASH-TABLE path (NIL test) does NOT get this
    ;; tail — it stays the pure-alist shape so boot-critical tables (the symbol
    ;; intern table, macro table, ...) are byte-identical and never bucketed.
    ;; EQUALP tables get their own index mode: STRCMP? is :EQUALP, keys hash
    ;; by %HT-EQUALP-HASH (case-folded, = numbers alike) and buckets compare
    ;; with EQUALP.  They used to be linear for good -- cl-bench's MIXBAG,
    ;; 16k mixed keys, was 840x SBCL.
    (let ((holder (cons (if (%ht-standard-test-p test) nil (%ht-nohash))
                        (cons 0 (cond ((eq test 'equal) t)
                                      ((eq test 'equalp) :equalp)
                                      (t nil))))))
      ;; The 7th element, (EPOCH), is the ADDRESS INDEX's cell for EQ/EQL
      ;; tables -- see %HT-ADDR-CELL.  Tables built without it (the 0-arg path,
      ;; a core made before it existed) never index object keys by address.
      ;; The 8th, SYNC, is SBCL's :SYNCHRONIZED as given (SB-EXT:HASH-TABLE-
      ;; SYNCHRONIZED-P reports it; %HT-SYNCHRONIZED-P).  It changes nothing else:
      ;; a table is only ever mutated by the thread that made it here.
      ;; The 9th, of a test of the program's own with a hash function: %HT-CUSTOM.
      ;; (A standard test's index hashes consistently with it already.)
      (cons nil
            (cons (%ht-tag)
                  (list test rsize rthresh size holder (cons nil nil) sync
                        (if (%ht-standard-test-p test)
                            nil
                            (let ((f (or hashf (%ht-custom-hash-for test))))
                              (if f (cons f (make-hash-table :test 'eql)) nil)))))))))

;;; ============================================================
;;; Gensym (for macro expansion)
;;; ============================================================

(defvar *gensym-counter* 0)

;;; ============================================================
;;; String construction (for format replacement)
;;; ============================================================

;;; ============================================================
;;; Multiple Values (bare-metal stub)
;;; ============================================================
;;;
;;; values is a compiler special form (compile-values).
;;; This function handles the funcall/apply case: (apply #'values list).
;;; Its body is the compiler's inline VALUES-LIST, which stores them and checks
;;; how many there are.  The function epilogue does NOT emit set-mv-count 1
;;; (special-cased in compiler).
(defun values (&rest args)
  "Return multiple values. Sets MV buffer for count and extra values."
  (values-list args))

;;; ============================================================
;;; Global Variable Store (bare-metal)
;;; ============================================================
;;;
;;; The MVM compiler emits calls to SYMBOL-VALUE and SET-SYMBOL-VALUE
;;; for defvar/defparameter globals. On bare metal, we implement these
;;; using an alist stored at fixed address 0x600000.
;;; (Was 0x400000 but image+fn-table can extend past 0x400000 for large
;;; builds like fixpoint-ssh. 0x600000 is above page tables at 0x500000.)
;;; Keys are tagged name hashes (fixnums), values are arbitrary.
;;; mem-ref :u64 returns raw bits, which for tagged Lisp values is
;;; the value itself (cons pointers, fixnums, etc.).

;; The global special-variable store at #x10000080 is a HASH TABLE keyed by
;; name-hash (a 60-bit FIXNUM per compute-name-hash — so %ht-hash buckets it
;; O(1)).  It was a hand-rolled LINEAR ALIST until this commit: every global
;; read/write walked the whole chain (symbol-value/set-symbol-value/boundp),
;; and each non-matching node paid an EQL→%IEEE-FLOAT-P comparator call.  UIOP
;; defines hundreds of specials, so the walk cost grew with the corpus and the
;; asdf-gauntlet's big WITH-UPGRADABILITY blocks (which read/write many globals)
;; hit an O(#globals × #accesses) quadratic — minutes/form at forms ~99–109.
;; This is the SAME family as 194bbfb (unindexed alist) but a DIFFERENT site.
;; A 0-arg make-hash-table graduates to the O(1) 256-bucket index past its
;; threshold; the head slot is forwarded by GC exactly like the keyword table
;; (#x10000148) and pkg-by-hash table (#x10000170), which are already
;; hash-table objects at BSS slots — so NO GC change is needed.  (The store
;; head is a hash-table = a cons whose car is the alist and whose cdr carries
;; the %HT-TAG metadata; a value of raw 0 means "not yet created".)
;;; ============================================================
;;; THE RUNTIME-TABLE LOCK
;;; ============================================================
;;;
;;; THE PROBLEM IT EXISTS FOR.  The globals hash table below, the symbol intern
;;; table at #x10000088, the keyword table at #x10000148, the package-by-hash
;;; table at #x10000170 and the macro expander table in mvm/cl-eval.lisp are ONE
;;; SET OF SHARED MUTABLE STRUCTURES.  Every thread interns into them, and a
;;; concurrent PUTHASH is not merely a lost entry: two threads that both miss the
;;; same GETHASH both allocate a symbol and both store it, so `(eq 'foo 'foo)'
;;; stops holding ACROSS THREADS — the one invariant the whole symbol system
;;; rests on.  Until this existed, a second thread could run computation but not
;;; Lisp, and the threaded selftests said so in their headers.
;;;
;;; IT IS A GATE, AND THE GATE IS OFF EVERYWHERE BY DEFAULT.  #x10000DB8 is a
;;; BSS word; nothing writes it unless a program deliberately declares that it
;;; is running more than one thread through the runtime.  While it reads zero —
;;; which is every image ever built, every bare-metal target, every ANSI gate
;;; runner and every ordinary ./modus — %RT-ENTER and %RT-LEAVE are one 32-bit
;;; load and a branch, and the two functions they would call are the NO-OPS
;;; defined here.  A hosted x86-64 image overrides those two
;;; (net/hosted-sync.lisp) with the real thing: a RECURSIVE futex mutex that
;;; also makes region 0 the active heap for the duration, so that everything
;;; allocated while the shared tables are being mutated lands in ONE region
;;; rather than in the mutating thread's own — a symbol reachable only from a
;;; table in region 0 would otherwise be collected the next time its own
;;; thread's region was.
;;;
;;; WHY THE NO-OPS ARE DEFINED HERE RATHER THAN LEFT UNRESOLVED.  An unresolved
;;; call resolves to %UNRESOLVED-FN, which is harmless at runtime but shows up
;;; in every build's unresolved-function census; and the census is a ratchet.
;;; Two one-line defuns keep every non-hosted image's count exactly where it was.
(defun %rt-threads-live-p ()
  "Non-zero when more than one thread is running Lisp through the shared
   runtime tables.  Zero — the BSS default — everywhere else."
  (mem-ref #x10000DB8 :u32))

(declaim (overridable %rt-enter-locked))
(defun %rt-enter-locked () 0)
(declaim (overridable %rt-leave-locked))
(defun %rt-leave-locked () 0)
(declaim (overridable %rt-abandon))
(defun %rt-abandon ()
  "Release the runtime lock entirely if this thread holds it (net/hosted-sync.lisp); a no-op
   where nothing takes it."
  0)

(defun %rt-enter ()
  (if (= (mem-ref #x10000DB8 :u32) 0) 0 (%rt-enter-locked)))

(defun %rt-leave ()
  (if (= (mem-ref #x10000DB8 :u32) 0) 0 (%rt-leave-locked)))

(defun %globals-table ()
  "The globals hash-table object at #x10000080, or NIL if not yet created."
  (let ((head (mem-ref #x10000080 :u64)))
    (if (or (eql head 0) (not (consp head))) nil head)))

;;; ============================================================
;;; PER-THREAD DYNAMIC BINDINGS
;;; ============================================================
;;;
;;; A DYNAMIC BINDING MADE ON A WORKER MUST NOT BE PUBLISHED INTO REGION 0.
;;; Modus shallow-binds specials: COMPILE-LET-WITH-SPECIALS saves the global
;;; cell into a lexical, writes the new value with SET-SYMBOL-VALUE and puts
;;; the old one back in an unwind-protect.  On a worker thread that is the one
;;; forbidden direction of the rule per-region collection rests on:
;;;
;;;   (let ((*tx* (list 0))) …)   on a worker
;;;     1. (LIST 0) conses in the WORKER's region;
;;;     2. the bind writes that cons into the globals table, which lives in
;;;        REGION 0.
;;;
;;; The worker's collector is copying, so the cons is evacuated or reclaimed
;;; and the region-0 slot is never updated: the cell is re-issued as fresh
;;; allocation while *TX* still names it, and its CAR comes back a CHARACTER
;;; or a FUNCTION.  Measured with a between-arm control in
;;; test/glass-tx-cell.lisp: `txfr' (*tx* = a fresh cons) goes FR[pre]=0 ->
;;; FR[post]=1 while `bothnilfr' (*tx* = NIL — nothing to publish) stays 0,
;;; with the same nesting, the same lock and the same 17 collections of the
;;; worker's region between them.
;;;
;;; SO THE BINDING LIVES IN THE THREAD'S OWN STORAGE, WHICH IS WHAT SBCL DOES
;;; WITH PER-SYMBOL TLS INDICES.  Three shapes were rejected first and none of
;;; them should be re-proposed:
;;;   * keeping the value alive in the binding's stack record — it stops being
;;;     COLLECTED but the copying collector still MOVES it, and nothing updates
;;;     the region-0 slot: a use-after-free traded for a stale pointer;
;;;   * copying the value on publish (the CL:INTERN arena route) — interning
;;;     copies a STRING whose identity nobody holds, but a special can be bound
;;;     to any object and EQ IS OBSERVABLE: *TX* must be the same cons TX+
;;;     increments;
;;;   * evaluating the initform in the arena — fixes (let ((*x* (list 0)))) and
;;;     not (let ((*x* some-existing-worker-object))), i.e. it passes the test
;;;     and leaves the general case broken.
;;;
;;; WHERE IT LIVES.  Each thread's 4 KB PER-THREAD WINDOW block (net/hosted-
;;; sync.lisp's %THR-TLS-BLOCK) has its top unused: the window's own slots stop
;;; at offset 0xC37.  Offsets 0xC50..0xFFF of a WORKER's block are private
;;; memory nothing else addresses — the process-global words that share those
;;; ADDRESSES (0x10000DB8, 0x10000DF0, 0x10000E00…, 0x10000F08) are main-image
;;; BSS, not part of any worker's block, which is why this area is addressed
;;; ABSOLUTELY from the thread's own base rather than being claimed as new
;;; window offsets.  (The claim in the campaign notes that "0xC38..0xFFF are
;;; unclaimed" is about window OFFSETS and is false as an address range.)
;;;
;;;   blk+0xC50   address of the next free entry (0 = never used yet)
;;;   blk+0xC58   depth, as a TAGGED fixnum — the collector reads it and
;;;               untags with one SHR, exactly like the MV count
;;;   blk+0xC60   base of this thread's EXTENSION stack (tagged), 0 = none
;;;   blk+0xC70   fallback entry 0: [key][value], 16 bytes, 57 to blk+0x1000
;;;
;;; THE EXTENSION.  57 entries is not enough for real work: the in-image
;;; compiler binds ~12 specials per function it compiles plus one per nested
;;; statement, so a worker that JIT-compiled a closure inside a function died
;;; "dynamic binding stack exhausted" (bordeaux-threads' WITH-LOCK-HELD
;;; reached it).  %TLS-INSTALL (net/hosted-sync.lisp) points blk+0xC60 at a
;;; 16 KB per-CPU area in the thread band -- 960 entries, the top 1 KB being
;;; %DYNB-LOOKUP's index cache -- and the stack
;;; lives there; a thread whose base is 0 uses the 57 in-window entries, as
;;; before.  The collector reads the same word (EMIT-DYNBIND-ROOT-SCAN).
;;;
;;; THE VALUE SLOTS ARE A GC ROOT OF THE OWNING THREAD'S REGION.  A raw
;;; per-thread word is NOT a root — the precise root set is the fixed list in
;;; EMIT-GC-TRAMPOLINE — so translate-x64's trampoline grew a loop over exactly
;;; DEPTH value words, reached through EMIT-TLS-BASE just as the MV-extras loop
;;; is.  The collector runs on the thread that hit its own limit, so the stack
;;; it walks is that thread's.  Without it this would be the rejected shape
;;; above with the staleness merely moved.
;;;
;;; AND EVERY UNARMED THREAD TAKES TODAY'S PATH.  The gate is
;;; (mem-ref #x10000DB8 :u32) — the SAME word %RT-ENTER already tests, zero in
;;; every image that has not declared it is running Lisp on more than one
;;; thread — so a single-threaded ./modus, every bare-metal image and every
;;; ANSI gate runner pays one 32-bit load and a branch on the read path and
;;; reaches the identical code.  The MAIN thread of an armed image has no
;;; WINDOW block: its FS base is 0 (nothing ever wrote the self slot) and
;;; %DYNB-BLOCK answers 0.  It used to shallow-bind for that reason, which was
;;; right for the collector (main IS region 0's mutator) and wrong for CL: every
;;; other thread read main's bindings.  It binds in a stack of its own now --
;;; THE MAIN THREAD'S BINDING STACK, below.
(defun %dynb-block ()
  "This thread's per-thread window BLOCK, or 0 when it has none.

   Reads the self slot THROUGH the window (offset 0xC30 is a window slot, so
   the access carries the FS override), which is what makes it answer about
   THIS thread.  The slot holds the segment BASE, not the block, so the main
   thread's BSS zero is both the correct base and the correct answer here."
  (let ((lo (mem-ref #x10000C30 :u32))
        (hi (mem-ref #x10000C34 :u32)))
    (if (eql hi 0)
        (if (eql lo 0) 0 (+ (%conv-addr #x10000000) lo))
        ;; A NEGATIVE base (AArch64 on macOS: the block is below the region)
        ;; is sign-extended from the high half.
        (if (>= hi #x80000000)
            (+ (%conv-addr #x10000000) (+ (* (* (- hi 4294967296) 65536) 65536) lo))
            (+ (%conv-addr #x10000000) (+ (* (* hi 65536) 65536) lo))))))

;;; ---- THE MAIN THREAD'S BINDING STACK (#x10000D60) ----
;;;
;;; A LET of a special on the MAIN thread used to write the globals pair --
;;; shallow binding -- even with threads running, so a worker reading a
;;; special it had not bound saw main's binding: (let ((*x* :main)) (join-thread
;;; (make-thread (lambda () *x*)))) answered :MAIN where CL (and SBCL) answer
;;; the global value.  secp256k1-fast's per-call scratch specials then made main
;;; and a worker share scratch ("ECDH produced the point at infinity").
;;;
;;; So main has a binding stack too, in the same layout as a worker's window
;;; block (C50 next, C58 depth, C60 extension stack, C70 wide filter), in raw
;;; memory of its own (net/hosted-sync.lisp %DYNB-MAIN-INIT maps it at boot).
;;; Its address cannot be main's window block: main's window IS the low block,
;;; whose C50..FFF are process-global words.  The word at #x10000D60 holds the
;;; block's SEGMENT DELTA (block - #x10000000), the same encoding as the self
;;; slot, so the collector reaches the entries exactly as it reaches a worker's
;;; (EMIT-DYNBIND-ROOT-SCAN, the stop-the-world and parked-actor scans).  Its
;;; LOW BYTE is a flag, the delta being page-aligned:
;;;
;;;   0            no stack (bare metal, every other image): main binds
;;;                shallowly, exactly as before.
;;;   delta | 1    LOG MODE, threads not yet declared.  Main binds shallowly
;;;                (the unarmed path is untouched), and every LET of a special
;;;                also pushes [key][OUTER value] here (the compiler's
;;;                %MLOG-PUSH-FORM; PROGV's %PROGV-SET), popped by its cleanup.
;;;   delta        DEEP MODE, threads declared (gate #x10000DB8 open).  Main
;;;                binds in this stack like any worker; the globals pair keeps
;;;                the GLOBAL value.
;;;
;;; WHY A LOG.  Threads are declared at the first MAKE-THREAD, and main is
;;; usually inside bindings by then -- LOAD's *PACKAGE* / *READTABLE*, or the
;;; LET around the MAKE-THREAD itself.  Those were made shallowly, so the
;;; global values exist only in the cleanups' saved lexicals, out of reach.
;;; The log records them; %DYNB-MAIN-ARM (at %RT-THREADS-ON, gate still shut)
;;; turns the log into deep bindings -- each entry takes the value the binding
;;; above it saved, the innermost one the pair's current value, and the pair
;;; gets back the outermost entry's saved value: the global.  The values are
;;; GC roots in both modes (they are live objects either way).
(defun %dynb-main-block ()
  "Address of the main thread's binding stack's block (see THE MAIN THREAD'S
   BINDING STACK), or 0 when it has none.  The flag byte is masked off."
  (let ((lo (logand (mem-ref #x10000D60 :u32) #xFFFFFF00))
        (hi (mem-ref #x10000D64 :u32)))
    (if (eql hi 0)
        (if (eql lo 0) 0 (+ (%conv-addr #x10000000) lo))
        (if (>= hi #x80000000)
            (+ (%conv-addr #x10000000) (+ (* (* (- hi 4294967296) 65536) 65536) lo))
            (+ (%conv-addr #x10000000) (+ (* (* hi 65536) 65536) lo))))))

(defun %dynb-bblk ()
  "THIS thread's BINDING block: its window block, or on the main thread (no
   window block) main's binding stack -- 0 when it has neither, i.e. when it
   binds shallowly.  %DYNB-BLOCK keeps answering 0 on main: every other user of
   it asks 'am I main / do I own a region', not 'where are my bindings'."
  (let ((b (%dynb-block)))
    (if (eql b 0) (%dynb-main-block) b)))

(defun %mlog-main-p ()
  "T on the main thread (no window block of its own)."
  (and (eql (mem-ref #x10000C30 :u32) 0) (eql (mem-ref #x10000C34 :u32) 0)))

;;; LOG MODE'S FAST PATH IS INLINE (mvm/compiler.lisp %MLOG-PUSH-FORM): the log
;;; lives at a FIXED address on the targets that have it (hosted x86-64 and
;;; threaded hosted AArch64: block #x10020000, the layout's :MAIN-DYNB --
;;; written (%LAYOUT :MAIN-DYNB #x10020000) here, a default x86-64 relies on,
;;; having no such key; entries from block+0x1000, 896 of them before the 64-entry
;;; headroom), and the inline push and pop keep both the next-free word (C50)
;;; and the depth (C58).  These two are its slow paths: a full log, and the
;;; pops that match a full log's pushes.  The ORDER is the inline one: entry,
;;; next-free, depth; pop: depth, next-free.
(defun %mlog-push (key saved)
  "LOG MODE, the log full (see THE MAIN THREAD'S BINDING STACK): COUNT the push
   (blk+0xC68), so its pop is matched; such a binding just stays shallow."
  (when (%mlog-main-p)
    (let ((blk (%dynb-main-block)))
      (unless (eql blk 0)
        (let ((d (mem-ref (+ blk #xC58) :u64)))
          (if (or (> (mem-ref (+ blk #xC68) :u64) 0) (>= d 896))
              (setf (mem-ref (+ blk #xC68) :u64) (+ (mem-ref (+ blk #xC68) :u64) 1))
              (let ((a (%dynb-next blk)))
                (setf (mem-ref a :u64) key)
                (setf (mem-ref (+ a 8) :u64) saved)
                (%dynb-set-top blk (+ a 16) (+ d 1))))))))
  saved)

(defun %mlog-pop (key)
  "The matching push's cleanup: undo a counted push, else pop the top entry
   when it is KEY's (a LET* init that threw before its binding was made leaves
   the top to the binding below)."
  (when (%mlog-main-p)
    (let ((blk (%dynb-main-block)))
      (unless (eql blk 0)
        (let ((sk (mem-ref (+ blk #xC68) :u64))
              (d (mem-ref (+ blk #xC58) :u64)))
          (if (> sk 0)
              (setf (mem-ref (+ blk #xC68) :u64) (- sk 1))
              (when (> d 0)
                (let ((a (- (%dynb-next blk) 16)))
                  (when (eql (mem-ref a :u64) key)
                    (%dynb-set-top blk a (- d 1))))))))))
  0)

;;; The PowerPC Mac's binding log, where there is none: a 32-bit portable layer calls these behind a
;;; flag only the Mac sets (compiler.lisp %CO-LOG-P); net/ppcmac-threads.lisp has the real ones.
(declaim (overridable %co-log-push %co-log-pop))
(defun %co-log-push (key saved) saved)
(defun %co-log-pop (key saved) saved)

(defun %own-region-object-p (x)
  "T when X is a heap object inside THIS thread's own region pair -- the
   shared-store guard's own test (translate-x64, %SSG-EMIT-IN-REGION): the
   objects a worker may not store into shared memory.  NIL on main (which has
   no window block, and no region pair), for immediates, and wherever no
   window was ever seeded.  The pair is the window's words +0x5040 (semispace
   A), +0x5048 (B) and +0x5050 (size), read from this thread's block 32 bits
   at a time (a :U64 MEM-REF is not exact) -- as %SB-WORKER-OBJECT-P reads
   them in a hosted image."
  (let ((blk (%dynb-block)))
    (if (eql blk 0)
        nil
        (let ((w (%val->word x)))
          (if (not (eql (logand w 5) 1))
              nil
              (let ((a (logand w -16))
                    (ba (+ (mem-ref (+ blk #x5040) :u32) (* 4294967296 (mem-ref (+ blk #x5044) :u32))))
                    (bb (+ (mem-ref (+ blk #x5048) :u32) (* 4294967296 (mem-ref (+ blk #x504C) :u32))))
                    (sz (+ (mem-ref (+ blk #x5050) :u32) (* 4294967296 (mem-ref (+ blk #x5054) :u32)))))
                (and (> sz 0)
                     (or (and (>= a ba) (< a (+ ba sz)))
                         (and (>= a bb) (< a (+ bb sz)))))))))))

(defun %dynb-depth (blk)
  "Number of live dynamic bindings on this thread's stack.  Stored TAGGED so
   the collector can untag it with one SHR, as it does the MV count."
  (mem-ref (+ blk #xC58) :u64))

(defun %dynb-base (blk)
  "Address of entry 0: the extension stack when %TLS-INSTALL gave this thread
   one, else the in-window fallback."
  (let ((x (mem-ref (+ blk #xC60) :u64)))
    (if (eql x 0) (+ blk #xC70) x)))

(defun %dynb-capacity (blk)
  "How many entries this thread's stack holds (see THE EXTENSION): 57 in the
   window, else the word just below the extension's entry 0 (%DYNB-EXT-CAP)."
  (let ((ext (mem-ref (+ blk #xC60) :u64)))
    (if (eql ext 0) 57 (%dynb-ext-cap ext))))

;;; AN EXTENSION GROWS.  Each extension holds its capacity in the word just
;;; below entry 0, and its INDEX CACHE (see %DYNB-LOOKUP) follows its last
;;; entry: EXT + 16 x capacity.  The first one is 16 KB -- main's 960 entries
;;; from block+0x1000 (cache at +0x4C00, where the inline paths expect it), a
;;; worker's 959 from its per-CPU area + 16 (%THR-DYNB-STACK) -- and when it
;;; fills, %DYNB-GROW maps one four times the size and moves the entries
;;; there, to 65535 entries (the cache's slots are u16).  SBCL binds 5000
;;; specials deep without a word; 896 here was "dynamic binding stack
;;; exhausted" (test/deep-unwind.lisp).
(defun %dynb-ext-cap (ext) (mem-ref (- ext 8) :u64))

(defun %dynb-cache-slot (ext key)
  "Address of KEY's u16 slot in the index cache of the extension at EXT."
  (+ ext (+ (ash (%dynb-ext-cap ext) 4) (ash (logand key 511) 1))))

(defun %dynb-copy-entries (from to n)
  (let ((i 0))
    (loop
      (when (>= i n) (return nil))
      (setf (mem-ref (+ to (ash i 4)) :u64) (mem-ref (+ from (ash i 4)) :u64))
      (setf (mem-ref (+ to (+ (ash i 4) 8)) :u64) (mem-ref (+ from (+ (ash i 4) 8)) :u64))
      (setq i (+ i 1)))))

(defun %dynb-grow (blk)
  "Move this thread's full extension to a fresh mapping four times its size
   (see AN EXTENSION GROWS).  T when it did; NIL where it cannot (no extension,
   65535 entries already, no %DYNB-MAP-PRIVATE in this image (it is
   net/hosted-sync.lisp's), mmap failed) -- the caller
   then reports the overflow as before.

   THE VALUES ARE ROOTS WHILE THEY MOVE.  The copy loop has back-edges, where a
   stop-the-world collection may park this thread and update the entries --
   the OLD ones, which are still the published stack.  So the copy is redone
   until no collection of region 0 came between its start and its end, and
   the new base and next-free are published right after that check, with no
   back-edge in between.  This thread's own region collects only when it
   allocates, and the copy does not."
  (let* ((ext (mem-ref (+ blk #xC60) :u64))
         (mm (and (not (eql ext 0)) (fboundp '%dynb-map-private)
                  (symbol-function '%dynb-map-private))))
    (when mm
      (let* ((cap (%dynb-ext-cap ext))
             (ncap (min 65535 (* cap 4))))
        (when (> ncap cap)
          (let ((area (funcall mm (logand (+ 16 (ash ncap 4) 1024 4095) (lognot 4095)))))
            (when (and (integerp area) (> area 65536))
              (let ((nx (+ area 16)) (d 0) (done nil))
                (setf (mem-ref (+ area 8) :u64) ncap)
                (loop
                  (when done (return nil))
                  (let ((e (%ht-addr-epoch)))
                    (setq d (%dynb-depth blk))
                    (%dynb-copy-entries ext nx d)
                    (when (eql e (%ht-addr-epoch))
                      (setf (mem-ref (+ blk #xC60) :u64) nx)
                      (setf (mem-ref (+ blk #xC50) :u64) (+ nx (ash d 4)))
                      (setq done t))))
                ;; The index cache, from the moved entries (indices, not
                ;; objects: nothing a collection touches).
                (let ((i 0))
                  (loop
                    (when (>= i d) (return nil))
                    (setf (mem-ref (%dynb-cache-slot nx (mem-ref (+ nx (ash i 4)) :u64)) :u16)
                          (+ i 1))
                    (setq i (+ i 1))))
                t))))))))

(defun %dynb-next (blk)
  "Address of the next free entry's KEY word."
  (let ((a (mem-ref (+ blk #xC50) :u64)))
    (if (eql a 0) (%dynb-base blk) a)))

(defun %dynb-set-top (blk next depth)
  "Publish the stack top.  ORDER IS THE CONTRACT: a caller writes the entry
   BEFORE calling this, because the collector scans exactly DEPTH entries and
   would otherwise walk a word the previous occupant left behind."
  (setf (mem-ref (+ blk #xC50) :u64) next)
  (setf (mem-ref (+ blk #xC58) :u64) depth)
  depth)

(defun %dynb-find (key a i base)
  "Address of the VALUE word of the innermost binding of KEY, or 0.  A is the
   KEY word of entry I; walk DOWN so an inner binding shadows an outer one, and
   never below BASE (entry 0).

   NO MULTIPLICATION AND NO GLOBAL READ ANYWHERE ON THIS PATH — it is called
   from SYMBOL-VALUE, so anything that itself read a global would recurse.

   A LOOP, NOT A RECURSION.  The recursive form took one native frame (about
   1.1 KB) per entry it passed, and this compiler does not eliminate the tail
   call: on an actor's 256 KB stack a miss past ~230 live bindings ran off the
   stack, and the fault came back through an unarmed handler frame to address 0
   (operandi's ACP session actor, second turn).  BASE bounds the walk too, so a
   depth word that disagreed with the entries could never read below them."
  (loop
    (when (or (< i 0) (< a base)) (return 0))
    (when (eql (mem-ref a :u64) key) (return (+ a 8)))
    (setq a (- a 16))
    (setq i (- i 1))))

(defun %dynb-filter (blk)
  "Address of this thread's BOUND-KEY FILTER, or 0 when it has none.

   A read of a special this thread has NOT bound -- almost every read, since a
   worker starts with its per-computation bindings and nothing else -- used to
   walk the whole binding stack before falling through to the global: 0.76 us
   against main's 3 ns, which made elliptic-curve code 6x slower on a thread.
   The filter counts each bound key in a slot chosen by its low bits: %DYNBIND
   counts a key in, %DYNB-UNWIND counts every truncated entry out, and a zero
   counter answers \"not bound here\" without the walk.  Anything that
   desynchronises it can only leave a counter too HIGH (a thread that died with
   bindings live, a saturated counter), which costs a walk and never a wrong
   answer.

   TWO SHAPES.  The WIDE filter -- 4096 one-byte counters, saturating at 255
   and sticky there -- is a hosted thread's, in the thread page, its address in
   the window block's +0xC70 (%TLS-PREPARE-BLOCK writes it).  The NARROW one
   -- 256 16-bit counters in the in-window fallback area, blk+0xC80..0xE7F --
   is what a stack with no wide filter (an actor's) uses.  256 slots were too
   few: a page worker binds some 300 specials for its whole life (weft, shuttle,
   scribe, loom's WITH-THREAD-STATE), which leaves a third of the slots zero,
   so two reads in three of a special it never bound walked all 300 entries --
   LENGTH 5x slower there, Hacker News laid out 2.7x slower than on main.
   With 4096 slots 93% stay zero.

   Both areas are unused exactly when the thread has an extension stack
   (blk+0xC60 non-zero); a thread without one keeps its entries there and has
   no filter."
  (if (eql (mem-ref (+ blk #xC60) :u64) 0)
      0
      (let ((w (mem-ref (+ blk #xC70) :u64)))
        (if (eql w 0) (+ blk #xC80) w))))

(defun %dynb-filter-wide-p (blk)
  (not (eql (mem-ref (+ blk #xC70) :u64) 0)))

(defun %dynb-filter-slot (f key)
  "The narrow filter's 16-bit counter for KEY."
  (+ f (ash (logand key 255) 1)))

(defun %dynb-filter-count (blk f key)
  "Count KEY in: one more live binding of it on this thread."
  (if (%dynb-filter-wide-p blk)
      (let* ((slot (+ f (logand key 4095))) (v (mem-ref slot :u8)))
        (when (< v 255) (setf (mem-ref slot :u8) (+ v 1))))
      (let ((slot (%dynb-filter-slot f key)))
        (setf (mem-ref slot :u16) (logand (+ (mem-ref slot :u16) 1) #xFFFF))))
  0)

(defun %dynb-filter-unbound-p (blk f key)
  "T when the filter proves this thread has no binding of KEY."
  (if (%dynb-filter-wide-p blk)
      (eql (mem-ref (+ f (logand key 4095)) :u8) 0)
      (eql (mem-ref (%dynb-filter-slot f key) :u16) 0)))

(defun %dynb-filter-clear (blk)
  "Zero BLK's filters.  Called wherever the stack is emptied."
  (let ((a (+ blk #xC80)))
    (loop
      (when (>= a (+ blk #xE80)) (return 0))
      (setf (mem-ref a :u32) 0)
      (setq a (+ a 4))))
  (when (%dynb-filter-wide-p blk)
    (let* ((w (mem-ref (+ blk #xC70) :u64)) (a w))
      (loop
        (when (>= a (+ w 4096)) (return 0))
        (setf (mem-ref a :u32) 0)
        (setq a (+ a 4)))))
  0)

(defun %dynb-filter-drop (blk f a top)
  "Count out every entry from the KEY word at A up to TOP."
  (let ((wide (%dynb-filter-wide-p blk)))
    (loop
      (when (>= a top) (return 0))
      (let ((key (mem-ref a :u64)))
        (if wide
            (let* ((slot (+ f (logand key 4095))) (v (mem-ref slot :u8)))
              ;; 255 is sticky: once saturated the true count is lost, so the
              ;; slot stays \"maybe bound\" (a walk, never a wrong answer).
              (when (and (> v 0) (< v 255)) (setf (mem-ref slot :u8) (- v 1))))
            (let ((slot (%dynb-filter-slot f key)))
              (setf (mem-ref slot :u16) (logand (- (mem-ref slot :u16) 1) #xFFFF)))))
      (setq a (+ a 16)))))

(defun %dynb-lookup (blk key)
  "Address of the VALUE word of this thread's innermost binding of KEY, or 0:
   the index cache, then %DYNB-FIND behind the filter (wide or narrow:
   %DYNB-FILTER-UNBOUND-P).  Same no-global-read
   rule as %DYNB-FIND.

   THE INDEX CACHE.  The filter answers a read of a special this thread has
   NOT bound; a read of one it HAS bound still walked the stack down to the
   binding, and the code that binds specials binds MANY and then reads them
   in its inner loops: secp256k1-fast's WITH-FRESH-CT-SCRATCH binds ~55
   scratch specials per call, so every field operation on a worker walked
   ~27 entries per special read, and BIP-340 verify ran 2.5-3.5x slower on a
   worker than on main.  So 1 KB after the extension's last entry
   (%DYNB-CACHE-SLOT; ext+0x3C00 in the first 16 KB area) is 512 u16 slots, one per
   (KEY mod 512), each holding the 1-based INDEX of the binding of a key in
   that slot (0 = none).  %DYNBIND writes the slot on every push and a walk
   that finds the key writes it back, so a slot only ever names the innermost
   binding of its key: a push of the same key overwrites it, and a slot whose
   entry was popped is caught by the two checks a hit makes -- the index is
   at or below the live depth, and that entry's key word is KEY.  Popping
   needs no maintenance, and neither does a reused stack: until this thread
   pushes into a slot, no live entry carries a key of that slot, so whatever
   the slot holds fails the key check.  Collisions only cost a walk.

   NOT BOUND IS REMEMBERED TOO.  A special that shares its filter counter with
   one bound for the thread's whole life is walked for at every read, in vain:
   *GF-CACHE-EPOCH*, read at every generic call, shares *MVM-EVAL-CACHE*'s,
   which each coroutine binds, and the walks were 14% of TI Explorer's launch
   under cortez.  A walk that finds nothing writes 65535 in KEY's index slot,
   and KEY in one of 64 words at blk+0xC80 (the narrow filter's, unused beside
   a wide one).  Both must match.  A push of KEY overwrites the index slot, so
   the pair cannot outlive a binding; another key's miss that marks the slot
   again (equal mod 512, so mod 64) overwrites the word.  Not on a stack of
   65535 entries, where the mark is an index."
  (let ((ext (mem-ref (+ blk #xC60) :u64)))
    (if (eql ext 0)
        (%dynb-find key (- (%dynb-next blk) 16) (- (%dynb-depth blk) 1) (+ blk #xC70))
        (let* ((cs (%dynb-cache-slot ext key))
               (ix (mem-ref cs :u16))
               (d (mem-ref (+ blk #xC58) :u64)))
          (if (and (> ix 0) (<= ix d)
                   (eq (mem-ref (+ ext (ash (- ix 1) 4)) :u64) key))
              (+ ext (- (ash ix 4) 8))
              (if (or (%dynb-filter-unbound-p blk (%dynb-filter blk) key)
                      (and (eq ix 65535)
                           (eq (mem-ref (+ blk (+ #xC80 (ash (logand key 63) 3))) :u64) key)
                           (%dynb-filter-wide-p blk)
                           (< (%dynb-ext-cap ext) 65535)))
                  0
                  (let ((a (%dynb-find key (- (%dynb-next blk) 16) (- d 1) ext)))
                    (if (eql a 0)
                        (progn
                          (when (and (%dynb-filter-wide-p blk) (< (%dynb-ext-cap ext) 65535))
                            (setf (mem-ref (+ blk (+ #xC80 (ash (logand key 63) 3))) :u64) key)
                            (setf (mem-ref cs :u16) 65535))
                          0)
                        (progn
                          (setf (mem-ref cs :u16) (+ (ash (- (- a 8) ext) -4) 1))
                          a)))))))))

(defun %dynb-unwind (blk key a i)
  "Pop this thread's innermost binding when it is a binding of KEY: A is the
   KEY word of the TOP entry, I its index.  Answers 1 when it popped one, 0
   when the top entry is not KEY's (nothing is touched).

   ONLY THE TOP ENTRY, NEVER A SEARCH.  Every binding is undone by its own
   cleanup, innermost first, and a LET or PROGV of several specials undoes
   them in REVERSE binding order (COMPILE-LET-WITH-SPECIALS, %PROGV-RESTORE)
   -- so when a restore runs, its own entry is the one on top, or it was never
   made (a LET* init that threw before it) and the top belongs to the binding
   below.  This used to search down for KEY and truncate there, with restores
   in binding order: the first restore of a LET took all of its own entries,
   and every later one then found an OUTER binding of its variable and
   truncated to it, taking every live binding above that.  shuttle's compiler
   binds (*strict* *in-function*) and then *out* in each function it compiles;
   compiling a nested JS function on a worker lost the outer *out*, and the
   outer compile read it unbound (test/let-specials-nested.lisp).  The main
   thread binds shallowly and never comes here."
  (declare (ignore i))
  (if (and (>= a (%dynb-base blk)) (eql (mem-ref a :u64) key))
      (let ((f (%dynb-filter blk)))
        (unless (eql f 0) (%dynb-filter-drop blk f a (%dynb-next blk)))
        (%dynb-set-top blk a (- (%dynb-depth blk) 1))
        1)
      0))

(defun %dynb-overflow (key)
  "This thread's binding stack is full (%DYNB-CAPACITY entries).  An honest error rather than a
   silent shallow bind: a shallow bind here is the region-0 publication this
   whole mechanism exists to prevent, and it would additionally desynchronise
   the stack so the matching %DYNUNBIND truncated somebody else's entry."
  (error "dynamic binding stack exhausted (~D nested specials) for key ~S"
         (%dynb-capacity (%dynb-bblk)) key))

;;; ---- UNBOUND, as a value a cell can hold ----
;;;
;;; A special that is unbound used to be simply ABSENT from the globals table,
;;; and that cannot express "unbound again": a LET of an unbound special saved
;;; absent as NIL and restored that NIL, leaving the variable BOUND after the
;;; LET, and MAKUNBOUND was a no-op because removing a pair would strand every
;;; cell memoised in code (the AOT cache, baked runtime cells, per-site
;;; caches -- all rely on pairs never being replaced).  So unbound is now also
;;; a VALUE: this immediate (low nibble 5, low byte #xB5 -- not a character,
;;; whose low byte is #x05, and never a pointer, so no collector touches it).
;;; A cell holding it is unbound.  Every READ maps it: the compiled AOT reads
;;; to NIL (exactly what an absent pair already read as), runtime reads to
;;; UNBOUND-VARIABLE, BOUNDP to NIL.  Only the LET / PROGV SAVE keeps it as
;;; is, which is what makes the restore put "unbound" back.  The literal is
;;; repeated at each hot site rather than called; keep them identical.
(defun %unbound-marker ()
  "The value a globals cell holds while its special is unbound."
  (%word->val #x0BADB0B5))

;;; THE ARMED MAIN THREAD'S PUSH AND POP (inline in %DYNBIND and %DYNUNBIND)
;;; at the block's fixed addresses (net/hosted-sync.lisp %DYNB-MAIN-INIT:
;;; #x10020000 on hosted x86-64 and threaded hosted AArch64, so the delta word
;;; reads #x20000 -- spelled (%LAYOUT :MAIN-DYNB #x10020000), a literal at
;;; compile time; the default must be the registered block, or x86-64 silently
;;; takes the general path: fixed-addresses.lisp CHECK H4): next-free C50,
;;; depth C58, entries from +0x1000, index cache +0x4C00, wide filter +0x5000.
;;; The same stores %DYNBIND / %DYNB-UNWIND make through the generic helpers, in raw
;;; fixnum arithmetic and no calls -- the generic path made a LET of three
;;; specials 7x dearer on main once a thread had run.  Order as there: entry,
;;; next-free, depth (the collector scans DEPTH entries), then filter, cache.
(defun %dynbind (key val)
  "Establish a dynamic binding of the global named by KEY (a name hash).
   A drop-in replacement for the SET-SYMBOL-VALUE that COMPILE-LET-WITH-
   SPECIALS used to emit, and identical to it on every unarmed thread.

   THE UNARMED ARM GOES THROUGH %GV-SET, NOT SET-SYMBOL-VALUE.  %GV-SET is
   SET-SYMBOL-VALUE with the in-place update the compiled SETQ of a special
   already uses: it probes the globals table's bucket layout directly with
   %GV-CELL and SET-CDRs the pair, where SET-SYMBOL-VALUE reaches the same
   table through the generic PUTHASH.  A LET of a special paid that twice,
   once to install and once to restore, and a dynamic binding is not a rare
   operation -- it is every WITH-* macro in the system.

   THE ARMED MAIN THREAD (threads declared, this thread has no binding
   block) binds shallowly too, and an EXISTING pair is stored in place,
   unlocked -- exactly what the compiled SETQ of a special has always done
   on that thread (%GV-SET's armed arm).  Only an INSERT (no pair yet) goes
   through SET-SYMBOL-VALUE.  This arm used to be SET-SYMBOL-VALUE for every
   bind and unbind, which made a LET on main 20-100x dearer once any thread
   had run.  What that call's %RT-ENTER / %RT-LEAVE buys, chased:
     * on an EXISTING pair, PUTHASH is a publish fence and a SET-CDR -- no
       allocation, no rehash, nothing for the lock's region hop to redirect.
       The lock only orders the store against other threads' LOCKED
       sections, and none of them depends on a pair's value staying put:
       lock-free readers (%GV-CELL, %HT-GET-RO) were already the design,
       a rehash (%HT-REBUILD-INDEX) builds a new bucket vector over the SAME
       pairs and publishes it whole, and pairs are never replaced.  The
       fence orders a freshly built value before the store that publishes
       it: a no-op on x86 (stores are not reordered with stores), and on a
       weakly ordered target this store is exactly as strong as the
       unlocked compiled SETQ on main already was -- no weaker.
     * on an INSERT, it is everything: the new pair and bucket entry are
       allocated in region 0 (the lock arena), the bucket index may be
       rebuilt, and two threads inserting the same key must not both win.
       So the insert keeps the lock.
   A worker NEVER reaches this arm once its window is installed (its block is
   non-zero).  SINCE 2026-11-27 main does not reach it either where it has a
   binding stack of its own (x86-64 hosted: see THE MAIN THREAD'S BINDING
   STACK, whose fixed-address push is inline just above), because main's
   shallow binding WAS the global value a worker read for a special it had not
   bound; test/thread-bindings.lisp holds that against SBCL.  The arm stays
   for a main thread without a stack (the other threaded targets).  (The READER-ERROR an
   earlier attempt at this recorded did not reproduce on this tree, nor on a
   rebuild of the commit that recorded it with the change re-applied; that
   tree failed hosted-dynbind identically with and without the change.)"
  (if (eql (mem-ref #x10000DB8 :u32) 0)
      (%gv-set key val)
      (if (and (eq (mem-ref #x10000C30 :u32) 0) (eq (mem-ref #x10000C34 :u32) 0)
               (eq (mem-ref #x10000D60 :u32) (+ (%layout :main-dynb #x10020000) -268435456)) (eq (mem-ref #x10000D64 :u32) 0)
               ;; %DYNB-MAIN-PUSH, inline -- on the first extension only (a
               ;; grown one's cache is elsewhere: %DYNB-GROW)
               (eql (mem-ref (+ (%layout :main-dynb #x10020000) #xC60) :u64)
                    (+ (%layout :main-dynb #x10020000) #x1000))
               (< (the fixnum (mem-ref (+ (%layout :main-dynb #x10020000) #xC58) :u64)) 896))
          (let ((n (the fixnum (mem-ref (+ (%layout :main-dynb #x10020000) #xC50) :u64)))
                (d (the fixnum (mem-ref (+ (%layout :main-dynb #x10020000) #xC58) :u64)))
                (fa (%fixnum-+ (+ (%layout :main-dynb #x10020000) #x5000) (logand key 4095))))
            (setf (mem-ref n :u64) key)
            (setf (mem-ref (%fixnum-+ n 8) :u64) val)
            (setf (mem-ref (+ (%layout :main-dynb #x10020000) #xC50) :u64) (%fixnum-+ n 16))
            (setf (mem-ref (+ (%layout :main-dynb #x10020000) #xC58) :u64) (%fixnum-+ d 1))
            (let ((v (the fixnum (mem-ref fa :u8))))
              (when (< v 255) (setf (mem-ref fa :u8) (%fixnum-+ v 1))))
            (setf (mem-ref (%fixnum-+ (+ (%layout :main-dynb #x10020000) #x4C00) (%fixnum-+ (logand key 511) (logand key 511))) :u16)
                  (%fixnum-+ d 1))
            val)
      (let ((blk (%dynb-bblk)))
        (if (eql blk 0)
            ;; ARMED, NO BLOCK: the main thread (see THE ARMED MAIN THREAD
            ;; in the docstring).  An EXISTING pair is stored in place, unlocked, like
            ;; the compiled SETQ; only an insert takes SET-SYMBOL-VALUE's lock.
            (let ((cl (%gv-cell key)))
              (if cl (progn (set-cdr cl val) val) (set-symbol-value key val)))
            (let ((d (%dynb-depth blk))
                  (a (%dynb-next blk)))
              ;; HEADROOM.  Signalling the overflow binds specials too
              ;; (condition creation, the handler machinery), so an error
              ;; raised with the stack FULL overflowed again inside its own
              ;; signalling and took the process down silently.  With the
              ;; 1024-entry extension the error is raised 64 entries short of
              ;; full -- only on the way up, at exactly that depth -- and the
              ;; handler runs in the reserve.  The hard stop stays at capacity.
              (if (or (>= d (%dynb-capacity blk))
                      (and (> (%dynb-capacity blk) 64)
                           (= d (- (%dynb-capacity blk) 64))))
                  ;; AN EXTENSION GROWS (see %DYNB-EXT-CAP) before it overflows.
                  (if (%dynb-grow blk)
                      (%dynbind key val)
                      (%dynb-overflow key))
                  (progn
                    ;; Entry first, top second — see %DYNB-SET-TOP.
                    (setf (mem-ref a :u64) key)
                    (setf (mem-ref (+ a 8) :u64) val)
                    (%dynb-set-top blk (+ a 16) (+ d 1))
                    (let ((f (%dynb-filter blk)))
                      (unless (eql f 0)
                        (%dynb-filter-count blk f key)
                        ;; The index cache (see %DYNB-LOOKUP): this push is
                        ;; now KEY's innermost binding, entry D, 1-based D+1.
                        ;; F is non-zero exactly when the extension is.
                        (setf (mem-ref (%dynb-cache-slot (mem-ref (+ blk #xC60) :u64) key)
                                       :u16)
                              (+ d 1))))
                    val))))))))

(defun %dynunbind (key saved)
  "Undo the matching %DYNBIND.  SAVED is the value the compiler read before
   the binding was made; it is what the shallow path restores and what the
   deep path ignores, because the deep path's outer value is still sitting in
   the entry below the one it truncates away."
  (if (eql (mem-ref #x10000DB8 :u32) 0)
      (%gv-set key saved)
      (if (and (eq (mem-ref #x10000C30 :u32) 0) (eq (mem-ref #x10000C34 :u32) 0)
               (eq (mem-ref #x10000D60 :u32) (+ (%layout :main-dynb #x10020000) -268435456)) (eq (mem-ref #x10000D64 :u32) 0)
               ;; %DYNB-MAIN-POP, inline
               (> (the fixnum (mem-ref (+ (%layout :main-dynb #x10020000) #xC58) :u64)) 0)
               (eq (mem-ref (%fixnum-- (the fixnum (mem-ref (+ (%layout :main-dynb #x10020000) #xC50) :u64)) 16) :u64) key))
          (let ((n (the fixnum (mem-ref (+ (%layout :main-dynb #x10020000) #xC50) :u64)))
                (d (the fixnum (mem-ref (+ (%layout :main-dynb #x10020000) #xC58) :u64)))
                (fa (%fixnum-+ (+ (%layout :main-dynb #x10020000) #x5000) (logand key 4095))))
            (setf (mem-ref (+ (%layout :main-dynb #x10020000) #xC58) :u64) (%fixnum-- d 1))
            (setf (mem-ref (+ (%layout :main-dynb #x10020000) #xC50) :u64) (%fixnum-- n 16))
            (let ((v (the fixnum (mem-ref fa :u8))))
              (when (and (> v 0) (< v 255)) (setf (mem-ref fa :u8) (%fixnum-- v 1))))
            saved)
      (let ((blk (%dynb-bblk)))
        (if (eql blk 0)
            (let ((cl (%gv-cell key)))
              (if cl (progn (set-cdr cl saved) saved) (set-symbol-value key saved)))
            (let ((d (%dynb-depth blk)))
              (if (and (> d 0)
                       (eql (%dynb-unwind blk key (- (%dynb-next blk) 16) (- d 1)) 1))
                  saved
                  ;; NOTHING OF KEY'S ON TOP.  On the MAIN thread that is a
                  ;; binding made shallowly -- before its stack existed, or
                  ;; past the log's headroom (%MLOG-PUSH) -- so it is undone
                  ;; shallowly.  A worker's never were: nothing to undo.
                  (if (and (eql (%dynb-block) 0) (eql (%dynb-lookup blk key) 0))
                      (let ((cl (%gv-cell key)))
                        (if cl (progn (set-cdr cl saved) saved) (set-symbol-value key saved)))
                      saved))))))))

(defun set-symbol-value (name-hash value)
  "Set a global variable by its tagged name hash.  O(1) via the globals
   hash table at #x10000080, created lazily on first use."
  ;; A SETQ OF A SPECIAL THIS THREAD HAS BOUND MUST HIT THAT BINDING, not the
  ;; process-wide cell — otherwise (let ((*x* …)) (setq *x* …)) on a worker
  ;; would put the worker's object back into region 0 through the side door.
  ;; Assignment to a special this thread has NOT bound still writes the shared
  ;; table: that is a different operation with a different (and still open)
  ;; cross-region story, and it is not what a LET does.
  (unless (eql (mem-ref #x10000DB8 :u32) 0)
    (let ((blk (%dynb-bblk)))
      (unless (eql blk 0)
        (let ((a (%dynb-lookup blk name-hash)))
          (unless (eql a 0)
            (setf (mem-ref a :u64) value)
            (return-from set-symbol-value value))))))
  (%rt-enter)
  (let ((tbl (%globals-table)))
    (unless tbl
      ;; (pinned: see %HT-PINNED-P)
      (setq tbl (make-hash-table))
      (setf (mem-ref #x10000080 :u64) tbl))
    ;; No memo to drop when a pair is CREATED: a memo for this key could only
    ;; point at an earlier pair for it, and this table never has one -- it is
    ;; pinned (%HT-PINNED-P: its pairs are kept, never re-consed), nothing
    ;; REMHASHes it and MAKUNBOUND keeps the pair.  Runtime-compiled code
    ;; quotes these pairs on the same grounds.  Dropping all 16384 memos per
    ;; new global was 2.7 G instructions of an x64 start.
    (puthash name-hash tbl value))
  (%rt-leave)
  value)

(defun %gv-cell (%gv-key)
  "The (key . value) pair for global KEY (a name-hash fixnum) in the globals
   table, or NIL if absent / table not yet built.  HOT PATH: this is the
   compiled read/write of every special variable (compile-variable-ref and
   compile-setq emit %GV-REF / %GV-SET).  A tight probe of the existing
   table — same bucket layout as GETHASH's fixnum path (see %HT-HASH) — with
   none of GETHASH's generality: a special read went 112 ns -> ~25 ns.  Falls
   back to NIL (= use the slow path) while the table is still small (no
   bucket vector yet)."
  (let ((%gv-ht (mem-ref #x10000080 :u64)))
    ;; EQ, not EQL: EQL is a full function here, and any callee of this probe
    ;; that reads a special re-enters %GV-REF -> %GV-CELL (boot stack overflow).
    (if (or (eq %gv-ht 0) (not (consp %gv-ht)))
        nil
        (let* ((%gv-c (cdr %gv-ht))
               (%gv-holder (and (consp %gv-c) (car (cdr (cdr (cdr (cdr (cdr %gv-c))))))))
               (%gv-vec (and %gv-holder (car %gv-holder))))
          (if (or (null %gv-vec) (fixnump %gv-vec))
              (%gv-cell-slow %gv-key %gv-ht)
              ;; ONE HASH FUNCTION, CALLED — never a second copy of the mix.
              ;; This used to inline %HT-HASH's fixnum arithmetic for speed.
              ;; The copy and the original are the same source and still
              ;; disagreed once compiled: on the JS MVM (web/mvm.js) the same
              ;; key and mask gave bucket 0x74F here and 0x8DE in %HT-HASH, so
              ;; every global read missed its bucket, %GV-SET re-inserted
              ;; instead of updating, and *SYMBOL-FUNCTION-TABLE* read back NIL
              ;; at boot.  %HT-BUCKET-FIND and %HT-BUCKET-PUT already state the
              ;; rule this violated: both call THIS function, so they cannot
              ;; diverge.  A duplicated hash is a latent bug on any target
              ;; whose codegen differs at the two sites.
              (let ((%gv-h (%ht-hash %gv-key nil
                                     (- (%prim-array-length %gv-vec) 1))))
                (if (fixnump %gv-h)
                    (let ((%gv-cur (%word-aref %gv-vec %gv-h)))
                      (loop
                        (when (null %gv-cur) (return nil))
                        (let ((%gv-e (car %gv-cur)))
                          (when (eq (car %gv-e) %gv-key) (return %gv-e)))
                        (setq %gv-cur (cdr %gv-cur))))
                    ;; :NOHASH — not a bucketable key; the alist is the answer
                    (%gv-cell-slow %gv-key %gv-ht))))))))

(defun %gv-cell-slow (%gv-key %gv-ht)
  "Linear-alist probe for a globals table that has no bucket index yet."
  (let ((%gv-cur (car %gv-ht)))
    (loop
      (when (null %gv-cur) (return nil))
      (let ((%gv-pair (car %gv-cur)))
        (when (eq (car %gv-pair) %gv-key) (return %gv-pair)))
      (setq %gv-cur (cdr %gv-cur)))))

(defun %dynb-value-addr (key)
  "Address of THIS THREAD's innermost dynamic binding of KEY, or 0.

   The one place the three COMPILED read paths ask the question, so they
   cannot drift apart again -- which is exactly what happened: %DYNBIND puts
   a worker's binding in that thread's own storage, SYMBOL-VALUE was taught
   to look there, and the compiled reads (which is what a reference to a
   special in compiled code actually becomes) were not.  The gate is the
   word %RT-ENTER and %DYNBIND already test, so an unarmed image pays one
   32-bit load and a branch."
  ;; THE COMMON CASES ARE FUSED, with no call: this thread's block
  ;; (%DYNB-BLOCK's arithmetic, inline); then, with an extension stack, the
  ;; wide filter's counter for KEY (zero: not bound here -- a worker's read of
  ;; a special it never bound, its commonest read) and the INDEX CACHE's hit
  ;; (KEY bound by an enclosing LET, the next commonest; see %DYNB-LOOKUP).
  ;; Anything else -- no extension, the narrow filter, a cache miss -- takes
  ;; %DYNB-LOOKUP, which repeats both and walks.  EQ, not EQL: every word
  ;; compared here is a fixnum, and EQL compiles to a type dispatch.
  (if (eq (mem-ref #x10000DB8 :u32) 0)
      0
      (let ((lo (mem-ref #x10000C30 :u32))
            (hi (mem-ref #x10000C34 :u32)))
        ;; A WORKER WITH A BLOCK ABOVE 4 GB (a 64-bit hosted one), first and with no call: the
        ;; compiler binds forty specials and reads them all the time, and in a coroutine a
        ;; sixth of compiling was here.
        (when (not (eq hi 0))
          (let* ((d (mem-ref #x10000C30 :u64))     ; half the block's distance, as a fixnum
                 (o (%fixnum-+ d d))
                 (w (mem-ref (%fixnum-+ (%conv-addr #x10000C70) o) :u64))
                 (x (mem-ref (%fixnum-+ (%conv-addr #x10000C60) o) :u64)))
            (when (not (or (eq w 0) (eq x 0)))
              (when (eq (mem-ref (%fixnum-+ w (logand key 4095)) :u8) 0)
                (return-from %dynb-value-addr 0))
              ;; the u16 at X + 16 * CAP + 2 * (KEY mod 512) (%DYNB-CACHE-SLOT), and its entry
              (let* ((k (logand key 511))
                     (n (the fixnum (mem-ref (%fixnum-+ x -8) :u64)))
                     (n2 (%fixnum-+ n n)) (n4 (%fixnum-+ n2 n2)) (n8 (%fixnum-+ n4 n4))
                     (i (mem-ref (%fixnum-+ (%fixnum-+ x (%fixnum-+ n8 n8)) (%fixnum-+ k k)) :u16))
                     (i2 (%fixnum-+ i i)) (i4 (%fixnum-+ i2 i2)) (i8 (%fixnum-+ i4 i4))
                     (e (%fixnum-+ x (%fixnum-+ i8 i8))))     ; just past entry I
                (when (and (not (eq i 0))
                           (<= (the fixnum i) (the fixnum (mem-ref (%fixnum-+ (%conv-addr #x10000C58) o) :u64)))
                           (eq (mem-ref (%fixnum-+ e -16) :u64) key))
                  (return-from %dynb-value-addr (%fixnum-+ e -8)))
                (return-from %dynb-value-addr
                  (%dynb-lookup (%fixnum-+ (%conv-addr #x10000000) o) key))))))
        ;; MAIN (no window block): its binding stack, if it has one.
        (when (and (eq hi 0) (eq lo 0))
          (setq lo (logand (mem-ref #x10000D60 :u32) #xFFFFFF00))
          (setq hi (mem-ref #x10000D64 :u32))
          ;; THE FIXED ONE, fused at its constant addresses (see THE
          ;; ARMED MAIN THREAD'S PUSH AND POP): the filter, then the index cache.
          ;; Not once it has grown (AN EXTENSION GROWS): the general path.
          (when (and (eq lo (+ (%layout :main-dynb #x10020000) -268435456)) (eq hi 0)
                     (eq (mem-ref (+ (%layout :main-dynb #x10020000) #xC60) :u64)
                         (+ (%layout :main-dynb #x10020000) #x1000)))
            (return-from %dynb-value-addr
              (if (eq (mem-ref (%fixnum-+ (+ (%layout :main-dynb #x10020000) #x5000) (logand key 4095)) :u8) 0)
                  0
                  (let ((ix (the fixnum (mem-ref (%fixnum-+ (+ (%layout :main-dynb #x10020000) #x4C00) (%fixnum-+ (logand key 511) (logand key 511))) :u16))))
                    (let* ((i2 (%fixnum-+ ix ix)) (i4 (%fixnum-+ i2 i2))
                           (i8 (%fixnum-+ i4 i4)) (i16 (%fixnum-+ i8 i8)))
                      (if (and (> ix 0)
                               (<= ix (the fixnum (mem-ref (+ (%layout :main-dynb #x10020000) #xC58) :u64)))
                               (eq (mem-ref (%fixnum-+ (+ (%layout :main-dynb #x10020000) #xFF0) i16) :u64) key))
                          (%fixnum-+ (+ (%layout :main-dynb #x10020000) #xFF8) i16)
                          (%dynb-lookup (%conv-addr (%layout :main-dynb #x10020000)) key))))))))
        (if (and (eq hi 0) (eq lo 0))
            0
            (let* ((blk (if (eq hi 0)
                            (+ (%conv-addr #x10000000) lo)
                            (if (>= hi #x80000000)
                                (+ (%conv-addr #x10000000) (+ (* (* (- hi 4294967296) 65536) 65536) lo))
                                (+ (%conv-addr #x10000000) (+ (* (* hi 65536) 65536) lo)))))
                   (ext (mem-ref (+ blk #xC60) :u64)))
              (if (eq ext 0)
                  (%dynb-lookup blk key)
                  (let ((w (mem-ref (+ blk #xC70) :u64)))
                    (if (and (not (eq w 0))
                             (eq (mem-ref (+ w (logand key 4095)) :u8) 0))
                        0
                        (let ((ix (mem-ref (%dynb-cache-slot ext key) :u16)))
                          (if (and (> ix 0)
                                   (<= ix (mem-ref (+ blk #xC58) :u64))
                                   (eq (mem-ref (+ ext (- (ash ix 4) 16)) :u64) key))
                              (+ ext (- (ash ix 4) 8))
                              (%dynb-lookup blk key)))))))))))

(defun %gv-ref (%gv-key)
  "Compiled special-variable READ: value of global KEY, NIL if absent
   (SYMBOL-VALUE's contract for an integer key).  Locals are %GV-prefixed on
   purpose: a plain name that is also a known global would compile as a
   DYNAMIC bind, which calls %GV-SET, which calls this — infinite recursion
   at boot (seen with the first version).

   THIS THREAD'S OWN DYNAMIC BINDINGS COME FIRST, for the same reason
   SYMBOL-VALUE consults them: %DYNBIND puts a worker's binding in that
   thread's own storage and NOT in the globals table, so a read that goes
   straight to the table does not see the binding it is inside.  This is the
   COMPILED read — what every reference to a special in compiled code
   becomes — so without this the per-thread mechanism is established by the
   binding and then ignored by every reader of it.  The gate is the word
   %RT-ENTER and %DYNBIND already test: an image that never declared itself
   threaded pays one 32-bit load and a branch and reaches the identical line
   below, and the main thread of a threaded image pays two more and reaches
   it too, because its window base is zero."
  ;; The arming-word test is INLINE, not inside the helper: a CALL here is not
  ;; "one load and a branch", and this is the read every reference to a
  ;; special in compiled code becomes.  Measured with the helper called
  ;; unconditionally: PRIN1-TO-STRING +30%.
  ;; A cell holding the unbound marker reads as an absent one: NIL.
  (let ((%gv-v (if (eql (mem-ref #x10000DB8 :u32) 0)
                   (let ((%gv-cl (%gv-cell %gv-key)))
                     (if %gv-cl (cdr %gv-cl) nil))
                   (let ((%gv-a (%dynb-value-addr %gv-key)))
                     (if (eql %gv-a 0)
                         (let ((%gv-cl (%gv-cell %gv-key)))
                           (if %gv-cl (cdr %gv-cl) nil))
                         (mem-ref %gv-a :u64))))))
    (if (eq %gv-v (%word->val #x0BADB0B5)) nil %gv-v)))

(defun %gv-save (%gv-key)
  "The LET / PROGV SAVE of a special: %GV-REF, except that unbound -- an
   absent pair or one holding the unbound marker -- comes back AS the marker,
   so the restore makes the variable unbound again instead of binding it to
   NIL."
  (if (eql (mem-ref #x10000DB8 :u32) 0)
      (let ((%gv-cl (%gv-cell %gv-key)))
        (if %gv-cl (cdr %gv-cl) (%word->val #x0BADB0B5)))
      (let ((%gv-a (%dynb-value-addr %gv-key)))
        (if (eql %gv-a 0)
            (let ((%gv-cl (%gv-cell %gv-key)))
              (if %gv-cl (cdr %gv-cl) (%word->val #x0BADB0B5)))
            (mem-ref %gv-a :u64)))))

;;; ---- The global-cell cache (see the block comment above
;;; ---- %COMPILE-GLOBAL-READ-AOT in mvm/compiler.lisp) ----
;;;
;;; #x10000FA0 holds a vector of 16384 cells, indexed by a slot the COMPILER
;;; assigned to each global name at build time.  An AOT read loads the vector,
;;; loads its slot, and CDRs the pair; only a miss reaches here.  The literals
;;; are spelled out rather than shared through a constant because prelude and
;;; compiler are compiled as separate units and a defconstant that disagreed
;;; would alias two globals onto one slot silently.

(defun %gv-cache-init-once ()
  "Create the cache vector, at most once.  The guard word at #x10000FA8 is
   what makes this safe to call from the miss path: MAKE-ARRAY itself reads
   specials, and each of those reads misses and calls back in here, so an
   unguarded version recurses until the stack ends."
  (when (eq (mem-ref #x10000FA8 :u64) 0)
    (setf (mem-ref #x10000FA8 :u64) 2)   ; tagged fixnum 1
    ;; NIL-filled, not merely zero-filled.  ALLOC-ARRAY zero-inits to FIXNUM 0
    ;; on the arches that have the zero-init (x64, i386); the read site's CONSP
    ;; test rejects a 0 anyway, but a bare-metal arena that is not zeroed would
    ;; otherwise hand the read a word that could be cons-TAGGED garbage, and a
    ;; cached pointer is exactly the thing that must never be garbage.
    ;; Publish the vector LAST: until #x10000FA0 is non-fixnum every read takes
    ;; the miss path, which is what makes the fill loop's own special reads
    ;; (and MAKE-ARRAY's) safe.
    (let ((%gv-cv (make-array 16384)) (%gv-i 0))
      (loop
        (when (>= %gv-i 16384) (return nil))
        (%ht-vec-set %gv-cv %gv-i nil)
        (setq %gv-i (+ %gv-i 1)))
      (setf (mem-ref #x10000FA0 :u64) %gv-cv))))

(defun %gv-cache-flush ()
  "Drop every memoised cell.  Nothing needs it today (see SET-SYMBOL-VALUE):
   kept for a change that would let the globals table replace a pair."
  (let ((%gv-cv (mem-ref #x10000FA0 :u64)))
    (if (fixnump %gv-cv)
        nil
        (let ((%gv-i 0))
          (loop
            (when (>= %gv-i 16384) (return nil))
            (%ht-vec-set %gv-cv %gv-i nil)
            (setq %gv-i (+ %gv-i 1)))))))

(defun %gv-ref-fill (%gv-key %gv-slot)
  "AOT special-variable read, slow path: the value of global KEY, NIL when it
   has no cell -- %GV-REF's contract exactly -- memoising the cell in cache
   slot SLOT when there is one.  A global with no cell is NOT cached, so one
   created later by SETQ is picked up by the next read.
   The slot is re-checked before probing: the inline read already did, so that
   costs one load there, and it is what makes the CALL-only emission
   (*GV-CACHE-MODE* :call) a real fallback rather than a slowdown."
  (let ((%gv-cv (mem-ref #x10000FA0 :u64)))
    ;; THREADS ARMED (the inline read sends every read here then): this
    ;; thread's own dynamic binding, which the memoised pair cannot see, wins;
    ;; with none -- always so on main, whose window base is zero -- the cache
    ;; below answers as usual.
    (let ((%gv-a (if (or (eql (mem-ref #x10000DB8 :u32) 0)
                        ;; A WORKER THAT HAS NOT BOUND KEY, its commonest read, is told here and
                        ;; not by a call: it has a window block, and its wide filter (window
                        ;; +0xC70) counts nothing for KEY.  %DYNB-VALUE-ADDR's own first test.
                        (and (not (eq (mem-ref #x10000C34 :u32) 0))   ; a block above 4 GB: a 64-bit hosted one
                             (let* ((%gv-d (mem-ref #x10000C30 :u64))  ; half the block's distance, as a fixnum
                                    (%gv-w (mem-ref (%fixnum-+ (%conv-addr #x10000C70) (%fixnum-+ %gv-d %gv-d)) :u64)))
                               (and (not (eq %gv-w 0))
                                    (eq (mem-ref (%fixnum-+ %gv-w (logand %gv-key 4095)) :u8) 0)))))
                    0
                    (%dynb-value-addr %gv-key))))
     (if (not (eql %gv-a 0))
      (let ((%gv-v (mem-ref %gv-a :u64))) (if (eq %gv-v (%word->val #x0BADB0B5)) nil %gv-v))
     (if (fixnump %gv-cv)
        ;; Never built on a WORKER: its allocations die with it.  Boot builds
        ;; the vector at the first special read, long before threads arm.
        (progn (when (eql (mem-ref #x10000DB8 :u32) 0) (%gv-cache-init-once))
               (%gv-ref %gv-key))
        (let ((%gv-hit (%word-aref %gv-cv %gv-slot)))
          (if (if (consp %gv-hit) (eq (car %gv-hit) %gv-key) nil)
              ;; The inline read sends an unbound-marked cell here too.
              (let ((%gv-v (cdr %gv-hit))) (if (eq %gv-v (%word->val #x0BADB0B5)) nil %gv-v))
              (let ((%gv-cl (%gv-cell %gv-key)))
                (if (consp %gv-cl)
                    ;; The store is BOUND, not sequenced: a variable-index
                    ;; ASET in a non-last position compiles with dest=nil and
                    ;; may not land (CLAUDE.md Active Limitation 2) --
                    ;; %HT-VEC-SET does the same.
                    (let ((%gv-st (%word-aset %gv-cv %gv-slot %gv-cl)))
                      %gv-st
                      (let ((%gv-v (cdr %gv-cl))) (if (eq %gv-v (%word->val #x0BADB0B5)) nil %gv-v)))
                    nil)))))))))

(defun %gv-save-fill (%gv-key %gv-slot)
  "The AOT LET-special SAVE through cache slot SLOT: %GV-SAVE's contract
   (unbound comes back as the unbound marker), memoising the cell."
  (if (or (eql (mem-ref #x10000DB8 :u32) 0)       ; unarmed, or no binding
          (and (eql (mem-ref #x10000C30 :u32) 0)  ; block (main): see THE
               (eql (mem-ref #x10000C34 :u32) 0)
               (or (and (eql (mem-ref #x10000D60 :u32) 0) (eql (mem-ref #x10000D64 :u32) 0))
                   ;; main's own stack: the cell is right while main holds no
                   ;; binding of the key (its filter counter, fixed address)
                   (and (eql (mem-ref #x10000D60 :u32) (+ (%layout :main-dynb #x10020000) -268435456)) (eql (mem-ref #x10000D64 :u32) 0)
                        (eql (mem-ref (%fixnum-+ (+ (%layout :main-dynb #x10020000) #x5000) (logand %gv-key 4095)) :u8) 0))))) ; ARMED MAIN THREAD
      (let ((%gv-c (%gv-memo-cell %gv-key %gv-slot)))
        (if %gv-c (cdr %gv-c) (%gv-save %gv-key)))
      (%gv-save %gv-key)))

(defun %gv-memo-cell (%gv-key %gv-slot)
  "The globals cell for KEY through cache slot SLOT (filling the slot on a
   miss), or NIL when there is no cell or no cache vector yet.  For threads
   that bind SHALLOWLY only (unarmed, or the armed main thread -- see
   %DYNBIND): a memoised pair cannot see a worker's own binding."
  (let ((%gv-cv (mem-ref #x10000FA0 :u64)))
    (if (fixnump %gv-cv)
        nil
        (let ((%gv-hit (%word-aref %gv-cv %gv-slot)))
          (if (if (consp %gv-hit) (eq (car %gv-hit) %gv-key) nil)
              %gv-hit
              (let ((%gv-cl (%gv-cell %gv-key)))
                (if (consp %gv-cl)
                    (let ((%gv-st (%word-aset %gv-cv %gv-slot %gv-cl)))
                      %gv-st
                      %gv-cl)
                    nil)))))))

(defun %gv-set-c (%gv-key %gv-val %gv-slot)
  "%GV-SET through the cell cache: the AOT SETQ of a special that has a slot.
   Unarmed and the cell exists: store in place, no table probe.  Otherwise
   exactly %GV-SET (which consults this thread's bindings, and creates the
   cell -- flushing the cache -- when there is none)."
  (if (or (eql (mem-ref #x10000DB8 :u32) 0)       ; unarmed, or no binding
          (and (eql (mem-ref #x10000C30 :u32) 0)  ; block (main): see THE
               (eql (mem-ref #x10000C34 :u32) 0)
               (or (and (eql (mem-ref #x10000D60 :u32) 0) (eql (mem-ref #x10000D64 :u32) 0))
                   ;; main's own stack: the cell is right while main holds no
                   ;; binding of the key (its filter counter, fixed address)
                   (and (eql (mem-ref #x10000D60 :u32) (+ (%layout :main-dynb #x10020000) -268435456)) (eql (mem-ref #x10000D64 :u32) 0)
                        (eql (mem-ref (%fixnum-+ (+ (%layout :main-dynb #x10020000) #x5000) (logand %gv-key 4095)) :u8) 0))))) ; ARMED MAIN THREAD
      (let ((%gv-c (%gv-memo-cell %gv-key %gv-slot)))
        (if %gv-c
            (progn (set-cdr %gv-c %gv-val) %gv-val)
            (%gv-set %gv-key %gv-val)))
      (%gv-set %gv-key %gv-val)))

(defun %dynbind-c (%gv-key %gv-val %gv-slot)
  "%DYNBIND through the cell cache: its unarmed arm is %GV-SET (see there)."
  (if (or (eql (mem-ref #x10000DB8 :u32) 0)       ; unarmed, or no binding
          (and (eql (mem-ref #x10000C30 :u32) 0)  ; block (main): see THE
               (eql (mem-ref #x10000C34 :u32) 0)
               (eql (mem-ref #x10000D60 :u32) 0) (eql (mem-ref #x10000D64 :u32) 0))) ; ARMED MAIN THREAD
      (%gv-set-c %gv-key %gv-val %gv-slot)
      (%dynbind %gv-key %gv-val)))

(defun %dynunbind-c (%gv-key %gv-saved %gv-slot)
  "%DYNUNBIND through the cell cache: its unarmed arm is %GV-SET too."
  (if (or (eql (mem-ref #x10000DB8 :u32) 0)       ; unarmed, or no binding
          (and (eql (mem-ref #x10000C30 :u32) 0)  ; block (main): see THE
               (eql (mem-ref #x10000C34 :u32) 0)
               (eql (mem-ref #x10000D60 :u32) 0) (eql (mem-ref #x10000D64 :u32) 0))) ; ARMED MAIN THREAD
      (%gv-set-c %gv-key %gv-saved %gv-slot)
      (%dynunbind %gv-key %gv-saved)))

(defun %gv-cell-ref (%gv-cell %gv-key)
  "The LET-special save through a cell baked at a runtime compile: the
   cell's value on an unarmed image, else %GV-SAVE (thread bindings first)."
  (if (or (eql (mem-ref #x10000DB8 :u32) 0)       ; unarmed, or no binding
          (and (eql (mem-ref #x10000C30 :u32) 0)  ; block (main): see THE
               (eql (mem-ref #x10000C34 :u32) 0)
               (or (and (eql (mem-ref #x10000D60 :u32) 0) (eql (mem-ref #x10000D64 :u32) 0))
                   ;; main's own stack: the cell is right while main holds no
                   ;; binding of the key (its filter counter, fixed address)
                   (and (eql (mem-ref #x10000D60 :u32) (+ (%layout :main-dynb #x10020000) -268435456)) (eql (mem-ref #x10000D64 :u32) 0)
                        (eql (mem-ref (%fixnum-+ (+ (%layout :main-dynb #x10020000) #x5000) (logand %gv-key 4095)) :u8) 0))))) ; ARMED MAIN THREAD
      (cdr %gv-cell)
      (%gv-save %gv-key)))

(defun %dynbind-cell (%gv-cell %gv-key %gv-val)
  "%DYNBIND through a cell baked at a runtime compile: its unarmed arm is a
   store into the cell (%GV-SET's in-place update, without the probe)."
  (if (or (eql (mem-ref #x10000DB8 :u32) 0)       ; unarmed, or no binding
          (and (eql (mem-ref #x10000C30 :u32) 0)  ; block (main): see THE
               (eql (mem-ref #x10000C34 :u32) 0)
               (eql (mem-ref #x10000D60 :u32) 0) (eql (mem-ref #x10000D64 :u32) 0))) ; ARMED MAIN THREAD
      (progn (set-cdr %gv-cell %gv-val) %gv-val)
      (%dynbind %gv-key %gv-val)))

(defun %let-unwind (%gv-cell %gv-key %gv-saved)
  "The restore a LET of a special makes in line (compiler.lisp %COMPILE-LET-SPECIALS-FAST, its
   RECHECK arm), for the copy an error or a non-local exit runs: the log's pop, then the store
   into the cell.  NIL when the binding is not the cell's to undo; the caller then unbinds it."
  (when (if (eql (mem-ref #x10000D60 :u8) 0)
            (and %gv-cell (eql (mem-ref #x10000DB8 :u32) 0))
            (progn (%mlog-pop %gv-key) %gv-cell))
    (set-cdr %gv-cell %gv-saved)
    t))

;;; A LET OF A SPECIAL OUT OF LINE (compiler.lisp %COMPILE-LET-SPECIALS-CALLS): what the inline
;;; form does, for code not asked to be fast.  In line it is some 40 forms a special, and compiling
;;; them was most of the time to compile a small function with one; these are three calls.
;;; #x10000DB8 is zero until threads are declared, #x10000D60's low byte set while main logs its
;;; shallow bindings (THE MAIN THREAD'S BINDING STACK).
(defun %let-save-cell (%gv-cell %gv-key)
  (if (eql (mem-ref #x10000DB8 :u32) 0) (cdr %gv-cell) (%gv-save %gv-key)))

(defun %let-bind-cell (%gv-cell %gv-key %gv-saved %gv-val)
  (if (eql (mem-ref #x10000DB8 :u32) 0)
      (progn
        (unless (eql (mem-ref #x10000D60 :u8) 0)
          (let ((n (the fixnum (mem-ref (+ (%layout :main-dynb #x10020000) #xC50) :u64))))
            (if (< n (+ (%layout :main-dynb #x10020000) #x4800))
                (progn
                  (setf (mem-ref n :u64) %gv-key)
                  (setf (mem-ref (%fixnum-+ n 8) :u64) %gv-saved)
                  (setf (mem-ref (+ (%layout :main-dynb #x10020000) #xC50) :u64) (%fixnum-+ n 16))
                  (setf (mem-ref (+ (%layout :main-dynb #x10020000) #xC58) :u64)
                        (%fixnum-+ (the fixnum (mem-ref (+ (%layout :main-dynb #x10020000) #xC58) :u64)) 1)))
                (%mlog-push %gv-key %gv-saved))))
        (set-cdr %gv-cell %gv-val))
      (%dynbind-cell %gv-cell %gv-key %gv-val))
  nil)

(defun %let-unbind-cell (%gv-cell %gv-key %gv-saved)
  "The body may have started the first thread: the gate is asked again."
  (cond ((not (eql (mem-ref #x10000D60 :u8) 0))
         (let ((n (the fixnum (mem-ref (+ (%layout :main-dynb #x10020000) #xC50) :u64))))
           (if (< n (+ (%layout :main-dynb #x10020000) #x4800))
               (when (and (> n (+ (%layout :main-dynb #x10020000) #x1000))
                          (eql (mem-ref (%fixnum-- n 16) :u64) %gv-key))
                 (setf (mem-ref (+ (%layout :main-dynb #x10020000) #xC58) :u64)
                       (%fixnum-- (the fixnum (mem-ref (+ (%layout :main-dynb #x10020000) #xC58) :u64)) 1))
                 (setf (mem-ref (+ (%layout :main-dynb #x10020000) #xC50) :u64) (%fixnum-- n 16)))
               (%mlog-pop %gv-key)))
         (set-cdr %gv-cell %gv-saved))
        ((eql (mem-ref #x10000DB8 :u32) 0) (set-cdr %gv-cell %gv-saved))
        (t (%dynunbind-cell %gv-cell %gv-key %gv-saved)))
  nil)

(defun %dynunbind-cell (%gv-cell %gv-key %gv-saved)
  "%DYNUNBIND through a cell baked at a runtime compile."
  (if (or (eql (mem-ref #x10000DB8 :u32) 0)       ; unarmed, or no binding
          (and (eql (mem-ref #x10000C30 :u32) 0)  ; block (main): see THE
               (eql (mem-ref #x10000C34 :u32) 0)
               (eql (mem-ref #x10000D60 :u32) 0) (eql (mem-ref #x10000D64 :u32) 0))) ; ARMED MAIN THREAD
      (progn (set-cdr %gv-cell %gv-saved) %gv-saved)
      (%dynunbind %gv-key %gv-saved)))

(defun %gv-set-cell (%gv-key %gv-val %gv-cell)
  "A runtime SETQ of a special whose cell was baked at compile time, slow arm
   (a value that may be an in-module closure): on an unarmed image store into
   the cell, else %GV-SET (this thread's binding first)."
  (if (or (eql (mem-ref #x10000DB8 :u32) 0)       ; unarmed, or no binding
          (and (eql (mem-ref #x10000C30 :u32) 0)  ; block (main): see THE
               (eql (mem-ref #x10000C34 :u32) 0)
               (or (and (eql (mem-ref #x10000D60 :u32) 0) (eql (mem-ref #x10000D64 :u32) 0))
                   ;; main's own stack: the cell is right while main holds no
                   ;; binding of the key (its filter counter, fixed address)
                   (and (eql (mem-ref #x10000D60 :u32) (+ (%layout :main-dynb #x10020000) -268435456)) (eql (mem-ref #x10000D64 :u32) 0)
                        (eql (mem-ref (%fixnum-+ (+ (%layout :main-dynb #x10020000) #x5000) (logand %gv-key 4095)) :u8) 0))))) ; ARMED MAIN THREAD
      (progn (set-cdr %gv-cell %gv-val) %gv-val)
      (%gv-set %gv-key %gv-val)))

(defun %gv-set-def (%gv-key %gv-val)
  "The DEFVAR/DEFPARAMETER store: %GV-SET under a name the bytecode
   interpreter recognises as a storage sink (see %MVM-STORE-FN-NAME-P)."
  (%gv-set %gv-key %gv-val))

(defun %gv-set (%gv-key %gv-val)
  "Compiled special-variable WRITE: update in place when the global exists,
   else insert through SET-SYMBOL-VALUE (which also creates the table).

   A SETQ OF A SPECIAL THIS THREAD HAS BOUND MUST HIT THAT BINDING, which is
   the rule SET-SYMBOL-VALUE already states and this -- the COMPILED write,
   i.e. what every SETQ of a special in compiled code becomes -- did not
   follow.  The read twin of the same omission is in %GV-REF.  Without it a
   worker's (let ((*x* 1)) (setq *x* 9) ...) wrote 9 into the PROCESS-WIDE
   cell, so the binding did not see its own assignment and main was left
   holding 9 after the worker exited: bits 16 and 32 of
   test/hosted-dynbind.lisp, plus its *DA*-on-main check.

   Assignment to a special this thread has NOT bound still writes the shared
   table.  That is a different operation with its own open cross-region
   story, and it is not what a LET does."
  ;; Inline gate, as in %GV-REF: a call on the store path is not free either.
  (if (eql (mem-ref #x10000DB8 :u32) 0)
      (let ((%gv-cl (%gv-cell %gv-key)))
        (if %gv-cl
            (progn (set-cdr %gv-cl %gv-val) %gv-val)
            (set-symbol-value %gv-key %gv-val)))
      (let ((%gv-a (%dynb-value-addr %gv-key)))
        (if (eql %gv-a 0)
            (let ((%gv-cl (%gv-cell %gv-key)))
              (if %gv-cl
                  (progn (set-cdr %gv-cl %gv-val) %gv-val)
                  (set-symbol-value %gv-key %gv-val)))
            (progn (setf (mem-ref %gv-a :u64) %gv-val) %gv-val)))))

;;; ============================================================
;;; Interned Symbols
;;; ============================================================
;;;
;;; Symbols are 1-slot objects with subtag #x50.
;;;   Slot 0: name-hash (tagged fixnum, dual-FNV-1a)
;;;
;;; The intern table at 0x620000 maps name-hash → symbol object.
;;; %intern-symbol is called by compile-quote for every quoted symbol
;;; and by the reader's mksym for every parsed symbol.
;;; Since intern returns the same object for the same name, eq works.

(defun init-symbol-table ()
  "Initialize the intern table at 0x620000."
  (setf (mem-ref #x10000088 :u64) (make-hash-table)))

(defun init-keyword-table ()
  "Initialize the keyword intern table at #x10000148.
   Distinct from the symbol table so KEYWORDP can identify keywords without
   a per-symbol package slot.  See compile-keyword in mvm/compiler.lisp."
  (setf (mem-ref #x10000148 :u64) (make-hash-table)))

(defun %intern-symbol (name-hash)
  "Legacy 1-arg intern.  Delegates to %INTERN-SYMBOL-PKG with pkg-hash=0
   (i.e. no known home package).  Kept for back-compat with anything
   that interns a symbol without knowing its package — gensyms,
   constructed names, the old read path before the reader started
   passing *package*.  All `'foo' literals in source compile through
   %INTERN-SYMBOL-PKG instead and arrive package-tagged."
  (%intern-symbol-pkg name-hash 0))


(defun %intern-symbol-pkg (name-hash pkg-hash)
  "Intern a symbol identified by (NAME-HASH, PKG-HASH), under the runtime-table
   lock.  See %RT-ENTER: the lock is a load and a branch until a program
   declares that it is running Lisp on more than one thread, and from then on it
   both serialises the table and makes region 0 the heap the symbol is allocated
   in — a symbol reachable only from a table in region 0 would be collected the
   next time its own thread's region was.

   THE WRAPPER IS A SEPARATE FUNCTION because this compiler resolves every call
   to the LAST defun of a name, so a hosted image cannot wrap a function by
   redefining it and calling the old one.  Splitting the body out is the only
   shape that lets the lock be added in ONE place and still be overridable.

   A SYMBOL THAT ALREADY EXISTS IS FOUND WITHOUT THE LOCK (%HT-GET-RO): that
   is nearly every call, and taking the lock for each one serialised every
   thread running interpreted code on it (~31 interns per interpreted call).
   Only a miss takes the lock, and the locked body looks again before it
   inserts, so two threads that both miss still make one symbol."
  (let ((hit (%ht-get-ro (if (= pkg-hash 0)
                             name-hash
                             (%symbol-pkg-key name-hash pkg-hash))
                         (mem-ref #x10000088 :u64))))
    (if hit
        hit
        (progn
          (%rt-enter)
          (let ((r (%intern-symbol-pkg-1 name-hash pkg-hash)))
            (%rt-leave)
            r)))))

(defun %symbol-pkg-key (name-hash pkg-hash)
  "The per-package symbol-table key for (NAME-HASH, PKG-HASH).  ONE definition,
   called by %INTERN-SYMBOL-PKG-1 here and by cl-packages.lisp's INTERN path,
   which must produce the SAME key (they used to be two copies of one formula).

   The mask must be a FIXNUM at the target's width.  #x3FFFFFFFFFFFFFFF is one
   at 62 bits and a BIGNUM at 30, where (logand <fixnum> <bignum>) makes every
   package-qualified symbol's key a bignum -- so every GETHASH on the symbol
   table hashed and compared through the limb machinery, and the hosted RV32 CL
   image, with no collector yet, ran out of heap in BIGNUM-CMP while compiling
   its first --eval form.  At 30 bits the mask is +fixnum-max+; the 64-bit
   expression is unchanged."
  (if (> +fixnum-bits+ 32)
      (logand (%fixnum-+ name-hash (%fixnum-* pkg-hash +fixnum-half-max+))
              #x3FFFFFFFFFFFFFFF)
      (logand (%fixnum-+ name-hash (%fixnum-* pkg-hash +fixnum-half-max+))
              +fixnum-max+)))

(defun %intern-symbol-pkg-1 (name-hash pkg-hash)
  "Intern a symbol identified by (NAME-HASH, PKG-HASH).  Per CLHS
   11.1.2 — see SYMBOLS_PLAN.md — symbol identity is per-package: the
   same NAME-HASH in two different packages produces two distinct
   symbol objects.  This is a reversal of the prior unified model
   where `(eq cl-test::x ds4::x)' was T.

   Returns the canonical symbol for the (NAME-HASH, PKG-HASH) pair;
   multiple calls with the same pair return `eq' results.

   The symbol is always 3-slot [hash, package, name].  PKG-HASH = 0
   means `no home package' (uninterned gensyms): those still share by
   NAME-HASH alone via the single-key path so that
   `(eq (gensym) (gensym))' false but `(eq '#:G '#:G)' from the same
   literal holds.

   Storage: the symbol intern table at #x10000088 is keyed by a
   composite of NAME-HASH and PKG-HASH.  pkg-hash=0 uses the bare
   name-hash so the legacy uninterned path stays compatible.

   GC-safety: %ALLOC-SYM3 can trigger GC, which moves the hash table
   to to-space and updates the root slot at #x10000088.  Re-read the
   root AFTER the allocation."
  (setf (mem-ref #x10000C80 :u64) (+ (mem-ref #x10000C80 :u64) 1))
  ;; Composite key: name-hash for no-package syms (legacy / uninterned),
  ;; otherwise combine name-hash + pkg-hash so that the same name in two
  ;; packages keys to two distinct slots.  Multiplier is a large prime;
  ;; mod 2^62 keeps the result in fixnum range.  MUST use %fixnum-+ / %fixnum-*
  ;; (raw, wrapping :add / :mul): plain + and * now promote on overflow to a
  ;; BIGNUM, and in-image (logand <bignum> mask) is lossy — that produced an
  ;; inconsistent intern key and symbols failed to resolve ("implicit
  ;; global <param>").  The mask makes the wraparound irrelevant.
  (let ((key (if (= pkg-hash 0)
                 name-hash
                 (%symbol-pkg-key name-hash pkg-hash))))
    (let ((table (mem-ref #x10000088 :u64)))
      (let ((existing (gethash key table)))
        (cond
          (existing
           ;; Same (name, pkg) pair — return cached.
           (setf (mem-ref #x10000C80 :u64) (- (mem-ref #x10000C80 :u64) 1))
           existing)
          (t
           (let ((sym (%alloc-sym3)))
             (aset sym 0 name-hash)
             (aset sym 3 nil)    ; property list (cl-packages %SYM-PLIST)
             (aset sym 4 nil)    ; qualified-name memo (cl-eval %SYM-QN-REMEMBER)
             ;; Look up the home package.  pkg-hash=0 means none.
             ;;
             ;; A NON-zero pkg-hash means compile-quote knew this literal's
             ;; home package at build time — it is a genuine interned
             ;; symbol, never a gensym (those pass pkg-hash=0).  But the
             ;; build-host package may not have a runtime counterpart in
             ;; the pkg-by-hash table: ANSI-test deftest bodies and our own
             ;; source are READ into host packages like MODUS.MVM /
             ;; COMMON-LISP-USER, only some of which are registered.  When
             ;; the lookup misses, leaving slot 1 NIL is WRONG: the printer
             ;; then treats the symbol as uninterned and emits `#:NAME`
             ;; (format-s, print-cons, print-array all expect bare `NAME`).
             ;; So a known-but-unresolved home package falls back to the
             ;; default user package (CL-USER) — the symbol IS interned,
             ;; just in a package whose hash we don't carry.  Genuine
             ;; uninterned symbols keep slot 1 = NIL via the pkg-hash=0
             ;; branch; keywords never reach here (they intern through
             ;; %INTERN-KEYWORD).
             (let ((pkg nil))
               (when (> pkg-hash 0)
                 (let ((pkg-tab (mem-ref #x10000170 :u64)))
                   (when pkg-tab
                     (setq pkg (gethash pkg-hash pkg-tab))
                     (when (null pkg)
                       ;; Unresolved known package — default to CL-USER,
                       ;; looked up from the same table by its canonical
                       ;; name hash (self-heals if registration changes).
                       (setq pkg (gethash 51798093 pkg-tab))))))  ; COMMON-LISP-USER
               (aset sym 1 pkg))
             (aset sym 2 "")    ; name — SYMBOL-NAME reverse-fills via *SYM-NAME-TABLE*
             ;; Re-read the root — %ALLOC-SYM3 may have triggered GC.
             (let ((live-table (mem-ref #x10000088 :u64)))
               (puthash key live-table sym))
             (setf (mem-ref #x10000C80 :u64) (- (mem-ref #x10000C80 :u64) 1))
             sym)))))))

;;; Pkg-by-hash root.  We DON'T use a Lisp special variable because
;;; referencing `*pkg-by-hash*' from %INTERN-SYMBOL-PKG would recurse
;;; to intern that variable's name and blow the stack at boot.  The
;;; slot at #x10000170 holds a hash-table object; readers go through
;;; (mem-ref #x10000170 :u64) and trust the GC to walk the slot as a
;;; root (same convention as the symbol intern table at #x10000088).
(defun %init-pkg-by-hash ()
  (setf (mem-ref #x10000170 :u64) (make-hash-table)))

(defun %seed-static-keyword (kw)
  "Register static keyword object KW (image constant pool) in the keyword
   table, so %INTERN-KEYWORD -- the reader, INTERN, runtime-compiled code --
   returns the same object the image's literals load.  Called only from the
   generated %SEED-STATIC-KEYWORDS, right after INIT-KEYWORD-TABLE.  A heap
   keyword already in the table under the same hash means something interned
   it before seeding: EQ between it and the literal is lost, so say so."
  (let* ((table (mem-ref #x10000148 :u64))
         (h (aref kw 0))
         (old (gethash h table)))
    (cond ((null old) (puthash h table kw))
          ((eq old kw) nil)
          (t (write-string-serial "  !! static keyword seeded after a heap copy: hash ")
             (write-object h)
             (write-char-serial 10)))))

(defun %intern-keyword (name-hash)
  "Intern a keyword by name hash, under the runtime-table lock.  Split into a
   wrapper and a body for the reason %INTERN-SYMBOL-PKG gives.

   THIS ONE IS HOT: compile-keyword emits a call to it for EVERY `:foo' literal
   in compiled code, so it runs on every evaluation of every keyword, FORMAT's
   included.  That is exactly why it must be locked once a second thread exists,
   and exactly why the lock has to cost nothing until then.

   So a keyword that exists — every one after its first use — is found
   WITHOUT the lock (%HT-GET-RO).  Measured before that: ~116 keyword interns
   per interpreted function call, each a lock acquisition, which put every
   thread running interpreted code in one queue.  A miss takes the lock and
   the locked body looks again before it inserts."
  (let ((hit (%ht-get-ro name-hash (mem-ref #x10000148 :u64))))
    (if hit
        hit
        (progn
          (%rt-enter)
          (let ((r (%intern-keyword-1 name-hash)))
            (%rt-leave)
            r)))))

(defun %intern-keyword-1 (name-hash)
  "Intern a keyword by name hash.  Same shape as %INTERN-SYMBOL but uses
   the keyword table at #x10000148 and allocates a #x53-subtag object so
   KEYWORDP can identify it.  Compile-keyword in compiler.lisp emits
   `(li v0 hash) (call %INTERN-KEYWORD)' for every `:foo' literal in
   compiled code; the runtime reader's `intern KEYWORD' path lands here
   too via cl-packages.lisp.  Eq across both routes is preserved by the
   shared name-hash → object table."
  (let ((table (mem-ref #x10000148 :u64)))
    (let ((existing (gethash name-hash table)))
      (if existing
          existing
          (let ((kw (%make-keyword-obj)))
            (aset kw 0 name-hash)
            ;; Re-read the root (see %intern-symbol comment) — GC during
            ;; %make-keyword-obj may have relocated the table.
            (let ((live-table (mem-ref #x10000148 :u64)))
              (puthash name-hash live-table kw))
            kw)))))

;;; ============================================================
;;; Error handling (bare-metal stubs)
;;; ============================================================
;;;
;;; On bare metal, errors halt the system. MVM-compiled code calls
;;; these with variable arity — extra args are silently ignored.

;; FORMAT lives in cl-printer.lisp.  A nil-stub at this location used
;; to mask the real prelude FORMAT above (L1010); both are then masked
;; in turn by cl-printer's.  Removed 2026-06-01 as part of the
;; redefinition audit.

;;; ============================================================
;;; Type checking stubs
;;; ============================================================

;;; ============================================================
;;; Hash / symbol stubs
;;; ============================================================

;;; ============================================================
;;; Sequence utilities
;;; ============================================================

;; Does SUBSEQ of a narrow (base) string return a narrow string, as CL's
;; "same actual array element type" says?  Off by default (every image keeps
;; its old wide result); the Mac turns it on: its boot cuts thousands of names
;; out of narrow packed text, and each came out wide, 4 bytes a character.
(declaim (overridable %base-subseq-p))
(defun %base-subseq-p () nil)

(defun subseq (seq start &optional end-arg)
  "Return a subsequence from START to END (END defaults to length)."
  ;; A narrow string, where %BASE-SUBSEQ-P: a narrow copy of the bytes.
  (when (and (%base-subseq-p) (%prim-base-string-p seq))
    (let* ((n (array-length seq))
           (end (if end-arg end-arg n)))
      (when (and (fixnump start) (fixnump end) (<= 0 start) (<= start end) (<= end n))
        (let* ((len (- end start)) (r (%make-base-string len)) (i 0))
          (loop (when (>= i len) (return-from subseq r))
            (%u8-set r i (%u8-ref seq (+ start i)))
            (setq i (+ i 1)))))))
  ;; A packed string where fresh strings are 32-bit (%STRING32-STRINGS-P).
  (when (and (%string32-strings-p)
             (or (%prim-string32-p seq) (%prim-base-string-p seq)))
    (let* ((n (array-length seq))
           (end (if end-arg end-arg n)))
      (when (and (fixnump start) (fixnump end) (<= 0 start) (<= start end) (<= end n))
        (let ((r (%make-string-array (- end start))))
          (when (%string-bulk-copy r 0 seq start (- end start))
            (return-from subseq r))))))
  ;; A simple string with fixnum bounds in range: the code words copied
  ;; directly (the general path below asked LENGTH twice and the bulk-copy
  ;; predicates; JSON-SIMPLE:PARSE spent a fifth of its time here).
  (when (%prim-simple-string-p seq)
    (let* ((n (array-length seq))
           (end (if end-arg end-arg n)))
      (when (and (fixnump start) (fixnump end) (<= 0 start) (<= start end) (<= end n)
                 (< (- end start) 64))
        (let* ((len (- end start)) (r (%make-string-array len)) (i 0))
          ;; a narrow-strings build makes 32-bit (#x15) strings
          (cond ((%prim-string32-p r)
                 (loop (when (>= i len) (return-from subseq r))
                   (%c32-set r i (%word-aref seq (+ start i)))
                   (setq i (+ i 1))))
                ;; a narrow string (*BASE-STRINGS-ONLY*): a checked byte store
                ((%prim-base-string-p r)
                 (loop (when (>= i len) (return-from subseq r))
                   (%base-string-set r i (%word-aref seq (+ start i)))
                   (setq i (+ i 1))))
                (t
                 (loop (when (>= i len) (return-from subseq r))
                   (%word-aset r i (%word-aref seq (+ start i)))
                   (setq i (+ i 1)))))))))
;; A NARROW string where SUBSEQ makes word strings (the web image): the
  ;; byte codes into the word string's slots.  The general path below stored
  ;; each through %ASET-SLOW.
  (when (and (%prim-base-string-p seq) (not (%base-subseq-p)))
    (let* ((n (array-length seq))
           (end (if end-arg end-arg n)))
      (when (and (fixnump start) (fixnump end) (<= 0 start) (<= start end) (<= end n))
        (let* ((len (- end start)) (r (%make-string-array len)) (i 0))
          (when (%prim-simple-string-p r)
            (loop (when (>= i len) (return-from subseq r))
              (%word-aset r i (%u8-ref seq (+ start i)))
              (setq i (+ i 1))))))))
  ;; An EXPLICIT nil end (CL: (subseq s start nil)) means \"to the end\" —
  ;; same as omitting it.  Guarding on end-arg alone left end=NIL, which the
  ;; array path then fed to (- end start) → TYPE-ERROR (the list path tolerates
  ;; it via its (null cur) terminator).  Treat present-but-nil like absent.
  (let ((end (if end-arg end-arg (length seq))))
  ;; BOUNDING INDICES ARE CHECKED (CLHS 17.3): START and END must satisfy
  ;; 0 <= START <= END <= (LENGTH SEQ).  There was no check: (subseq "abc" 0 10)
  ;; bulk-copied past the end of the string, and the fault surfaced from native
  ;; copy code as a TYPE-ERROR (datum T, expected NUMBER) that no HANDLER-CASE
  ;; saw -- a caller guarding a short string with an error handler was killed.
  (let ((n (length seq)))
    (unless (and (integerp start) (<= 0 start n))
      (%signal-type-error start (list 'integer 0 n)))
    (unless (and (integerp end) (<= start end n))
      (%signal-type-error end (list 'integer start n))))
  ;; NIL is a (empty) list: (subseq nil 0 0) must return NIL, not #().
  ;; The consp-only test sent NIL down the array branch, returning an
  ;; empty VECTOR — which broke the in-image compiler's static-rest
  ;; pre-pack ((append (subseq args 0 0) ...) → TYPE-ERROR) for any
  ;; 0-arg call to a req=0 &rest/&key callee in the same mvm-eval module.
  (if (or (null seq) (consp seq))
      ;; List: build new list
      (let ((result nil)
            (cur (nthcdr start seq))
            (i start))
        (loop
          (when (or (null cur) (>= i end)) (return (nreverse result)))
          (setq result (cons (car cur) result))
          (setq cur (cdr cur))
          (setq i (+ i 1))))
      ;; Array: copy elements.  Preserve string-ness so (subseq "abc" 1)
      ;; returns a STRING, not a general char-vector (aref/aset now move
      ;; characters; %make-string-array keeps the result string-typed).
      (let* ((len (- end start))
             ;; Preserve the specialized element type: a subseq of a packed
             ;; u8 (#x11) / single-float (#x12) vector is the same packed
             ;; type, so (array-element-type (subseq v …)) matches V
             ;; (ANSI subseq.specialized-vector.2).
             (result (cond
                       ((stringp seq) (%make-string-array len))
                       ((bit-vector-p seq) (make-array len :element-type 'bit))
                       ((and (not (consp seq)) (not (%mda-p seq))
                             (eq (obj-subtag seq) #x11)) (%make-u8-vector len))
                       ((and (not (consp seq)) (not (%mda-p seq))
                             (eq (obj-subtag seq) #x12)) (%make-f32-vector len))
                       ((and (not (consp seq)) (not (%mda-p seq))
                             (eq (obj-subtag seq) #x17)) (%make-u32-vector len))
                       ((%f64-bare-p seq) (%make-f64-vector len))
                       (t (make-array len)))))
        (let ((i 0))
          (cond
            ;; Byte vectors: %BULK-COPY-OK-P excludes #x11 on purpose (word
            ;; slots are not bytes), so they fell to the element loop below --
            ;; a generic AREF/ASET per byte.  pagetree slices every overflow
            ;; value out of its leaf blob with SUBSEQ: cabinet's WRITE-FILE of a
            ;; 1.8 MB clip spent 58% of 314 s on the Zero right here.
            ((%bulk-copy-u8-ok-p result seq)
             (%bulk-copy-u8 result 0 seq start len) result)
            ((%bulk-copy-u32-ok-p result seq)
             (%bulk-copy-u32 result 0 seq start len) result)
            ((%bulk-copy-f64-ok-p result seq)
             (%bulk-copy-f64 result 0 seq start len) result)
            ((%bulk-copy-ok-p result seq)
             (%bulk-copy result 0 seq start len) result)
            (t
              (loop
                (when (= i len) (return result))
                (aset result i (aref seq (+ start i)))
                (setq i (+ i 1))))))))))

;;; UIOP/OS environment-variable helpers.
;;;
;;; UIOP (vendor/asdf/asdf.lisp) defines GETENV and GETENVP inside a single
;;; (with-upgradability () (defun getenv …) (defsetf getenv …) (defun getenvp …))
;;; form.  Under runtime EVAL that whole form ABORTS on the (defsetf getenv …)
;;; — leaving GETENVP undefined — so every later UIOP form that calls GETENVP
;;; (detect-os, default-temporary-directory, argv0, configuration probing, …)
;;; signals UNDEFINED-FUNCTION (asdf gauntlet FAILFORM 87 / 109).  Pre-defining
;;; them here in the image makes them available regardless of whether that form
;;; completes, and matches UIOP's own #+modus behaviour: Modus has no
;;; environment access yet, so GETENV returns NIL and GETENVP therefore returns
;;; NIL.  If runtime EVAL of the UIOP form ever succeeds it re-installs
;;; identical-behaving definitions (last-defun-wins).
;;; LENIENT-USE CENSUS.  A path that tolerates what CLHS makes an error calls
;;; %LENIENT-HIT with a tag; normally nothing happens.  With MODUS_LENIENT_LOG=FILE
;;; in the environment each distinct tag and caller chain is appended to FILE once
;;; (net/hosted-backtrace.lisp; hits during boot are kept raw and written when the
;;; CLI toplevel arms it) -- the census of the code that relies on the tolerance,
;;; so that code can be fixed and the tolerance removed.  That is how the image's
;;; lenient arithmetic, comparisons, LOGAND, SYMBOL-VALUE and DESTRUCTURING-BIND
;;; went (2026-12): run the suites with a tag at each lenient path, fix what the
;;; log names, then make the path signal.  The MODUS_ARITY_CENSUS build's
;;; argument-count prologues (compiler EMIT-ARITY-CENSUS-PROLOGUE) report here.
(defvar *%lenient-state* 3
  "3: boot -- a hit is only noted, raw (%LENIENT-BOOT-NOTE), since an image
   entry point can run before anything a recording needs; 0: armed by the
   CLI toplevel, not yet looked at MODUS_LENIENT_LOG; 2: on; 1: off.")

(defun %lenient-hit (tag)
  (let ((st *%lenient-state*))
    (cond ((eql st 1))
          ((eql st 3)
           (when (fboundp '%lenient-boot-note)
             (funcall (symbol-function '%lenient-boot-note) tag)))
          ((fboundp '%lenient-record)
           (funcall (symbol-function '%lenient-record) tag))
          (t (setq *%lenient-state* 1))))
  nil)

(defun getenv (x)
  "Query the environment, as in C getenv.  Modus has no environment access
   yet, so this always returns NIL (the variable is treated as unset)."
  (declare (ignorable x))
  nil)

(defun getenvp (x)
  "Predicate: returns the named environment variable's value when it is
   present and non-empty, else NIL.  See GETENV — on Modus the environment
   is empty, so this is always NIL."
  (let ((g (getenv x)))
    (and g (stringp g) (> (length g) 0) g)))

;;; ---- Unicode case, letters and digits ----------------------------------------------------
;;; The code-point primitives every case-folding site uses: the character predicates,
;;; CHAR-UPCASE / CHAR-DOWNCASE, STRING-UPCASE and friends, STRING-EQUAL / CHAR-EQUAL, the
;;; reader's symbol case and digits, and the printer's case.  ASCII is arithmetic; everything
;;; at or above 128 is a binary search of the tables generated below from SBCL, so modus folds
;;; case exactly as SBCL does (it used to stop at ASCII: (char-upcase #\LATIN_SMALL_LETTER_E_WITH_ACUTE)
;;; was itself, and comb's \w missed every non-ASCII letter).  CODE arguments are char codes,
;;; never characters; the results are codes, or NIL.

(defun %uc-val (tbl i)
  "Integer I of table TBL: four characters, base 40, from (code-char 40)."
  (let ((p (* i 4)))
    (+ (* (- (%ensure-char-code (aref tbl p)) 40) 64000)
       (* (- (%ensure-char-code (aref tbl (+ p 1))) 40) 1600)
       (* (- (%ensure-char-code (aref tbl (+ p 2))) 40) 40)
       (- (%ensure-char-code (aref tbl (+ p 3))) 40))))

(defun %uc-row (tbl width code)
  "The last row of TBL (WIDTH integers a row) whose first integer is <= CODE, or -1."
  (let ((lo 0)
        (hi (- (ash (array-length tbl) (if (= width 2) -3 -4)) 1))
        (best -1))
    (loop
      (when (> lo hi) (return best))
      (let ((mid (ash (+ lo hi) -1)))
        (if (<= (%uc-val tbl (* mid width)) code)
            (progn (setq best mid) (setq lo (+ mid 1)))
            (setq hi (- mid 1)))))))

(defun %uc-in (tbl code)
  "True when CODE is in one of range table TBL's lo..hi ranges."
  (let ((r (%uc-row tbl 2 code)))
    (and (>= r 0) (<= code (%uc-val tbl (+ (* r 2) 1))))))

(defun %uc-map (tbl code)
  "CODE through case-run table TBL: CODE + delta inside a run, else CODE."
  (let ((r (%uc-row tbl 4 code)))
    (if (< r 0)
        code
        (let* ((i (* r 4))
               (lo (%uc-val tbl i)))
          (if (and (<= code (%uc-val tbl (+ i 1)))
                   (= 0 (mod (- code lo) (%uc-val tbl (+ i 3)))))
              (+ code (- (%uc-val tbl (+ i 2)) #x110000))
              code)))))

(defun %code-upcase (code)
  (cond ((< code 97) code)
        ((<= code 122) (- code 32))
        ((< code 128) code)
        (t (%uc-map (%uc-upcase-table) code))))
(defun %code-downcase (code)
  (cond ((< code 65) code)
        ((<= code 90) (+ code 32))
        ((< code 128) code)
        (t (%uc-map (%uc-downcase-table) code))))
(defun %code-upper-p (code)
  (if (< code 128) (and (>= code 65) (<= code 90)) (%uc-in (%uc-upper-table) code)))
(defun %code-lower-p (code)
  (if (< code 128) (and (>= code 97) (<= code 122)) (%uc-in (%uc-lower-table) code)))
(defun %code-both-case-p (code)
  (if (< code 128)
      (or (and (>= code 65) (<= code 90)) (and (>= code 97) (<= code 122)))
      (%uc-in (%uc-both-table) code)))
(defun %code-alpha-p (code)
  (if (< code 128)
      (or (and (>= code 65) (<= code 90)) (and (>= code 97) (<= code 122)))
      (%uc-in (%uc-alpha-table) code)))
(defun %code-digit-weight (code radix)
  "DIGIT-CHAR-P on a code: its weight in RADIX, or NIL.  Non-ASCII decimal digits (Arabic-Indic,
   Devanagari, fullwidth ...) weigh 0..9 as in SBCL."
  (let ((w (cond ((< code 48) nil)
                 ((<= code 57) (- code 48))
                 ((< code 65) nil)
                 ((<= code 90) (- code 55))
                 ((< code 97) nil)
                 ((<= code 122) (- code 87))
                 ((< code 128) nil)
                 (t (let* ((tbl (%uc-digit-table))
                           (r (%uc-row tbl 2 code)))
                      (and (>= r 0) (<= code (%uc-val tbl (+ (* r 2) 1)))
                           (- code (%uc-val tbl (* r 2)))))))))
    (and w (< w radix) w)))
(defun %code-fold (code)
  "The key CHAR-EQUAL compares: CHAR-DOWNCASE of CHAR-UPCASE."
  (if (< code 128)
      (if (and (>= code 65) (<= code 90)) (+ code 32) code)
      (%code-downcase (%code-upcase code))))

;;; BEGIN GENERATED UNICODE TABLES -- written by scripts/gen-unicode-case.lisp from SBCL 2.2.9.debian; do not edit.
;;; Code points >= 128 only (ASCII is arithmetic in %CODE-UPCASE and friends).
(defun %UC-ALPHA-TABLE ()
  "ALPHA-CHAR-P ranges: lo hi ... (583 rows)"
  "((,2((,2((,=((,=((,B((,B((,H((-6((-8((..((.0((9A((9F((:)((:8((:<((:D((:D((:F((:F((>(((>,((>.((>/((>2((>5((>7((>7((>>((>>((>@((>B((>D((>D((>F((?1((?3((A5((A7((DI((E*((I/((I1((J.((J1((J1((J9((K7((M0((MJ((N(((N*((O0()(2()).())/())1()+C()+E()+E(),-(),.(),6(),7(),B(),D(),G(),G()-0()-0()-2()-O().E()0M()11()11()1J()2B()2L()2M()3*()3*()30()3E()3J()3J()4,()4,()40()40()4H()58()5@()5J()70()7D()7F()7M()9D();)();-();-();@();@();H()<)()<9()<H()<M()=,()=/()=0()=3()=H()=J()>(()>*()>*()>.()>1()>5()>5()>F()>F()?,()?-()?/()?1()?@()?A()?L()?L()@-()@2()@7()@8()@;()A(()A*()A0()A2()A3()A5()A6()A8()A9()B1()B4()B6()B6()BJ()BL()C5()C=()C?()CA()CC()D0()D2()D8()D:()D;()D=()DA()DE()DE()E0()E0()E@()EA()F1()F1()F=()FD()FG()FH()FK()G8()G:()G@()GB()GC()GE()GI()GM()GM()HD()HE()HG()HI()I1()I1()IC()IC()IE()IJ()IN()J(()J*()J-()J1()J2()J4()J4()J6()J7()J;()J<()J@()JB()JF()K)()K@()K@()LM()M,()M.()M0()M2()MH()MJ()N1()N5()N5()O(()O*()O0()O1(*(((*(((*(-(*(4(*(6(*(8(*(:(*)((*)*(*)3(*)5(*)9(*)=(*)=(**6(**6(**8(**9(**I(**J(*+5(*+<(*+>(*+@(*+B(*,B(*,E(*,E(*-.(*-.(*-4(*-6(*-?(*-A(*.2(*.7(*.=(*.N(*/*(*/A(*/C(*/K(*/M(*/M(*0((*0.(*1A(*2H(*2J(*2K(*30(*36(*4I(*4J(*4L(*4L(*4O(*5((*5*(*5*(*5-(*5-(*54(*57(*59(*5?(*5A(*5C(*5E(*5E(*5G(*5G(*5J(*5K(*5M(*6((*6*(*6+(*65(*65(*68(*6<(*6>(*6>(*7,(*7/(*8((*8((*9@(*9G(*9I(*:D(*;8(*;<(*>8(*?:(*?O(*?O(*@8(*@=(*@B(*@E(*@I(*@I(*@M(*@N(*A.(*A0(*A5(*AA(*AN(*AN(*B8(*C5(*C7(*C7(*C=(*C=(*C@(*DB(*DD(*M((*M*(*M-(*M0(*M6(*M8(*M8(*M:(*M=(*M@(*N@(*NB(*NE(*NH(*O@(*OB(*OE(*OH(*ON(+(((+(((+(*(+(-(+(0(+(>(+(@(+*((+**(+*-(+*0(++J(+,H(+-/(+-@(+/E(+/H(+/M(+0)(+?<(+??(+?O(+@)(+@B(+@H(+BB(+BI(+C((+C0(+C<(+C>(+CA(+D((+D9(+DH(+E1(+E@(+EL(+EN(+F((+F8(+GC(+H?(+H?(+HD(+HD(+J8(+L?(+LH(+LL(+LO(+MH(+MJ(+MJ(+N((+OE(,(((,(F(,*((,*E(,*H(,*L(,+0(,,3(,,8(,-)(,.8(,.N(,/0(,0<(,2?(,2?(,4M(,6+(,6=(,6C(,8+(,8H(,9.(,9/(,9:(,:=(,;0(,<+(,=-(,=/(,=:(,>5(,>8(,>@(,A)(,A,(,A.(,A1(,A5(,A6(,A@(,F7(,H((,NM(,O((,O-(,O0(-(-(-(0(-(5(-(8(-(?(-(A(-(A(-(C(-(C(-(E(-(E(-(G(-)=(-)@(-*L(-*N(-+,(-+.(-+.(-+2(-+4(-+6(-+<(-+@(-+C(-+F(-+K(-,((-,4(-,:(-,<(-,>(-,D(-/A(-/A(-/O(-/O(-08(-0D(-32(-32(-37(-37(-3:(-3C(-3E(-3E(-3I(-3M(-4,(-4,(-4.(-4.(-40(-40(-42(-45(-47(-4A(-4D(-4G(-4M(-5)(-5.(-5.(-6;(-6<(/)@(/*F(/*H(/+N(/,((//4(//;(//>(//B(//C(/0((/0M(/0O(/0O(/1-(/1-(/10(/2?(/2G(/2G(/30(/3F(/4((/4.(/40(/46(/48(/4>(/4@(/4F(/4H(/4N(/5((/5.(/50(/56(/58(/5>(/7?(/7?(/C5(/C6(/D9(/D=(/DC(/DD(/DI(/FN(/G-(/G/(/G1(/I:(/I<(/I?(/IE(/JF(/JI(/M.(/M@(/N2(/O@(/OO(04H(495(4;0(A?:(A@((B5,(B6H(B7M(B8((B>D(B>H(B?/(B?:(B?;(B@((BA.(BA?(BB5(BB8(BD-(BE7(BE?(BEB(BH0(BH3(BI.(BI0(BI7(BJO(BK1(BK3(BK5(BK7(BK:(BK<(BL*(BLH(BN+(BN:(BOC(C)2(C)7(C);(C);(C)=(C)=(C)J(C*=(C*H(C+6(C,((C,D(C,L(C.*(C.G(C.G(C/0(C/4(C/6(C/?(C/J(C/N(C0((C1((C1@(C1B(C1D(C1K(C28(C2N(C3*(C3*(C3.(C47(C49(C49(C4=(C4>(C4A(C4E(C4H(C4H(C4J(C4J(C5;(C5=(C5@(C5J(C6*(C6,(C69(C6>(C6A(C6F(C6I(C6N(C70(C76(C78(C7>(C7@(C8B(C8D(C8M(C90(C<*(C<H(J<+(J<8(J<N(J=+(J>3(OI@)(*E)(*H)(-9)(.8)(.>)(.K)(.O)(/-)(/-)(//)(/8)(/:)(/F)(/H)(/L)(/N)(/N)(0()(0))(0+)(0,)(0.)(2I)(3C)(<E)(=0)(>G)(>J)(@/)(A0)(A;)(D8)(D<)(D>)(GL)(HI)(I:)(IA)(J2)(J>)(LF)(LJ)(LO)(M*)(M/)(M2)(M7)(M:)(M<)(N8)(NC)(NE)(O6)(O8)(OJ)(OL)(OM)(OO))(5))(8))(E)))@)),B))68))7,))70))88))9@)):7)):E));0));2));9));@))<=))<H))==))=@))>;))>@))>G))@())CM))D8))E3))E8))F3))F8))G7))G@))HK))LH)*,>)*,H)*-5)*-@)*-G)*1@)*1E)*1H)*1H)*1J)*2M)*2O)*3()*3,)*3,)*3/)*3E)*4()*4>)*4H)*5>)*70)*7B)*7D)*7E)*8()*8=)*8H)*99)*;0)*<?)*<F)*<G)*>8)*>8)*>H)*>K)*>M)*>O)*?))*?C)*@H)*A<)*A@)*B4)*C0)*C7)*C9)*D,)*DH)*F-)*F8)*FM)*G0)*GB)*H()*H9)*K0)*M()*N8)*OB)+(()+)2)+<K)+>/)+@+)+A/)+B()+B@)+C3)+D.)+E0)+F*)+F.)+F.)+F;)+GB)+H))+H,)+HB)+HB)+HD)+HD)+I@)+J))+J+)+JC)+LH)+LN)+M()+M()+M*)+M-)+M/)+M=)+M?)+MH)+N()+O.),(-),(4),(7),(8),(;),)(),)*),)0),)2),)3),)5),)9),)=),)=),*(),*(),*5),*9),.8),/D),0/),02),1@),2G),34),35),37),37),8(),9.),:0),:3),;0),<7),<L),<L),>8),?:),A@),B1),L(),M?),N7),N7)-,H)-,H)--+)-.*)-.2)-.2)-.H)-.H)-/,)-0+)-0.)-01)-1@)-3()-9@)-9H)-9J)-:F)-;0)-;0)-<:)-=/)-@()-@.)-@0)-@1)-@3)-A0)-AF)-AF).+0).B1).H().LK)0A@)146)3I@)40.)9@()9N0)9N8)9O.):*():*E):+0):,7):,H):,K):-C):./):.5):.G):DH):F<):FH):FH):H;):HG):J8):J9):K0)>D4)>DH)?/B)E,H)E3N)E6()E?K)G)@)G,2)G,8)G,D)G,H)G-()G-0)G-9)JK0)JM4)JM6)JO,)JO.)JO/)JO2)JO2)JO5)JO6)JO9)JO<)JO>)JOI)JOK)JOK)JOM)K(+)K(-)K)E)K)G)K)J)K)M)K*,)K*.)K*4)K*6)K+))K++)K+.)K+0)K+4)K+6)K+6)K+:)K+@)K+B)K4-)K40)K4H)K4J)K5:)K5<)K62)K64)K6L)K6N)K7D)K7F)K86)K88)K9.)K90)K9H)K9J)K:@)K:B)K;2)K;4)K;;)N+0)N0,)N1@)N33)O)@)O)C)O)E)O*7)O*9)O*:)O*<)O*<)O*?)O*?)O*A)O*J)O*L)O*O)O+))O+))O++)O++)O+2)O+2)O+7)O+7)O+9)O+9)O+;)O+;)O+=)O+?)O+A)O+B)O+D)O+D)O+G)O+G)O+I)O+I)O+K)O+K)O+M)O+M)O+O)O+O)O,))O,*)O,,)O,,)O,/)O,2)O,4)O,:)O,<)O,?)O,A)O,D)O,F)O,F)O,H)O-))O-+)O-;)O-A)O-C)O-E)O-I)O-K)O.3*)LH*D@>*DA@*G14*G1@*G7-*G70*JO1*JO@*OB8+)@(+)M=")
(defun %UC-UPPER-TABLE ()
  "UPPER-CASE-P ranges: lo hi ... (579 rows)"
  "((,H((-6((-8((->((.8((.8((.:((.:((.<((.<((.>((.>((.@((.@((.B((.B((.D((.D((.F((.F((.H((.H((.J((.J((.L((.L((.N((.N((/(((/(((/*((/*((/,((/,((/.((/.((/0((/0((/2((/2((/4((/4((/6((/6((/8((/8((/:((/:((/<((/<((/>((/>((/B((/B((/D((/D((/F((/F((/I((/I((/K((/K((/M((/M((/O((/O((0)((0)((0+((0+((0-((0-((0/((0/((02((02((04((04((06((06((08((08((0:((0:((0<((0<((0>((0>((0@((0@((0B((0B((0D((0D((0F((0F((0H((0H((0J((0J((0L((0L((0N((0N((1(((1(((1*((1*((1,((1,((1.((1.((10((10((12((12((14((14((16((16((18((19((1;((1;((1=((1=((1A((1B((1D((1D((1F((1G((1I((1K((1N((2)((2+((2,((2.((20((24((25((27((28((2:((2:((2<((2<((2>((2?((2A((2A((2D((2D((2F((2G((2I((2K((2M((2M((2O((3(((3,((3,((34((34((37((37((3:((3:((3=((3=((3?((3?((3A((3A((3C((3C((3E((3E((3G((3G((3I((3I((3K((3K((3N((3N((4(((4(((4*((4*((4,((4,((4.((4.((40((40((42((42((44((44((46((46((49((49((4<((4<((4>((4@((4B((4B((4D((4D((4F((4F((4H((4H((4J((4J((4L((4L((4N((4N((5(((5(((5*((5*((5,((5,((5.((5.((50((50((52((52((54((54((56((56((58((58((5:((5:((5<((5<((5>((5>((5@((5@((5B((5B((5D((5D((5F((5F((5H((5H((5J((5J((5L((5L((5N((5N((6(((6(((6*((6*((62((63((65((66((69((69((6;((6>((6@((6@((6B((6B((6D((6D((6F((6F((>(((>(((>*((>*((>.((>.((>7((>7((>>((>>((>@((>B((>D((>D((>F((>G((>I((?1((?3((?;((@7((@7((@@((@@((@B((@B((@D((@D((@F((@F((@H((@H((@J((@J((@L((@L((@N((@N((A(((A(((A*((A*((A,((A,((A.((A.((A7((A7((A9((A:((A=((BG((D(((D(((D*((D*((D,((D,((D.((D.((D0((D0((D2((D2((D4((D4((D6((D6((D8((D8((D:((D:((D<((D<((D>((D>((D@((D@((DB((DB((DD((DD((DF((DF((DH((DH((E*((E*((E,((E,((E.((E.((E0((E0((E2((E2((E4((E4((E6((E6((E8((E8((E:((E:((E<((E<((E>((E>((E@((E@((EB((EB((ED((ED((EF((EF((EH((EH((EJ((EJ((EL((EL((EN((EN((F(((F(((F*((F*((F,((F,((F.((F.((F0((F0((F2((F2((F4((F4((F6((F6((F8((F9((F;((F;((F=((F=((F?((F?((FA((FA((FC((FC((FE((FE((FH((FH((FJ((FJ((FL((FL((FN((FN((G(((G(((G*((G*((G,((G,((G.((G.((G0((G0((G2((G2((G4((G4((G6((G6((G8((G8((G:((G:((G<((G<((G>((G>((G@((G@((GB((GB((GD((GD((GF((GF((GH((GH((GJ((GJ((GL((GL((GN((GN((H(((H(((H*((H*((H,((H,((H.((H.((H0((H0((H2((H2((H4((H4((H6((H6((H8((H8((H:((H:((H<((H<((H>((H>((H@((H@((HB((HB((HD((HD((HF((HF((HH((HH((HJ((HJ((HL((HL((HN((HN((I(((I(((I*((I*((I,((I,((I.((I.((I1((J.(*B8(*C5(*C7(*C7(*C=(*C=(+-@(+/E(,H((,H((,H*(,H*(,H,(,H,(,H.(,H.(,H0(,H0(,H2(,H2(,H4(,H4(,H6(,H6(,H8(,H8(,H:(,H:(,H<(,H<(,H>(,H>(,H@(,H@(,HB(,HB(,HD(,HD(,HF(,HF(,HH(,HH(,HJ(,HJ(,HL(,HL(,HN(,HN(,I((,I((,I*(,I*(,I,(,I,(,I.(,I.(,I0(,I0(,I2(,I2(,I4(,I4(,I6(,I6(,I8(,I8(,I:(,I:(,I<(,I<(,I>(,I>(,I@(,I@(,IB(,IB(,ID(,ID(,IF(,IF(,IH(,IH(,IJ(,IJ(,IL(,IL(,IN(,IN(,J((,J((,J*(,J*(,J,(,J,(,J.(,J.(,J0(,J0(,J2(,J2(,J4(,J4(,J6(,J6(,J8(,J8(,J:(,J:(,J<(,J<(,J>(,J>(,J@(,J@(,JB(,JB(,JD(,JD(,JF(,JF(,JH(,JH(,JJ(,JJ(,JL(,JL(,JN(,JN(,K((,K((,K*(,K*(,K,(,K,(,K.(,K.(,K0(,K0(,K2(,K2(,K4(,K4(,K6(,K6(,K8(,K8(,K:(,K:(,K<(,K<(,K>(,K>(,K@(,K@(,KB(,KB(,KD(,KD(,L((,L((,L*(,L*(,L,(,L,(,L.(,L.(,L0(,L0(,L2(,L2(,L4(,L4(,L6(,L6(,L8(,L8(,L:(,L:(,L<(,L<(,L>(,L>(,L@(,L@(,LB(,LB(,LD(,LD(,LF(,LF(,LH(,LH(,LJ(,LJ(,LL(,LL(,LN(,LN(,M((,M((,M*(,M*(,M,(,M,(,M.(,M.(,M0(,M0(,M2(,M2(,M4(,M4(,M6(,M6(,M8(,M8(,M:(,M:(,M<(,M<(,M>(,M>(,M@(,M@(,MB(,MB(,MD(,MD(,MF(,MF(,MH(,MH(,MJ(,MJ(,ML(,ML(,MN(,MN(,N((,N((,N*(,N*(,N,(,N,(,N.(,N.(,N0(,N0(,N2(,N2(,N4(,N4(,N6(,N6(,N@(,NG(,O((,O-(,O8(,O?(,OH(,OO(-(0(-(5(-(A(-(A(-(C(-(C(-(E(-(E(-(G(-(G(-)((-)/(-+((-++(-+8(-+;(-+H(-+K(-,0(-,4(-,@(-,C(-4:(-4:(-6;(-6;(/)@(/*F(/,((/,((/,*(/,,(/,/(/,/(/,1(/,1(/,3(/,3(/,5(/,8(/,:(/,:(/,=(/,=(/,F(/,H(/,J(/,J(/,L(/,L(/,N(/,N(/-((/-((/-*(/-*(/-,(/-,(/-.(/-.(/-0(/-0(/-2(/-2(/-4(/-4(/-6(/-6(/-8(/-8(/-:(/-:(/-<(/-<(/->(/->(/-@(/-@(/-B(/-B(/-D(/-D(/-F(/-F(/-H(/-H(/-J(/-J(/-L(/-L(/-N(/-N(/.((/.((/.*(/.*(/.,(/.,(/..(/..(/.0(/.0(/.2(/.2(/.4(/.4(/.6(/.6(/.8(/.8(/.:(/.:(/.<(/.<(/.>(/.>(/.@(/.@(/.B(/.B(/.D(/.D(/.F(/.F(/.H(/.H(/.J(/.J(/.L(/.L(/.N(/.N(//((//((//*(//*(//,(//,(//.(//.(//0(//0(//2(//2(//;(//;(//=(//=(//B(//B(B@((B@((B@*(B@*(B@,(B@,(B@.(B@.(B@0(B@0(B@2(B@2(B@4(B@4(B@6(B@6(B@8(B@8(B@:(B@:(B@<(B@<(B@>(B@>(B@@(B@@(B@B(B@B(B@D(B@D(B@F(B@F(B@H(B@H(B@J(B@J(B@L(B@L(B@N(B@N(BA((BA((BA*(BA*(BA,(BA,(BA@(BA@(BAB(BAB(BAD(BAD(BAF(BAF(BAH(BAH(BAJ(BAJ(BAL(BAL(BAN(BAN(BB((BB((BB*(BB*(BB,(BB,(BB.(BB.(BB0(BB0(BB2(BB2(BEB(BEB(BED(BED(BEF(BEF(BEH(BEH(BEJ(BEJ(BEL(BEL(BEN(BEN(BF*(BF*(BF,(BF,(BF.(BF.(BF0(BF0(BF2(BF2(BF4(BF4(BF6(BF6(BF8(BF8(BF:(BF:(BF<(BF<(BF>(BF>(BF@(BF@(BFB(BFB(BFD(BFD(BFF(BFF(BFH(BFH(BFJ(BFJ(BFL(BFL(BFN(BFN(BG((BG((BG*(BG*(BG,(BG,(BG.(BG.(BG0(BG0(BG2(BG2(BG4(BG4(BG6(BG6(BG8(BG8(BG:(BG:(BG<(BG<(BG>(BG>(BGI(BGI(BGK(BGK(BGM(BGN(BH((BH((BH*(BH*(BH,(BH,(BH.(BH.(BH3(BH3(BH5(BH5(BH8(BH8(BH:(BH:(BH>(BH>(BH@(BH@(BHB(BHB(BHD(BHD(BHF(BHF(BHH(BHH(BHJ(BHJ(BHL(BHL(BHN(BHN(BI((BI((BI*(BI.(BI0(BI4(BI6(BI6)(HI)(I:))@())@O))D8))E3)*N8)*OB),L(),LG)N1@)N29")
(defun %UC-LOWER-TABLE ()
  "LOWER-CASE-P ranges: lo hi ... (593 rows)"
  "((-@((..((.0((.7((.9((.9((.;((.;((.=((.=((.?((.?((.A((.A((.C((.C((.E((.E((.G((.G((.I((.I((.K((.K((.M((.M((.O((.O((/)((/)((/+((/+((/-((/-((//((//((/1((/1((/3((/3((/5((/5((/7((/7((/9((/9((/;((/;((/=((/=((/?((/?((/C((/C((/E((/E((/G((/G((/J((/J((/L((/L((/N((/N((0(((0(((0*((0*((0,((0,((0.((0.((00((00((03((03((05((05((07((07((09((09((0;((0;((0=((0=((0?((0?((0A((0A((0C((0C((0E((0E((0G((0G((0I((0I((0K((0K((0M((0M((0O((0O((1)((1)((1+((1+((1-((1-((1/((1/((11((11((13((13((15((15((17((17((1:((1:((1<((1<((1>((1>((1@((1@((1C((1C((1E((1E((1H((1H((1L((1L((2*((2*((2-((2-((21((22((26((26((29((29((2;((2;((2=((2=((2@((2@((2E((2E((2H((2H((2L((2L((2N((2N((3)((3)((3-((3-((3/((3/((36((36((39((39((3<((3<((3>((3>((3@((3@((3B((3B((3D((3D((3F((3F((3H((3H((3J((3J((3L((3M((3O((3O((4)((4)((4+((4+((4-((4-((4/((4/((41((41((43((43((45((45((47((47((4;((4;((4=((4=((4A((4A((4C((4C((4E((4E((4G((4G((4I((4I((4K((4K((4M((4M((4O((4O((5)((5)((5+((5+((5-((5-((5/((5/((51((51((53((53((55((55((57((57((59((59((5;((5;((5=((5=((5?((5?((5C((5C((5E((5E((5G((5G((5I((5I((5K((5K((5M((5M((5O((5O((6)((6)((6+((6+((64((64((67((68((6:((6:((6?((6?((6A((6A((6C((6C((6E((6E((6G((6L((6N((6O((7)((7)((7+((7,((70((71((73((73((75((76((78((7<((7?((7?((7A((7B((7E((7E((7M((7M((8(((8(((8+((8+((8/((84((8:((8:((8E((8F((>)((>)((>+((>+((>/((>/((>3((>5((?<((??((?A((@)((@+((@6((@?((@?((@A((@A((@C((@C((@E((@E((@G((@G((@I((@I((@K((@K((@M((@M((@O((@O((A)((A)((A+((A+((A-((A-((A/((A/((A2((A3((A8((A8((A;((A;((BH((CO((D)((D)((D+((D+((D-((D-((D/((D/((D1((D1((D3((D3((D5((D5((D7((D7((D9((D9((D;((D;((D=((D=((D?((D?((DA((DA((DC((DC((DE((DE((DG((DG((DI((DI((E+((E+((E-((E-((E/((E/((E1((E1((E3((E3((E5((E5((E7((E7((E9((E9((E;((E;((E=((E=((E?((E?((EA((EA((EC((EC((EE((EE((EG((EG((EI((EI((EK((EK((EM((EM((EO((EO((F)((F)((F+((F+((F-((F-((F/((F/((F1((F1((F3((F3((F5((F5((F7((F7((F:((F:((F<((F<((F>((F>((F@((F@((FB((FB((FD((FD((FF((FG((FI((FI((FK((FK((FM((FM((FO((FO((G)((G)((G+((G+((G-((G-((G/((G/((G1((G1((G3((G3((G5((G5((G7((G7((G9((G9((G;((G;((G=((G=((G?((G?((GA((GA((GC((GC((GE((GE((GG((GG((GI((GI((GK((GK((GM((GM((GO((GO((H)((H)((H+((H+((H-((H-((H/((H/((H1((H1((H3((H3((H5((H5((H7((H7((H9((H9((H;((H;((H=((H=((H?((H?((HA((HA((HC((HC((HE((HE((HG((HG((HI((HI((HK((HK((HM((HM((HO((HO((I)((I)((I+((I+((I-((I-((I/((I/((J9((K6(+/H(+/M(,DA(,DA(,DE(,DE(,H)(,H)(,H+(,H+(,H-(,H-(,H/(,H/(,H1(,H1(,H3(,H3(,H5(,H5(,H7(,H7(,H9(,H9(,H;(,H;(,H=(,H=(,H?(,H?(,HA(,HA(,HC(,HC(,HE(,HE(,HG(,HG(,HI(,HI(,HK(,HK(,HM(,HM(,HO(,HO(,I)(,I)(,I+(,I+(,I-(,I-(,I/(,I/(,I1(,I1(,I3(,I3(,I5(,I5(,I7(,I7(,I9(,I9(,I;(,I;(,I=(,I=(,I?(,I?(,IA(,IA(,IC(,IC(,IE(,IE(,IG(,IG(,II(,II(,IK(,IK(,IM(,IM(,IO(,IO(,J)(,J)(,J+(,J+(,J-(,J-(,J/(,J/(,J1(,J1(,J3(,J3(,J5(,J5(,J7(,J7(,J9(,J9(,J;(,J;(,J=(,J=(,J?(,J?(,JA(,JA(,JC(,JC(,JE(,JE(,JG(,JG(,JI(,JI(,JK(,JK(,JM(,JM(,JO(,JO(,K)(,K)(,K+(,K+(,K-(,K-(,K/(,K/(,K1(,K1(,K3(,K3(,K5(,K5(,K7(,K7(,K9(,K9(,K;(,K;(,K=(,K=(,K?(,K?(,KA(,KA(,KC(,KC(,KE(,KE(,L)(,L)(,L+(,L+(,L-(,L-(,L/(,L/(,L1(,L1(,L3(,L3(,L5(,L5(,L7(,L7(,L9(,L9(,L;(,L;(,L=(,L=(,L?(,L?(,LA(,LA(,LC(,LC(,LE(,LE(,LG(,LG(,LI(,LI(,LK(,LK(,LM(,LM(,LO(,LO(,M)(,M)(,M+(,M+(,M-(,M-(,M/(,M/(,M1(,M1(,M3(,M3(,M5(,M5(,M7(,M7(,M9(,M9(,M;(,M;(,M=(,M=(,M?(,M?(,MA(,MA(,MC(,MC(,ME(,ME(,MG(,MG(,MI(,MI(,MK(,MK(,MM(,MM(,MO(,MO(,N)(,N)(,N+(,N+(,N-(,N-(,N/(,N/(,N1(,N1(,N3(,N3(,N5(,N5(,N7(,N?(,NH(,NM(,O0(,O7(,O@(,OG(-(((-(-(-(9(-(9(-(;(-(;(-(=(-(=(-(?(-(?(-(H(-(O(-)0(-)=(-*H(-*I(-+@(-+A(-,((-,)(-,-(-,-(-5.(-5.(-6<(-6<(/*H(/+N(/,)(/,)(/,-(/,.(/,0(/,0(/,2(/,2(/,4(/,4(/,;(/,;(/,>(/,>(/,I(/,I(/,K(/,K(/,M(/,M(/,O(/,O(/-)(/-)(/-+(/-+(/--(/--(/-/(/-/(/-1(/-1(/-3(/-3(/-5(/-5(/-7(/-7(/-9(/-9(/-;(/-;(/-=(/-=(/-?(/-?(/-A(/-A(/-C(/-C(/-E(/-E(/-G(/-G(/-I(/-I(/-K(/-K(/-M(/-M(/-O(/-O(/.)(/.)(/.+(/.+(/.-(/.-(/./(/./(/.1(/.1(/.3(/.3(/.5(/.5(/.7(/.7(/.9(/.9(/.;(/.;(/.=(/.=(/.?(/.?(/.A(/.A(/.C(/.C(/.E(/.E(/.G(/.G(/.I(/.I(/.K(/.K(/.M(/.M(/.O(/.O(//)(//)(//+(//+(//-(//-(///(///(//1(//1(//3(//3(//<(//<(//>(//>(//C(//C(/0((/0M(/0O(/0O(/1-(/1-(B@)(B@)(B@+(B@+(B@-(B@-(B@/(B@/(B@1(B@1(B@3(B@3(B@5(B@5(B@7(B@7(B@9(B@9(B@;(B@;(B@=(B@=(B@?(B@?(B@A(B@A(B@C(B@C(B@E(B@E(B@G(B@G(B@I(B@I(B@K(B@K(B@M(B@M(B@O(B@O(BA)(BA)(BA+(BA+(BA-(BA-(BAA(BAA(BAC(BAC(BAE(BAE(BAG(BAG(BAI(BAI(BAK(BAK(BAM(BAM(BAO(BAO(BB)(BB)(BB+(BB+(BB-(BB-(BB/(BB/(BB1(BB1(BB3(BB3(BEC(BEC(BEE(BEE(BEG(BEG(BEI(BEI(BEK(BEK(BEM(BEM(BEO(BEO(BF+(BF+(BF-(BF-(BF/(BF/(BF1(BF1(BF3(BF3(BF5(BF5(BF7(BF7(BF9(BF9(BF;(BF;(BF=(BF=(BF?(BF?(BFA(BFA(BFC(BFC(BFE(BFE(BFG(BFG(BFI(BFI(BFK(BFK(BFM(BFM(BFO(BFO(BG)(BG)(BG+(BG+(BG-(BG-(BG/(BG/(BG1(BG1(BG3(BG3(BG5(BG5(BG7(BG7(BG9(BG9(BG;(BG;(BG=(BG=(BG?(BG?(BGJ(BGJ(BGL(BGL(BGO(BGO(BH)(BH)(BH+(BH+(BH-(BH-(BH/(BH/(BH4(BH4(BH9(BH9(BH;(BH;(BH?(BH?(BHA(BHA(BHC(BHC(BHE(BHE(BHG(BHG(BHI(BHI(BHK(BHK(BHM(BHM(BHO(BHO(BI)(BI)(BI5(BI5(BI7(BI7(C8;(C8;(C90(C;/)(IA)(J2))A())AO))E8))F3)+(()+)2),LH),M?)N2:)N33")
(defun %UC-BOTH-TABLE ()
  "BOTH-CASE-P ranges: lo hi ... (119 rows)"
  "((,H((-6((-8((->((-@((..((.0((/?((/B((/G((/I((00((02((1>((1@((1L((1N((22((24((2A((2D((3)((3,((3-((3/((3/((34((34((36((37((39((3:((3<((47((49((49((4;((5@((5B((6+((62((6L((6N((6O((7)((7)((7+((7,((70((71((73((73((75((76((78((7<((7?((7?((7A((7B((7E((7E((7M((7M((8(((8(((8+((8+((8/((84((8:((8:((8E((8F((>(((>+((>.((>/((>3((>5((>7((>7((>>((>>((>@((>B((>D((>D((>F((>G((>I((?1((?3((??((?A((@)((@+((@7((@?((A/((A2((A3((A7((A;((A=((DI((E*((I/((I1((J.((J9((K6(*B8(*C5(*C7(*C7(*C=(*C=(+-@(+/E(+/H(+/M(,DA(,DA(,DE(,DE(,H((,KE(,L((,NM(,O((,O-(,O0(-(-(-(0(-(5(-(9(-(9(-(;(-(;(-(=(-(=(-(?(-(?(-(A(-(A(-(C(-(C(-(E(-(E(-(G(-)=(-*H(-*I(-+((-++(-+8(-+;(-+@(-+A(-+H(-+K(-,((-,)(-,-(-,-(-,0(-,4(-,@(-,C(-4:(-4:(-5.(-5.(-6;(-6<(/)@(/*F(/*H(/+N(/,((/,8(/,:(/,;(/,=(/,>(/,F(//3(//;(//>(//B(//C(/0((/0M(/0O(/0O(/1-(/1-(B@((BA-(BA@(BB3(BEB(BEO(BF*(BG?(BGI(BH/(BH3(BH5(BH8(BH;(BH>(BI.(BI0(BI7(C8;(C8;(C90(C;/)(HI)(I:)(IA)(J2))@())AO))D8))E3))E8))F3)*N8)*OB)+(()+)2),L(),M?)N1@)N33")
(defun %UC-DIGIT-TABLE ()
  "decimal digit ranges, value (- code lo): lo hi ... (58 rows)"
  "()(H()))(),8(),A()1@()1I()<.()<7()?6()??()B>()BG()EF()EO()HN()I/()L.()L7()O6()O?(**>(**G(*-F(*-O(*0N(*1/(*3@(*3I(*6H(*7)(*8H(*9)(*@((*@1(*B((*B1(+HH(+I)(+J((+J1(,)F(,)O(,-0(,-9(,1@(,1I(,2((,21(,6H(,7)(,90(,99(,<H(,=)(,=0(,=9(B?0(B?9(C(8(C(A(C)@(C)I(C.H(C/)(C/@(C/I(C2((C21(C<8(C<A)(H8)(HA))D())D1)+?6)+??)+BH)+C))+D>)+DG)+H8)+HA)+O@)+OI),08),0A),3@),3I),=0),=9),@(),@1),BH),C)),M@),MI)-;@)-;I)-B()-B1)9O0)9O9):-0):-9)K;>)K;G)K;H)K<))K<*)K<3)K<4)K<=)K<>)K<G)N3@)N3I")
(defun %UC-UPCASE-TABLE ()
  "CHAR-UPCASE runs: lo hi delta+#x110000 stride ... (151 rows)"
  "((-@((..984(((()((.0((.6984(((()((.7((.7987I((()((.9((/?984G(((*((/C((/G984G(((*((/J((00984G(((*((03((17984G(((*((1:((1>984G(((*((1@((1@989C((()((1C((1E984G(((*((1H((1H984G((()((1L((1L984G((()((2*((2*984G((()((2-((2-9871((()((21((21984G((()((22((22988K((()((26((26988*((()((29((2=984G(((*((2@((2@984G((()((2E((2E984G((()((2H((2H984G((()((2L((2N984G(((*((3)((3)984G((()((3-((3-984G((()((3/((3/9860((()((36((36984F((()((39((39984F((()((3<((3<984F((()((3>((3L984G(((*((3M((3M982I((()((3O((47984G(((*((4;((4;984F((()((4=((4=984G((()((4A((5?984G(((*((5C((6+984G(((*((64((64984G((()((67((689?+/((()((6:((6:984G((()((6?((6G984G(((*((6H((6H9?*7((()((6I((6I9?*4((()((6J((6J9?*6((()((6K((6K98/>((()((6L((6L98/B((()((6N((6O98/C((()((7)((7)98/F((()((7+((7+98/E((()((7,((7,:*FG((()((70((7098/C((()((71((71:*FC((()((73((7398/A((()((75((75:*EH((()((76((76:*F<((()((78((7898/?((()((79((7998/=((()((7:((7::*F<((()((7;((7;9?)7((()((7<((7<:*F9((()((7?((7?98/=((()((7A((7A9?)=((()((7B((7B98/;((()((7E((7E98/:((()((7M((7M9?(O((()((8(((8(98/6((()((8+((8+98/6((()((8/((8/:*EJ((()((80((8098/6((()((81((81983+((()((82((8398/7((()((84((84983)((()((8:((8:98/5((()((8E((8E:*E5((()((8F((8F:*E2((()((>)((>+984G(((*((>/((>/984G((()((>3((>5988*((()((?<((?<983J((()((?=((??983K((()((?A((@)984(((()((@+((@3984(((()((@4((@49830((()((@5((@69831((()((@?((@?984@((()((@A((A/984G(((*((A2((A2984O((()((A3((A3981L((()((A8((A8984G((()((A;((A;984G((()((BH((C?984(((()((C@((CO982H((()((D)((DI984G(((*((E+((F7984G(((*((F:((FF984G(((*((FG((FG9849((()((FI((I/984G(((*((J9((K6983@((()(+/H(+/M984@((()(,DA(,DA9N8,((()(,DE(,DE9:D.((()(,H)(,KE984G(((*(,L)(,N7984G(((*(,N8(,N?985(((()(,NH(,NM985(((()(,O0(,O7985(((()(,O@(,OG985(((()(-(((-(-985(((()(-(9(-(?985((((*(-(H(-(O985(((()(-)0(-)1986B((()(-)2(-)5986N((()(-)6(-)79874((()(-)8(-)9988(((()(-):(-);987@((()(-)<(-)=987N((()(-*H(-*I985(((()(-+@(-+A985(((()(-,((-,)985(((()(-,-(-,-984O((()(-5.(-5.984,((()(-6<(-6<984G((()(/*H(/+N983@((()(/,)(/,)984G((()(/,-(/,-91>M((()(/,.(/,.91?(((()(/,0(/,4984G(((*(/,;(/,;984G((()(/,>(/,>984G((()(/,I(//3984G(((*(//<(//>984G(((*(//C(//C984G((()(/0((/0M93G0((()(/0O(/0O93G0((()(/1-(/1-93G0((()(B@)(BA-984G(((*(BAA(BB3984G(((*(BEC(BEO984G(((*(BF+(BG?984G(((*(BGJ(BGL984G(((*(BGO(BH/984G(((*(BH4(BH4984G((()(BH9(BH;984G(((*(BH?(BI)984G(((*(BI5(BI7984G(((*(C8;(C8;97E@((()(C90(C;/8H)0((())(IA)(J2984(((()))A())AO983H((()))E8))F3983H((())+(()+)29830((()),LH),M?984(((())N2:)N33983N((()")
(defun %UC-DOWNCASE-TABLE ()
  "CHAR-DOWNCASE runs: lo hi delta+#x110000 stride ... (151 rows)"
  "((,H((-6985@((()((-8((->985@((()((.8((/>984I(((*((/B((/F984I(((*((/I((0/984I(((*((02((16984I(((*((18((18981G((()((19((1=984I(((*((1A((1A98:*((()((1B((1D984I(((*((1F((1F989N((()((1G((1G984I((()((1I((1J989M((()((1K((1K984I((()((1N((1N986G((()((1O((1O989J((()((2(((2(989K((()((2)((2)984I((()((2+((2+989M((()((2,((2,989O((()((2.((2.98:+((()((2/((2/98:)((()((20((20984I((()((24((2498:+((()((25((2598:-((()((27((2798:.((()((28((2<984I(((*((2>((2>98:2((()((2?((2?984I((()((2A((2A98:2((()((2D((2D984I((()((2F((2F98:2((()((2G((2G984I((()((2I((2J98:1((()((2K((2M984I(((*((2O((2O98:3((()((3(((3(984I((()((3,((3,984I((()((34((34984J((()((37((37984J((()((3:((3:984J((()((3=((3K984I(((*((3N((46984I(((*((49((49984J((()((4<((4<984I((()((4>((4>9827((()((4?((4?9838((()((4@((5>984I(((*((5@((5@981>((()((5B((6*984I(((*((62((629?*C((()((63((63984I((()((65((65980E((()((66((669?*@((()((69((69984I((()((6;((6;98/M((()((6<((6<986=((()((6=((6=986?((()((6>((6F984I(((*((>(((>*984I(((*((>.((>.984I((()((>7((>7987D((()((>>((>>985F((()((>@((>B985E((()((>D((>D9868((()((>F((>G9867((()((>I((?1985@((()((?3((?;985@((()((@7((@7985(((()((@@((A.984I(((*((A7((A7984I((()((A9((A9984A((()((A:((A:984I((()((A=((A?981>((()((A@((AO986H((()((B(((BG985@((()((D(((DH984I(((*((E*((F6984I(((*((F8((F8985/((()((F9((FE984I(((*((FH((I.984I(((*((I1((J.986(((()(*B8(*C59<J8((()(*C7(*C79<J8((()(*C=(*C=9<J8((()(+-@(+/?:(@8((()(+/@(+/E985(((()(,H((,KD984I(((*(,L((,N6984I(((*(,N@(,NG984@((()(,O((,O-984@((()(,O8(,O?984@((()(,OH(,OO984@((()(-(0(-(5984@((()(-(A(-(G984@(((*(-)((-)/984@((()(-+((-+)984@((()(-+*(-++982N((()(-+8(-+;982B((()(-+H(-+I984@((()(-+J(-+K9824((()(-,0(-,1984@((()(-,2(-,3982(((()(-,4(-,4984A((()(-,@(-,A981@((()(-,B(-,C981B((()(-4:(-4:985<((()(-6;(-6;984I((()(/)@(/*F986(((()(/,((/,(984I((()(/,*(/,*91@1((()(/,+(/,+95M:((()(/,,(/,,91@A((()(/,/(/,3984I(((*(/,5(/,591?4((()(/,6(/,691@+((()(/,7(/,791?1((()(/,8(/,891?2((()(/,:(/,:984I((()(/,=(/,=984I((()(/,F(/,G91>9((()(/,H(//2984I(((*(//;(//=984I(((*(//B(//B984I((()(B@((BA,984I(((*(BA@(BB2984I(((*(BEB(BEN984I(((*(BF*(BG>984I(((*(BGI(BGK984I(((*(BGM(BGM8J1<((()(BGN(BH.984I(((*(BH3(BH3984I((()(BH5(BH58EKH((()(BH8(BH:984I(((*(BH>(BI(984I(((*(BI*(BI*8EK,((()(BI+(BI+8EJI((()(BI,(BI,8EJM((()(BI-(BI-8EK/((()(BI.(BI.8EK,((()(BI0(BI08EL6((()(BI1(BI18EKF((()(BI2(BI28EL3((()(BI3(BI398L(((()(BI4(BI6984I(((*)(HI)(I:985@((()))@())@O985H((()))D8))E3985H((())*N8)*OB9868((()),L(),LG985@((())N1@)N29985B((()")
;;; END GENERATED UNICODE TABLES
