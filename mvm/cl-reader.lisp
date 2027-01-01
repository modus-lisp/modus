;;;; cl-reader.lisp — Reader, readtable, eval infrastructure
;;;; Part of the Modus CL runtime. Depends on cl-printer.lisp.

(in-package :modus.runtime)

;;; ============================================================
;;; Common Lisp Reader (Layer 2)
;;; ============================================================

;;; --- Reader variables ---
;;; NOTE: defvar init-thunks are NOT run (init-all-globals is skipped).
;;; These are initialized explicitly by %init-reader.

(defvar *read-base* nil)
(defvar *read-suppress* nil)
(defvar *read-eval* nil)
(defvar *read-conditional-log* nil
  "When a cons, the reader pushes onto its CAR each #+ / #- test it makes,
   (:FEATURE EXPR PRESENT), and each #. it evaluates, (:EVAL FORM VALUE): what
   a read of the same text in another image must reproduce to read the same
   forms.  A pea's bytecode layer keeps a file's log (lib/pea.lisp).")
;; WS5 self-host: when non-nil, a package-qualified token `PKG:NAME` /
;; `PKG::NAME` whose PKG does NOT exist interns NAME in *PACKAGE* instead of
;; signalling a reader-error.  This lets the single-package self-host image
;; READ its own source, which carries host-only package qualifiers
;; (modus.asm:make-code-buffer, modus.mvm.x64::*x64-call-relocs*, etc.) that
;; resolve to those packages only under SBCL — in the collapsed single-package
;; Modus image the qualifier is redundant (last-defun-wins already unifies the
;; names).  DEFAULT NIL: the ANSI gate keeps strict CLHS behaviour (unknown
;; package → reader-error), so gate builds are byte-identical.  The selfhost
;; kernel-main sets it T.
(defvar *reader-missing-package-lenient* nil)
(defvar *read-default-float-format* nil)
;; CLHS 2.2 step 9 / 23.1: a single whitespace char that *terminates* a
;; token is DISCARDED by `read`/`read-from-string` but PRESERVED (unread)
;; by `read-preserving-whitespace`.  %token-read-loop consults the GLOBAL
;; value of this var.  defvar init-thunks don't run at boot (CLAUDE.md), so
;; the quiescent value is NIL ("discard"); the reader entry points setq it
;; explicitly: `read`/`read-from-string` → NIL, read-preserving-whitespace
;; → T, and read-from-string honours its :preserve-whitespace kwarg.  Not
;; in the compiler's special-var allowlist, so `let` of it would bind
;; lexically — callers mutate+restore the global with setq.
(defvar *reader-preserve-ws* nil)

;; *features* — consulted by #+ / #- via %feature-present-p.  Initialised
;; in %init-reader (defvar init-thunks don't run; see CLAUDE.md).
(defvar *features* nil)

;; Shared-structure label tables for #N= / #N# (CLHS 2.4.8.{15,16}).
;; *sharp-labels* is an alist of (label . placeholder-cons) for each
;; #N= currently being read.  Top-level reader entries rebind it to nil
;; so labels do not leak across reads.  Inside a read, a forward #N#
;; (used before the labelled form completes — self-cycle case) returns
;; the placeholder cons, which is patched in-place by %sharp-label-fixup
;; once the labelled object is known.
(defvar *sharp-labels* nil)

;;; --- Print variables (stubs for with-standard-io-syntax) ---

(defvar *print-array* nil)
(defvar *print-base* nil)
(defvar *print-case* nil)
(defvar *print-circle* nil)
(defvar *print-escape* nil)
(defvar *print-gensym* nil)
(defvar *print-length* nil)
(defvar *print-level* nil)
(defvar *print-lines* nil)
(defvar *print-miser-width* nil)
(defvar *print-pprint-dispatch* nil)
(defvar *print-pretty* nil)
(defvar *print-radix* nil)
(defvar *print-readably* nil)
(defvar *print-right-margin* nil)

;;; --- Readtable data structure ---
;;; Readtable = (cons 7770003 data)
;;; data = array[5]:
;;;   [0] = case (:upcase, :downcase, :preserve, :invert)
;;;   [1] = macro-table: array[128] of (fn . non-terminating-p) or nil
;;;   [2] = dispatch-table: alist of (dispatch-char . sub-table)
;;;         sub-table = array[128] of fn-or-nil
;;;   [3] = syntax-table: array[128] of syntax-type
;;;         :constituent, :whitespace, :single-escape, :multiple-escape, nil(=constituent)
;;;   [4] = reserved

(defun %make-readtable ()
  "Create a new readtable with standard CL syntax."
  (let ((data (make-array 5))
        ;; NIL-filled: a bare MAKE-ARRAY holds 0s, neither NIL nor a syntax, and a
        ;; plain constituent is told by its NILs (%RD-TAKE-PLAIN)
        (macros (%make-nil-array-128))
        (syntax (%make-nil-array-128))
        (dispatch nil))
    ;; Default: all entries nil (constituent)
    ;; Set whitespace
    (aset syntax 32 :whitespace)   ; space
    (aset syntax 9 :whitespace)    ; tab
    (aset syntax 10 :whitespace)   ; newline
    (aset syntax 13 :whitespace)   ; return
    (aset syntax 12 :whitespace)   ; page (form feed)
    ;; Set escape characters
    (aset syntax 92 :single-escape)    ; backslash
    (aset syntax 124 :multiple-escape) ; |
    ;; Set macro characters (terminating)
    ;; We store (cons fn non-terminating-p)
    ;; fn is a symbol or function; we use keywords as placeholders
    (aset macros 40 (cons :lparen nil))     ; (
    (aset macros 41 (cons :rparen nil))     ; )
    (aset macros 39 (cons :quote nil))      ; '
    (aset macros 34 (cons :string nil))     ; "
    (aset macros 96 (cons :backquote nil))  ; `
    (aset macros 44 (cons :comma nil))      ; ,
    (aset macros 59 (cons :semicolon nil))  ; ;
    ;; # is non-terminating macro character
    (aset macros 35 (cons :sharpsign t))    ; #
    ;; Set up dispatch table for # (NIL-filled — make-array doesn't
    ;; zero-init, and get-dispatch-macro-character / user
    ;; set-dispatch-macro-character read these slots directly).
    (let ((sharp-table (%make-nil-array-128)))
      (setq dispatch (list (cons 35 sharp-table))))
    ;; Store in data array
    (aset data 0 :upcase)
    (aset data 1 macros)
    (aset data 2 dispatch)
    (aset data 3 syntax)
    (aset data 4 nil)
    (cons (%marker :readtable) data)))

(defun readtablep (obj)
  "True if OBJ is a readtable."
  (if (consp obj)
      (eq (car obj) (%marker :readtable))
      nil))

(defun %rt-data (rt)
  ;; Every readtable accessor comes through here.  Other objects are tagged
  ;; conses too (a package is one), so without the check (SETF (READTABLE-CASE
  ;; <package>) :UPCASE) wrote into the package's own data vector.
  (unless (readtablep rt)
    (error 'type-error :datum rt :expected-type 'readtable))
  (cdr rt))
(defun readtable-case (rt) (aref (%rt-data rt) 0))
(defun %set-readtable-case (rt val)
  (aset (%rt-data rt) 0 val)
  val)
;; (setf (readtable-case rt) v) compiles to (SET-READTABLE-CASE rt v) -- the
;; SETF fallback's SET-<name>, value last -- and nothing defined it, so every
;; such SETF was UNDEFINED-FUNCTION (all of the upstream PRINT.SYMBOL.*).
(defun set-readtable-case (rt val)
  (unless (member val '(:upcase :downcase :preserve :invert))
    (error 'type-error :datum val :expected-type '(member :upcase :downcase :preserve :invert)))
  (%set-readtable-case rt val))
(defun %rt-macros (rt) (%word-aref (%rt-data rt) 1))
(defun %rt-dispatch (rt) (aref (%rt-data rt) 2))
(defun %rt-syntax (rt) (%word-aref (%rt-data rt) 3))

(defun %copy-array-128 (src dst)
  "Copy 128 entries from SRC array to DST array."
  (let ((i 0))
    (loop
      (when (>= i 128) (return nil))
      (aset dst i (aref src i))
      (setq i (+ i 1)))))

(defun %make-nil-array-128 ()
  "Allocate a 128-slot array explicitly NIL-filled.  The bare make-array
   primitive does NOT zero-initialise, so a fresh dispatch sub-table
   carried heap garbage in its slots; %read-user-dispatch then (aref'd a
   non-NIL non-function value and funcall'd it → type-error instead of
   the CLHS reader-error for an undefined dispatch sub-char."
  (let ((a (make-array 128))
        (i 0))
    (loop
      (when (>= i 128) (return nil))
      (aset a i nil)
      (setq i (+ i 1)))
    a))

(defun %copy-macro-entry (entry)
  "Deep-copy a macro table entry."
  (if (consp entry) (cons (car entry) (cdr entry)) nil))

(defun %copy-macro-table (src dst)
  "Copy macro table entries. Uses shallow copy for entries (safe since we
   replace whole entries via set-macro-character, never mutate cons cells)."
  (%copy-array-128 src dst))

(defun %copy-dispatch-tables (from-rt)
  "Copy dispatch tables from FROM-RT, returning new dispatch alist."
  (let ((new-dispatch nil)
        (dl (%rt-dispatch from-rt)))
    (dolist (entry dl)
      (let ((ch (car entry))
            (src-sub (cdr entry))
            (dst-sub (make-array 128)))
        (%copy-array-128 src-sub dst-sub)
        (setq new-dispatch (cons (cons ch dst-sub) new-dispatch))))
    new-dispatch))

(defun copy-readtable (&rest args)
  "Copy a readtable. (copy-readtable) copies *readtable*.
   (copy-readtable nil) copies the standard readtable.
   (copy-readtable from to) copies from into to."
  (let ((from-rt (if args
                     (if (null (car args))
                         *standard-readtable*
                         (car args))
                     *readtable*))
        (to-rt (if (cdr args) (cadr args) nil)))
    (let ((result (if (and to-rt (readtablep to-rt)) to-rt (%make-readtable))))
      ;; Copy case
      (let ((from-data (%rt-data from-rt))
            (to-data (%rt-data result)))
        (aset to-data 0 (aref from-data 0))
        (%copy-macro-table (aref from-data 1) (aref to-data 1))
        (%copy-array-128 (aref from-data 3) (aref to-data 3))
        ;; DEEP-copy dispatch tables so SET-DISPATCH-MACRO-CHARACTER on a
        ;; copy can't mutate *standard-readtable*'s `#' sub-table (which
        ;; would wedge every later reader test inheriting from the
        ;; standard).  Each source sub-table is now NIL-filled, so the
        ;; full 128-slot copy carries no heap garbage.
        (aset to-data 2 (%copy-dispatch-tables from-rt)))
      result)))

;;; Readtable globals (initialized by %init-reader)
(defvar *standard-readtable* nil)
(defvar *readtable* nil)

;;; Reader "no value" sentinel — returned by read paths that consume input but
;;; produce no object (comment skip, suppressed #+/#-, etc.) and checked with
;;; (eq x *rdr-no-value*).  MUST be a fresh, NON-source-representable object: the
;;; old `*rdr-no-value*` KEYWORD collided with itself under self-hosting — when
;;; the in-image reader read the literal keyword `*rdr-no-value*` in the reader's
;;; OWN source (e.g. `(eq obj *rdr-no-value*)`), it returned the canonical
;;; keyword == the sentinel, so the value was DROPPED, turning `(eq obj X)` into
;;; the 1-arg `(eq obj)` → compile-eq baked `(error "wrong number of arguments")`
;;; into modus2's reader → modus2 couldn't read source or --eval.  A fresh cons
;;; can never be produced by READ, so no literal can ever alias it.
(defvar *rdr-no-value* nil)

(defun %init-reader-vars ()
  "Initialize reader/print variables."
  ;; Fresh unique sentinel object (see *rdr-no-value* defvar).  A cons is never
  ;; EQ to anything READ can construct, so the self-referential keyword collision
  ;; is structurally impossible.
  (setq *rdr-no-value* (cons '%rdr-no-value% nil))
  (setq *read-base* 10)
  (setq *read-suppress* nil)
  (setq *read-eval* t)
  (setq *read-default-float-format* 'single-float)  ; CLHS default (numeric tower N1)
  (setq *print-array* t)
  (setq *print-base* 10)
  (setq *print-case* :upcase)
  (setq *print-circle* nil)
  (setq *print-escape* t)
  (setq *print-gensym* t)
  (setq *print-length* nil)
  (setq *print-level* nil)
  (setq *print-lines* nil)
  (setq *print-miser-width* nil)
  (setq *print-pprint-dispatch* nil)
  (setq *print-pretty* nil)
  (setq *print-radix* nil)
  (setq *print-readably* nil)
  (setq *print-right-margin* nil)
  ;; Default *features* — built-ins always present.  Tests can rebind
  ;; via (let ((*features* …)) …) since *features* is dynamic.
  ;; :MODUS-MUL-SPLIT advertises the %MUL-SPLIT-LO/-HI compiler intrinsic, so
  ;; a library (natrium's fe25519) can use it under #+modus-mul-split and fall
  ;; back to portable code on a modus that predates it -- #+modus alone made
  ;; such a modus fail with %MUL-SPLIT-LO undefined.
  (setq *features* (list :common-lisp :cl :ansi-cl :modus :modus-mul-split)))

(defun %init-reader ()
  "Initialize reader. Must be called after %init-packages."
  (%init-reader-vars)
  (setq *standard-readtable* (%make-readtable))
  ;; Create a separate readtable for *readtable* (not a copy, to avoid cons-in-loop crash)
  (setq *readtable* (%make-readtable)))

;;; --- Macro character API ---

;;; Standard reader-macro functions with the CLHS (stream char) signature.
;;; The macro table stores keyword placeholders (:lparen etc.) for the
;;; standard chars and %read-macro-dispatch-simple dispatches on them.
;;; But GET-MACRO-CHARACTER must return a genuine function per CLHS
;;; (the ANSI tests check (functionp (car vals))), so these wrappers
;;; bridge the keyword placeholders to real funcallable objects.  If a
;;; test installs one of these via SET-MACRO-CHARACTER, the dispatcher's
;;; (or (functionp fn) ...) branch funcalls it with (stream char).
(defun %rmf-lparen (stream char)
  (declare (ignore char))
  (%read-list stream *readtable* t))
(defun %rmf-rparen (stream char)
  (declare (ignore char))
  (%reader-error "unmatched close parenthesis" stream))
(defun %rmf-quote (stream char)
  (declare (ignore char))
  (let ((obj (%read-internal stream t nil t)))
    (if *read-suppress* nil (list 'quote obj))))
(defun %rmf-string (stream char)
  (%read-string stream char))
(defun %rmf-backquote (stream char)
  (declare (ignore char))
  (%read-backquote stream))
(defun %rmf-comma (stream char)
  (declare (ignore char))
  (%read-comma stream))
(defun %rmf-semicolon (stream char)
  (declare (ignore char))
  (%skip-line-comment stream)
  *rdr-no-value*)
(defun %rmf-sharpsign (stream char)
  (declare (ignore char))
  (%read-sharpsign stream *readtable*))

(defun %macro-keyword-to-fn (kw)
  "Translate a standard macro-char keyword placeholder to its
   reader-macro function so GET-MACRO-CHARACTER returns a real function."
  (cond
    ((eq kw :lparen) #'%rmf-lparen)
    ((eq kw :rparen) #'%rmf-rparen)
    ((eq kw :quote) #'%rmf-quote)
    ((eq kw :string) #'%rmf-string)
    ((eq kw :backquote) #'%rmf-backquote)
    ((eq kw :comma) #'%rmf-comma)
    ((eq kw :semicolon) #'%rmf-semicolon)
    ((eq kw :sharpsign) #'%rmf-sharpsign)
    ;; :dispatch has no single function; CLHS says a dispatching macro
    ;; character's function is implementation-defined but must be a
    ;; function — reuse the sharpsign reader shape.
    ((eq kw :dispatch) #'%rmf-sharpsign)
    (t kw)))

(defun get-macro-character (char &rest args)
  "Get the macro function and non-terminating-p for CHAR."
  (let ((rt (if args (if (car args) (car args) *standard-readtable*) *readtable*)))
    (let ((code (char-code char)))
      (if (>= code 128)
          (values nil nil)
          (let ((entry (aref (%rt-macros rt) code)))
            (if (consp entry)
                (let ((fn (car entry)))
                  ;; Map keyword placeholders to real functions; user
                  ;; functions/symbols pass through unchanged (the cond's
                  ;; default branch returns FN as-is).
                  (values (%macro-keyword-to-fn fn) (cdr entry)))
                (values nil nil)))))))

(defun set-macro-character (char fn &rest args)
  "Set the macro function for CHAR. Optional non-terminating-p and readtable."
  (let ((non-term-p (if args (car args) nil))
        (rt (if (cdr args) (if (cadr args) (cadr args) *readtable*) *readtable*)))
    (let ((code (char-code char)))
      (when (< code 128)
        (aset (%rt-macros rt) code (cons fn non-term-p))))
    t))

;;; --- Dispatch macro character API ---

(defun %get-dispatch-table (disp-char rt)
  "Get the dispatch sub-table for DISP-CHAR in RT."
  (let ((code (char-code disp-char))
        (dl (%rt-dispatch rt)))
    (let ((found nil))
      (dolist (entry dl)
        (when (= (car entry) code)
          (setq found (cdr entry))))
      found)))

(defun make-dispatch-macro-character (char &rest args)
  "Make CHAR a dispatch macro character."
  (let ((non-term-p (if args (car args) nil))
        (rt (if (cdr args) (if (cadr args) (cadr args) *readtable*) *readtable*)))
    (let ((code (char-code char)))
      ;; Set as macro character
      (when (< code 128)
        (aset (%rt-macros rt) code (cons :dispatch non-term-p)))
      ;; Create dispatch sub-table if not exists (NIL-filled — see
      ;; %make-nil-array-128).
      (unless (%get-dispatch-table char rt)
        (aset (%rt-data rt) 2
              (cons (cons code (%make-nil-array-128)) (%rt-dispatch rt)))))
    t))

(defun get-dispatch-macro-character (disp-char sub-char &rest args)
  "Get the dispatch function for DISP-CHAR SUB-CHAR.  CLHS: signals an
   error if DISP-CHAR is not a dispatching macro character in RT."
  (let ((rt (if args (if (car args) (car args) *standard-readtable*) *readtable*)))
    (let ((sub-table (%get-dispatch-table disp-char rt)))
      (if sub-table
          (let ((code (char-code (char-upcase sub-char))))
            (if (< code 128)
                (aref sub-table code)
                nil))
          ;; Not a dispatching macro character → error (get-dispatch-
          ;; macro-character.1 collects any char that does NOT error).
          (error "get-dispatch-macro-character: not a dispatching macro character")))))

(defun set-dispatch-macro-character (disp-char sub-char fn &rest args)
  "Set the dispatch function for DISP-CHAR SUB-CHAR."
  (let ((rt (if args (if (car args) (car args) *readtable*) *readtable*)))
    (let ((sub-table (%get-dispatch-table disp-char rt)))
      (unless sub-table
        (make-dispatch-macro-character disp-char nil rt)
        (setq sub-table (%get-dispatch-table disp-char rt)))
      (let ((code (char-code (char-upcase sub-char))))
        (when (< code 128)
          (aset sub-table code fn))))
    t))

(defun set-syntax-from-char (to-char from-char &rest args)
  "Copy syntax from FROM-CHAR to TO-CHAR."
  (let ((to-rt (if args (car args) *readtable*))
        (from-rt (if (cdr args) (cadr args) *standard-readtable*)))
    (let ((to-code (char-code to-char))
          (from-code (char-code from-char)))
      (when (and (< to-code 128) (< from-code 128))
        ;; Copy syntax type
        (aset (%rt-syntax to-rt) to-code (aref (%rt-syntax from-rt) from-code))
        ;; Copy macro character entry
        (let ((from-entry (aref (%rt-macros from-rt) from-code)))
          (aset (%rt-macros to-rt) to-code
                (if (consp from-entry) (cons (car from-entry) (cdr from-entry)) nil))))))
  t)

;;; --- Reader helper: character classification ---

(defun %whitespace-char-p (ch)
  "True if CH is a whitespace character."
  (let ((code (char-code ch)))
    (or (= code 32) (= code 9) (= code 10) (= code 13) (= code 12))))

(defun %rt-ws-p (ch rt)
  "CH has WHITESPACE syntax in readtable RT -- consulted, not assumed, so
   SET-SYNTAX-FROM-CHAR can make Newline a comment or 'a' whitespace
   (upstream SET-SYNTAX-FROM-CHAR.*).  RT that is not a readtable falls
   back to the standard set."
  (let ((code (char-code ch)))
    (if (and (< code 128) (consp rt))
        (and (eq (aref (%rt-syntax rt) code) :whitespace)
             (not (consp (aref (%rt-macros rt) code))))
        (%whitespace-char-p ch))))

(defun %terminating-macro-p (ch rt)
  "True if CH is a terminating macro character in RT."
  (let ((code (char-code ch)))
    (if (>= code 128) nil
        (let ((entry (aref (%rt-macros rt) code)))
          (if (consp entry)
              (not (cdr entry))  ; not non-terminating = terminating
              nil)))))

(defun %macro-char-p (ch rt)
  "True if CH is any macro character in RT."
  (let ((code (char-code ch)))
    (if (>= code 128) nil
        (if (consp (aref (%rt-macros rt) code)) t nil))))

(defun %syntax-type (ch rt)
  "Get syntax type for CH in RT."
  (let ((code (char-code ch)))
    (if (>= code 128) :constituent
        (let ((syn (aref (%rt-syntax rt) code)))
          (if syn syn :constituent)))))

;;; --- Core reader implementation ---

(defun %reader-error (msg &optional stream)
  "Signal a READER-ERROR condition (CLHS 23 / 49.1).  Many ANSI reader
   tests wrap reads in (handler-case ... (reader-error (c) :good)); the
   old (error msg) signalled a SIMPLE-ERROR which those handlers missed,
   so malformed input surfaced as :bad / uncaught instead of :good.
   Build a condition of type READER-ERROR carrying MSG as its
   format-control so the message still prints."
  (error (make-condition 'simple-reader-error
                         :stream stream
                         :format-control msg
                         :format-arguments nil)))


(defun %reader-eof (stream msg)
  "The file ended inside an object: CLHS READ, an error of type END-OF-FILE,
   whatever EOF-ERROR-P says -- not a READER-ERROR.  SBCL agrees; a cortez
   corpus read reported 35 truncated files as READER-ERROR where SBCL said
   END-OF-FILE.  MSG says where it ended, for the report."
  (declare (ignore msg))
  (error (make-condition 'end-of-file :stream stream)))

;; The loops of %RD-SCAN and %RD-PLAIN-STRING: VEC a file buffer or a stream's string, one loop
;; for each kind of element, indices and codes declared so their arithmetic is a word's.  (SPEED 3
;; also keeps them in registers in an aarch64 image: %PROMOTE-LOCALS-P.)
(defmacro %rd-each-kind (vec i &rest body)
  "BODY with (CODE-AT) as VEC's element I, once for each kind of element."
  `(cond ((let ((st (obj-subtag ,vec))) (or (eq st #x11) (eq st #x13)))
          (macrolet ((code-at () '(%u8-ref ,vec ,i))) ,@body))
         ((%prim-string32-p ,vec)
          (macrolet ((code-at () '(%c32-ref ,vec ,i))) ,@body))
         (t
          (macrolet ((code-at () '(%prim-aref ,vec ,i))) ,@body))))

(defun %rd-scan-ws (vec i end syn mac)
  "The first index from I, or END, whose character is not ASCII whitespace by SYN and MAC."
  (declare (optimize (speed 3)) (type (unsigned-byte 56) i end))
  (%rd-each-kind vec i
    (loop (when (>= i end) (return i))
          (let ((c (code-at)))
            (declare (type (unsigned-byte 32) c))
            (unless (and (< c 128) (eq (%word-aref syn c) :whitespace) (not (consp (%word-aref mac c))))
              (return i)))
          (setq i (+ i 1)))))

(defun %rd-scan-to (vec i end a b)
  "The first index from I, or END, whose code is A or B or not ASCII."
  (declare (optimize (speed 3)) (type (unsigned-byte 56) i end) (type (unsigned-byte 32) a b))
  (%rd-each-kind vec i
    (loop (when (>= i end) (return i))
          (let ((c (code-at)))
            (declare (type (unsigned-byte 32) c))
            (when (or (>= c 128) (= c a) (= c b)) (return i)))
          (setq i (+ i 1)))))

(defun %rd-scan-literal (vec i end delim syn)
  "The index from I of code DELIM, when only plain ASCII with no single escape comes before it,
   else NIL."
  (declare (optimize (speed 3)) (type (unsigned-byte 56) i end) (type (unsigned-byte 32) delim))
  (%rd-each-kind vec i
    (loop (when (>= i end) (return nil))
          (let ((c (code-at)))
            (declare (type (unsigned-byte 32) c))
            (when (= c delim) (return i))
            (when (or (>= c 128) (eq (%word-aref syn c) :single-escape)) (return nil)))
          (setq i (+ i 1)))))

(defun %rd-narrow-copy (vec i s n)
  "Narrow string S, its N characters taken from VEC at I on."
  (declare (optimize (speed 3)) (type (unsigned-byte 56) i n))
  (let ((k 0))
    (declare (type (unsigned-byte 56) k))
    (%rd-each-kind vec i
      (loop (when (>= k n) (return s))
            (%u8-set s k (code-at))
            (setq k (+ k 1) i (+ i 1))))))

(defun %rd-scan (stream syn mac a b)
  "Step STREAM over a run of characters its buffer already holds, without a call for each: with
   SYN and MAC (a readtable's vectors) over whitespace, else up to a character whose code is A or
   B.  The character that ends the run is not taken.  Only the streams %RD-CHAR has fast paths
   for, and only ASCII; whatever stops the scan early, %RD-CHAR goes on from there, so a caller
   scans and then asks %RD-CHAR as if it had not."
  (when (and stream (not (eq stream t)) (%native-stream-p stream))
    (let* ((ty (%stream-type stream)) (d (%stream-data stream)) (vec nil) (pc nil) (bc nil) (from 0) (end 0))
      (cond ((eql ty 1)
             (setq pc (cdr d))
             (when (null (cdr pc)) (setq vec (car d) from (car pc) end (%prim-array-length vec))))
            ((eql ty 9)
             (when (>= (car d) 0)
               (setq pc (cddr d) bc (cddr pc) vec (car (cdr pc)) from (car bc) end (car (cdr bc))))))
      (when vec
        (let ((i (if syn (%rd-scan-ws vec from end syn mac) (%rd-scan-to vec from end a b))))
          (when (> i from)
            (if bc
                (progn (set-car bc i) (set-car pc (+ (car pc) (- i from))))
                (set-car pc i))))
        nil))))

(defun %rd-plain-string (stream delim-code syn)
  "The rest of a string literal, when STREAM's buffer holds all of it, all ASCII and with no
   single escape: a fresh narrow string, its closing delimiter taken too.  Else NIL, and nothing
   has been taken."
  (when (and syn (< delim-code 128) (%narrow-strings-p) stream (not (eq stream t)) (%native-stream-p stream))
    (let* ((ty (%stream-type stream)) (d (%stream-data stream)) (vec nil) (pc nil) (bc nil) (from 0) (end 0))
      (cond ((eql ty 1)
             (setq pc (cdr d))
             (when (null (cdr pc)) (setq vec (car d) from (car pc) end (%prim-array-length vec))))
            ((eql ty 9)
             (when (>= (car d) 0)
               (setq pc (cddr d) bc (cddr pc) vec (car (cdr pc)) from (car bc) end (car (cdr bc))))))
      (when vec
        (let ((i (%rd-scan-literal vec from end delim-code syn)))
          (when i
            (let* ((n (- i from)) (s (%rd-narrow-copy vec from (%make-base-string n) n)))
              (if bc
                  (progn (set-car bc (+ i 1)) (set-car pc (+ (car pc) n 1)))
                  (set-car pc (+ i 1)))
              s)))))))

(defun %read-skip-whitespace (stream)
  "Skip whitespace chars AND line comments (semicolon to newline).
   Returns first non-whitespace non-comment char or nil on EOF.
   Without comment-skip, %read-internal hands `;' to the macro dispatch
   which has no :semicolon clause — the test files (every ANSI .lsp
   starts with a `;-*- Mode: Lisp -*-' magic line + author comments)
   would have their first form misread."
  (let* ((ch nil) (rt *readtable*)
         ;; the vectors once, not through READTABLEP per character (%RT-WS-P)
         (syn (and (consp rt) (%rt-syntax rt))) (mac (and (consp rt) (%rt-macros rt))))
    (loop
      (when syn (%rd-scan stream syn mac 0 0))
      (setq ch (%rd-char stream nil nil))
      (when (null ch) (return nil))
      (cond
        ((if syn
             (let ((code (char-code ch)))
               (if (< code 128)
                   (and (eq (aref syn code) :whitespace) (not (consp (aref mac code))))
                   (%whitespace-char-p ch)))
             (%rt-ws-p ch rt))
         nil)   ; skip whitespace
        ((if (consp rt)
             (let ((code (char-code ch)))
               (and (< code 128) (let ((e (aref mac code))) (and (consp e) (eq (car e) :semicolon)))))
             (eql ch (code-char 59)))         ; #\;
         ;; skip to end-of-line (or EOF)
         (%rd-scan stream nil nil 10 13)
         (loop (let ((c (%rd-char stream nil nil)))
                 (when (or (null c) (eql c (code-char 10)) (eql c (code-char 13)))
                   (return nil)))))
        (t (return ch))))))

(defun %invalid-constituent-p (ch)
  "Per CLHS 2.1.4 (Figure 2-7): in standard syntax only #\\Backspace and
   #\\Rubout have the constituent trait :invalid -- using one in a token is a
   reader error.  Tab, Linefeed, Page and Return are whitespace here.  Every
   OTHER control character is an ordinary constituent, as in SBCL: a Lisp
   Machine's font had a glyph for every code, and TI's sources write them in
   symbol names (the ^Z of kernel/initial-zlc-symbols.lisp; 163 of them across
   118 files).  Refusing them \"by analogy\" made those files unreadable."
  (let ((code (char-code ch)))
    (and (or (= code 8) (= code 127))
         t)))

(defun %read-as-token (ch stream rt)
  "Read ch as start of a token.  Invalid-constituent chars signal a
   reader-error per CLHS 2.4.4.4."
  (when (%invalid-constituent-p ch)
    (%reader-error "invalid character in token" stream))
  (%read-token-from stream ch rt nil))

(defun %read-check-macro-rt (ch rt)
  "Check if CH is a macro character in RT. Returns macro fn or nil.
   The readtable is a PARAMETER so a caller that is about to dispatch on
   *READTABLE* anyway can read the variable once instead of twice: every
   %read-internal iteration used to read it here and again to pass it to
   the dispatcher, and an out-of-line global read is a call plus a hash
   probe.  Both reads happened before any reader macro ran, so they could
   not have disagreed."
  (let ((code (char-code ch)))
    (if (< code 128)
        (let ((entry (aref (%rt-macros rt) code)))
          (if (consp entry) (car entry) nil))
        nil)))

(defun %read-check-macro (ch)
  "Check if CH is a macro character in *READTABLE*. Returns macro fn or nil."
  (%read-check-macro-rt ch *readtable*))

(defun %read-internal (stream eof-error-p eof-value recursive-p)
  "Internal read function.

   No-value protocol (2026-06-10): reader macros that produce nothing —
   #+/#- with a failed feature test, #| |# block comments — return the
   *rdr-no-value* sentinel instead of recursively reading the next
   form.  The old recursion broke whenever the suppressed form was the
   LAST element of a list: the recursive read hit the closing paren and
   signaled (uiop is full of trailing #+clisp/#+clozure elements).
   Here we LOOP past no-value results; when the next char is a close
   paren we return the sentinel so %read-list/%read-vector/
   read-delimited-list can drop it and close normally; at EOF we honor
   eof-error-p/eof-value, so toplevel callers never see the sentinel."
  (loop
    (let ((ch (%read-skip-whitespace stream)))
      (when (null ch)
        (return (if eof-error-p (%reader-eof stream "end of file during read") eof-value)))
      ;; ONE *READTABLE* read per form, re-done on every iteration of this
      ;; loop: a reader macro is user code and may rebind or assign the
      ;; variable, so the value is not carried across a dispatch.
      (let* ((rt *readtable*)
             (macro-fn (%read-check-macro-rt ch rt))
             (result (if macro-fn
                         (%read-macro-dispatch-simple macro-fn ch stream rt)
                         (%read-as-token ch stream rt))))
        (if (eq result *rdr-no-value*)
            (let ((next (%read-skip-whitespace stream)))
              (cond
                ((null next)
                 (return (if eof-error-p
                             (%reader-eof stream "end of file during read")
                             eof-value)))
                ((eql next #\))
                 (%rd-unread next stream)
                 (return *rdr-no-value*))
                (t (%rd-unread next stream))))
            (return result))))))

(defun %read-after-ws2 (ch stream eof-error-p eof-value)
  "Dispatch after whitespace skip."
  (let* ((rt *readtable*)
         (macro-fn (%read-check-macro-rt ch rt)))
    (if (null macro-fn)
        (%read-as-token ch stream rt)
        (if (eq macro-fn :semicolon)
            (progn (%skip-line-comment stream)
                   (%read-internal stream eof-error-p eof-value nil))
            (%read-macro-dispatch-simple macro-fn ch stream rt)))))

(defun %call-reader-macro (fn stream ch &rest arg)
  "Call a reader macro function the program installed.  CLHS 2.2 step 4: one that
   returns ZERO values read nothing -- a comment, a false #+ -- and the reader goes on
   to the next object.  Taking its primary value instead made every such call an
   object: a readtable whose #+ is the program's own read each false conditional as
   NIL (a cortez corpus read gained 2525 NIL forms, and a NIL in a list)."
  (let ((vals (multiple-value-list (if arg (funcall fn stream ch (car arg)) (funcall fn stream ch)))))
    (if vals (car vals) *rdr-no-value*)))

(defun %read-macro-dispatch-simple (fn ch stream rt)
  "Handle common macro character types."
  (cond
    ((eq fn :lparen) (%read-list stream rt nil))
    ((eq fn :rparen) (%reader-error "unmatched close parenthesis" stream))
    ((eq fn :quote)
     (let ((obj (%read-internal stream t nil t)))
       (if *read-suppress* nil (list 'quote obj))))
    ((eq fn :string) (%read-string stream ch))
    ((eq fn :backquote) (%read-backquote stream))
    ((eq fn :comma) (%read-comma stream))
    ((eq fn :sharpsign) (%read-sharpsign stream rt))
    ;; A char given semicolon syntax via set-syntax-from-char reaches the
    ;; dispatcher (the literal `;' is consumed earlier in skip-whitespace).
    ;; Skip to end of line and yield the no-value sentinel so the
    ;; %read-internal loop reads the next form, matching `;'-comment semantics.
    ((eq fn :semicolon) (%skip-line-comment stream) *rdr-no-value*)
    ((eq fn :dispatch) (%read-user-dispatch ch stream rt))
    ((or (functionp fn) (%cl-sym-p fn))
     (let ((result (%call-reader-macro fn stream ch)))
       (if (or (eq result *rdr-no-value*) (not *read-suppress*)) result nil)))
    (t nil)))

;;; --- Token reader ---
;;;
;;; A token is read into a buffer, TB = #(CODES ESCS SCRATCH ANY-ESCAPE WIDE BUSY): CODES
;;; and ESCS are simple vectors, a character code and its escaped flag per
;;; position, grown by doubling; SCRATCH is a vector of strings by length, for
;;; looking a symbol up without making its name.  The token used to be two
;;; lists consed a cell per character, NREVERSEd, case-converted into a third
;;; list, turned into a string, tried as three kinds of number and handed to
;;; INTERN, whose three table probes each consed an entry: half of READ's time.
;;; Now the case is applied in place, a token is tried as a number only when
;;; it can be one, and a symbol that already exists is found with a reused
;;; string of its length; a name string is made only for a symbol INTERN must
;;; create, a package prefix, or a name of codes past 255.
;;;
;;; READ and the other entry points bind *%RD-TOK* for one top-level read, and
;;; a nested read uses the binding it finds -- unless the buffer is BUSY: a
;;; token being read or interpreted.  A reader macro runs between tokens, but
;;; interpreting one is not closed: FIND-PACKAGE of its prefix can install a
;;; package on demand by evaluating source text (SB-EXT's shim), and that READ
;;; overwrote the codes of the very token asking -- SB-EXT:POSIX-GETENV became
;;; a symbol named ES*LE-CLASS-.  A busy buffer is never lent: whoever finds
;;; it so gets a small one of its own, as does a token read with no READ
;;; around it.  A non-local exit leaves the buffer busy, and the rest of that
;;; READ takes small ones.

(defvar *%rd-tok* nil
  "The token buffer of the READ in progress on this thread, or NIL.")

(defun %rd-tok-new (n)
  "A token buffer with room for N characters."
  (let ((tb (make-array 6)))
    (%word-aset tb 0 (make-array n))
    (%word-aset tb 1 (make-array n :initial-element nil))
    (%word-aset tb 2 nil)
    (%word-aset tb 3 nil)
    (%word-aset tb 4 nil)
    (%word-aset tb 5 nil)
    tb))

(defvar *%rd-tok-spare* nil
  "The main thread's token buffer between READs, its scratch strings with it, or NIL: a program
   that reads a file form by form made both again for every form.")

(defun %rd-tok-take ()
  "The buffer for a READ about to start: the one of the READ it is inside of, the spare, or a
   new one.  The spare is region 0's thread's alone: a global may not refer into a worker's region."
  (or *%rd-tok*
      (let ((tb *%rd-tok-spare*))
        (if (and tb (%ht-addr-ok-p))
            (progn (setq *%rd-tok-spare* nil) tb)
            (%rd-tok-new 64)))))

(defun %rd-tok-keep (tb)
  "A READ that used TB has returned (its binding of *%RD-TOK* undone): keep TB for the next one if
   that was the outermost.  Not one left busy by an error handled inside, nor one grown huge.  A
   READ left by a non-local exit keeps nothing; the next one makes a new buffer."
  (when (and (null *%rd-tok*) (%ht-addr-ok-p)
             (not (%word-aref tb 5))
             (<= (%prim-array-length (%word-aref tb 0)) 1024))
    (setq *%rd-tok-spare* tb))
  nil)

(defun %rd-tok ()
  "The buffer for the token about to be read, marked busy: this READ's, unless
   it is busy, else a small one of the token's own.  %RD-TOK-DONE frees it."
  (let ((tb *%rd-tok*))
    (if (and tb (not (%word-aref tb 5)))
        (progn (%word-aset tb 5 t) tb)
        (%rd-tok-new 16))))

(defun %rd-tok-done (tb value)
  "Free TB for the next token; VALUE."
  (%word-aset tb 5 nil)
  value)

(defun %rd-tok-grow (tb n)
  "Double TB's vectors, keeping their first N entries."
  (let* ((c (%word-aref tb 0)) (e (%word-aref tb 1)) (m (* 2 (%prim-array-length c)))
         (c2 (make-array m)) (e2 (make-array m :initial-element nil)) (i 0))
    (loop (when (>= i n) (return nil))
          (%word-aset c2 i (%word-aref c i))
          (%word-aset e2 i (%word-aref e i))
          (setq i (+ i 1)))
    (%word-aset tb 0 c2)
    (%word-aset tb 1 e2)
    tb))

(defun %token-check-invalid (ch &optional stream)
  "CLHS 2.1.4.2: Backspace, Tab, Newline, Page, Return, Space and Rubout have
   the INVALID constituent trait, so one read unescaped as part of a token is
   a reader error -- what SET-SYNTAX-FROM-CHAR exposes when it makes
   whitespace a constituent (SET-SYNTAX-FROM-CHAR-TRAIT-X-Space ...)."
  (let ((c (char-code ch)))
    (when (and (not *read-suppress*)
               (or (= c 8) (= c 9) (= c 10) (= c 12) (= c 13) (= c 32) (= c 127)))
      (%reader-error "invalid constituent character in a token" stream))))

(defun %rd-take-plain (vec i end syn mac codes escs n cap cs)
  "Store VEC's characters from I on into CODES from N on, unescaped and in case CS (%RD-READ-TOKEN's
   1 up, 2 down, 0 as they are), while they are ASCII with neither syntax nor macro -- the letters,
   digits and signs that are nearly all of any token.  Returns the index of the first that is not,
   or where END or the buffer's CAP stopped it; N moves on by as much."
  (declare (optimize (speed 3)) (type (unsigned-byte 56) i end n cap))
  (let ((lo (if (eq cs 1) 97 (if (eq cs 2) 65 128))) (hi (if (eq cs 1) 122 (if (eq cs 2) 90 0))))
    (declare (type (unsigned-byte 32) lo hi))
    (%rd-each-kind vec i
      (loop (when (or (>= i end) (>= n cap)) (return i))
            (let ((c (code-at)))
              (declare (type (unsigned-byte 32) c))
              (unless (and (< c 128) (null (%word-aref syn c)) (null (%word-aref mac c))) (return i))
              ;; the cases differ by one bit
              (%word-aset codes n (if (and (>= c lo) (<= c hi)) (logxor c 32) c))
              (%word-aset escs n nil))
            (setq i (+ i 1) n (+ n 1))))))

(defun %rd-quick-token (stream first-char rt tb)
  "%RD-READ-TOKEN for the token nearly every token is: plain characters all in the stream's buffer,
   and there too the whitespace or terminating macro character that ends it.  Its length, or NIL
   with nothing taken for %RD-READ-TOKEN to read.  Apart from that function because its size, and
   what it sets up for escapes, growth and refills, cost more than a short name's characters do."
  (let* ((data (%rt-data rt)) (syn (%word-aref data 3)) (mac (%word-aref data 1))
         (rc (%word-aref data 0)) (cs (if (eq rc :upcase) 1 (if (eq rc :downcase) 2 0)))
         (c0 (char-code first-char)) (codes (%word-aref tb 0)) (escs (%word-aref tb 1))
         (vec nil) (pc nil) (bc nil) (from 0) (end 0))
    (when (and (> c0 32) (< c0 127) (null (%word-aref syn c0)) (null (%word-aref mac c0))
               stream (not (eq stream t)) (%native-stream-p stream))
      (let ((ty (%stream-type stream)) (d (%stream-data stream)))
        (cond ((eql ty 1)
               (setq pc (cdr d))
               (when (null (cdr pc)) (setq vec (car d) from (car pc) end (%prim-array-length vec))))
              ((eql ty 9)
               (when (>= (car d) 0)
                 (setq pc (cddr d) bc (cddr pc) vec (car (cdr pc)) from (car bc) end (car (cdr bc)))))))
      (when vec
        (%word-aset codes 0 (cond ((and (eq cs 1) (>= c0 97) (<= c0 122)) (- c0 32))
                                  ((and (eq cs 2) (>= c0 65) (<= c0 90)) (+ c0 32))
                                  (t c0)))
        (%word-aset escs 0 nil)
        (let* ((cap (%prim-array-length codes))
               (i (%rd-take-plain vec from end syn mac codes escs 1 cap cs))
               (n (+ 1 (- i from))))
          (when (and (< i end) (< n cap))
            (let ((c (%prim-aref vec i)))
              (when (< c 128)
                (let* ((m (%word-aref mac c))
                       (ws (and (eq (%word-aref syn c) :whitespace) (not (consp m)))))
                  (when (or ws (and (consp m) (not (cdr m))))
                    (let ((to (if (and ws (not *reader-preserve-ws*)) (+ i 1) i)))   ; as (UNREAD CH) there
                      (if bc
                          (progn (set-car bc to) (set-car pc (+ (car pc) (- to from))))
                          (set-car pc to)))
                    (%word-aset tb 3 nil)
                    (%word-aset tb 4 nil)
                    n))))))))))

(defun %rd-read-token (stream first-char rt tb)
  "Read the token that begins with FIRST-CHAR into TB; return its length, with
   TB's ANY-ESCAPE set when any character of it was escaped.

   CLHS 2.2: a single escape (\\) takes the next character literally; a
   multiple escape (|) does so until the next one, and EOF inside it is
   END-OF-FILE.  Unescaped, whitespace ends the token -- unread only when
   whitespace is being preserved (step 9) -- and so does a terminating macro
   character, which is unread.  The readtable's syntax and macro vectors are
   fetched once per token, and each character classified with one look into
   each: the tests and the order of %RT-WS-P, %TERMINATING-MACRO-P and
   %SYNTAX-TYPE.

   Characters are taken from the stream's own state where %RD-CHAR's fast
   paths would: a string-input stream with nothing unread (MODE 1: its string
   and position), or a file stream's buffered ASCII bytes (MODE 9: its buffer,
   position and count).  The positions live in locals and are written back
   (SYNC) before anything else can look at the stream -- %RD-CHAR, an error,
   the return.  A character outside the fast path (end of the string or the
   buffer, a non-ASCII byte) hands the rest of the token to %RD-CHAR (MODE 0).
   Unreading the terminating character there is stepping back one."
  (let* ((syn (%rt-syntax rt)) (mac (%rt-macros rt))
         (codes (%word-aref tb 0)) (escs (%word-aref tb 1)) (cap (%prim-array-length codes)) (n 0)
         (anyesc nil) (inesc nil) (wide nil)
         ;; the readtable case applied as an unescaped character is stored: 1
         ;; up, 2 down, 0 none (:PRESERVE, and :INVERT, which needs the whole
         ;; token and is %RD-TOK-CASE's)
         (cs (let ((rc (readtable-case rt))) (cond ((eq rc :upcase) 1) ((eq rc :downcase) 2) (t 0))))
         (mode 0)
         ;; MODE 1: STR, POS (local), SLEN; PC is the stream's (pos . unread) cell
         ;; MODE 9: BUF, BPOS (local), BLEN, K characters taken; PC (pos ...), BC (bpos blen ...)
         (str nil) (pos 0) (slen 0) (pc nil)
         (buf nil) (bpos 0) (blen 0) (k 0) (bc nil))
    (when (and stream (not (eq stream t)) (%native-stream-p stream))
      (let ((ty (%stream-type stream)))
        (cond
          ((eql ty 1)
           (let ((d (%stream-data stream)))
             (when (null (cdr (cdr d)))
               (setq str (car d) pc (cdr d) pos (car pc) slen (%prim-array-length str) mode 1))))
          ((eql ty 9)
           ;; data: (fd dir pos buf bpos blen ...)
           (let ((d (%stream-data stream)))
             (when (>= (car d) 0)
               (setq pc (cddr d) bc (cddr pc)
                     buf (car (cdr pc)) bpos (car bc) blen (car (cdr bc)) mode 9)))))))
    (macrolet ((put (code esc)
                 `(let ((c ,code) (e ,esc))
                    (when (>= n cap)
                      (%rd-tok-grow tb n)
                      (setq codes (%word-aref tb 0) escs (%word-aref tb 1) cap (%prim-array-length codes)))
                    (when (>= c 256) (setq wide t))
                    (unless (or e (eql cs 0))
                      (setq c (cond ((>= c 128) (if (eql cs 1) (%code-upcase c) (%code-downcase c)))
                                    ((eql cs 1) (if (and (>= c 97) (<= c 122)) (- c 32) c))
                                    (t (if (and (>= c 65) (<= c 90)) (+ c 32) c)))))
                    (%word-aset codes n c)
                    (%word-aset escs n e)
                    (setq n (+ n 1))))
               (sync ()
                 '(cond ((eql mode 1) (set-car pc pos))
                        ((eql mode 9)
                         (set-car bc bpos)
                         (set-car pc (+ (car pc) k))
                         (setq k 0))))
               (slow ()
                 ;; leave the fast path for the rest of the token
                 '(progn (sync) (setq mode 0) (%rd-char stream nil nil)))
               (next ()
                 '(cond
                    ((eql mode 1)
                     (if (< pos slen)
                         (let ((c (code-char (%prim-aref str pos)))) (setq pos (+ pos 1)) c)
                         (slow)))
                    ((eql mode 9)
                     (if (< bpos blen)
                         (let ((b (%prim-aref buf bpos)))
                           (if (< b #x80)
                               (progn (setq bpos (+ bpos 1) k (+ k 1)) (code-char b))
                               (slow)))
                         (slow)))
                    (t (%rd-char stream nil nil))))
               (next-or-eof ()
                 ;; the character an escape takes: end of file is an error
                 '(or (next) (progn (sync) (%rd-char stream t nil))))
               (unread (ch)
                 `(cond ((eql mode 1) (setq pos (- pos 1)))
                        ((eql mode 9) (setq bpos (- bpos 1) k (- k 1)))
                        (t (%rd-unread ,ch stream))))
               (done ()
                 '(progn (sync) (%word-aset tb 3 anyesc) (%word-aset tb 4 wide) (return n))))
      (let ((sy (%syntax-type first-char rt)))
        (cond ((eq sy :single-escape)
               (put (char-code (next-or-eof)) t)
               (setq anyesc t))
              ((eq sy :multiple-escape)
               (setq inesc t anyesc t))
              (t
               (%token-check-invalid first-char stream)
               (put (char-code first-char) nil))))
      (loop
        (let ((ch (next)))
          (when (null ch)
            (when inesc
              (sync)
              (%reader-eof stream "end of file inside | ... |"))
            (done))
          (let* ((code (char-code ch))
                 (sy (if (< code 128) (%word-aref syn code) nil)))
            (if inesc
                ;; inside |...| only a multiple escape closes it; a single
                ;; escape takes the next character; anything else is itself
                (cond ((eq sy :multiple-escape) (setq inesc nil))
                      ((eq sy :single-escape) (put (char-code (next-or-eof)) t))
                      (t (put code t)))
                (let ((m (if (< code 128) (%word-aref mac code) nil)))
                  (cond
                    ;; a plain constituent: nearly every character of a token
                    ((and (null sy) (null m)) (put code nil))
                    ((and (eq sy :whitespace) (not (consp m)))
                     (when *reader-preserve-ws* (unread ch))
                     (done))
                    ((and (consp m) (not (cdr m)))
                     (unread ch)
                     (done))
                    ((eq sy :single-escape)
                     (put (char-code (next-or-eof)) t)
                     (setq anyesc t))
                    ((eq sy :multiple-escape)
                     (setq inesc t anyesc t))
                    (t (put code nil)))))))))))

(defun %rd-tok-case-map (codes escs n up)
  "Upcase (UP) or downcase TB's first N unescaped codes, in place."
  (let ((i 0))
    (loop (when (>= i n) (return nil))
          (unless (%word-aref escs i)
            (let ((c (%word-aref codes i)))
              (cond ((>= c 128)
                     (%word-aset codes i (if up (%code-upcase c) (%code-downcase c))))
                    (up (when (and (>= c 97) (<= c 122)) (%word-aset codes i (- c 32))))
                    (t (when (and (>= c 65) (<= c 90)) (%word-aset codes i (+ c 32)))))))
          (setq i (+ i 1)))))

(defun %rd-tok-case (tb n rt)
  "Apply RT's readtable case to the first N codes of TB, escaped ones excepted
   (CLHS 23.1.2), where %RD-READ-TOKEN has not: :UPCASE and :DOWNCASE it
   applies as it stores each character, and :INVERT -- which inverts only when
   every unescaped letter has the same case -- needs the whole token first."
  (let ((rc (readtable-case rt)) (codes (%word-aref tb 0)) (escs (%word-aref tb 1)))
    (cond
      ((eq rc :invert)
       (let ((up nil) (lo nil) (i 0))
         (loop (when (>= i n) (return nil))
               (unless (%word-aref escs i)
                 (let ((c (%word-aref codes i)))
                   (when (%code-upper-p c) (setq up t))
                   (when (%code-lower-p c) (setq lo t))))
               (setq i (+ i 1)))
         (cond ((and up (not lo)) (%rd-tok-case-map codes escs n nil))
               ((and lo (not up)) (%rd-tok-case-map codes escs n t)))))
      (t nil))))

(defun %rd-tok-list (tb start end)
  "TB's codes START..END as a fresh list, for the number parsers."
  (let ((codes (%word-aref tb 0)) (acc nil) (i (- end 1)))
    (loop (when (< i start) (return acc))
          (setq acc (cons (%word-aref codes i) acc))
          (setq i (- i 1)))))

(defun %rd-tok-narrow-p (codes start end)
  "Every code START..END is below 256."
  (let ((i start))
    (loop (when (>= i end) (return t))
          (unless (< (%word-aref codes i) 256) (return nil))
          (setq i (+ i 1)))))

(defun %rd-tok-fill (s codes start len)
  "Store CODES START..START+LEN into string S from 0, with S's kind's own store
   (as %CODES-TO-WIDE-STRING: ASET dispatched on the array per character)."
  (let ((i 0))
    (cond ((%prim-base-string-p s)
           (loop (when (>= i len) (return s))
                 (let ((c (%word-aref codes (+ start i))))
                   (if (< c 256) (%u8-set s i c) (%base-string-set s i c)))    ; its refusal
                 (setq i (+ i 1))))
          ((%prim-string32-p s)
           (loop (when (>= i len) (return s))
                 (%c32-set s i (%word-aref codes (+ start i)))
                 (setq i (+ i 1))))
          ((= (obj-subtag s) #x13)
           (loop (when (>= i len) (return s))
                 (%u8-set s i (%word-aref codes (+ start i)))
                 (setq i (+ i 1))))
          (t
           (loop (when (>= i len) (return s))
                 (%word-aset s i (%word-aref codes (+ start i)))
                 (setq i (+ i 1)))))))

(defun %rd-tok-new-string (len narrow)
  "A string of LEN characters: narrow when NARROW and the build has narrow
   strings, else the build's string, which holds any code."
  (if (and narrow (%narrow-strings-p)) (%make-base-string len) (%make-string-array len)))

(defun %rd-tok-string (tb start end)
  "A fresh string of TB's codes START..END: narrow when the build has narrow
   strings and every code fits, as %CODES-TO-STRING makes it."
  (let* ((codes (%word-aref tb 0)) (len (- end start))
         (s (%rd-tok-new-string len (or (not (%word-aref tb 4)) (%rd-tok-narrow-p codes start end)))))
    (%rd-tok-fill s codes start len)))

(defun %rd-tok-span-is (tb start end str)
  "TB's codes START..END spell STR."
  (let ((codes (%word-aref tb 0)) (len (length str)))
    (and (= (- end start) len)
         (let ((i 0))
           (loop (when (>= i len) (return t))
                 (unless (= (%word-aref codes (+ start i)) (char-code (char str i))) (return nil))
                 (setq i (+ i 1)))))))

(defun %rd-symtab-get (table name hash)
  "TABLE's symbol for NAME, whose %STRING-HASH is HASH, and T, or NIL and NIL:
   %SYMTAB-FIND without consing an entry to answer with."
  (cond ((null table) (values nil nil))
        ((hash-table-p table) (%gethash-string-h name table hash))
        (t (let ((cur table))
             (loop (when (null cur) (return (values nil nil)))
                   (when (string= (car (car cur)) name)
                     (return (values (cdr (car cur)) t)))
                   (setq cur (cdr cur)))))))

(defun %rd-find-symbol (pkg name)
  "The symbol NAME, a plain string, names in package PKG, and T -- external,
   internal, then a used package's external, INTERN's order -- or NIL and NIL.
   The answer kept in *%SYM-CACHE*, else the search's."
  (let* ((hash (%string-hash name)) (v *%sym-cache*)
         (e (if v (aref v (logand hash 2047)) nil)))
    (if (and e (eq (car e) pkg)
             (let ((k (car (cdr e))))
               (if (and (%prim-base-string-p name) (%prim-base-string-p k))
                   (and (eq (%prim-array-length k) (%prim-array-length name)) (%base-string= k name))
                   (string= k name))))
        (values (cdr (cdr e)) t)
        (%rd-find-symbol-1 pkg name hash))))

(defun %rd-find-symbol-1 (pkg name hash)
  (let ((epoch *%sym-cache-epoch*))
    (multiple-value-bind (s found) (%rd-search-symbol pkg name hash)
      ;; a symbol that carries its name, which no one changes; MAIN only: a
      ;; worker's conses are its own
      (when (and found (%cl-sym-p s) (modus-int::%mvm-on-main-thread-p))
        (let ((k (%cl-sym-name s)) (i (logand hash 2047)))
          (when (and (stringp k) (string= k name))
            (let ((v (or *%sym-cache* (setq *%sym-cache* (make-array 2048 :initial-element nil)))))
              (aset v i (cons pkg (cons k s)))
              (unless (eq epoch *%sym-cache-epoch*) (aset v i nil))))))
      (values s found))))

(defun %rd-search-symbol (pkg name hash)
  "The symbol NAME names in package PKG, and T -- external, internal, then a
   used package's external, INTERN's order -- or NIL and NIL."
  (let ((data (%pkg-data pkg)))
    (multiple-value-bind (s p) (%rd-symtab-get (aref data 3) name hash)
      (if p
          (values s t)
          (multiple-value-bind (s2 p2) (%rd-symtab-get (aref data 2) name hash)
            (if p2
                (values s2 t)
                (let ((use (%pkg-use-list pkg)))
                  (loop (when (null use) (return (values nil nil)))
                        (multiple-value-bind (s3 p3)
                            (%rd-symtab-get (aref (%pkg-data (car use)) 3) name hash)
                          (when p3 (return (values s3 t))))
                        (setq use (cdr use))))))))))

(defun %rd-scratch (tb len)
  "TB's reusable string of length LEN, of the kind %RD-TOK-STRING makes for a
   name of codes below 256."
  (let ((v (%word-aref tb 2)))
    (when (null v)
      (setq v (make-array 65 :initial-element nil))
      (%word-aset tb 2 v))
    (or (%word-aref v len)
        (let ((s (%rd-tok-new-string len t))) (%word-aset v len s) s))))

(defun %rd-intern (tb start end pkg)
  "INTERN TB's codes START..END in PKG.  A name of up to 64 codes below 256 is
   first looked up in TB's scratch string of its length, which no table keeps:
   only a symbol INTERN has to create costs a name string.  (Narrow and wide
   strings of the same characters hash and compare alike, so the scratch's
   kind need not be the table key's.)"
  (let ((len (- end start)) (codes (%word-aref tb 0)))
    (if (and (<= len 64) (%pkg-p pkg)
             (or (not (%word-aref tb 4)) (%rd-tok-narrow-p codes start end)))
        (let ((scr (%rd-tok-fill (%rd-scratch tb len) codes start len)))
          (multiple-value-bind (s found) (%rd-find-symbol pkg scr)
            (if found s (values (intern (%rd-tok-string tb start end) pkg)))))
        (values (intern (%rd-tok-string tb start end) pkg)))))

(defun %rd-tok-symbol (tb n stream)
  "The symbol TB's first N codes name, package qualifier and all.  Colons that
   were escaped are constituents, not package markers."
  (let ((codes (%word-aref tb 0)) (escs (%word-aref tb 1)) (anyesc (%word-aref tb 3)) (colon nil) (i 0))
    (loop (when (>= i n) (return nil))
          (when (and (= (%word-aref codes i) 58) (not (%word-aref escs i)))
            (setq colon i)
            (return nil))
          (setq i (+ i 1)))
    (cond
      ((null colon)
       ;; NIL and T only when nothing was escaped: `\T' is a symbol named "T"
       ;; in *PACKAGE*, not the boolean.  Case-sensitive, after the readtable
       ;; case: under :PRESERVE "t" names |t| (READ-SYMBOL.16-18).
       (cond ((and (not anyesc) (= n 3) (= (%word-aref codes 0) 78)
                   (= (%word-aref codes 1) 73) (= (%word-aref codes 2) 76))
              nil)
             ((and (not anyesc) (= n 1) (= (%word-aref codes 0) 84)) t)
             (t (%rd-intern tb 0 n *package*))))
      ;; a leading colon: a keyword
      ((= colon 0) (%rd-intern tb 1 n (%keyword-package)))
      (t
       (let ((pkg-name (%rd-tok-string tb 0 colon)) (start (+ colon 1)))
         (when (and (< start n) (= (%word-aref codes start) 58))
           (setq start (+ start 1)))
         (let ((pkg (find-package pkg-name)))
           (cond
             ((null pkg)
              ;; CLHS 2.3.2 / 2.4.8.17: under *READ-SUPPRESS* an unknown
              ;; package must not signal (#+clisp (system::x ...)).
              ;; *READER-MISSING-PACKAGE-LENIENT*: the self-host's collapsed
              ;; image interns the bare name in *PACKAGE*.
              (cond (*read-suppress* nil)
                    (*reader-missing-package-lenient* (%rd-intern tb start n *package*))
                    (t (%reader-error "package not found" stream))))
             ;; COMMON-LISP:T and CL:NIL are the constants, as unqualified
             ((and (eq pkg (find-package "COMMON-LISP")) (%rd-tok-span-is tb start n "T")) t)
             ((and (eq pkg (find-package "COMMON-LISP")) (%rd-tok-span-is tb start n "NIL")) nil)
             ;; pkg:sym and pkg::sym both intern (the single colon is not yet
             ;; held to external symbols)
             (t (%rd-intern tb start n pkg)))))))))

(defun %rd-tok-interpret (tb n stream rt)
  "What the token in TB's first N codes reads as: a number, or a symbol.
   CLHS 2.3.3: unescaped dots alone are reserved.  In a base up to ten an
   integer, a float and a ratio all begin with a digit, a sign or a dot, so a
   token that begins otherwise is a symbol without being parsed; above ten a
   letter can be a digit and every unescaped token is tried."
  (%rd-tok-case tb n rt)
  (let ((codes (%word-aref tb 0)) (anyesc (%word-aref tb 3)))
    (when (and (not anyesc) (> n 0))
      (let ((i 0))
        (loop (when (>= i n)
                (%reader-error "token consisting only of dots is reserved" stream))
              (unless (= (%word-aref codes i) 46) (return nil))
              (setq i (+ i 1)))))
    (if (and (not anyesc) (> n 0)
             (or (> *read-base* 10)
                 (let ((c (%word-aref codes 0)))
                   (or (and (>= c 48) (<= c 57)) (= c 43) (= c 45) (= c 46)))))
        (let* ((lst (%rd-tok-list tb 0 n))
               (num (%try-parse-integer lst *read-base*)))
          (if num
              (car num)
              (let ((flt (%try-parse-float lst)))
                (if flt
                    flt
                    (let ((ratio (%try-parse-ratio lst stream)))
                      (if ratio ratio (%rd-tok-symbol tb n stream)))))))
        (%rd-tok-symbol tb n stream))))

(defun %read-token-from (stream first-char rt has-escape)
  "Read and interpret a token starting with FIRST-CHAR.  (HAS-ESCAPE is the
   caller's view of FIRST-CHAR's syntax; the token reader sees it itself.)"
  (declare (ignore has-escape))
  (let* ((tb (%rd-tok))
         (n (or (%rd-quick-token stream first-char rt tb)
                (%rd-read-token stream first-char rt tb))))
    (%rd-tok-done tb (if *read-suppress*
                         nil
                         (%rd-tok-interpret tb n stream rt)))))

(defun %rd-char (stream eof-error-p eof-value)
  "READ-CHAR for the reader's own use, every character it reads.  The two streams it reads
   nearly everything from take one call: a file stream (type 9) with an ASCII byte in its
   buffer, a string-input stream (type 1) with no character unread -- the same cells
   %FS-READ-BYTE-CODE and %READ-CHAR-FROM-STREAM move, each walked once.  Anything else
   (a refill, a non-ASCII byte, an unread character, end of file, any other stream) is
   %READ-CHAR-FROM-STREAM's, as before.  The public READ-CHAR went READ-CHAR ->
   %RESOLVE-INPUT-STREAM -> %READ-CHAR-FROM-STREAM -> %FS-READ-CHAR -> %FS-READ-BYTE-CODE,
   each accessor re-walking the stream's state list: a quarter of READ's time.
   Only for Modus's own streams: a Gray stream is a CLOS instance, STREAMP but no list to take
   a type from (READ on micros's REPL input stream signalled \"not of type LIST\"), and goes to
   the public READ-CHAR, which calls its STREAM-READ-CHAR."
  (if (and stream (not (eq stream t)) (%native-stream-p stream))
      (let ((ty (%stream-type stream)))
        (cond
          ((eql ty 9)
           ;; data: (fd dir pos buf bpos blen ...)
           (let* ((d (%stream-data stream)) (pc (cddr d)) (bc (cddr pc)) (bpos (car bc)))
             (if (and (>= (car d) 0) (< bpos (car (cdr bc))))
                 (let ((b (%prim-aref (car (cdr pc)) bpos)))
                   (if (< b #x80)
                       (progn (set-car bc (+ bpos 1))
                              (set-car pc (+ (car pc) 1))
                              (code-char b))
                       (%read-char-from-stream stream eof-error-p eof-value)))
                 (%read-char-from-stream stream eof-error-p eof-value))))
          ((eql ty 1)
           ;; data: (string pos . unread)
           (let* ((d (%stream-data stream)) (str (car d)) (pc (cdr d)) (pos (car pc)))
             ;; a string stream holds a plain string (%SIS-NORMALIZE-STRING)
             (if (and (null (cdr pc)) (< pos (%prim-array-length str)))
                 (progn (set-car pc (+ pos 1))
                        (code-char (%prim-aref str pos)))
                 (%read-char-from-stream stream eof-error-p eof-value))))
          (t (%read-char-from-stream (%resolve-input-stream stream) eof-error-p eof-value))))
      (read-char stream eof-error-p eof-value t)))

(defun %rd-unread (ch stream)
  "UNREAD-CHAR for the reader's own use: CH, just read from STREAM by %RD-CHAR, put back.
   A file stream whose buffer still holds CH's byte just before its position, or a string
   stream whose string holds CH there, steps back one -- the inverse of %RD-CHAR's fast
   paths.  Anything else is the public UNREAD-CHAR's."
  (when (and stream (not (eq stream t)) (%native-stream-p stream))
    (let ((ty (%stream-type stream)) (code (char-code ch)))
      (cond
        ((and (eql ty 9) (< code #x80))
         (let* ((d (%stream-data stream)) (pc (cddr d)) (bc (cddr pc)) (bpos (car bc)))
           (when (and (> bpos 0) (eql (%prim-aref (car (cdr pc)) (- bpos 1)) code))
             (set-car bc (- bpos 1))
             (set-car pc (- (car pc) 1))
             (return-from %rd-unread nil))))
        ((eql ty 1)
         (let* ((d (%stream-data stream)) (str (car d)) (pc (cdr d)) (pos (car pc)))
           (when (and (null (cdr pc)) (> pos 0) (<= pos (length str))
                      (eql (%prim-aref str (- pos 1)) code))
             (set-car pc (- pos 1))
             (return-from %rd-unread nil)))))))
  (unread-char ch stream))

;;; --- Token interpretation ---

(defun %codes-to-string (codes)
  "Convert a list of char codes to a string -- NARROW (a byte per character,
   subtag #x13) when the build has them and every code fits, which is nearly
   every literal and symbol name; the reader's strings are literals and token
   names, which CL leaves immutable."
  (if (and (%narrow-strings-p) (%codes-narrow-p codes))
      (let ((s (%make-base-string (list-length codes))) (i 0) (cur codes))
        (loop
          (when (null cur) (return s))
          (%u8-set s i (car cur))
          (setq i (+ i 1))
          (setq cur (cdr cur))))
      (%codes-to-wide-string codes)))

(defun %codes-narrow-p (codes)
  (let ((cur codes))
    (loop
      (when (null cur) (return t))
      (let ((c (car cur)))
        (unless (and (fixnump c) (>= c 0) (< c 256)) (return nil)))
      (setq cur (cdr cur)))))

(defun %codes-to-wide-string (codes)
  "A wide string (a word per character) of CODES."
  (let ((len (list-length codes)))
    (let ((s (%make-string-array len))
          (i 0)
          (cur codes))
      ;; the kind's own store, chosen once, as MAKE-STRING (ASET dispatched on
      ;; the array per character: 5% of READ)
      (cond ((%prim-string32-p s)
             (loop (when (null cur) (return s))
               (%c32-set s i (car cur))
               (setq i (+ i 1) cur (cdr cur))))
            ((%prim-base-string-p s)
             (loop (when (null cur) (return s))
               (%base-string-set s i (car cur))
               (setq i (+ i 1) cur (cdr cur))))
            (t
             (loop (when (null cur) (return s))
               (%word-aset s i (car cur))
               (setq i (+ i 1) cur (cdr cur))))))))

(defun %try-parse-integer (codes base)
  "Try to parse char codes as an integer in BASE. Returns (value . t) or nil."
  (if (null codes) nil
      ;; A token ending in "." is decimal whatever BASE is (CLHS 2.3.1.1), so it is
      ;; decided before the digits are checked against BASE -- checked after, "8." in
      ;; base 8 stopped at the 8, never reached the dot, and fell through to a float.
      (if (and (/= base 10) (= (car (last codes)) 46))
          (%try-parse-integer (%codes-drop-last codes) 10)
      (let ((sign 1) (cur codes) (n 0) (got-digit nil))
        ;; Check sign
        (when (= (car cur) 43) (setq cur (cdr cur)))    ; +
        (when (and cur (= (car codes) 45))               ; -
          (setq sign -1) (setq cur (cdr cur)))
        (when (null cur) (return-from %try-parse-integer nil))
        ;; Parse digits
        (loop
          (when (null cur)
            (if got-digit
                (return-from %try-parse-integer
                  (cons (if (bignump n)
                            (if (= sign -1) (bignum-sub 0 n) n)
                            (* sign n))
                        t))
                (return-from %try-parse-integer nil)))
          (let ((code (car cur)))
            (let ((digit (%code-digit-weight code 36)))   ; any decimal digit, as SBCL
              (if (and digit (< digit base))
                  (progn
                    ;; Lazy bignum promote: while n stays small, use fast
                    ;; inline (+ (* n base) digit).  Once n exceeds the
                    ;; safe fixnum*base threshold OR is already a bignum,
                    ;; route through bignum-mul / bignum-add so large
                    ;; literals (e.g. 100000000000000000000) parse to a
                    ;; real bignum instead of silently overflowing :mul.
                    (cond
                      ((or (bignump n) (>= n +fixnum-read-guard+))   ; 2^61 / 20 (safe for base ≤ 20)
                       (setq n (bignum-add (bignum-mul n base) digit)))
                      (t
                       (setq n (+ (* n base) digit))))
                    (setq got-digit t) (setq cur (cdr cur)))
                  ;; Check for trailing dot (integer token like "123.").
                  ;; CLHS 2.3.1: a token of digits with a single trailing dot
                  ;; is ALWAYS decimal regardless of *read-base*.  Re-parse the
                  ;; digits (without the dot) in base 10.  If any digit is not
                  ;; a valid decimal digit (e.g. "1F."), this returns NIL and
                  ;; the token falls through to be read as a symbol.
                  (if (and (= code 46) (null (cdr cur)) got-digit)
                      (return-from %try-parse-integer
                        (%try-parse-integer (%codes-drop-last codes) 10))
                      (return-from %try-parse-integer nil))))))))))

(defun %codes-drop-last (codes)
  "Return a fresh list of CODES with its final element removed.
   Used by %try-parse-integer to strip a trailing decimal dot."
  (let ((acc nil) (cur codes))
    (loop
      (when (or (null cur) (null (cdr cur)))
        (return (nreverse acc)))
      (setq acc (cons (car cur) acc))
      (setq cur (cdr cur)))))

;;; The name `%make-float` is intercepted by Modus's compiler as a
;;; primop that allocates a 1-slot uninitialized float object (see
;;; compile-make-float in compiler.lisp ~line 9640).  The 6-arg defun
;;; below NEVER ran from compiled callers — the parser's call site
;;; emitted the alloc primop with no init, returning a 1-slot float
;;; that displayed as 0.0.  Every runtime-EVAL literal float read as
;;; 0.0 with %ieee-float-p = NIL, so generic-add fell to the fixnum
;;; path and produced garbage bit-pattern arithmetic.
;;;
;;; Rename the constructor to `%build-float-from-parts` so the
;;; compiler emits a normal call instead of the primop shortcut.

(defun %float-marker-class (code)
  "Map an exponent-marker char CODE to the float type class it denotes
   (numeric tower N1).  short-float==single-float, long-float==double-float."
  (cond ((or (= code 83) (= code 115)) :single)   ; s S (short)
        ((or (= code 70) (= code 102)) :single)   ; f F
        ((or (= code 68) (= code 100)) :double)   ; d D
        ((or (= code 76) (= code 108)) :double)   ; l L (long)
        (t :default)))                            ; e E — use *read-default-float-format*

(defun %resolve-float-type (marker)
  "Resolve a float MARKER class (:single / :double / :default) to the CL
   float type symbol, consulting *read-default-float-format* for :default."
  (cond ((eq marker :single) 'single-float)
        ((eq marker :double) 'double-float)
        (t (let* ((d  *read-default-float-format*)
                  ;; Compare by NAME: user code may bind the default to a
                  ;; CL-TEST/CL symbol that isn't EQ to this file's literal.
                  (dn (if (symbolp d) (symbol-name d) "SINGLE-FLOAT")))
             (cond ((string= dn "DOUBLE-FLOAT") 'double-float)
                   ((string= dn "LONG-FLOAT")   'double-float)
                   ;; nil / single-float / short-float / anything else → single
                   (t 'single-float))))))

(defun %pow2-scale (x p)
  "X * 2^P by repeated exact doubling/halving.  A power-of-two step is exact
   at every magnitude down to 2^-1074, and there is no EXPT on a float base,
   which overflows for the 1.79d308 boundary literal."
  (loop (when (<= p 0) (return)) (setq x (* x 2.0d0)) (setq p (- p 1)))
  (loop (when (>= p 0) (return)) (setq x (* x 0.5d0)) (setq p (+ p 1)))
  x)

(defun %exact-ratio-to-double (n d)
  "The double nearest N/D (N >= 0, D > 0 integers), round-half-even, with
   denormals.  Integer arithmetic only until the final exact scaling, so the
   result is bit-identical to a host that reads the same literal (DDC needs
   the reader's float thunks to match SBCL's bits)."
  (if (zerop n) 0.0d0
      (let* ((bl (- (integer-length n) (integer-length d)))
             (k (- 54 bl)) (q 0) (r 0))
        (loop
          (let ((nn (if (>= k 0) (* n (expt 2 k)) n))
                (dd (if (>= k 0) d (* d (expt 2 (- k))))))
            (multiple-value-bind (qq rr) (floor nn dd) (setq q qq) (setq r rr)))
          (cond ((< q (expt 2 54)) (setq k (+ k 1)))
                ((>= q (expt 2 55)) (setq k (- k 1)))
                (t (return))))
        ;; q in [2^54, 2^55): value = q * 2^-k, leading-bit exponent e = 54-k.
        (let* ((e (- 54 k))
               (shift (if (< e -1022) (- -1022 e) 0))
               (drop (+ 2 shift))
               (pw (expt 2 drop))
               (m (floor q pw))
               (rem (- q (* m pw)))
               (half (expt 2 (- drop 1))))
          (when (or (> rem half) (and (= rem half) (or (not (zerop r)) (oddp m))))
            (setq m (+ m 1)))
          (if (> e 1023)
              (error "float literal out of range")
              (%pow2-scale (%bignum-to-float m) (- drop k)))))))

(defun %build-float-from-parts (sign int-part frac-part frac-div exp-sign exp-part &rest type-arg)
  "Create a real IEEE-bit boxed float from parsed components.
   value = sign * (int-part + frac-part/frac-div) * 10^(exp-sign*exp-part)
   TYPE-ARG optionally carries the declared float type ('single-float
   default per CLHS, or 'double-float).  Built via SSE2 %float-from-int +
   %float-div as a #x60 double payload; single results are rounded to
   24-bit and retagged #x61 via %round-to-single (numeric tower N1)."
  (let ((mantissa (+ (* int-part frac-div) frac-part))
        (divisor frac-div)
        (exp-val (* exp-sign exp-part)))
    ;; Apply decimal exponent: positive → multiply mantissa, negative → multiply divisor.
    (let ((i 0))
      (loop
        (when (>= i exp-val) (return nil))
        (setq mantissa (* mantissa 10))
        (setq i (+ i 1))))
    (let ((i 0))
      (loop
        (when (>= i (- 0 exp-val)) (return nil))
        (setq divisor (* divisor 10))
        (setq i (+ i 1))))
    ;; Convert num/den → IEEE via SSE2 (a #x60 double payload).
    (let* (;; Correctly rounded from the exact integer ratio.  The former
           ;; %bignum-to-float / %float-div tail rounded TWICE (each operand,
           ;; then the quotient) and folded bignum limbs in float domain, so
           ;; 1.7976931348623157d308 read as +inf and 0.1d0 could be one ulp
           ;; off SBCL — 14 float-constant init thunks differed between the
           ;; host build and the in-image self-compile (test/run-uefi-ddc.sh).
           (mag (%exact-ratio-to-double mantissa divisor))
           (raw (if (< sign 0) (* -1.0d0 mag) mag))
           (type (if type-arg (car type-arg) 'single-float)))
      ;; Single (the CLHS default) rounds to 24-bit + retags #x61; double
      ;; keeps the full #x60 payload.
      (if (eq type 'double-float)
          raw
          (%round-to-single raw)))))

(defun %try-parse-float (codes)
  "Try to parse char codes as a float. Returns float or nil.
   For MVM, we parse but return an integer approximation.

   CL float literals: either a decimal point or an exponent marker
   with at least one digit IN THE INT PART before the marker (so
   `1s2' is a float, `s1' is the symbol S1).  The pre-scan tracks
   whether the exponent marker was preceded by a digit; if not, the
   token is not a float."
  ;; Simple float detection: contains . or exponent marker (e, s, f, d, l)
  ;; but not just a dot
  (let ((has-dot nil) (has-exp nil) (len 0) (saw-pre-exp-digit nil)
        (saw-digit-yet nil))
    (let ((cur codes))
      ;; Skip leading sign for the pre-scan.
      (when (and cur (or (= (car cur) 45) (= (car cur) 43)))
        (setq cur (cdr cur)))
      (loop
        (when (null cur) (return nil))
        (let ((code (car cur)))
          (when (= code 46) (setq has-dot t))
          (when (and (>= code 48) (<= code 57))
            (setq saw-digit-yet t))
          (when (or (= code 69) (= code 101)  ; E e
                    (= code 83) (= code 115)  ; S s
                    (= code 70) (= code 102)  ; F f
                    (= code 68) (= code 100)  ; D d
                    (= code 76) (= code 108)) ; L l
            (setq has-exp t)
            ;; Did we see a digit before this marker?  Without one
            ;; the token isn't a CL float literal.
            (setq saw-pre-exp-digit (or saw-pre-exp-digit saw-digit-yet)))
          (setq len (+ len 1)))
        (setq cur (cdr cur))))
    (when (and (not has-dot) (not has-exp)) (return-from %try-parse-float nil))
    (when (and (= len 1) has-dot) (return-from %try-parse-float nil))
    ;; Exponent without a preceding int digit isn't a float (CL §2.3.2.2).
    (when (and has-exp (not has-dot) (not saw-pre-exp-digit))
      (return-from %try-parse-float nil))
    ;; Parse the float: integer-part.fraction-part[exponent]
    (let ((sign 1) (cur codes) (int-part 0) (frac-part 0) (frac-div 1)
          (exp-sign 1) (exp-part 0) (in-frac nil) (in-exp nil) (got-digit nil)
          ;; Significant-digit cap (17): decimal digits beyond a double's
          ;; precision cannot affect the value, and UNCAPPED accumulation
          ;; pushed mantissa AND frac-div into bignum range together for
          ;; long literals ("1.0<1000 zeros>1", ANSI syntax-tokens
          ;; 25765/25766) — %bignum-to-float then gave inf/inf = NaN.
          ;; (The pre-2ee5273 cvtsi2sd-of-pointer bug ACCIDENTALLY passed
          ;; those tests: two consecutively-allocated bignums' pointers
          ;; divide to ~1.0.)  Excess INT digits count into int-extra
          ;; (added to the decimal exponent); excess FRAC digits drop.
          ;; Leading fractional zeros are scale, not significance — they
          ;; keep growing frac-div (deterministic inf -> underflow 0.0 is
          ;; correct for sub-denormal magnitudes).
          (sig-digits 0) (int-extra 0)
          (marker :default)    ; exponent-marker class (numeric tower N1)
          (got-exp-digit nil))
      ;; Sign
      (when (and cur (= (car cur) 45)) (setq sign -1) (setq cur (cdr cur)))
      (when (and cur (= (car cur) 43)) (setq cur (cdr cur)))
      (loop
        (when (null cur) (return nil))
        (let ((code (car cur)))
          (cond
            ((and (>= code 48) (<= code 57))
             (let ((d (- code 48)))
               (setq got-digit t)
               (when in-exp (setq got-exp-digit t))
               (cond
                 ;; Clamp the exponent digits: the value saturates to
                 ;; inf/0 long before 9999, and an unclamped exp-part
                 ;; drives the 10^n scaling loops into huge bignums.
                 (in-exp (when (< exp-part 9999)
                           (setq exp-part (+ (* exp-part 10) d))))
                 (in-frac
                  (cond ((< sig-digits 17)
                         (setq frac-part (+ (* frac-part 10) d))
                         (setq frac-div (* frac-div 10))
                         (when (or (> int-part 0) (> frac-part 0))
                           (setq sig-digits (+ sig-digits 1))))
                        (t nil)))   ; beyond double precision: drop
                 (t
                  (cond ((< sig-digits 17)
                         (setq int-part (+ (* int-part 10) d))
                         (when (> int-part 0)
                           (setq sig-digits (+ sig-digits 1))))
                        ;; extra integer digits are pure scale
                        (t (setq int-extra (+ int-extra 1))))))))
            ((= code 46)
             (if in-frac (return-from %try-parse-float nil)
                 (setq in-frac t)))
            ((or (= code 69) (= code 101) (= code 83) (= code 115)
                 (= code 70) (= code 102) (= code 68) (= code 100)
                 (= code 76) (= code 108))
             (if in-exp (return-from %try-parse-float nil))
             ;; An exponent marker needs a mantissa digit BEFORE it (CLHS 2.3.1.1):
             ;; `f26.6', `d1.5', `-f2.5' are symbols.  The pre-scan only caught
             ;; this for tokens without a dot, so the marker was taken as the
             ;; first character and the rest read as the exponent -- 0.0 -- and
             ;; scribe's (defun f26.6 ...) became a DEFUN of a float.
             (unless got-digit (return-from %try-parse-float nil))
             (setq in-exp t)
             (setq in-frac nil)
             (setq marker (%float-marker-class code))   ; record float type (numeric tower N1)
             ;; Check for exponent sign
             (when (cdr cur)
               (let ((next-code (cadr cur)))
                 (when (= next-code 45)
                   (setq exp-sign -1) (setq cur (cdr cur)))
                 (when (= next-code 43)
                   (setq cur (cdr cur))))))
            (t (return-from %try-parse-float nil))))
        (setq cur (cdr cur)))
      (unless got-digit (return-from %try-parse-float nil))
      ;; ...and digits AFTER it: `1e' and `1.5e' are symbols, not 1.0 and 1.5.
      (when (and in-exp (not got-exp-digit)) (return-from %try-parse-float nil))
      ;; Build a boxed float.  Use the rename'd builder — `%make-float'
      ;; is the compiler primop that allocates an uninitialized 1-slot
      ;; float, NOT a defun call.
      ;; Fold capped-integer-digit scale into the decimal exponent.
      (let ((eff-exp (+ (* exp-sign exp-part) int-extra)))
        (%build-float-from-parts sign int-part frac-part frac-div
                                 (if (< eff-exp 0) -1 1) (abs eff-exp)
                                 (%resolve-float-type marker))))))

(defun %tag-as-float (arr)
  "Tag an array as a float object (subtag #x60 = 96).
   Retained as a stub for any caller that imported the old reader path —
   the new %make-float returns a real #x60 IEEE object directly so this
   is effectively dead code."
  arr)

(defun %try-parse-ratio (codes &optional stream)
  "Try to parse char codes as a ratio N/D. Returns value or nil."
  (let ((slash-pos nil) (i 0) (cur codes))
    (loop
      (when (null cur) (return nil))
      (when (= (car cur) 47)  ; /
        (when slash-pos (return-from %try-parse-ratio nil))  ; multiple slashes
        (setq slash-pos i))
      (setq i (+ i 1))
      (setq cur (cdr cur)))
    (unless slash-pos (return-from %try-parse-ratio nil))
    (when (= slash-pos 0) (return-from %try-parse-ratio nil))
    ;; Split at slash
    (let ((num-codes nil) (den-codes nil) (j 0) (cur codes))
      (loop
        (when (null cur) (return nil))
        (if (< j slash-pos)
            (setq num-codes (cons (car cur) num-codes))
            (when (> j slash-pos)
              (setq den-codes (cons (car cur) den-codes))))
        (setq j (+ j 1))
        (setq cur (cdr cur)))
      (setq num-codes (nreverse num-codes))
      (setq den-codes (nreverse den-codes))
      (let ((num (%try-parse-integer num-codes *read-base*))
            (den (%try-parse-integer den-codes *read-base*)))
        (cond
          ;; Well-formed ratio: build it via exact-divide.
          ((and num den (not (= (car den) 0)))
           (exact-divide (car num) (car den)))
          ;; Both halves parse as integers but denominator is zero —
          ;; CLHS 2.3.2.2 says this is a reader-error, not a symbol.
          ((and num den (= (car den) 0))
           (%reader-error "ratio with zero denominator" stream))
          ;; Otherwise: not a ratio.  Caller falls through to symbol.
          (t nil))))))

;;; --- List reader ---

(defun %read-list (stream rt recursive-p)
  "Read a list until closing paren."
  (let ((result nil) (tail nil) (dotted nil)
        ;; RT's vectors once: %RT-WS-P and %READ-CHECK-MACRO-RT fetched them through
        ;; READTABLEP for every character between elements
        (syn (%rt-syntax rt)) (mac (%rt-macros rt)))
   (macrolet ((ws-p (c) `(let ((code (char-code ,c)))
                           (if (< code 128)
                               (and (eq (aref syn code) :whitespace) (not (consp (aref mac code))))
                               (%whitespace-char-p ,c))))
              (semicolon-p (c) `(let ((code (char-code ,c)))
                                  (and (< code 128)
                                       (let ((e (aref mac code))) (and (consp e) (eq (car e) :semicolon)))))))
    (loop
      ;; Skip whitespace AND line comments.  Comments must be skipped HERE
      ;; (not delegated to %read-internal) so that a `;'-comment appearing
      ;; immediately before a consing dot — e.g. `(a b ;c\n . tail)' in uiop's
      ;; pathname-root/pathname-host-pathname — lands the loop directly on the
      ;; `.' and triggers the consing-dot branch below.  Without this the `;'
      ;; fell through to %read-internal, whose %read-skip-whitespace consumed
      ;; the comment AND the trailing whitespace, then tried to read the lone
      ;; `.' as a token and signalled a reader-error (dot context lost).
      (let ((ch nil))
        (loop
          (%rd-scan stream syn mac 0 0)
          (setq ch (%rd-char stream nil nil))
          (when (null ch) (%reader-eof stream "end of file reading list"))
          (cond
            ((ws-p ch) nil)               ; keep skipping
            ((semicolon-p ch)
             (%skip-line-comment stream))  ; skip comment, keep going
            (t (return nil))))
        ;; Check for close paren
        (when (eql ch #\))
          (if *read-suppress*
              (return nil)
              (return (if dotted (car result) result))))
        ;; Check for dot (consing dot)
        (when (eql ch #\.)
          ;; Peek at next char to disambiguate dot from symbol starting with dot
          (let ((next (%rd-char stream nil nil)))
            (cond
              ((null next) (%reader-eof stream "end of file after dot"))
              ((or (ws-p next) (eql next #\)) (%terminating-macro-p next rt))
               ;; It's the consing dot.  Under *read-suppress* the list
               ;; elements are NOT accumulated (result stays nil even
               ;; after reading items — see the (not *read-suppress*)
               ;; guards below), so the "dot at start of list" check must
               ;; be skipped while suppressing; otherwise a perfectly
               ;; legal dotted list inside a feature-suppressed form
               ;; (e.g. uiop/lisp-build's `#+clozure … (destructuring-bind
               ;; (fun . more) …)`) signals a spurious reader-error and
               ;; desyncs the stream.
               (when (and (null result) (not *read-suppress*))
                 (%reader-error "dot at start of list" stream))
               (%rd-unread next stream)
               (let ((cdr-val (%read-internal stream t nil t)))
                 ;; Skip to the closing paren.  Whitespace is not all that may
                 ;; come between: a ; or #| |# comment or a false #+ reads as
                 ;; nothing (CLHS 2.4.1), so read one item and go on if it is
                 ;; the no-value sentinel.  `(a . ,b ; why\n)' was a reader-error.
                 (let ((close-ch nil))
                   (loop
                     (setq close-ch (%rd-char stream nil nil))
                     (when (null close-ch) (%reader-eof stream "end of file after dotted pair"))
                     (cond ((ws-p close-ch) nil)
                           ((eql close-ch #\)) (return nil))
                           ((semicolon-p close-ch)
                            (%skip-line-comment stream))   ; as the element loop above
                           (t (%rd-unread close-ch stream)
                              (unless (eq (%read-internal stream t nil t) *rdr-no-value*)
                                (%reader-error "more than one object after dot" stream))))))
                 ;; Set cdr of last cons
                 (if tail (set-cdr tail cdr-val) (setq result (list cdr-val)))
                 (setq dotted t)
                 ;; Continue to read closing paren — already consumed above
                 (return (if (and (not tail) dotted) cdr-val
                             (progn (when tail (set-cdr tail cdr-val)) result)))))
              (t
               ;; Dot followed by constituent — it's part of a symbol/number.
               ;; ONE unread, and the dot handed over as the token's first
               ;; char: unreading both is two unreads in a row, which CLHS
               ;; does not allow and a string input stream here does not
               ;; honour, so (read-from-string "(a .5)") signalled
               ;; READER-ERROR -- every LOAD through the fasl cache, which
               ;; reads the file's text with READ-FROM-STRING, died on
               ;; ANSI typep.lsp's (&optional (prob .5)).
               (%rd-unread next stream)
               (let ((obj (%read-as-token ch stream rt)))
                 (when (and (not *read-suppress*)
                            (not (eq obj *rdr-no-value*)))
                   (let ((new-cons (list obj)))
                     (if tail (progn (set-cdr tail new-cons) (setq tail new-cons))
                         (progn (setq result new-cons) (setq tail new-cons))))))))))
        ;; Not close paren and not dot — unread and read an object.
        ;; *rdr-no-value* elements (trailing #+failed-form / #|comment|#
        ;; before the close paren) are dropped — see %read-internal.
        (when (not (eql ch #\.))
          ;; CH begins the next element: dispatch on it, as %READ-INTERNAL would
          ;; after skipping to it -- it used to be unread for %READ-INTERNAL to
          ;; fetch and classify again.  A no-value result (a comment, a false
          ;; #+) adds nothing either way, and this loop reads on by itself.
          (let ((obj (let* ((rt2 *readtable*) (mf (%read-check-macro-rt ch rt2)))
                       (if mf
                           (%read-macro-dispatch-simple mf ch stream rt2)
                           (%read-as-token ch stream rt2)))))
            (when (and (not *read-suppress*)
                       (not (eq obj *rdr-no-value*)))
              (let ((new-cons (list obj)))
                (if tail (progn (set-cdr tail new-cons) (setq tail new-cons))
                    (progn (setq result new-cons) (setq tail new-cons))))))))))))
;;; --- String reader ---

(defun %read-string (stream &optional (delim #\"))
  "Read a string ended by DELIM, the character that opened it.  That is
   not always the double quote: SET-SYNTAX-FROM-CHAR can give another
   character string syntax (upstream SET-SYNTAX-FROM-CHAR.DOUBLE-QUOTE)."
  (let* ((chars nil)
         (syn (and (consp *readtable*) (%rt-syntax *readtable*)))
         (plain (%rd-plain-string stream (char-code delim) syn)))
    (when plain (return-from %read-string (if *read-suppress* nil plain)))
    (loop
      (let ((ch (%rd-char stream nil nil)))
        (when (null ch) (%reader-eof stream "end of file reading string"))
        (cond
          ((eql ch delim)
           ;; End of string
           (if *read-suppress* (return nil)
               (return (%codes-to-string (nreverse chars)))))
          ;; Any SINGLE ESCAPE character of the readtable, not only the
          ;; backslash (SET-SYNTAX-FROM-CHAR.SINGLE-ESCAPE.2)
          ((if syn
               (let ((code (char-code ch))) (and (< code 128) (eq (aref syn code) :single-escape)))
               (eq (%syntax-type ch *readtable*) :single-escape))
           ;; Escape: next char is literal
           (let ((next (%rd-char stream t nil)))
             (setq chars (cons (char-code next) chars))))
          (t
           (setq chars (cons (char-code ch) chars))))))))

;;; --- Comment reader ---

(defun %skip-line-comment (stream)
  "Skip to end of line."
  (loop
    (%rd-scan stream nil nil 10 10)
    (let ((ch (%rd-char stream nil nil)))
      (when (null ch) (return nil))
      (when (eql ch #\Newline) (return nil)))))

;;; --- Backquote/comma reader ---

;;; A comma is only legal inside a backquote.  *backquote-depth*
;;; counts how many backquotes are currently open; each comma
;;; consumes one level.  When the reader sees a comma at depth 0 it
;;; signals a reader-error per CLHS 2.4.6.1.  Tracked dynamically so
;;; nested reads (e.g. `(foo ,(bar ',baz))) see the right depth.
(defvar *backquote-depth* 0)

(defun %read-backquote (stream)
  "Read a backquote expression."
  (declare (special *backquote-depth*))
  (let ((*backquote-depth* (+ *backquote-depth* 1)))
    (declare (special *backquote-depth*))
    (let ((obj (%read-internal stream t nil t)))
      (if *read-suppress* nil
          (list 'backquote obj)))))

(defun %read-comma (stream)
  "Read a comma expression.  Outside of a backquote (depth=0) this
   is a reader-error per CLHS 2.4.6.1."
  (declare (special *backquote-depth*))
  (when (<= *backquote-depth* 0)
    (unless *read-suppress*
      (%reader-error "comma outside of a backquote" stream)))
  (let ((*backquote-depth* (- *backquote-depth* 1))
        (next (%rd-char stream t nil)))
    (declare (special *backquote-depth*))
    (cond
      ((eql next #\@)
       (let ((obj (%read-internal stream t nil t)))
         (if *read-suppress* nil
             (list 'comma-at obj))))
      ((eql next #\.)
       (let ((obj (%read-internal stream t nil t)))
         (if *read-suppress* nil
             (list 'comma-dot obj))))
      (t
       (%rd-unread next stream)
       (let ((obj (%read-internal stream t nil t)))
         (if *read-suppress* nil
             (list 'comma obj)))))))

;;; --- Sharpsign dispatch ---

(defun %sharp-label-fixup (root marker obj seen)
  "Walk ROOT (the object that was the target of #N=) and replace every
   occurrence of MARKER (the placeholder cons) with OBJ.  SEEN is an
   alist of conses/vectors we've already visited so we terminate on the
   cycle that #N= itself introduces.

   Walks cons cells and simple vectors.  Symbols, numbers and strings
   never contain markers, so they short-circuit.  This handles the
   syntax.sharp-circle.{1..7} ANSI tests."
  (cond
    ((or (null root) (eq root marker)) nil)
    ((consp root)
     (let ((ent (assoc root seen)))
       (when (and ent (eq (cdr ent) t)) (return-from %sharp-label-fixup nil)))
     (let ((seen2 (cons (cons root t) seen)))
       (when (eq (car root) marker) (set-car root obj))
       (unless (eq (car root) marker) (%sharp-label-fixup (car root) marker obj seen2))
       (when (eq (cdr root) marker) (set-cdr root obj))
       (unless (eq (cdr root) marker) (%sharp-label-fixup (cdr root) marker obj seen2))))
    ((vectorp root)
     ;; Vectors compared by EQ via assoc with cons keys won't dedupe — that
     ;; is fine for the small shapes the tests use.  No SEEN protection
     ;; for vectors because we only descend into them once from inside a
     ;; surrounding cons.
     (let ((len (length root)) (i 0))
       (loop
         (when (>= i len) (return nil))
         (let ((e (aref root i)))
           (cond
             ((eq e marker) (aset root i obj))
             ((consp e)     (%sharp-label-fixup e marker obj seen))
             ((vectorp e)   (%sharp-label-fixup e marker obj seen))))
         (setq i (+ i 1)))))))

(defun %ensure-keyword (x)
  "Coerce X to a keyword symbol if it's a non-keyword symbol/string.
   Used by #S to handle unkeyworded slot names like (a x b y)."
  (cond
    ((null x) (intern "NIL" (%keyword-package)))
    ((eq x t) (intern "T" (%keyword-package)))
    ((characterp x) (intern (string x) (%keyword-package)))
    ((stringp x) (intern x (%keyword-package)))
    ((symbolp x)
     (let ((pkg (symbol-package x)))
       (if (and pkg (string= (package-name pkg) "KEYWORD"))
           x
           (intern (symbol-name x) (%keyword-package)))))
    (t x)))

(defun %build-sharp-s (form)
  "Build a structure from #S(struct-type slot1 val1 ...).
   FORM is the inner list as read.  We construct a call to the
   structure constructor (MAKE-<struct-type>) via eval, normalising
   slot names to keywords first."
  (let ((struct-type (car form))
        (slot-args (cdr form)))
    ;; Normalize slot names: convert non-keyword symbols to keywords.
    ;; Slot list is (slot1 val1 slot2 val2 ...).  Keep vals as-is by
    ;; quoting them so eval doesn't re-evaluate (e.g. quote a symbol
    ;; value like X — the test expects the symbol X, not X's value).
    (let ((normalized nil)
          (seen nil)
          (cur slot-args))
      ;; CLHS 3.4.1.4: for duplicate slot keys, the LEFTMOST occurrence
      ;; wins.  We dedup here because the constructor's &key handling is
      ;; last-wins, the opposite of what #S requires.
      (loop
        (when (null cur) (return nil))
        (let* ((slot-name (car cur))
               (slot-val (if (cdr cur) (cadr cur) nil))
               (kw (%ensure-keyword slot-name)))
          (unless (member kw seen)
            (setq seen (cons kw seen))
            (setq normalized (cons kw normalized))
            (setq normalized (cons (list 'quote slot-val) normalized))))
        (setq cur (if (cdr cur) (cddr cur) nil)))
      (let ((ctor-name (concatenate 'string "MAKE-" (symbol-name struct-type))))
        (let ((ctor-sym (intern ctor-name (symbol-package struct-type))))
          ;; Build: (MAKE-<type> :slot1 'val1 ...) and eval it.
          (let ((call-form (cons ctor-sym (nreverse normalized))))
            (handler-case (eval call-form)
              (error (c) (declare (ignore c)) nil))))))))

(defun %collect-flat-elements (obj acc)
  "Flatten OBJ (a nested list, vector, string, or bit-vector) into a
   list of leaf elements, appending to ACC in reverse order.  Used by
   #A to populate the array with :initial-contents in row-major order
   when ACC is later nreversed."
  (cond
    ((null obj) acc)
    ((stringp obj)
     (let ((i 0) (n (length obj)))
       (loop
         (when (>= i n) (return acc))
         (setq acc (cons (aref obj i) acc))   ; AREF→char already
         (setq i (+ i 1)))))
    ((consp obj)
     (let ((cur obj))
       (loop
         (when (null cur) (return acc))
         (setq acc (%collect-flat-elements (car cur) acc))
         (setq cur (cdr cur)))))
    ((vectorp obj)
     (let ((i 0) (n (length obj)))
       (loop
         (when (>= i n) (return acc))
         (setq acc (%collect-flat-elements (aref obj i) acc))
         (setq i (+ i 1)))))
    (t (cons obj acc))))

(defun %compute-dims (rank contents)
  "Compute the dimension list for a rank-RANK array whose top-level
   structure is CONTENTS.  Descends RANK levels: at each level we read
   the length of the sequence and recurse on the first element.  For
   rank 0, returns the empty list.  For strings/bit-vectors at the
   leaf level we treat them as the leaf sequence."
  (cond
    ((<= rank 0) nil)
    (t
     (let ((len (cond
                  ((null contents) 0)
                  ((stringp contents) (length contents))
                  ((consp contents) (list-length contents))
                  ((vectorp contents) (length contents))
                  (t 0)))
           (first-elt (cond
                        ((null contents) nil)
                        ((stringp contents) nil)
                        ((consp contents) (car contents))
                        ((vectorp contents)
                         (if (> (length contents) 0) (aref contents 0) nil))
                        (t nil))))
       (cons len (%compute-dims (- rank 1) first-elt))))))

(defun %build-sharp-a (rank contents)
  "Build a multi-dimensional array from #NA(contents).
   For rank=0: contents is the sole element of a 0-d array.
   For rank>=1: descend to compute dims, pass nested contents directly
   to make-array — its :initial-contents handler descends per-rank.
   Strings as inner contents are converted to char-lists so the array
   stores characters (general T-typed) rather than fixnums.

   IMPORTANT: We use (funcall #'make-array DIMS …) instead of plain
   (make-array DIMS …) for the DIMS-is-runtime-list case.  compile-make-
   array's variable-dim path only handles integer sizes; given a runtime
   LIST it SAR's the pointer and ALLOC-ARRAYs a garbage size, segfaulting
   the kernel.  funcall forces the runtime-defun path which understands
   list dims."
  (cond
    ((<= rank 0)
     (funcall #'make-array nil :initial-element contents))
    ((= rank 1)
     (let ((len (cond
                  ((null contents) 0)
                  ((stringp contents) (length contents))
                  ((consp contents) (list-length contents))
                  ((vectorp contents) (length contents))
                  (t 0)))
           (init (cond
                   ((stringp contents)
                    (let ((acc nil) (i 0) (n (length contents)))
                      (loop
                        (when (>= i n) (return (nreverse acc)))
                        (setq acc (cons (aref contents i) acc))   ; AREF→char already
                        (setq i (+ i 1)))))
                   (t contents))))
       (if (= len 0)
           (funcall #'make-array (list 0))
           (funcall #'make-array (list len) :initial-contents init))))
    (t
     ;; Rank > 1: compute dims, pass nested contents directly.
     (let ((dims (%compute-dims rank contents)))
       (let ((total 1))
         (let ((cur dims))
           (loop
             (when (null cur) (return nil))
             (setq total (* total (car cur)))
             (setq cur (cdr cur))))
         (if (= total 0)
             (funcall #'make-array dims)
             (funcall #'make-array dims :initial-contents contents)))))))

(defun %read-sharpsign (stream rt)
  "Read #-dispatched forms."
  (let ((sub-ch (%rd-char stream t nil))
        (arg nil))
    ;; Read optional numeric argument
    (when (and (characterp sub-ch) (digit-char-p sub-ch))
      (setq arg 0)
      (loop
        (let ((d (digit-char-p sub-ch)))
          (if d
              (progn (setq arg (+ (* arg 10) d))
                     (setq sub-ch (%rd-char stream t nil)))
              (return nil)))))
    ;; Dispatch on sub-char
    (let* ((code (if (characterp sub-ch) (char-code sub-ch) 0))
           ;; A function the PROGRAM installed for this sub-char comes first.  The built-ins
           ;; below are the standard syntax, and the standard readtable's dispatch table is
           ;; empty, so an entry there was put there by SET-DISPATCH-MACRO-CHARACTER -- and
           ;; CLHS says it is what #<sub-char> means in RT.  Consulted only after the built-ins,
           ;; a program's own #. #\ #+ #R ... was silently ignored.
           (user-fn (let ((sub-table (%get-dispatch-table #\# rt))
                          (upper-code (%code-upcase code)))
                      (and sub-table (< upper-code 128) (aref sub-table upper-code)))))
      (cond
        (user-fn (%call-reader-macro user-fn stream sub-ch arg))
        ;; #' — function
        ((= code 39)  ; '
         (let ((obj (%read-internal stream t nil t)))
           (if *read-suppress* nil
               (list 'function obj))))
        ;; #( — vector
        ((= code 40)  ; (
         (%read-vector stream arg))
        ;; #\ — character
        ((= code 92)  ; \
         (%read-character stream))
        ;; #: — uninterned symbol
        ((= code 58)  ; :
         (%read-uninterned-symbol stream rt))
        ;; #| — block comment: no-value sentinel (see %read-internal).
        ;; The old recursive read broke on `(foo #|c|#)` — trailing
        ;; comment before the close paren.
        ((= code 124) ; |
         (%skip-block-comment stream)
         *rdr-no-value*)
        ;; #+ — feature read
        ((= code 43)  ; +
         (%read-feature stream t))
        ;; #- — feature suppress
        ((= code 45)  ; -
         (%read-feature stream nil))
        ;; #x — hex integer
        ((or (= code 88) (= code 120))  ; X x
         (%read-radix-integer stream 16))
        ;; #o — octal integer
        ((or (= code 79) (= code 111))  ; O o
         (%read-radix-integer stream 8))
        ;; #b — binary integer
        ((or (= code 66) (= code 98))   ; B b
         (%read-radix-integer stream 2))
        ;; #r — radix integer (arg is the radix)
        ((or (= code 82) (= code 114))  ; R r
         ;; under *READ-SUPPRESS* the radix may be missing (READ-SUPPRESS.SHARP-R.4)
         (if (or arg *read-suppress*)
             (%read-radix-integer stream (or arg 10))
             (%reader-error "missing radix for #R" stream)))
        ;; #* — bit vector
        ((= code 42)  ; *
         (%read-bit-vector stream arg))
        ;; #. — read-time eval (CLHS 2.4.8.6).
        ;;   *read-eval* nil → reader-error.
        ;;   *read-suppress* t → swallow the form, return NIL.
        ;;   else → eval the form and return the value.
        ((= code 46)  ; .
         (let ((obj (%read-internal stream t nil t)))
           (cond
             (*read-suppress* nil)
             ((not *read-eval*)
              (%reader-error "#. read-time eval disabled by *read-eval*" stream))
             ;; EVAL here is mvm-eval, which SETQs *mvm-eval-runtime-p* and
             ;; *mvm-emit-halves* to T for its own compile and leaves them so
             ;; ("mvm-eval-leaked", WS5).  A #. met while READING a source text
             ;; for a static build (modus-sh --compile-uefi: interp.lisp's
             ;; #.+op-nop+ CASE keys) must not flip the enclosing compile into
             ;; runtime-eval codegen for every form after it.  Restore both.
             (t (let ((%rt *mvm-eval-runtime-p*) (%hv *mvm-emit-halves*) (%v nil))
                  (unwind-protect (setq %v (eval obj))
                    (setq *mvm-eval-runtime-p* %rt)
                    (setq *mvm-emit-halves* %hv))
                  (when (consp *read-conditional-log*)
                    (setf (car *read-conditional-log*)
                          (cons (list :eval obj %v) (car *read-conditional-log*))))
                  %v)))))
        ;; #S(struct-type slot1 val1 slot2 val2 ...) — structure literal.
        ;; CLHS 2.4.8.13.  Read the inner list, then call the structure's
        ;; constructor with keyword args.  If a slot symbol is unkeyworded
        ;; (e.g. `a` instead of `:a`), coerce it to a keyword.  Repeated
        ;; slots are allowed (first value wins per CLHS); we delegate to
        ;; the constructor whose &key handler observes the first-wins
        ;; rule.  Bad slots without :allow-other-keys t signal an error,
        ;; but the tests only exercise that via :allow-other-keys nil/t
        ;; which the constructor enforces — we just pass the kwargs
        ;; through.
        ((or (= code 83) (= code 115))  ; S s
         (let ((form (%read-internal stream t nil t)))
           (cond
             (*read-suppress* nil)
             ((not (consp form))
              (%reader-error "#S: expected (struct-type . initargs)" stream))
             (t
              (%build-sharp-s form)))))
        ;; #NA(initial-contents) — array literal.  CLHS 2.4.8.12.
        ;; ARG is the rank.  Read the contents form and call make-array.
        ;; For rank 0: contents is the single initial element.
        ;; For rank 1: contents is a sequence (list, vector, or string).
        ;; For rank > 1: contents is a nested sequence; compute dims by
        ;; descending the structure.
        ((or (= code 65) (= code 97))  ; A a
         (let ((contents (%read-internal stream t nil t)))
           (cond
             (*read-suppress* nil)
             ((null arg) (%build-sharp-a 1 contents))
             (t (%build-sharp-a arg contents)))))
        ;; #C(r i) — complex literal.  Read the inner (r i) list, then
        ;; build the complex object.
        ((or (= code 67) (= code 99))  ; C c
         (let ((pair (%read-internal stream t nil t)))
           (cond
             (*read-suppress* nil)
             ((and (consp pair) (consp (cdr pair)))
              (complex (car pair) (cadr pair)))
             (t (car pair)))))
        ;; #P"path" — pathname literal.  CLHS 2.4.8.14.  Modus pathnames
        ;; are just strings, so we read the inner form and call pathname
        ;; on it.  Works for "string", #.(parse-namestring ...), and
        ;; #.(make-array ... :element-type 'base-char) shapes the ANSI
        ;; tests use.
        ((or (= code 80) (= code 112))  ; P p
         (let ((inner (%read-internal stream t nil t)))
           (if *read-suppress* nil (pathname inner))))
        ;; #N= — label the next form for later #N# reference.
        ;; CLHS 2.4.8.15.  We register a placeholder marker first so a
        ;; reference inside the form (self-cycle: `#1=(A B . #1#)`) reads
        ;; as the marker; after %read-internal completes we walk the
        ;; result and substitute the marker with the labelled object.
        ;; Under *READ-SUPPRESS* labels are neither defined nor referenced
        ;; (CLHS 2.4.8.15/16, 2.2 read-suppress): #N= reads its object and
        ;; #N# reads as NIL.  They passed the ANSI READ-SUPPRESS.SHARP-SHARP
        ;; tests only while labels leaked from one READ into the next.
        ((and (= code 61) *read-suppress*)
         (%read-internal stream t nil t))
        ((and (= code 35) *read-suppress*)
         nil)
        ((= code 61)  ; =
         (when (null arg) (%reader-error "missing label for #=" stream))
         (let ((marker (cons :sharp-label arg)))
           (setq *sharp-labels* (cons (cons arg marker) *sharp-labels*))
           (let ((obj (%read-internal stream t nil t)))
             ;; Mark the marker as resolved so #N# inside SIBLINGS at the
             ;; same nesting can short-circuit to obj.  We also walk
             ;; (obj) once to splice any embedded marker -> obj for
             ;; self-cycle cases like #1=(A B . #1#).
             (set-car marker obj)
             (set-cdr marker :sharp-resolved)
             (%sharp-label-fixup obj marker obj nil)
             obj)))
        ;; #N# — return the previously-labelled object.
        ((= code 35)  ; #
         (when (null arg) (%reader-error "missing label for ##" stream))
         (let ((entry (assoc arg *sharp-labels*)))
           (if entry
               (let ((marker (cdr entry)))
                 (if (eq (cdr marker) :sharp-resolved)
                     (car marker)
                     marker))
               (%reader-error "undefined sharp-label" stream))))
        ;; # before whitespace is an error even under *READ-SUPPRESS* (CLHS
        ;; 2.4.8.22; READ-SUPPRESS.ERROR.3)
        ((or (= code 32) (= code 9) (= code 10) (= code 12) (= code 13))
         (%reader-error "# followed by whitespace" stream))
        ;; #< — unreadable object error
        ((= code 60)  ; <
         (%reader-error "unreadable object" stream))
        ;; #) — error
        ((= code 41)  ; )
         (%reader-error "unmatched #)" stream))
        ;; Check user dispatch table
        (t
         (let ((sub-table (%get-dispatch-table #\# rt)))
           (if sub-table
               (let ((upper-code (%code-upcase code)))
                 (let ((fn (if (< upper-code 128) (aref sub-table upper-code) nil)))
                   (if fn
                       (%call-reader-macro fn stream sub-ch arg)
                       (if *read-suppress* nil
                           (%reader-error "unknown # dispatch character" stream)))))
               (if *read-suppress* nil
                   (%reader-error "unknown # dispatch character" stream)))))))))

;;; --- Sharpsign helpers ---

(defun %read-vector (stream len)
  "Read #( ... ) as a simple vector."
  (let ((elements nil))
    (loop
      (let ((ch nil))
        ;; Skip whitespace AND ; comments, as %read-list does: a comment ending
        ;; the last line before the ) left %read-internal facing the ) alone.
        (loop
          (setq ch (%rd-char stream nil nil))
          (when (null ch) (%reader-eof stream "end of file reading vector"))
          (cond ((%whitespace-char-p ch) nil)
                ((eq (%read-check-macro-rt ch *readtable*) :semicolon) (%skip-line-comment stream))
                (t (return nil))))
        (when (eql ch #\))
          ;; End of vector
          (if *read-suppress* (return nil)
              (let ((elts (nreverse elements)))
                (let ((actual-len (list-length elts)))
                  (let ((vec-len (if len len actual-len)))
                    (let ((v (make-array vec-len))
                          (i 0)
                          (cur elts)
                          (last-elt nil))
                      (loop
                        (when (>= i vec-len) (return nil))
                        (if cur
                            (progn (aset v i (car cur))
                                   (setq last-elt (car cur))
                                   (setq cur (cdr cur)))
                            ;; Fill with last element if len > actual
                            (aset v i last-elt))
                        (setq i (+ i 1)))
                      (return v)))))))
        ;; Read element — drop *rdr-no-value* (trailing #+failed /
        ;; #|comment|# before the close paren; see %read-internal).
        (%rd-unread ch stream)
        (let ((obj (%read-internal stream t nil t)))
          (unless (eq obj *rdr-no-value*)
            (setq elements (cons obj elements))))))))

(defun %read-character (stream)
  "Read #\\ character."
  (let ((ch (%rd-char stream t nil)))
    (if *read-suppress*
        ;; Suppressed: still consume the whole token (#\boguscharname),
        ;; so reading resumes after it (upstream READ-SUPPRESS.SHARP-SLASH.*).
        (loop
          (let ((c (%rd-char stream nil nil)))
            (when (or (null c) (%whitespace-char-p c)
                      (%terminating-macro-p c *readtable*))
              (when c (%rd-unread c stream))
              (return nil))))
        ;; Check for character name
        (let ((next (%rd-char stream nil nil)))
          (if (or (null next) (%whitespace-char-p next)
                  (%terminating-macro-p next *readtable*))
              (progn
                (when next (%rd-unread next stream))
                ch)
              ;; Multi-character name.  Accumulate reversed (chars are
              ;; consed onto the front), so seed with NEXT then CH so the
              ;; final nreverse yields CH NEXT ... in source order.
              (let ((name-chars (list (char-code next) (char-code ch))))
                (loop
                  (let ((c (%rd-char stream nil nil)))
                    (when (or (null c) (%whitespace-char-p c)
                              (%terminating-macro-p c *readtable*))
                      (when c (%rd-unread c stream))
                      (return nil))
                    (setq name-chars (cons (char-code c) name-chars))))
                (let ((name-str (%codes-to-string (nreverse name-chars))))
                  (cond
                    ((string-equal name-str "Space") #\Space)
                    ((string-equal name-str "Newline") #\Newline)
                    ((string-equal name-str "Tab") #\Tab)
                    ((string-equal name-str "Return") #\Return)
                    ((string-equal name-str "Linefeed") #\Linefeed)
                    ((string-equal name-str "Page") #\Page)
                    ((string-equal name-str "Rubout") (code-char 127))
                    ((string-equal name-str "Backspace") (code-char 8))
                    ((string-equal name-str "Nul") (code-char 0))
                    ((string-equal name-str "Null") (code-char 0))
                    ((string-equal name-str "Escape") (code-char 27))
                    ((string-equal name-str "Altmode") (code-char 27))
                    ((string-equal name-str "Delete") (code-char 127))
                    ;; every other name CHAR-NAME gives (Bel, ...)
                    ((name-char name-str))
                    ;; LOUD: never a guessed character.  Name it, and say when this image
                    ;; simply has no Unicode name table (a bare-metal build)
                    (t (error (make-condition
                               'simple-reader-error
                               :stream stream
                               :format-control "unknown character name: #\\~A~A"
                               :format-arguments
                               (list name-str
                                     (if (%ucn-present-p)
                                         ""
                                         " (this image has no Unicode name table: write #\\U+XXXX, or build with MODUS_UNICODE_NAMES=1)")))))))))))))

(defun %read-uninterned-symbol (stream rt)
  "Read #:symbol — uninterned symbol.
   The NAME is taken from the token's characters, never by reading the token as a symbol and
   copying that one's name: that INTERNED it in *PACKAGE* on the way.  `(import ..)' of a name
   an earlier #:NAME had touched then signalled a conflict -- glass's transports.lisp lists the
   names it imports as #:NAMEs, and on modus the import failed for every one."
  (let ((ch (%rd-char stream nil nil)))
    ;; #: at end of file: the token after it is empty, so the symbol is #:|| (SBCL too).
    ;; Likewise when a delimiter ends it at once: "#: x" is #:|| and then X.
    (when (null ch) (return-from %read-uninterned-symbol (if *read-suppress* nil (make-symbol ""))))
    (when (or (%rt-ws-p ch rt) (%terminating-macro-p ch rt))
      (%rd-unread ch stream)
      (return-from %read-uninterned-symbol (if *read-suppress* nil (make-symbol ""))))
    ;; %RD-READ-TOKEN consumes CH as the first char and reads the REST from the stream -- do
    ;; NOT unread CH, or the first char of the name is doubled (#:foo -> FFOO).  What follows
    ;; #: is a symbol name even when it would read as a number or the consing dot (#:. is
    ;; the symbol named ".", SYNTAX.SHARP-COLON.7): it is never interpreted, only named.
    (let* ((tb (%rd-tok))
           (n (%rd-read-token stream ch rt tb)))
      (%rd-tok-done tb
       (if *read-suppress*
          nil
          (let ((codes (aref tb 0)) (escs (aref tb 1)) (i 0))
            ;; An unescaped package marker: #:a:b is a reader-error (CLHS 2.4.8.5).
            (loop (when (>= i n) (return nil))
                  (when (and (= (aref codes i) 58) (not (aref escs i)))
                    (%reader-error "#: followed by a token with a package marker" stream))
                  (setq i (+ i 1)))
            (%rd-tok-case tb n rt)
            (make-symbol (%rd-tok-string tb 0 n))))))))

(defun %skip-block-comment (stream)
  "Skip #| ... |# block comment, handling nesting."
  (let ((depth 1))
    (loop
      (when (= depth 0) (return nil))
      (%rd-scan stream nil nil 35 124)          ; to the next # or |
      (let ((ch (%rd-char stream nil nil)))
        (when (null ch) (%reader-eof stream "end of file in block comment"))
        (cond
          ((eql ch #\#)
           (let ((next (%rd-char stream nil nil)))
             (when (and next (eql next #\|))
               (setq depth (+ depth 1)))
             (when (and next (not (eql next #\|)))
               (%rd-unread next stream))))
          ((eql ch #\|)
           (let ((next (%rd-char stream nil nil)))
             (when (and next (eql next #\#))
               (setq depth (- depth 1)))
             (when (and next (not (eql next #\#)))
               (%rd-unread next stream)))))))))

(defun %read-feature (stream include-if-present)
  "Read #+feature or #-feature.  CLHS 2.4.8.{17,18}: when the feature
   test does NOT match, the next form is skipped (consumed under
   *read-suppress*) and reading continues at the form after.  Returning
   (values) here would make `(read-from-string \"#-cl :good\")` return
   nil instead of recursing past the suppressed form.  When the test
   matches, just read and return the next form.

   "
  ;; CLHS 2.4.8.17: the feature expression is read in the KEYWORD package,
  ;; so #+X is :X and does not match a CL-TEST::X in *FEATURES*
  ;; (upstream SYNTAX.SHARP-PLUS.8).
  (let* ((feature-expr (let ((*read-suppress* nil)
                             (*package* (or (find-package "KEYWORD") *package*)))
                         (%read-internal stream t nil t)))
         (present (%feature-present-p feature-expr)))
    (when (consp *read-conditional-log*)
      (setf (car *read-conditional-log*)
            (cons (list :feature feature-expr (and present t)) (car *read-conditional-log*))))
    (cond
      ((eq present include-if-present)
       (%read-internal stream t nil t))
      (t
       ;; Skip the next form under *read-suppress*, then return the
       ;; no-value sentinel.  %read-internal's loop continues to the
       ;; following form (making `#-X foo bar` return `bar`) and the
       ;; list readers drop the sentinel when the suppressed form was
       ;; the last element before a close paren.
       (let ((*read-suppress* t))
         (%read-internal stream t nil t))
       *rdr-no-value*))))

(defun %feature-name-eq (a b)
  "Compare two feature designators.  CLHS says #+ matches with EQ on
   symbols, so we compare via symbol-name to handle a test setting
   `*features* = (:a :x :b)` while the source uses `#+X` (the symbol X
   reads in package CL-TEST but should still match `:X`)."
  (and (symbolp a) (symbolp b)
       (or (eq a b)
           ;; Every symbol flavour (native #x50, keyword #x53, CL-sym) keeps
           ;; the compute-name-hash of its name in slot 0, so different
           ;; hashes mean different names.  SYMBOL-NAME on a hash-only
           ;; symbol is a table lookup that hashes again, and a #+X miss used
           ;; to pay it against every element of *FEATURES*: ~6% of a
           ;; Quicklisp load.  Only a hash match (or NIL/T, gensyms) compares
           ;; names.
           ;; ... and only between two KEYWORDS: the expression is read in
           ;; the keyword package, so a non-keyword feature never matches it.
           (and (keywordp a) (keywordp b)
                (let ((ha (%feature-sym-hash a)) (hb (%feature-sym-hash b)))
                  (if (and ha hb (not (eql ha hb)))
                      nil
                      (string= (symbol-name a) (symbol-name b))))))))

(defun %feature-sym-hash (s)
  "Slot-0 name hash of symbol S, or NIL for NIL/T/gensyms (no slot 0)."
  (cond ((or (null s) (eq s t)) nil)
        ((or (fixnump s) (characterp s) (stringp s) (consp s)) nil)
        (t (let ((st (obj-subtag s)))
             (if (or (= st 80) (= st 83)) (aref s 0) nil)))))

(defun %feature-present-p (expr)
  "Check if a feature expression EXPR matches *features*.
   - Symbol/keyword: (member EXPR *features* :test name-eq).
   - (AND …): all subforms present.
   - (OR  …): any subform present.
   - (NOT x): x not present.
   Accepts both `:and`/`:or`/`:not` and `and`/`or`/`not` head symbols
   so source written with either keyword or symbol heads matches per
   the typical Lisp convention.  Always-on built-ins (`:common-lisp`,
   `:cl`, `:ansi-cl`) match without consulting *features* — they are
   the de-facto modus identity."
  (cond
    ((symbolp expr)
     (or (%feature-name-eq expr :common-lisp)
         (%feature-name-eq expr :cl)
         (%feature-name-eq expr :ansi-cl)
         (let ((cur *features*) (found nil))
           (loop (when (or found (null cur)) (return found))
             (when (%feature-name-eq expr (car cur)) (setq found t))
             (setq cur (cdr cur))))))
    ((and (consp expr)
          (symbolp (car expr))
          (or (%feature-name-eq (car expr) :and)
              (%feature-name-eq (car expr) 'and)))
     (let ((all t))
       (dolist (sub (cdr expr)) (unless (%feature-present-p sub) (setq all nil)))
       all))
    ((and (consp expr)
          (symbolp (car expr))
          (or (%feature-name-eq (car expr) :or)
              (%feature-name-eq (car expr) 'or)))
     (let ((any nil))
       (dolist (sub (cdr expr)) (when (%feature-present-p sub) (setq any t)))
       any))
    ((and (consp expr)
          (symbolp (car expr))
          (or (%feature-name-eq (car expr) :not)
              (%feature-name-eq (car expr) 'not)))
     (not (%feature-present-p (cadr expr))))
    (t nil)))

(defun %read-radix-integer (stream radix)
  "Read an integer or ratio in the given radix.
   Per CLHS 2.4.8.{3,4,5,6} #B / #O / #X / #nR may also read a ratio
   (e.g. `#B-1/10' → -1/2).  Try ratio N/D first; on failure fall back
   to integer."
  (let ((codes nil) (ch nil))
    (loop
      (setq ch (%rd-char stream nil nil))
      (when (null ch) (return nil))
      (when (or (%whitespace-char-p ch) (%terminating-macro-p ch *readtable*))
        (%rd-unread ch stream)
        (return nil))
      (setq codes (cons (char-code ch) codes)))
    (if *read-suppress* nil
        (let ((forward (nreverse codes)))
          ;; Try ratio first.
          (let ((ratio (%try-parse-ratio-radix forward radix)))
            (if ratio ratio
                (let ((num (%try-parse-integer forward radix)))
                  (if num (car num)
                      (%reader-error "invalid radix integer" stream)))))))))

(defun %try-parse-ratio-radix (codes radix)
  "Try to parse char codes as a ratio N/D in the given RADIX.
   Returns the ratio value or nil.  Mirrors %try-parse-ratio but uses
   RADIX instead of *read-base*."
  (let ((slash-pos nil) (i 0) (cur codes))
    (loop
      (when (null cur) (return nil))
      (when (= (car cur) 47)  ; /
        (when slash-pos (return-from %try-parse-ratio-radix nil))
        (setq slash-pos i))
      (setq i (+ i 1))
      (setq cur (cdr cur)))
    (unless slash-pos (return-from %try-parse-ratio-radix nil))
    (when (= slash-pos 0) (return-from %try-parse-ratio-radix nil))
    (let ((num-codes nil) (den-codes nil) (j 0) (cur codes))
      (loop
        (when (null cur) (return nil))
        (if (< j slash-pos)
            (setq num-codes (cons (car cur) num-codes))
            (when (> j slash-pos)
              (setq den-codes (cons (car cur) den-codes))))
        (setq j (+ j 1))
        (setq cur (cdr cur)))
      (setq num-codes (nreverse num-codes))
      (setq den-codes (nreverse den-codes))
      (let ((num (%try-parse-integer num-codes radix))
            (den (%try-parse-integer den-codes radix)))
        (if (and num den (not (= (car den) 0)))
            (exact-divide (car num) (car den))
            nil)))))

(defun %read-bit-vector (stream len)
  "Read #*bits as a bit vector.  Per CLHS 2.4.8.4: if LEN > actual
   length, the LAST supplied bit is repeated to fill.  When
   *read-suppress* is T, any character is consumed without error
   and the result is NIL."
  (let ((bits nil) (ch nil))
    (loop
      (setq ch (%rd-char stream nil nil))
      (when (null ch) (return nil))
      (when (or (%whitespace-char-p ch) (%terminating-macro-p ch *readtable*))
        (%rd-unread ch stream)
        (return nil))
      (cond
        ;; Suppress mode: consume any character without recording or
        ;; signaling.  This matches CLHS 2.4.4.5 — the entire body of
        ;; a suppressed read is parsed permissively.
        (*read-suppress* nil)
        ((eql ch #\0) (setq bits (cons 0 bits)))
        ((eql ch #\1) (setq bits (cons 1 bits)))
        (t (%reader-error "invalid bit vector character" stream))))
    (if *read-suppress* nil
        (let ((bit-list (nreverse bits)))
          (let ((actual-len (list-length bit-list)))
            (let ((vec-len (if len len actual-len)))
              ;; CLHS 2.4.8.4: when LEN > supplied count, the LAST bit
              ;; repeats; more bits than LEN, or LEN > 0 with no bits to
              ;; repeat, is a reader-error (#2*011, #1* X).  (Once tried and
              ;; backed out as "cascading ~75 tests", from when a reader
              ;; error carried no STREAM-ERROR-STREAM.)
              (when (and len (or (> actual-len len) (and (> len 0) (= actual-len 0))))
                (%reader-error (if (> actual-len len)
                                   "#n*: more bits than the length"
                                   "#n*: no bits to fill the length") stream))
              (let ((fill-bit (if bit-list
                                  (car (last bit-list))
                                  0))
                    (v (make-array vec-len :element-type 'bit))
                    (i 0) (cur bit-list))
                (loop
                  (when (>= i vec-len) (return nil))
                  (if cur
                      (progn (aset v i (car cur)) (setq cur (cdr cur)))
                      (aset v i fill-bit))
                  (setq i (+ i 1)))
                v)))))))

(defun %read-user-dispatch (disp-char stream rt)
  "Handle user-installed dispatch macro character."
  ;; Read numeric arg
  (let ((sub-ch (%rd-char stream t nil))
        (arg nil))
    (when (and (characterp sub-ch) (digit-char-p sub-ch))
      (setq arg 0)
      (loop
        (let ((d (digit-char-p sub-ch)))
          (if d
              (progn (setq arg (+ (* arg 10) d))
                     (setq sub-ch (%rd-char stream t nil)))
              (return nil)))))
    ;; Look up function
    (let ((sub-table (%get-dispatch-table disp-char rt)))
      (if sub-table
          (let ((code (if (characterp sub-ch) (char-code (char-upcase sub-ch)) 0)))
            (let ((fn (if (< code 128) (aref sub-table code) nil)))
              (if fn
                  (%call-reader-macro fn stream sub-ch arg)
                  (%reader-error "unknown dispatch sub-character" stream))))
          (%reader-error "not a dispatch macro character" stream)))))

;;; --- Public reader API ---

(defun read (&rest args)
  "Read one Lisp object from STREAM."
  (let ((stream (if args (car args) nil))
        (eof-error-p (if (cdr args) (cadr args) t))
        (eof-value (if (cddr args) (caddr args) nil))
        (recursive-p (if (cdddr args) (cadddr args) nil)))
    (let* ((s (%resolve-input-stream stream)) (tb (%rd-tok-take))
           (value
     (let ((*%rd-tok* tb))
      (declare (special *%rd-tok*))
      (if recursive-p
          (%read-internal s eof-error-p eof-value recursive-p)
          ;; Non-recursive read: discard the single terminating whitespace
          ;; (CLHS 2.2 step 9 / 23.1.2).  *reader-preserve-ws* is consulted
          ;; deep in %token-read-loop, which reads the GLOBAL — and the
          ;; let-binding of a non-allowlisted special is lexical here, so
          ;; mutate the global via setq.  The default/quiescent value is
          ;; NIL, so a non-local exit (reader-error) leaving it at NIL is
          ;; harmless — no unwind-protect needed on the discard path.
          (let ((*sharp-labels* nil))
            (declare (special *sharp-labels*))
            (setq *reader-preserve-ws* nil)
            (let ((result (%read-internal s eof-error-p eof-value recursive-p)))
              (setq *reader-preserve-ws* nil)
              result))))))
      (%rd-tok-keep tb)
      value)))

(defun read-preserving-whitespace (&rest args)
  "Read one Lisp object, preserving trailing whitespace."
  (let ((stream (if args (car args) nil))
        (eof-error-p (if (cdr args) (cadr args) t))
        (eof-value (if (cddr args) (caddr args) nil))
        (recursive-p (if (cdddr args) (cadddr args) nil)))
    (let ((s (%resolve-input-stream stream)))
      ;; Preserve the terminating whitespace (CLHS 23.1.2 / 2.2 step 9).
      ;; The token loop reads the GLOBAL *reader-preserve-ws*, so mutate it
      ;; (a let-binding of this non-allowlisted special is lexical here).
      ;; No unwind-protect: a non-local exit (reader-error/eof) leaving the
      ;; global at T is harmless — `read`/`read-from-string` setq it back to
      ;; their own value on entry, and wrapping the read in unwind-protect
      ;; perturbs how the signal-handler longjmp reports eof/program-error.
      (setq *reader-preserve-ws* t)
      (let ((result (let ((*%rd-tok* (or *%rd-tok* (%rd-tok-new 64))))
                     (declare (special *%rd-tok*))
                     (if recursive-p
                        (%read-internal s eof-error-p eof-value recursive-p)
                        (let ((*sharp-labels* nil))
                          (declare (special *sharp-labels*))
                          (%read-internal s eof-error-p eof-value recursive-p))))))
        (setq *reader-preserve-ws* nil)
        result))))

(defun read-delimited-list (char &rest args)
  "Read objects until CHAR is found. Returns a list."
  (let ((stream (if args (car args) nil))
        (recursive-p (if (cdr args) (cadr args) nil)))
    (let ((s (%resolve-input-stream stream))
          (result nil)
          (*%rd-tok* (or *%rd-tok* (%rd-tok-new 64))))
      (declare (special *%rd-tok*))
      (loop
        ;; Skip whitespace AND ; comments (see %read-vector)
        (let ((ch nil))
          (loop
            (setq ch (%rd-char s nil nil))
            (when (null ch) (%reader-eof s "end of file in read-delimited-list"))
            (cond ((%whitespace-char-p ch) nil)
                  ((eq (%read-check-macro-rt ch *readtable*) :semicolon) (%skip-line-comment s))
                  (t (return nil))))
          (when (eql ch char)
            (return (nreverse result)))
          ;; Read an object — drop *rdr-no-value* sentinel elements
          ;; (trailing suppressed forms; see %read-internal).
          (%rd-unread ch s)
          (let ((obj (%read-internal s t nil t)))
            (unless (eq obj *rdr-no-value*)
              (setq result (cons obj result)))))))))

(defun read-from-string (str &rest args)
  "Read one Lisp object from STR."
  (let ((eof-error-p (if args (car args) t))
        (eof-value (if (cdr args) (cadr args) nil))
        (kwargs (cddr args)))
    ;; Parse keyword args
    (let ((start 0) (end nil) (preserve-whitespace nil)
          (allow-other-keys nil)
          (bad-key nil))
      ;; First pass: determine the effective allow-other-keys.  CLHS
      ;; 3.4.1.4.1.1: "value of :ALLOW-OTHER-KEYS is determined by the
      ;; LEFTMOST occurrence … in the property list".  We bind aok-seen
      ;; on first sight so a later :allow-other-keys t can't override
      ;; an earlier :allow-other-keys nil.
      (let ((kw-cur kwargs)
            (aok-seen nil))
        (loop
          (when (null kw-cur) (return nil))
          (when (and (not aok-seen) (eq (car kw-cur) :allow-other-keys))
            (setq aok-seen t)
            (when (cadr kw-cur) (setq allow-other-keys t)))
          (setq kw-cur (cddr kw-cur))))
      ;; Second pass: assign known kwargs and remember the first bad
      ;; key (signalled at the end if allow-other-keys is still nil).
      (let ((kw-cur kwargs) (seen nil))
        (loop
          (when (null kw-cur) (return nil))
          ;; Odd-length kwarg list — value missing.  CLHS 3.4.1.4.1:
          ;; "if the number of keyword arguments and values is not
          ;; equal" → program-error.  Detect (null (cdr kw-cur)) before
          ;; (cadr) faults so we signal cleanly.
          (when (null (cdr kw-cur))
            (%signal-program-error)
            (return nil))
          (let ((key (car kw-cur))
                (val (cadr kw-cur)))
            ;; The LEFTMOST occurrence of a keyword wins (CLHS 3.4.1.4;
            ;; upstream READ-FROM-STRING.11/.12).
            (cond
              ((eq key :start) (unless (getf seen :start) (setq start val) (setf (getf seen :start) t)))
              ((eq key :end) (unless (getf seen :end) (setq end val) (setf (getf seen :end) t)))
              ((eq key :preserve-whitespace)
               (unless (getf seen :pw) (setq preserve-whitespace val) (setf (getf seen :pw) t)))
              ((eq key :allow-other-keys) nil)
              (t (when (null bad-key) (setq bad-key key)))))
          (setq kw-cur (cddr kw-cur))))
      ;; If a bad keyword appeared and :allow-other-keys was not
      ;; supplied (or was supplied as nil), signal program-error.
      (when (and bad-key (not allow-other-keys))
        (%signal-program-error))
      ;; Handle start/end.  :START alone -- reading a string form by form --
      ;; starts the stream AT start in the original string (no copy; the
      ;; position it reports is then already absolute).  Copying the rest of
      ;; the string at every call made such a loop quadratic: a fifth of
      ;; cl-bench COMPILER's instructions on the web image.
      (let* ((in-place (and (null end) (integerp start) (> start 0)
                            (stringp str) (<= start (length str))))
             (offset (if in-place 0 start))
             (actual-str (if (and (not in-place) (or (> start 0) end))
                             (%substring str start (if end end (length str)))
                             str)))
        ;; Create string input stream
        (let ((s (make-string-input-stream actual-str)))
          (when in-place (rplaca (cdr (%stream-data s)) start))
          ;; Read from stream — fresh #N= label table per top-level call.
          ;; Discard the terminating whitespace unless :preserve-whitespace
          ;; was requested (CLHS 23.2 read-from-string).  The token loop
          ;; reads the GLOBAL *reader-preserve-ws*, so setq+restore it (a
          ;; let-binding of this non-allowlisted special is lexical here).
          (let* ((tb (%rd-tok-take))
                 (saved-preserve *reader-preserve-ws*)
                 (result (let ((*sharp-labels* nil) (*%rd-tok* tb))
                           (declare (special *sharp-labels* *%rd-tok*))
                           (setq *reader-preserve-ws*
                                 (if preserve-whitespace t nil))
                           (let ((r (%read-internal s eof-error-p eof-value nil)))
                             (setq *reader-preserve-ws* saved-preserve)
                             r))))
            (%rd-tok-keep tb)
            ;; Get position.  CLHS 23.2 read-from-string: the second value
            ;; is the index of the first character not read.  Modus's token
            ;; reader UNREADS whatever char terminated the token — the
            ;; string-input stream advanced its pos counter past that char
            ;; but stashed it in the unread slot (cddr of stream-data)
            ;; without decrementing pos, so the raw pos over-counts by one.
            ;;
            ;; The CL correction differs by delimiter kind:
            ;;   - whitespace delimiter IS consumed by READ (it is the
            ;;     atom terminator and discarded) → no correction; CL
            ;;     reports the index AFTER the whitespace (`"abc   "` → 4).
            ;;   - a terminating macro char (e.g. `(`, or one installed via
            ;;     set-macro-character) is NOT consumed — it must remain for
            ;;     the next read → subtract 1 so the index points AT it
            ;;     (`"!?"` with `?` a macro char → 1).
            (let* ((data (%stream-data s))
                   (pos (car (cdr data)))
                   (pending (cdr (cdr data))))
              ;; Any UNREAD char (macro terminator, or — when preserving —
              ;; whitespace) over-counts pos by one; back up to point AT it.
              ;; A discarded whitespace terminator leaves no pending char,
              ;; so pos already points past it (CLHS `"abc   "` → 4).
              (when (and pending (characterp pending))
                (setq pos (- pos 1)))
              (values result (+ offset pos)))))))))

;;; --- Make-symbol (uninterned) ---


;;; --- with-standard-io-syntax support ---
;;; This is a function that evaluates a thunk with standard I/O bindings.
;;; The SBCL-side rewriter transforms (with-standard-io-syntax body) into
;;; (%with-standard-io-syntax (lambda () body))

(defun %with-standard-io-syntax (thunk)
  "Execute THUNK with standard I/O syntax (CLHS WITH-STANDARD-IO-SYNTAX).
   The variables are BOUND, not assigned and restored: they are standard
   specials, so the LET binds them dynamically -- per thread, undone on
   every exit, all values of THUNK passed through.  The old SETQ-and-restore
   rewrote the process-wide values: any other thread printing meanwhile saw
   them, and on an actor the fresh readtable stored into the global was
   refused by the shared-store guard (quri's URI-AUTHORITY, so RENDER-URI)."
  (let ((*package* (find-package "CL-USER"))
        (*readtable* (copy-readtable nil))
        (*read-base* 10)
        (*read-suppress* nil)
        (*read-eval* t)
        (*print-array* t)
        (*print-base* 10)
        (*print-case* :upcase)
        (*print-circle* nil)
        (*print-escape* t)
        (*print-gensym* t)
        (*print-length* nil)
        (*print-level* nil)
        (*print-lines* nil)
        (*print-miser-width* nil)
        (*print-pretty* nil)
        (*print-radix* nil)
        (*print-readably* nil)
        (*print-right-margin* nil)
        ;; NIL is the initial (standard) pprint dispatch table
        ;; (WITH-STANDARD-IO-SYNTAX.23)
        (*print-pprint-dispatch* nil))
    (funcall thunk)))


;; FIND-CLASS lives in cl-conditions.lisp with the real implementation
;; that consults %find-clos-class + the built-in class proxy table.
;; The reader-stub here unconditionally errored, shadowing the real defun
;; only if the load order ever flipped — keep the comment so future
;; refactors don't re-introduce a stub.


;;; ============================================================
;;; parse-integer — parse an integer from a string
;;; ============================================================
(defun parse-integer (string &rest args)
  "Parse an integer from STRING. Supports :start :end :radix :junk-allowed.
   Returns (values integer end-position).  Signals error on:
   - odd-length keyword arg list
   - unknown keyword (unless :allow-other-keys T)
   - empty / whitespace-only string (when :junk-allowed NIL)
   - sign-only string '+', '-' (no digits)
   - trailing non-digit / non-whitespace junk (when :junk-allowed NIL)"
  (let ((start 0)
        (end nil)
        (radix 10)
        (junk-allowed nil)
        (allow-other nil)
        (a args))
    ;; Pre-scan :allow-other-keys
    (let ((scan args))
      (loop (when (or (null scan) (null (cdr scan))) (return))
        (when (and (eq (car scan) :allow-other-keys) (cadr scan))
          (setq allow-other t))
        (setq scan (cddr scan))))
    ;; Parse keyword args with validation.  CLHS 7.1.1: for repeated
    ;; keywords the LEFTMOST value is used (parse-integer.23/.24/.35/.36),
    ;; so a key already seen is not overwritten.
    (let ((saw-start nil) (saw-end nil) (saw-radix nil) (saw-junk nil))
      (loop
        (when (null a) (return))
        (when (null (cdr a))
          (error 'simple-program-error :format-control "odd-length keyword argument list"))
        (let ((k (car a)) (v (cadr a)))
          (cond
            ((eq k :start)       (unless saw-start (setq start v saw-start t)))
            ((eq k :end)         (unless saw-end   (setq end v saw-end t)))
            ((eq k :radix)       (unless saw-radix (setq radix v saw-radix t)))
            ((eq k :junk-allowed)(unless saw-junk  (setq junk-allowed v saw-junk t)))
            ((eq k :allow-other-keys) nil)
            (allow-other nil)
            (t (error 'simple-program-error :format-control "parse-integer: unknown keyword argument"))))
        (setq a (cddr a))))
    ;; The scan below reads raw char codes with %PRIM-AREF, which is right only
    ;; for a SIMPLE string: a fill-pointer / adjustable one is a header object
    ;; (%MDA-P) whose own slots are not the characters, and %PRIM-STRINGP says T
    ;; for it too.  Scan a simple copy -- LENGTH honours the fill pointer, so
    ;; :START / :END and the returned position mean the same thing.
    (when (%mda-p string) (setq string (coerce string 'simple-string)))
    (let ((len (length string)))
      (when (null end) (setq end len))
      ;; Skip leading whitespace
      (let ((i start))
        (loop
          (when (>= i end) (return))
          ;; %prim-aref → raw char CODE (public aref returns a CHARACTER
          ;; since e159986; this code compares against fixnum codes) -- or
          ;; a CHARACTER from some strings, hence %ENSURE-CHAR-CODE: (= #\Space
          ;; 32) was false, so leading blanks there were not skipped.
          (let ((c (%ensure-char-code (%prim-aref string i))))
            ;; CL whitespace[2]: Space 32, Tab 9, Newline 10, Page 12, Return 13.
            (when (and (not (= c 32)) (not (= c 9)) (not (= c 10))
                       (not (= c 12)) (not (= c 13)))
              (return)))
          (setq i (+ i 1)))
        ;; Check for sign
        (let ((sign 1))
          (when (< i end)
            (let ((c (%ensure-char-code (%prim-aref string i))))
              (cond
                ((= c 43) (setq i (+ i 1)))  ; +
                ((= c 45) (setq sign -1) (setq i (+ i 1))))))  ; -
          ;; Parse digits
          (let ((result 0)
                (digit-count 0))
            (loop
              (when (>= i end) (return))
              (let* ((c (%prim-aref string i))
                     (digit (or (%code-digit-weight (%ensure-char-code c) radix)
                                radix)))  ; invalid -> radix (too large)
                (when (>= digit radix) (return))
                (setq result (+ (* result radix) digit))
                (setq digit-count (+ digit-count 1)))
              (setq i (+ i 1)))
            ;; Check we got at least one digit
            (when (= digit-count 0)
              (if junk-allowed
                  (return-from parse-integer (values nil i))
                  (error (make-condition 'parse-error
                                         :format-control "parse-integer: no digits"
                                         :format-arguments nil))))
            ;; Check trailing chars: skip trailing whitespace, then check
            ;; if anything non-whitespace remains.
            (unless junk-allowed
              (let ((j i))
                (loop
                  (when (>= j end) (return))
                  (let ((c (%ensure-char-code (%prim-aref string j))))
                    (when (and (not (= c 32)) (not (= c 9)) (not (= c 10))
                               (not (= c 12)) (not (= c 13)))
                      (error (make-condition 'parse-error
                                             :format-control "parse-integer: junk after digits"
                                             :format-arguments nil))))
                  (setq j (+ j 1)))
                (setq i j)))
            (values (* sign result) i)))))))
