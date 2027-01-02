;;;; cl-printer.lisp — Printer and format
;;;; Part of the Modus CL runtime. Depends on cl-streams.lisp.

(in-package :modus.runtime)

;;; ============================================================
;;; Layer 3: Printer — respects *print-* variables
;;; ============================================================

;;; Write a single char code to stream (may be nil for *standard-output*)
(defun %print-char (code stream)
  (write-char-to-stream code stream))

;;; Write a string to stream
(defun %print-string-raw (str stream)
  ;; A plain string onto a string-output stream: its code words pushed
  ;; directly (%SOS-PUSH-CODES), not a generic AREF and two calls per char.
  (when (and (%plain-string-p str) (consp stream) (eq (car stream) (%marker :stream))
             (consp (cdr stream)) (eql (car (cdr stream)) 2))
    (%sos-push-codes (cdr (cdr stream)) str 0 (array-length str))
    (return-from %print-string-raw nil))
  ;; LENGTH (fp-aware) so fill-pointer strings print only their active prefix.
  (let ((len (length str)) (i 0)
        (file (and (%native-stream-p stream) (= (%stream-type stream) 9)))
        (console (%console-stream-p stream)))
    (loop
      (when (= i len) (return nil))
      ;; the console: an ASCII run in one write
      (when console
        (setq i (%console-write-run str i len))
        (when (= i len) (return nil)))
      ;; an ASCII run straight into a buffered file's buffer (cl-fileio);
      ;; no progress at all means no buffer: stop asking
      (when file
        (let ((j (%fs-write-string-run stream str i len)))
          (if (= j i) (setq file nil) (setq i j)))
        (when (= i len) (return nil)))
      ;; %print-char wants a raw char-CODE.  Public AREF now lifts string
      ;; elements to characters, so
      ;; char-code converts back.  %ensure-char-code tolerates either a
      ;; character or a stray fixnum element.
      (%print-char (%ensure-char-code (aref str i)) stream)
      (setq i (+ i 1)))))

;;; Write a decimal integer (always base 10).  Routes bignums through
;;; the same %bignum-divmod-fixnum path as %print-integer-in-base so
;;; FRESH-LINE / radix prefixes / ratio numerator-denominator printing
;;; etc. all work for bignum operands.
(defun %print-decimal-to-stream (n stream)
  (cond
    ((bignump n)
     (%print-integer-in-base n 10 stream))
    ((< n 0)
     (%print-char 45 stream)
     (%print-decimal-to-stream (- 0 n) stream))
    ((= n 0)
     (%print-char 48 stream))
    (t
     (let ((digits nil) (tmp n))
       (loop
         (when (= tmp 0) (return nil))
         (setq digits (cons (+ 48 (mod tmp 10)) digits))
         (setq tmp (truncate tmp 10)))
       (dolist (d digits) (%print-char d stream))))))

;;; Digit char for base N (0-9 A-Z)
(declaim (inline %digit-char-upper))
(defun %digit-char-upper (n)
  (if (< n 10) (+ 48 n) (+ 55 n)))   ; 55 = 65-10

;;; Divide bignum or fixnum N by a small fixnum divisor D (positive).
;;; Returns (cons quotient remainder) where remainder is 0..D-1.
;;; Quotient may collapse to a fixnum.
;;;
;;; WIDTH: every limb is split into two +HALF-LIMB-BITS+ halves (31 on the
;;; 62-bit tower, 15 on the 30-bit one), so each digit-recurrence step
;;; r*2^half + half < D*2^half stays a fixnum for any D <= 2^(bits - half).
;;; This used to spell the split as the literals 31 / 2^31 / 2^31-1 / 2^62-1:
;;; exactly right at 62 bits and at 30 bits a product of bignums per digit --
;;; the recursion through TRUNCATE on those bignums is what SEGFAULTED on
;;; i386 and RV32 for any (print <bignum>), (mod <bignum> 10), (floor ...).
(defun %bignum-divmod-fixnum (n d)
  "Divide bignum or fixnum N by positive fixnum D ≤ 36.
   Returns (cons quotient remainder).  Handles big-bignum N via
   limb-by-limb digit-recurrence (process limbs MSB-first, each limb
   split into two 31-bit halves so half * (D*2^31) + previous-remainder
   fits in a 62-bit fixnum)."
  (cond
    ((not (bignump n))
     (if (< n 0)
         (let* ((np (- 0 n)) (q (truncate np d)) (r (mod np d)))
           (if (= r 0) (cons (- 0 q) 0) (cons (- 0 (+ q 1)) (- d r))))
         (cons (truncate n d) (mod n d))))
    ;; Big bignum: process limbs from MSB to LSB.  Each limb is 62-bit,
    ;; split into two 31-bit halves so (r * 2^31 + half) fits in
    ;; (D-1)*2^31 + (2^31-1) ≤ D*2^31 ≤ 36 * 2^31 ≈ 2^36.2 — well under 2^62.
    ((and (bignump n) (big-bignum-p n))
     (let ((sign (%bb-sign n))
           (nlimbs (%bb-nlimbs n)))
       (let ((quot-halves nil)   ; collected MSB-first as half-limbs
             (r 0)
             (i (- nlimbs 1)))
         (loop (when (< i 0) (return nil))
           (let* ((limb (%bb-limb n i))
                  (hi (ash limb +neg-half-limb-bits+))
                  (lo (logand limb +half-limb-mask+))
                  ;; Process high half.
                  (p1 (+ (* r (+ +half-limb-mask+ 1)) hi))
                  (q1 (truncate p1 d))
                  (r1 (mod p1 d))
                  ;; Process low half.
                  (p2 (+ (* r1 (+ +half-limb-mask+ 1)) lo))
                  (q2 (truncate p2 d))
                  (r2 (mod p2 d)))
             (setq quot-halves (cons q1 quot-halves))
             (setq quot-halves (cons q2 quot-halves))
             (setq r r2))
           (setq i (- i 1)))
         ;; Each iteration pushed HI then LO onto quot-halves; iterations
         ;; ran MSB → LSB across input limbs.  After the final push, the
         ;; FRONT of quot-halves is q[0].lo (LSB limb's low half), then
         ;; q[0].hi, then q[1].lo, q[1].hi, …, q[n-1].lo, q[n-1].hi.
         ;; That's already LSB-first with (lo, hi) per limb — exactly
         ;; what %halves-to-limbs consumes.  Reversing was the bug that
         ;; made (prin1 (expt 11 40)) etc. produce scrambled limbs.
         (let* ((q-limbs (%halves-to-limbs quot-halves))
                (q-mag (%make-bb 1 q-limbs))
                (q (if (= sign -1)
                       (if (= r 0) (bignum-negate q-mag)
                           ;; Floor-style: when remainder nonzero on
                           ;; negative dividend, q = -(q+1), r = d-r.
                           (bignum-negate (bignum-add q-mag 1)))
                       q-mag))
                (r-out (if (and (= sign -1) (> r 0)) (- d r) r)))
           (cons q r-out)))))
    ;; Small bignum: original 2-slot path.
    (t
     (let ((hi (bignum-hi n)))
       (if (< hi 0)
           (let* ((mag (bignum-negate n))
                  (qr  (%bignum-divmod-fixnum mag d))
                  (q (car qr)) (r (cdr qr)))
             (if (= r 0)
                 (cons (bignum-negate q) 0)
                 (cons (bignum-negate (bignum-add q 1)) (- d r))))
           (let* ((lo (bignum-lo n))
                  (q-hi (truncate hi d))
                  (r-hi (mod hi d))
                  (lo-hi31 (ash lo +neg-half-limb-bits+))
                  (lo-lo31 (logand lo +half-limb-mask+))
                  (partial1 (+ (* r-hi (+ +half-limb-mask+ 1)) lo-hi31))
                  (q1 (truncate partial1 d))
                  (r1 (mod partial1 d))
                  (partial2 (+ (* r1 (+ +half-limb-mask+ 1)) lo-lo31))
                  (q2 (truncate partial2 d))
                  (r2 (mod partial2 d))
                  (q-lo (+ (ash q1 +half-limb-bits+) q2))
                  (q (if (= q-hi 0)
                         q-lo
                         (bignum-to-fixnum-if-possible
                           (make-bignum (logand q-lo +fixnum-max+) q-hi)))))
             (cons q r2)))))))

;;; Print bignum or fixnum in given base.  Bignums route through
;;; %bignum-divmod-fixnum; pure fixnums use native (mod/truncate).
(defun %print-integer-in-base (n base stream)
  (cond
    ((bignump n)
     (if (or (and (big-bignum-p n) (= (%bb-sign n) -1))
             (and (not (big-bignum-p n)) (< (bignum-hi n) 0)))
         (progn (%print-char 45 stream)
                (%print-integer-in-base (bignum-negate n) base stream))
         (dolist (d (%bignum-digit-codes n base)) (%print-char d stream))))
    ((< n 0)
     (%print-char 45 stream)
     (%print-integer-in-base (- 0 n) base stream))
    ((= n 0)
     (%print-char 48 stream))
    (t
     ;; One TRUNCATE per digit, not a MOD and a TRUNCATE; the digits go out as
     ;; one string (%PRINT-STRING-RAW: a run into a file's buffer, or onto a
     ;; string-output stream), not a character at a time.
     (let* ((ds (%fmt-integer-digits n base))
            (s (make-string (length ds)))
            (i 0))
       (dolist (d ds) (aset s i (code-char d)) (setq i (+ i 1)))
       (%print-string-raw s stream)))))

;;; Print radix prefix: #b, #o, #x, #Nr. Base 10 with *print-radix* is
;;; conventionally written with a TRAILING dot (not a leading prefix), so
;;; this function skips base 10 — caller is responsible for emitting the
;;; trailing dot in that case.
(defun %print-radix-prefix (base stream)
  (cond
    ((= base 2)  (%print-char 35 stream) (%print-char 98 stream))  ; #b
    ((= base 8)  (%print-char 35 stream) (%print-char 111 stream)) ; #o
    ((= base 10) nil)                                              ; handled by trailing dot
    ((= base 16) (%print-char 35 stream) (%print-char 120 stream)) ; #x
    (t (%print-char 35 stream)
       (%print-decimal-to-stream base stream)
       (%print-char 114 stream))))  ; #Nr

;;; Char-class predicates on char codes: Unicode, as the reader's case conversion is
;;; (prelude.lisp's %CODE-*), so a symbol the reader upcased prints back unescaped and one
;;; holding a lower-case non-ASCII letter prints |escaped|, as in SBCL.  Inline, ASCII first:
;;; the escape tests ask them of every character of every symbol printed.
(declaim (inline %ch-upperp %ch-lowerp %ch-alphap %ch-to-upper %ch-to-lower))
(defun %ch-upperp (c) (if (< c 128) (and (>= c 65) (<= c 90)) (%code-upper-p c)))
(defun %ch-lowerp (c) (if (< c 128) (and (>= c 97) (<= c 122)) (%code-lower-p c)))
(defun %ch-alphap (c) (or (%ch-upperp c) (%ch-lowerp c)))
(defun %ch-to-upper (c) (%code-upcase c))
(defun %ch-to-lower (c) (%code-downcase c))

;;; Scan a name string and classify its case content.
;;; Returns one of :all-upper, :all-lower, :mixed, :no-alpha.
(defun %sym-name-case-class (name)
  (let ((len (array-length name)) (i 0)
        (has-upper nil) (has-lower nil))
    (loop
      (when (= i len) (return nil))
      (let ((c (%prim-aref name i)))   ; raw code for %ch-* classifiers
        (cond ((%ch-upperp c) (setq has-upper t))
              ((%ch-lowerp c) (setq has-lower t))))
      (setq i (+ i 1)))
    (cond ((and has-upper has-lower) :mixed)
          (has-upper :all-upper)
          (has-lower :all-lower)
          (t :no-alpha))))

;;; Print a symbol name applying the (readtable-case × *print-case*)
;;; matrix from CLHS §22.1.3.3.1.
;;;
;;; The pipeline is two-stage:
;;;   1. Readtable-case decides, per character, whether that char "matches
;;;      the readtable case" — only matching chars are touched by
;;;      *print-case*; non-matching chars print verbatim.
;;;      :preserve  → nothing matches (entire name verbatim).
;;;      :invert    → if the whole name is one case, invert it and print;
;;;                   otherwise print verbatim.  (Per CLHS: invert applies
;;;                   *no* *print-case* transform at all — the inverted
;;;                   characters are emitted as-is.)
;;;      :upcase    → uppercase chars are "in case", lowercase pass through
;;;      :downcase  → lowercase chars are "in case", uppercase pass through
;;;   2. For :upcase / :downcase readtables, *print-case* maps the matching
;;;      chars:
;;;        :upcase     → uppercase
;;;        :downcase   → lowercase
;;;        :capitalize → first matching alpha of each "word" uppercase,
;;;                      remaining matching alphas lowercase; word
;;;                      boundaries fall on non-alphanumerics.
(defun %print-symbol-name-with-case (name stream case)
  (let ((rt *readtable*))
    (let ((rc (if (and rt (readtablep rt))
                  (readtable-case rt)
                  :upcase)))
      (%print-symbol-name-matrix name stream case rc))))

;;; Core matrix driver.  Kept separate so callers that want to pass an
;;; explicit readtable-case (e.g. uninterned-symbol path, or tests) can.
(defun %print-symbol-name-matrix (name stream case rc)
  (cond
    ;; :preserve — every char verbatim
    ((eq rc :preserve)
     (%print-string-raw name stream))
    ;; :invert — if name is monocase, invert it; otherwise verbatim.
    ;; *print-case* has NO effect under :invert.
    ((eq rc :invert)
     (let ((class (%sym-name-case-class name)))
       (cond
         ((eq class :all-upper)
          ;; Invert: upper → lower.  Non-alpha pass through.
          (let ((len (array-length name)) (i 0))
            (loop
              (when (= i len) (return nil))
              (%print-char (%ch-to-lower (%prim-aref name i)) stream)
              (setq i (+ i 1)))))
         ((eq class :all-lower)
          (let ((len (array-length name)) (i 0))
            (loop
              (when (= i len) (return nil))
              (%print-char (%ch-to-upper (%prim-aref name i)) stream)
              (setq i (+ i 1)))))
         (t  ; :mixed or :no-alpha — verbatim
          (%print-string-raw name stream)))))
    ;; :upcase or :downcase readtable.  Build per-char "in-readtable-case"
    ;; predicate and stream out applying *print-case* to matching chars.
    (t
     (%print-name-with-rcase-and-pcase name stream case rc))))

;;; Emit NAME applying *print-case* (CASE) to chars that match RC.
;;; RC is :upcase or :downcase.
;;;
;;; In-case chars:
;;;   :upcase rc → uppercase chars
;;;   :downcase rc → lowercase chars
;;;
;;; Out-of-case chars pass through verbatim.
(defun %print-name-with-rcase-and-pcase (name stream case rc)
  ;; Every character verbatim -- the print case folds in-case letters to the
  ;; case they already have, or (:PRESERVE) none is in case -- the default
  ;; :UPCASE / :UPCASE above all: the whole name as one string, not a
  ;; character at a time through WRITE-CHAR-TO-STREAM.
  (when (or (eq rc :preserve)
            (and (eq rc :upcase) (eq case :upcase))
            (and (eq rc :downcase) (eq case :downcase)))
    (%print-string-raw name stream)
    (return-from %print-name-with-rcase-and-pcase nil))
  (let ((len (array-length name)) (i 0)
        (at-word-start t))
    (loop
      (when (= i len) (return nil))
      (let* ((ch (%prim-aref name i))   ; raw code for %ch-* / %print-char
             (in-case
               (cond ((eq rc :upcase)   (%ch-upperp ch))
                     ((eq rc :downcase) (%ch-lowerp ch))
                     (t nil))))
        (if (not in-case)
            ;; Out-of-case: print verbatim.  Word boundary rule for
            ;; :capitalize — non-alphanumerics reset at-word-start.  An
            ;; alpha that is out-of-case (the print folder doesn't touch
            ;; it) still counts as a letter and prevents word-start reset.
            (progn
              (%print-char ch stream)
              ;; An out-of-case letter or digit is inside a word, so the
              ;; next in-case char is not a word start: |Xyz| under a
              ;; :downcase readtable prints Xyz, not XYz (upstream
              ;; PRINT.SYMBOL.3/4/7/8).
              (when (eq case :capitalize)
                (setq at-word-start
                      (not (or (%ch-alphap ch)
                               (and (>= ch 48) (<= ch 57)))))))
            ;; In-case char: apply *print-case*.
            (progn
              (cond
                ((eq case :upcase)
                 (%print-char (%ch-to-upper ch) stream))
                ((eq case :downcase)
                 (%print-char (%ch-to-lower ch) stream))
                ((eq case :capitalize)
                 (if at-word-start
                     (progn
                       (%print-char (%ch-to-upper ch) stream)
                       (setq at-word-start nil))
                     (%print-char (%ch-to-lower ch) stream)))
                (t  ; defensive — treat unknown as upcase
                 (%print-char (%ch-to-upper ch) stream)))
              (when (eq case :capitalize)
                (setq at-word-start nil)))))
      (setq i (+ i 1)))))

;;; Back-compat: %apply-print-case is called from the format-directive
;;; code (~( ~)) for non-symbol case conversion.  Keep the simple
;;; character-by-character transform; readtable-case has no role here
;;; because the input isn't a symbol name.
(defun %apply-print-case (ch case readtable-case)
  (cond
    ((eq case :upcase) (%ch-to-upper ch))
    ((eq case :downcase) (%ch-to-lower ch))
    (t ch)))

;;; Escape policy under *print-escape* / *print-readably*.  A symbol
;;; name needs an escape (per CLHS 22.1.3.2) when:
;;;   (a) any alphabetic character is out of the readtable case —
;;;       printing it verbatim would change interpretation on read, or
;;;   (b) the first character is a digit — the name would parse as a
;;;       number on read, or
;;;   (c) the name is empty.
;;; Under :preserve / :invert, alpha chars never need readtable-case
;;; escapes (the readtable does no case folding); the leading-digit
;;; rule still applies.  This predicate stays neutral about which
;;; escape style (`\X` vs `|name|`) the caller chooses; the
;;; print-symbols / prin1.symbol tests accept either.
(defun %name-potential-number-p (name base)
  "NAME (a string) reads as a number in radix BASE: every character a BASE
   digit, a sign or a ratio/decimal point, and at least one digit.  Above
   base 10 that includes ordinary words -- BACKQUOTE is a base-31 integer --
   so such a symbol must print escaped (CLHS 22.1.3.3; upstream
   PRINT.BACKQUOTE.RANDOM.* print with *PRINT-BASE* 29..36)."
  (let ((len (array-length name)) (i 0) (digits 0) (ok t))
    (loop
      (when (or (not ok) (= i len)) (return (and ok (> digits 0))))
      (let* ((c (%prim-aref name i))
             (v (%code-digit-weight c 36)))   ; any decimal digit: the reader reads them
        (cond ((and v (< v base)) (setq digits (+ digits 1)))
              ((or (= c 43) (= c 45) (= c 46) (= c 47)) nil)
              (t (setq ok nil))))
      (setq i (+ i 1)))))

(defun %name-needs-rcase-escape-p (name rc)
  (let ((len (array-length name))
        (base (let ((b *print-base*)) (if (and (integerp b) (> b 10)) b nil))))
    (cond
      ((= len 0) t)
      ((and base (%name-potential-number-p name base)) t)
      ;; a package marker, whitespace, a macro or escape character
      ;; (READ-SYMBOL.10: (make-symbol ":") is #:|:|)
      ((%sym-name-needs-escape-p name) t)
      ;; a name of dots alone reads as the consing dot or an error
      ((let ((all-dots t) (j 0))
         (loop (when (or (not all-dots) (= j len)) (return all-dots))
               (unless (= (%prim-aref name j) 46) (setq all-dots nil))
               (setq j (+ j 1))))
       t)
      (t
       (let ((needs nil) (i 0))
         (loop
           (when (or needs (= i len)) (return needs))
           (let ((ch (%prim-aref name i)))   ; raw code
             (when (and (= i 0) (>= ch 48) (<= ch 57))
               (setq needs t))
             (when (and (not needs) (%ch-alphap ch))
               (cond ((eq rc :upcase)
                      (when (%ch-lowerp ch) (setq needs t)))
                     ((eq rc :downcase)
                      (when (%ch-upperp ch) (setq needs t))))))
           (setq i (+ i 1))))))))

;;; Emit a symbol name wrapped in `|…|` when *print-escape* /
;;; *print-readably* + the readtable-case combination would otherwise
;;; lose information on read-back.  Falls through to the matrix
;;; (no-escape) path when escape is off OR when no character needs it.
(defun %print-symbol-name-maybe-escape (name stream case rc escape readably)
  (cond
    ((and (or escape readably) (%name-needs-rcase-escape-p name rc))
     (%print-char 124 stream)  ; |
     ;; | and \ inside the bars take a backslash (the symbol named "|").
     (let ((len (array-length name)) (i 0))
       (loop
         (when (= i len) (return nil))
         (let ((ch (%prim-aref name i)))
           (when (or (= ch 124) (= ch 92)) (%print-char 92 stream))
           (%print-char ch stream))
         (setq i (+ i 1))))
     (%print-char 124 stream)) ; |
    (t
     (%print-symbol-name-matrix name stream case rc))))

;;; Check if a symbol name needs escaping (contains special chars)
(defun %sym-name-needs-escape-p (name)
  (let ((len (array-length name)) (i 0) (needs-escape nil))
    (when (= len 0) (return-from %sym-name-needs-escape-p t))
    (loop
      (when (= i len) (return needs-escape))
      (let ((ch (%prim-aref name i)))   ; raw code
        (when (or (= ch 32) (= ch 40) (= ch 41) (= ch 34) (= ch 39)
                  (= ch 96) (= ch 44) (= ch 59) (= ch 35) (= ch 92)
                  (= ch 124) (= ch 58) (= ch 9) (= ch 10) (= ch 13))
          (setq needs-escape t)))
      (setq i (+ i 1)))
    needs-escape))

;;; Print a symbol to stream respecting all print variables
(defun %print-symbol-to-stream (sym stream)
  ;; ONE read each.  RC (the readtable case) is computed here rather than
  ;; separately in each of the four terminal branches below — all four need
  ;; it and all four computed it identically.  CUR-PKG replaces three
  ;; separate reads of *PACKAGE* (the %pkg-p guard, the %pkg-find-sym
  ;; argument and the qualifier decision).  Hoisting them over the whole
  ;; body is safe because NOTHING this function calls can run user code:
  ;; %print-char bottoms out in %write-char-to-stream, a closed dispatch on
  ;; the stream type with no user-function arm, and the package/symbol
  ;; accessors are slot reads.
  (let* ((escape *print-escape*)
         (case *print-case*)
         (gensym *print-gensym*)
         (readably *print-readably*)
         (rt *readtable*)
         ;; *PRINT-READABLY* output must read back under the STANDARD
         ;; readtable, so its case is the one that counts (as SBCL;
         ;; PRINT.SYMBOL.RANDOM.*: |a| printed "a" under :DOWNCASE).
         (rc (if (and rt (readtablep rt) (not readably)) (readtable-case rt) :upcase))
         (cur-pkg *package*))
    ;; Native keyword (subtag #x53): just emit ":NAME" — no package qualifier
    ;; logic.  The CL-symbol path below handles KEYWORD-package CL symbols
    ;; via the qualifier branch (pkg-name = "" when KEYWORD).
    ;;
    ;; The leading ":" is a PACKAGE PREFIX and is therefore gated by
    ;; *print-escape* / *print-readably* exactly like every other package
    ;; qualifier (CLHS 22.1.3.3: "if *print-escape* is false ... only the
    ;; characters of the name of the symbol are output").  So (princ :foo)
    ;; and (format nil "~A" :foo) yield "FOO", while (prin1 :foo) and ~S
    ;; still yield ":FOO".  Getting this wrong broke every library that
    ;; builds a symbol name out of keywords — e.g. cl-base64's
    ;; define-base64-decoder does
    ;;   (intern (format nil "~A-~A-~A-~A" '#:base64 hose '#:to sink))
    ;; which produced BASE64-:STRING-TO-:STRING, so the exported
    ;; BASE64-STRING-TO-STRING had no function definition.
    (when (and (not (%cl-sym-p sym)) (not (null sym)) (not (eq sym t))
               (not (consp sym)) (not (integerp sym))
               (not (characterp sym)) (not (stringp sym))
               (= (obj-subtag sym) 83))   ; #x53 keyword
      (when (or escape readably)
        (%print-char 58 stream))          ; :
      (let ((name (symbol-name sym)))
        (%print-symbol-name-maybe-escape name stream case rc escape readably))
      (return-from %print-symbol-to-stream nil))
    (let* ((cl-sym-p (%cl-sym-p sym))
           (name (if cl-sym-p (%cl-sym-name sym) (symbol-name sym)))
           (pkg (if cl-sym-p (%cl-sym-package sym) nil))
           ;; For native MVM symbols (no package slot), treat as accessible
           ;; in *package* iff the name is findable there.  This stops
           ;; quoted-literal symbols from printing as uninterned (#:NAME).
           (native-accessible
             (and (not cl-sym-p) (not (null sym)) (not (eq sym t))
                  (stringp name) (> (array-length name) 0)
                  (%pkg-p cur-pkg)
                  (let ((found (%pkg-find-sym name cur-pkg)))
                    (and found t)))))
      ;; Determine if we need package qualifier
      (progn
        (let ((need-qualifier
               (if (or escape readably)
                   ;; Need qualifier if symbol not accessible in current pkg
                   (cond
                     (native-accessible nil)
                     ;; Native MVM symbol literal not found by the linear
                     ;; %pkg-find-sym walk: it is still interned (compile
                     ;; literal), so print it bare — no qualifier, no #:.
                     ((and (null pkg) (not cl-sym-p)) nil)
                     ((null pkg)
                      ;; Genuinely uninterned CL symbol (make-symbol/gensym)
                      (if (or gensym readably) t nil))
                     (t
                      ;; Check if symbol is accessible in current package.
                      ;; First fast path: if the symbol's HOME package IS the
                      ;; current package (by object identity OR by name —
                      ;; nicknames let two `find-package` calls return distinct
                      ;; package objects that share the same canonical name,
                      ;; e.g. CL-USER vs COMMON-LISP-USER), it is accessible
                      ;; without walking the package's internal/external
                      ;; lists.  Catches the post-`%intern-symbol-pkg` case
                      ;; where compile-quote sets the symbol's home package
                      ;; via the pkg-tag but does not splice the symbol into
                      ;; the package's internal slot.  Without it, every
                      ;; `'FOO` printed while `*package*` is the symbol's own
                      ;; home package falls through to `%pkg-find-sym` (which
                      ;; misses lazily-stamped symbols) and
                      ;; emits a bogus `PKG::FOO` qualifier.
                      (let ((accessible nil))
                        (cond
                          ((and (%pkg-p pkg) (%pkg-p cur-pkg)
                                (or (eq pkg cur-pkg)
                                    (let ((pn (package-name pkg))
                                          (cn (package-name cur-pkg)))
                                      (and (stringp pn) (stringp cn)
                                           (string= pn cn)))))
                           (setq accessible t))
                          ((%pkg-p cur-pkg)
                           (let ((found (%pkg-find-sym name cur-pkg)))
                             (when (and found (eq found sym))
                               (setq accessible t)))))
                        (not accessible))))
                   nil)))
          (cond
            ;; Uninterned symbol: print #:name (but native-accessible
            ;; symbols skip this branch).  Per CLHS §22.1.6.3, the #:
            ;; prefix is gated by *print-gensym* — when false, uninterned
            ;; symbols are printed WITHOUT the #: prefix even though
            ;; the result is not READably round-trippable.  *print-readably*
            ;; T forces #: (round-trip mandatory).  *print-escape* alone is
            ;; not enough; print.symbol.prefix.4 / .2 fail without this.
            ;;
            ;; CRITICAL: only CL-symbols (make-symbol / gensym give pkg=nil)
            ;; are genuinely uninterned.  A NATIVE MVM symbol is always a
            ;; compile-quote / read literal that IS interned in some package
            ;; — it merely lacks a package slot, so `pkg` is nil and the
            ;; %pkg-find-sym linear walk can miss it (lazily-stamped syms).
            ;; Printing such a literal as `#:NAME` was wrong: format-s.7/44/…
            ;; expect `(format nil "~S" 'ABC)` → "ABC", not "#:ABC".  Gate
            ;; the #: branch on cl-sym-p so native literals fall through to
            ;; the no-qualifier branch.
            ((and cl-sym-p (null pkg) (not native-accessible)
                  (or readably (and escape gensym)))
             (%print-char 35 stream) ; #
             (%print-char 58 stream) ; :
             (%print-symbol-name-maybe-escape name stream case rc escape readably))
            ;; Package-qualified
            (need-qualifier
             (let ((pkg-name (if (%pkg-p pkg) (package-name pkg) "")))
               ;; *PRINT-CASE* applies to the prefix too, unescaped (as SBCL).
               (%print-symbol-name-matrix pkg-name stream case rc)
               ;; Check if external: use : else ::
               (let ((ext (if (%pkg-p pkg)
                              (let ((s (%pkg-find-sym name pkg)))
                                (and s (%pkg-sym-external-p pkg s)))
                              nil)))
                 (if ext
                     (%print-char 58 stream)  ; :
                     (progn (%print-char 58 stream)  ; ::
                            (%print-char 58 stream))))
               (%print-symbol-name-maybe-escape name stream case rc escape readably)))
            ;; No qualifier needed
            (t
             (%print-symbol-name-maybe-escape name stream case rc escape readably))))))))

;;; Check if symbol is external in package.
;;; The external table is the per-package SYMTAB, an ALIST of
;;; (name-string . symbol) pairs (see cl-packages.lisp %symtab-add) — NOT
;;; a plain list of symbols.  The previous `(dolist (s ext-list) (%cl-sym-p
;;; s) …)` treated each alist CONS as a symbol, so %cl-sym-p was NIL for
;;; every entry and the predicate always returned NIL — an EXPORTED symbol
;;; of another package then printed with `::` instead of `:`
;;; (print.symbol.prefix.9).  Use the symtab's own name-keyed lookup.
(defun %pkg-sym-external-p (pkg sym)
  (if (%pkg-p pkg)
      (let ((name (if (%cl-sym-p sym) (%cl-sym-name sym) (symbol-name sym))))
        (and name
             (%symtab-find-in pkg 3 name)
             t))
      nil))

;;; The symbol named NAME accessible in PKG, or NIL: the hashed symtab index,
;;; own tables then the use-list (FIND-SYMBOL's order).  This used to walk EVERY
;;; accessible symbol with %do-symbols-fn -- all of COMMON-LISP through the
;;; use-list -- comparing with STRING-EQUAL (case-INSENSITIVE, wrong for
;;; symbol names) and without stopping at a match, once or twice per symbol
;;; PRINTED: ~26 ms a symbol on x64, so printing a symbol-heavy form looked
;;; like a hang.
;;; The hashed lookup directly, not FIND-SYMBOL: this file is compiled before
;;; cl-packages.lisp, so a direct call bound to prelude's one-argument
;;; FIND-SYMBOL stub (PROGRAM-ERROR on every qualified symbol printed).
(defun %pkg-find-sym (name pkg)
  "The symbol NAME is ACCESSIBLE as in PKG, or NIL -- CLHS 22.1.3.3.1's
   question is exactly FIND-SYMBOL's.  This used to walk EVERY accessible
   symbol of PKG through %DO-SYMBOLS-FN, comparing CASE-INSENSITIVELY, once
   per symbol printed: with the full ansi-test loaded (CL-TEST holds tens of
   thousands of symbols) printing one list of CL symbols from CL-TEST ran for
   many minutes.  FIND-SYMBOL is indexed and case-sensitive."
  (if (%pkg-p pkg)
      (find-symbol name pkg)
      nil))

;;; Print a multi-dim array: emit "#NA" then a nested-list literal whose
;;; structure follows DIMS, drawing elements from FLAT-DATA in row-major order.
;;; Forward-declared so %write-obj can recurse into it.
;;; *PRINT-LEVEL* / *PRINT-LENGTH* apply to the nested lists as they do to
;;; ordinary lists (CLHS 22.1.3.8; upstream PRINT.ARRAY.LEVEL.*, .LENGTH.*):
;;; every parenthesised slice is one level deeper, a slice at or past
;;; *PRINT-LEVEL* prints as #, and a slice longer than *PRINT-LENGTH* ends
;;; in "...".  LEVEL is the array's own depth (NIL = 0).
(defun %print-md-array (dims flat-data stream level escape)
  (%print-md-array-offset dims flat-data 0 stream level escape))

(defun %md-slice-size (dims)
  (let ((n 1))
    (dolist (d dims n) (setq n (* n d)))))

;;; Print one slice of an N-D array at nesting DEPTH.  Returns the index into
;;; FLAT-DATA after the slice, whether or not all of it was printed.
(defun %print-md-array-rec (dims flat-data start stream depth escape)
  (cond
    ((null dims)
     (%write-obj (aref flat-data start) stream depth escape)
     (+ start 1))
    (t
     (let ((plev (if *print-readably* nil *print-level*))
           (plen (if *print-readably* nil *print-length*))
           (after (+ start (%md-slice-size dims))))
       (if (and plev (>= depth plev))
           (%print-char 35 stream)
           (let ((n (car dims)) (rest-dims (cdr dims)) (i 0) (cur start))
             (%print-char 40 stream)
             (loop
               (when (= i n) (return nil))
               (when (> i 0) (%print-char 32 stream))
               (when (and plen (>= i plen))
                 (%print-string-raw "..." stream)
                 (return nil))
               (setq cur (%print-md-array-rec rest-dims flat-data cur stream
                                               (+ depth 1) escape))
               (setq i (+ i 1)))
             (%print-char 41 stream)))
       after))))

;;; Like %print-md-array but starts reading FLAT-DATA at START (for
;;; displaced MDAs: START = %mda-offset into the displaced-to target).
(defun %print-md-array-offset (dims flat-data start stream level escape)
  (let ((d0 (if (null level) 0 level)) (plev (if *print-readably* nil *print-level*)))
    (cond
      ((and plev (>= d0 plev)) (%print-char 35 stream))
      (t
       (%print-char 35 stream)  ; #
       (let ((rank 0) (d dims))
         (loop (when (null d) (return nil))
           (setq rank (+ rank 1))
           (setq d (cdr d)))
         (%print-decimal-to-stream rank stream))
       (%print-char 65 stream)  ; A
       (if (null dims)
           (%write-obj (aref flat-data start) stream (+ d0 1) escape)
           (%print-md-array-rec dims flat-data start stream d0 escape))))))

;;; Main printer: print OBJ to STREAM respecting all *print-* variables
;;; LEVEL: current nesting level (nil = not tracking)
;;; ESCAPE: current escape setting
(defvar *%circ-table* nil
  "While a *PRINT-CIRCLE* print is in progress: EQ table object -> :SHARED
   (seen more than once, not yet labelled) or its integer label N.  NIL
   otherwise.")
(defvar *%circ-next* 0)
(defvar *%circ-scan-mode* nil
  "True during the first of the two passes an outermost PPRINT-LOGICAL-BLOCK
   makes under *PRINT-CIRCLE* (as SBCL): output is discarded, and the table
   records what the block actually reaches -- so *PRINT-LENGTH* decides
   whether a second reference is printed, hence whether #n= appears
   (PPRINT-POP.7/8).")

(defun %pprint-lb-twice (sv lv thunk)
  "Run THUNK (a whole PPRINT-LOGICAL-BLOCK) once to find the shared objects it
   prints, then again to print, when it starts a *PRINT-CIRCLE* print."
  (if (and (symbol-value '*print-circle*) (null *%circ-table*)
           (%circ-labelable-p lv) (not (%pp-level-exceeded-p))
           (null (%ppx-current sv)))
      (let ((saved-next *%circ-next*))
        (unwind-protect
             (progn
               (setq *%circ-table* (make-hash-table :test 'eq))
               (setq *%circ-next* 0)
               (setq *%circ-scan-mode* t)
               (funcall thunk)
               (setq *%circ-scan-mode* nil)
               (setq *%circ-next* 0)
               (funcall thunk))
          (setq *%circ-scan-mode* nil)
          (setq *%circ-table* nil)
          (setq *%circ-next* saved-next)))
      (funcall thunk)))

(defun %pp-maybe-skip ()
  "Leave a logical block whose object is already labelled (it printed #n#)."
  (let ((st (car *%pp-ctx*)))
    (when (and (arrayp st) (eq (aref st 3) :skip))
      (throw :%pp-tag nil))))

(defun %circ-labelable-p (x)
  "Only what reaches %WRITE-OBJ-1's plain list / vector arms.  Symbols,
   packages, readtables and restart cells are tagged
   CONSES here, and conditions / complexes / struct instances / MDAs are
   array-shaped -- none of them may get a #n= label."
  (cond
    ;; An UNINTERNED symbol is labelled like a cons: #:X read twice is two
    ;; symbols, so (cons s s) prints (#1=#:X . #1#) (CLHS 22.1.3.3.1;
    ;; upstream PRINT.CONS.5/6).  %WRITE-OBJ-0 emits the label only when the
    ;; symbol would print with #:.
    ((symbolp x) (null (symbol-package x)))
    ((consp x)
     (not (or (%pkg-p x) (readtablep x) (%restart-cell-p x))))
    ((arrayp x)
     (not (or (stringp x) (%condition-p x) (%complex-p x)
              (%struct-instance-p x))))
    (t nil)))

(defun %circ-scan (x tbl depth)
  "Mark every cons / non-string array reachable from X that is reached more
   than once :SHARED in TBL (first sighting records :SEEN).  CDR chains are
   iterated, CARs recursed; DEPTH bounds the recursion."
  (loop
    (when (or (> depth 100000) (not (%circ-labelable-p x))) (return nil))
    (let ((e (gethash x tbl)))
      (cond
        (e (unless (eq e :shared) (setf (gethash x tbl) :shared))
           (return nil))
        (t (setf (gethash x tbl) :seen))))
    (cond
      ((symbolp x) (return nil))
      ((consp x)
       (%circ-scan (car x) tbl (+ depth 1))
       (setq x (cdr x)))
      ((%mda-p x)
       ;; A multidimensional (or fill-pointered) array: its ELEMENTS, not its
       ;; storage vector.  Excluding MDAs let a 2D array containing itself
       ;; recurse until the stack died (upstream PRINT.ARRAY.CIRCLE.1).
       (let ((n (array-total-size x)) (i 0))
         (loop (when (>= i n) (return nil))
           (%circ-scan (row-major-aref x i) tbl (+ depth 1))
           (setq i (+ i 1))))
       (return nil))
      (t
       (let ((n (array-length x)) (i 0))
         (loop (when (>= i n) (return nil))
           (%circ-scan (aref x i) tbl (+ depth 1))
           (setq i (+ i 1))))
       (return nil)))))

(defvar *%write-depth* 0
  "Printer nesting depth of the current WRITE: how many %WRITE-OBJ frames are
   live.  Bound, never assigned, so a non-local exit restores it for free.")

(defconstant +%write-depth-limit+ 1000
  "Deeper than this and the printer signals instead of recursing on.  Measured
   2026-09-30 on the x64 CLI: a list nested 3000 deep printed before this guard
   and 6000 deep took the process down with SIGSEGV; with the per-level binding
   the frames are larger and 3000 died too, so the limit is 1000 -- the 8 MB stack is gone and the fault stub
   has no stack left to recover on.  Structure that deep is either a mistake or
   a circular graph printed with *PRINT-CIRCLE* NIL (the upstream ansi-test
   harness reports a failing test's value that way, inside a HANDLER-CASE that
   can catch an ERROR but not a dead process: PRINT.CONS.RANDOM.2 took shard 26
   with it).")

;;; ------------------------------------------------------------------
;;; PRINT-OBJECT for instances and structures

(defvar *%struct-printers* nil
  "(type-name . (kind . function)) for each DEFSTRUCT given a :PRINT-FUNCTION
   (kind :PRINT-FUNCTION, called with object, stream and depth) or a
   :PRINT-OBJECT (kind :PRINT-OBJECT, object and stream).")

(defun %register-struct-printer (name fn kind)
  (setq *%struct-printers*
        (cons (cons name (cons kind fn))
              (remove name *%struct-printers* :key (function car))))
  name)

(defun %struct-printer (name)
  (cdr (assoc name *%struct-printers*)))

(defvar *%print-object-active* nil
  "The objects a user PRINT-OBJECT method is printing right now, innermost first.")

(defun %user-print-object-p (obj)
  "True when a PRINT-OBJECT method other than the default applies to OBJ -- and OBJ
   is not already being printed by one.  A method that prints its object back
   through the printer (PRINC/WRITE of the same object, or a fallback method on a
   general class that does) would otherwise come straight back here and recurse
   until the depth check: every condition on the Pi images died 'structure nested
   deeper than 1000 levels', which broke the runtime compiler's out-of-temporaries
   retry (it reads the error's text) and dropped DEFUNs."
  (and (not (member obj *%print-object-active* :test (function eq)))
       (let ((gf (%find-gf 'print-object)))
         ;; the system's own default method does not count: the printer IS
         ;; that default, and handles *PRINT-LEVEL* / readable pathnames
         (and gf (%gf-methods gf)
              (%gf-applicable-non-default-p gf (list obj *standard-output*))))))

(defun %print-object-user (obj stream)
  "PRINT-OBJECT, with OBJ marked as being printed (see %USER-PRINT-OBJECT-P)."
  (let ((*%print-object-active* (cons obj *%print-object-active*)))
    (declare (special *%print-object-active*))
    (print-object obj stream)))

(defun %instance-class-name (obj)
  (let ((c (aref obj 1)))
    (if (symbolp c) c (class-name c))))

(defun %print-instance-default (obj stream)
  (%print-char 35 stream) (%print-char 60 stream)          ; #<
  (%write-obj (%instance-class-name obj) stream nil t)
  (%print-char 62 stream))                                  ; >

(defun %print-struct-default (obj stream level escape)
       (%print-char 35 stream)   ; #
       (%print-char 83 stream)   ; S
       (%print-char 40 stream)   ; (
       ;; *PRINT-LENGTH* counts the slots, as SBCL does: the rest are "..."
       ;; (PRINT-LENGTH.11 accepts this layout).  The keywords print as
       ;; keywords, :FOO, even unescaped (PRINT-STRUCTURE.1).
       (let* ((tname (%struct-type-name obj))
              (desc (%find-struct-type tname))
              (slots (if desc (%struct-type-desc-slots desc) nil))
              (plen (if *print-readably* nil *print-length*))
              (n 0))
         (block items
           (flet ((room-p ()
                    (if (and (integerp plen) (>= n plen))
                        (progn (%print-string-raw " ..." stream) nil)
                        (progn (setq n (+ n 1)) t))))
             (%write-obj tname stream level escape)
             (let ((i 0) (cur slots))
               (loop
                 (when (null cur) (return nil))
                 (unless (room-p) (return-from items nil))
                 (%print-char 32 stream)   ; space
                 ;; slot keyword — intern :SLOTNAME in the KEYWORD package
                 (let ((kw (intern (symbol-name (car cur)) (%keyword-package))))
                   ;; unescaped, the symbol printer leaves the colon off
                   (unless escape (%print-char 58 stream))
                   (%write-obj kw stream level escape))
                 (%print-char 32 stream)
                 (%write-obj (aref obj (+ 2 i)) stream
                             (if (null level) 1 (+ level 1)) escape)
                 (setq i (+ i 1))
                 (setq cur (cdr cur)))))))
  (%print-char 41 stream))  ; )

(defun %write-obj (obj stream level escape)
  "Recursion guard around %WRITE-OBJ-0: an ERROR at +%WRITE-DEPTH-LIMIT+ levels
   instead of a stack overflow.  Every nested element print comes through here."
  ;; DECLARE SPECIAL is load-bearing: this compiler only treats CLHS-standard
  ;; names (and per-file DECLAIMs) as implicitly special in a LET, so without
  ;; it the binding below is LEXICAL, every frame reads the global 0 and the
  ;; guard never fires (measured: a 1500-deep list printed straight through).
  (declare (special *%write-depth*))
  ;; Before INIT-ALL-GLOBALS runs (boot FORMATs while compiling) the DEFVAR's
  ;; 0 has not been stored and the variable reads NIL.  That used to make the
  ;; guard (> NIL limit) -- quietly false, so the guard was off -- and the
  ;; binding (+ NIL 1).  Now that < > signal TYPE-ERROR for a non-number it
  ;; was a boot-time signal with no handler; read an unset depth as 0.
  (let ((d (if (fixnump *%write-depth*) *%write-depth* 0)))
    (when (> d +%write-depth-limit+)
      (error "printer: structure nested deeper than ~D levels -- a circular object printed with *PRINT-CIRCLE* NIL?" +%write-depth-limit+))
    (let ((*%write-depth* (+ d 1)))
      (declare (special *%write-depth*))
      (%write-obj-0 obj stream level escape))))

(defun %write-obj-0 (obj stream level escape)
  "*PRINT-CIRCLE* (CLHS 22.1.3) around %WRITE-OBJ-1.  It was only ever BOUND:
   a circular list hung the printer forever (upstream PRINT.CONS.7 stalled
   the whole ansi-test), and shared structure never printed as #n= / #n#.
   The outermost call scans for objects reached twice; every object then
   gets #n= on its first occurrence and #n# after."
  (declare (special *print-circle*))
  (when (%ppd-print obj stream)
    (return-from %write-obj-0 nil))
  (let ((tbl *%circ-table*))
    (cond
      ((and tbl *%circ-scan-mode*)
       ;; first pass: record OBJ and what it reaches; print nothing
       (if (and (%circ-labelable-p obj)
                (or (not (symbolp obj))
                    (and escape (symbol-value '*print-gensym*))))
           (if (gethash obj tbl)
               (setf (gethash obj tbl) :shared)
               (%circ-scan obj tbl 0))
           (%write-obj-1 obj stream level escape)))
      (tbl
       (if (and (%circ-labelable-p obj)
                (or (not (symbolp obj))
                    (and escape (symbol-value '*print-gensym*))))
           (let ((e (gethash obj tbl)))
             (cond
               ((integerp e)
                (%print-char 35 stream)
                (%print-integer-in-base e 10 stream)
                (%print-char 35 stream))
               ((eq e :shared)
                (let ((n (+ *%circ-next* 1)))
                  (setq *%circ-next* n)
                  (setf (gethash obj tbl) n)
                  (%print-char 35 stream)
                  (%print-integer-in-base n 10 stream)
                  (%print-char 61 stream)
                  (%write-obj-1 obj stream level escape)))
               (t (%write-obj-1 obj stream level escape))))
           (%write-obj-1 obj stream level escape)))
      ((and (null level) *print-circle* (%circ-labelable-p obj))
       (let ((scan (make-hash-table :test 'eq)))
         (%circ-scan obj scan 0)
         (let ((saved-next *%circ-next*))
           (setq *%circ-next* 0)
           (setq *%circ-table* scan)
           (unwind-protect (%write-obj obj stream level escape)
             (setq *%circ-table* nil)
             (setq *%circ-next* saved-next)))))
      (t (%write-obj-1 obj stream level escape)))))

(defun %circ-tail-labelled-p (tail)
  "T when TAIL, a cons in CDR position, must print as ' . #n...' because it is
   shared under an active *PRINT-CIRCLE* print."
  (let ((tbl *%circ-table*))
    (and tbl (let ((e (gethash tail tbl))) (or (integerp e) (eq e :shared))))))

(defun %write-obj-1 (obj stream level escape)
  ;; These *print-* vars are declared special so the let below reads them
  ;; via dynamic (symbol-value) lookup rather than lexical/global. Tests
  ;; that do (let ((*print-base* 2)) (prin1 N)) expect the printer to see
  ;; the dynamic binding — without this declare it read the global.
  (declare (special *print-length* *print-level* *print-base* *print-radix*
                    *print-case* *print-escape* *print-readably*
                    *print-gensym* *print-array*))
  ;; ONLY *print-readably* is read unconditionally — every branch needs it,
  ;; because it overrides ESCAPE.  The other eight used to be read here too,
  ;; so printing a fixnum paid nine out-of-line %GV-REF hash probes to use
  ;; two of them.  Each is now read in the arm that uses it; no arm reads a
  ;; variable it does not use, and every arm reads its variables before it
  ;; emits anything.  This is not a semantic change: nothing between this
  ;; point and any of those reads can run user code (see the comment on the
  ;; recursive calls below), so the value read late is the value that would
  ;; have been read early.
  (let ((preadably *print-readably*))
    ;; *print-readably* overrides *print-escape*
    (when preadably (setq escape t))
    (cond
      ;; Integer (fixnum or bignum — both route through %print-integer-in-base).
      ;; First, with the unescaped simple string below: neither is a hash
      ;; table, and HASH-TABLE-P was a call on every print.
      ((or (fixnump obj) (bignump obj))
       (let ((pbase *print-base*)
             (pradix *print-radix*))
         (when pradix (%print-radix-prefix pbase stream))
         (%print-integer-in-base obj pbase stream)
         ;; Base 10 with *print-radix* uses TRAILING dot, not a prefix.
         (when (and pradix (= pbase 10))
           (%print-char 46 stream))))
      ((and (not escape) (%plain-string-p obj))
       (%print-string-raw obj stream))
      ;; A HASH TABLE IS A CONS in this image (alist . (%ht-tag . meta)), so it
      ;; must be recognised before any cons arm, or it prints as its innards.
      ((hash-table-p obj)
       (%print-string-raw "#<HASH-TABLE :TEST " stream)
       (%print-string-raw (symbol-name (hash-table-test obj)) stream)
       (%print-string-raw " :COUNT " stream)
       (%print-string-raw (princ-to-string (hash-table-count obj)) stream)
       (%print-string-raw ">" stream))
      ;; NIL — honor *print-case*. NIL is a symbol whose name is "NIL";
      ;; under :downcase / :capitalize the printed form must follow.
      ;; (:capitalize on "NIL" → "Nil", which needs per-word handling.)
      ;; And the readtable's case: under :INVERT it is "nil" whatever
      ;; *PRINT-CASE* says (PRINT.CONS.RANDOM.1).
      ((or (null obj) (eq obj t))
       (let ((rt *readtable*))
         (%print-symbol-name-maybe-escape
          (if obj "T" "NIL") stream *print-case*
          (if (and rt (readtablep rt) (not preadably)) (readtable-case rt) :upcase)
          escape preadably)))
      ;; Character
      ((characterp obj)
       (if escape
           (let ((code (char-code obj)))
             (%print-char 35 stream)   ; #
             (%print-char 92 stream)   ; backslash
             (cond
               ;; Space (32) is a GRAPHIC character (CLHS graphic-char-p of
               ;; #\Space is T).  Per CLHS 22.1.3.2 a graphic standard char
               ;; prints as "#\<char>" — so #\Space ⇒ "#\ " when not printing
               ;; *print-readably*.  Under *print-readably* keep the name so
               ;; the form round-trips unambiguously (trailing-whitespace).
               ((= code 32)
                (if preadably
                    (%print-string-raw "Space" stream)
                    (%print-char 32 stream)))
               ((= code 10)  (%print-string-raw "Newline" stream))
               ((= code 9)   (%print-string-raw "Tab" stream))
               ((= code 13)  (%print-string-raw "Return" stream))
               ((= code 12)  (%print-string-raw "Page" stream))
               ((= code 8)   (%print-string-raw "Backspace" stream))
               ;; BEL (Altmode is ESC, code 27; PRINT.CHAR.7)
               ((%code-char-name code)
                (%print-string-raw (%code-char-name code) stream))
               (t (%print-char code stream))))
           (%print-char (char-code obj) stream)))
      ;; Float
      ((floatp-impl obj)
       ;; Use standard float printing
       (%print-float-to-stream obj stream escape))
      ;; Ratio
      ((ratiop obj)
       (let ((pbase *print-base*))
         (%print-integer-in-base (ratio-numerator obj) pbase stream)
         (%print-char 47 stream)  ; /
         (%print-integer-in-base (ratio-denominator obj) pbase stream)))
      ;; Condition (CLHS 9.1.3): printed WITHOUT escaping, a condition runs
      ;; its report; escaped, it is unreadable.  Before this, PRINC / ~A of a
      ;; condition printed its raw two-slot representation.
      ;; An ACTIVE RESTART (a cell on *restart-stack*): unescaped it prints
      ;; its report (CLHS 9.1.4.2.1 -- a string, or a function of the
      ;; stream), else its name; escaped, #<RESTART name>.  It used to print
      ;; as the raw cell list (FOO NIL "A report" NIL NIL :BC-CASE 0).
      ((and (not preadably) (consp obj) (symbolp (car obj)) (consp (cdr obj))
            (%active-restart-p obj))
       (let ((report (and (consp (cddr obj)) (caddr obj))))
         (cond
           (escape
            (%print-string-raw "#<RESTART " stream)
            (%write-obj-1 (car obj) stream level t)
            (%print-char 62 stream))
           ((stringp report) (%print-string-raw report stream))
           ((functionp report) (funcall report stream))
           (t (%write-obj-1 (car obj) stream level nil)))))
      ;; A user PRINT-OBJECT method on the condition's type wins over :REPORT
      ;; and the defaults (ASDF reports MISSING-COMPONENT this way).
      ((and (not preadably) (%condition-p obj) (%user-print-object-p obj))
       (%print-object-user obj stream))
      ((and (not preadably) (%condition-p obj))
       (if escape
           ;; #<SIMPLE-ERROR "boom">, as SBCL prints it: a simple condition
           ;; shows its format control, which is what tells two apart in a
           ;; log or a debugger's one-line summary.
           (let ((fc (and (typep obj 'simple-condition)
                          (handler-case (simple-condition-format-control obj) (t (e) e nil)))))
             (%print-string-raw "#<" stream)
             (%print-string-raw (symbol-name (%condition-type-name obj)) stream)
             (when (stringp fc)
               (%print-char 32 stream)
               (%write-obj-1 fc stream level t))
             (%print-char 62 stream))
           (%print-condition obj stream)))
      ;; Complex — 3-slot array with %complex-marker in slot 0.  Format
      ;; as #C(REAL IMAG) per CLHS.  Detect BEFORE the generic array
      ;; printer (which would emit #(%COMPLEX-MARKER 1 2)).
      ((%complex-p obj)
       (%print-char 35 stream)   ; #
       (%print-char 67 stream)   ; C
       (%print-char 40 stream)   ; (
       (%write-obj (aref obj 1) stream level escape)
       (%print-char 32 stream)   ; space
       (%write-obj (aref obj 2) stream level escape)
       (%print-char 41 stream))  ; )
      ;; Struct instance — slot-0 = '%struct-instance, slot-1 = type-name,
      ;; user slots from slot-2.  Print #S(TYPE-NAME :SLOT1 v1 :SLOT2 v2 …)
      ;; per CLHS 22.1.3.12.  Detect BEFORE the generic array printer.
      ;; CLOS INSTANCE: the user's PRINT-OBJECT method when one applies,
      ;; else #<CLASS-NAME> -- it used to fall through to the array printer
      ;; and print its raw representation, #(%CLOS-INSTANCE PT 1).
      ;; A PATHNAME is a %CLOS-INSTANCE underneath; leave it to the #P arm
      ;; below unless the user has a PRINT-OBJECT method for it.
      ;; a funcallable instance prints as the instance it is, not #<FUNCTION>
      ((%fin-p obj)
       (if (%user-print-object-p obj)
           (%print-object-user obj stream)
           (%print-instance-default (%fin-instance obj) stream)))
      ((and (%clos-instance-p obj)
            (or (not (%pathname-obj-p obj)) (%user-print-object-p obj)))
       (if (%user-print-object-p obj)
           (%print-object-user obj stream)
           (%print-instance-default obj stream)))
      ;; Struct instance: a user PRINT-OBJECT method, then the DEFSTRUCT's
      ;; :PRINT-FUNCTION / :PRINT-OBJECT, else #S(TYPE :SLOT v ...).
      ((%struct-instance-p obj)
       (let ((printer (%struct-printer (%struct-type-name obj))))
         (cond
           ((%user-print-object-p obj) (%print-object-user obj stream))
           ((and printer (eq (car printer) :print-function))
            (funcall (cdr printer) obj stream (if level level 0)))
           (printer (funcall (cdr printer) obj stream))
           ;; #S(...) is a level like a list: at or past *PRINT-LEVEL* it is
           ;; "#" (upstream PRINT-LEVEL.8/.9).
           ((let ((plev (if *print-readably* nil *print-level*)))
              (and plev (>= (or level 0) plev)))
            (%print-char 35 stream))
           (t (%print-struct-default obj stream level escape)))))
      ;; String  (also matches fill-pointer MDA strings.  Use LENGTH
      ;; (fill-pointer aware) instead of ARRAY-LENGTH so the printed form
      ;; respects the fp truncation.)
      ((stringp obj)
       (if escape
           (progn
             (%print-char 34 stream)  ; "
             (let ((len (length obj)) (i 0))
               (loop
                 (when (= i len) (return nil))
                 ;; ch as a raw CODE (public AREF now returns characters).
                 (let ((ch (%ensure-char-code (aref obj i))))
                   (when (or (= ch 34) (= ch 92))
                     (%print-char 92 stream))  ; escape " and backslash
                   (%print-char ch stream))
                 (setq i (+ i 1))))
             (%print-char 34 stream))  ; "
           ;; princ-style: no quotes
           (%print-string-raw obj stream)))
      ;; Symbol — CL syms (3-slot), T, NIL, and native MVM symbols
      ;; (1-slot subtag #x50, hash only).  symbolp recognises all four.
      ((symbolp obj)
       (%print-symbol-to-stream obj stream))
      ;; Restart object — a restart-case cell
      ;; (NAME FN REPORT INTERACTIVE TEST :CASE).  Per CLHS 9.1.4.2.3 a
      ;; restart prints, when *print-escape* is NIL, using its :report
      ;; (a string or a function of one stream arg) or, failing that, its
      ;; NAME.  Detect BEFORE the generic cons printer so the restart
      ;; doesn't print as a raw list.
      ((%restart-cell-p obj)
       (if escape
           (progn
             (%print-string-raw "#<RESTART " stream)
             (%write-obj (car obj) stream level nil)
             (%print-char 62 stream))    ; >
           (let ((report (caddr obj)))
             (cond
               ((stringp report) (%print-string-raw report stream))
               ((functionp report) (funcall report stream))
               (t (%write-obj (car obj) stream level nil))))))
      ;; PACKAGE and STREAM are marked conses -- ((%marker :package) . data)
      ;; and ((%marker :stream) type . data) -- so without these arms they reached the
      ;; generic CONS arm and printed their INSIDES: (print *package*) walked
      ;; every symbol alist of the package and of every package it uses, at
      ;; printer speed, which looked like a hang.  CLHS 22.1.3.13 / 21.1.1:
      ;; both print as #<...>, and are not readable.
      ((or (%pkg-p obj) (streamp obj))
       (when preadably
         (error 'print-not-readable :object obj))
       (%print-string-raw "#<" stream)
       (if (%pkg-p obj)
           (progn
             (%print-string-raw "PACKAGE " stream)
             (%write-obj (package-name obj) stream level t))
           (%print-string-raw
            (let ((ty (%stream-type obj)))
              (cond ((eql ty 1) "STRING-INPUT-STREAM")
                    ((eql ty 2) "STRING-OUTPUT-STREAM")
                    ((eql ty 3) "ECHO-STREAM")
                    ((eql ty 4) "TWO-WAY-STREAM")
                    ((eql ty 5) "BROADCAST-STREAM")
                    ((eql ty 6) "CONCATENATED-STREAM")
                    ((eql ty 7) "SYNONYM-STREAM")
                    ((eql ty 8) "FD-STREAM")
                    ((eql ty 9) "FILE-STREAM")
                    (t "STREAM")))
            stream))
       (%print-char 62 stream))
      ;; Native MDA (subtag #x34) — Phase 4 of multi-dim arrays.
      ;; Rank 1 → use the standard `#(...)` vector emitter (the data
      ;; slot is already a real vector or string); rank ≠ 1 → `#nA(...)`.
      ;; The data may be a string (char-element-typed), in which case the
      ;; downstream stringp branch handles it.
      ((%mda-p obj)
       (cond
         ;; *PRINT-READABLY* wins over *PRINT-ARRAY* (as SBCL): a readable
         ;; printer must not emit #<Array> (PRINT.ARRAY.0.11, 2.23).
         ((and (not *print-array*) (not *print-readably*))
          (%print-char 35 stream)
          (%print-char 60 stream)
          (%print-string-raw "Array" stream)
          (%print-char 62 stream))
         ;; #nA cannot say what follows a zero dimension: #2A() reads back
         ;; as (0 0) whatever the array was, so (0 3) is not printable
         ;; readably (CLHS 22.1.3.8; SBCL's answer is its own #A syntax).
         ((and *print-readably*
               (let ((seen0 nil) (bad nil))
                 (dolist (d (%mda-dims obj) bad)
                   (if (eql d 0) (setq seen0 t) (when seen0 (setq bad t))))))
          (error 'print-not-readable :object obj))
         ;; #nA reads back as an array of element type T, so a specialized
         ;; one (other than a bit or character vector, which have their own
         ;; syntax) is not printable readably (CLHS 22.1.3.8; PRINT.ARRAY.0.8,
         ;; 0.11, 2.24 read back a (UNSIGNED-BYTE n) / float array as T).
         ((and *print-readably*
               (not (eq (array-element-type obj) t))
               (not (and (= (length (%mda-dims obj)) 1)
                         (or (%mda-bit-p obj) (stringp obj)
                             (member (array-element-type obj)
                                     '(character base-char bit))))))
          (error 'print-not-readable :object obj))
         (t
          (let ((dims (%mda-dims obj)) (data (%mda-data obj)))
            (cond
              ;; A BIT array (packed bytes, cl-clos.lisp PACKED BIT ARRAYS):
              ;; #*0101 at rank 1 (CLHS 22.1.3.6), else the elements unpacked
              ;; for the #nA emitter.
              ((and (%mda-bit-p obj) dims (null (cdr dims)))
               (%print-char 35 stream) (%print-char 42 stream)
               (let ((n (length obj)) (i 0))
                 (loop (when (>= i n) (return nil))
                   (%print-char (if (eql (aref obj i) 0) 48 49) stream)
                   (setq i (+ i 1)))))
              ((%mda-bit-p obj)
               (let* ((total (array-total-size obj)) (tmp (make-array (max total 1))) (i 0))
                 (loop (when (>= i total) (return nil))
                   (aset tmp i (aref obj i))
                   (setq i (+ i 1)))
                 (%print-md-array-offset dims tmp 0 stream level escape)))
              ;; Rank 1: recurse on the data vector/string (fp aware via
              ;; the user-visible length).  Slice manually to fp when set.
              ((and dims (null (cdr dims)))
               (let ((fp (%mda-fp obj)))
                 (cond
                   ;; DISPLACED: the data slot is the whole displaced-to
                   ;; array, so print this vector's own elements
                   ;; (upstream PRINT.VECTOR.DISPLACED.1-3).
                   ((%mda-displaced obj)
                    (let* ((n (length obj))
                           (tmp (if (stringp data) (make-string n) (make-array n)))
                           (i 0))
                      (loop (when (>= i n) (return nil))
                        (setf (aref tmp i) (aref obj i))
                        (setq i (+ i 1)))
                      (%write-obj tmp stream level escape)))
                   ((or (null fp) (= fp (array-length data)))
                     (%write-obj data stream level escape))
                   (t
                     ;; Build a temp vector / string of fp items and print it.
                     (let ((tmp (if (stringp data)
                                    (%make-string-array fp)
                                    (make-array fp)))
                           (i 0))
                       (loop (when (>= i fp) (return nil))
                         (aset tmp i (if (stringp data)
                                         (if (characterp (aref data i))
                                             (char-code (aref data i))
                                             (aref data i))
                                         (aref data i)))
                         (setq i (+ i 1)))
                       (%write-obj tmp stream level escape))))))
              ;; Rank 0 or rank ≥ 2: full multi-dim emitter.  Honor
              ;; displacement: data slot holds the displaced-to target and
              ;; %mda-offset is the starting row-major index into it.
              (t (let ((off (if (%mda-displaced obj) (%mda-offset obj) 0)))
                   (%print-md-array-offset dims data off stream level escape))))))))
      ;; Package and readtable: both are TAGGED CONSES, so the cons case
      ;; below walked a package into its symbol tables and never returned --
      ;; (print (find-package "CL-USER")) hung, and so did the syntax.lsp
      ;; tests that print a SYMBOL-PACKAGE.  CLHS 22.1.3.13: unreadable.
      ((%pkg-p obj)
       (%print-char 35 stream) (%print-char 60 stream)
       (%print-string-raw "PACKAGE " stream)
       (%print-char 34 stream)
       (%print-string-raw (package-name obj) stream)
       (%print-char 34 stream) (%print-char 62 stream))
      ((readtablep obj)
       (%print-char 35 stream) (%print-char 60 stream)
       (%print-string-raw "READTABLE" stream)
       (%print-char 62 stream))
      ;; A RANDOM STATE is a tagged cons too, ((%marker :random-state) seed).
      ;; Readably (CLHS 22.1.3.10 asks only for similarity) it is a #. form
      ;; that rebuilds the state from its seed; the symbol goes through the
      ;; printer so it carries whatever package prefix reads it back.
      ((random-state-p obj)
       (cond
         ((and preadably *read-eval*)
          (%print-char 35 stream) (%print-char 46 stream)
          (%write-obj-0 (list '%random-state-from-seed (cadr obj)) stream level t))
         (preadably (error 'print-not-readable :object obj))
         (t (%print-string-raw "#<RANDOM-STATE " stream)
            (%print-string-raw (princ-to-string (cadr obj)) stream)
            (%print-char 62 stream))))
      ;; A method record is a tagged cons too (%MAKE-METHOD).
      ((%standard-method-p obj)
       (%print-string-raw "#<STANDARD-METHOD " stream)
       (%write-obj-0 (%method-qualifier obj) stream level t)
       (%print-char 32 stream)
       (%write-obj-0 (%method-specializers obj) stream level t)
       (%print-char 62 stream))
      ;; Cons (list)
      ((consp obj)
       ;; Check *print-level*.  LEVEL is the current depth — nil from
       ;; the top-level entry means "depth 0", not "ignore plev".  CLHS
       ;; 22.1.3.4 says objects at depth N>=*print-level* print as #.
       ;; (print-level.3 / .4 pass plev=0 and expect the top-level
       ;; object itself to be elided.)
       (let ((plev (if *print-readably* nil *print-level*))
             (plen (if *print-readably* nil *print-length*)))
        (cond
         ((and plev (>= (or level 0) plev))
          (%print-char 35 stream))   ; #
         ;; *print-length* = 0: print "(...)" — don't show the car.
         ;; Per CLHS 22.1.3.5 the elision marker stands in for the
         ;; entire elided portion, including the first element.
         ((and plen (= plen 0))
          (%print-char 40 stream)    ; (
          (%print-string-raw "..." stream)
          (%print-char 41 stream))   ; )
         (t
          ;; PLEN/PLEV are read ONCE for the whole list, not per element.
          ;; The per-element recursion below re-enters %write-obj, which
          ;; re-reads every variable, so a rebinding made while printing an
          ;; element is honoured by the NEXT element's own read — what is
          ;; reused here is only the truncation budget of THIS list, which
          ;; CLHS 22.1.3.5/.4 describe in terms of the single enclosing
          ;; object anyway.
          (let ((next-level (if (null level) 1 (+ level 1))))
            (%print-char 40 stream)  ; (
            (%write-obj (car obj) stream next-level escape)
            (let ((tail (cdr obj)) (count 1))
              (loop
                (cond
                  ((null tail) (return nil))
                  ;; Dotted tail (non-nil atom) is the natural end of
                  ;; the list — print " . TAIL" regardless of
                  ;; *print-length*.  CLHS 22.1.3.5 counts cons-elements
                  ;; only; the final dotted atom is not subject to
                  ;; truncation.  (print-length.4 / .6)
                  ((or (not (consp tail)) (%circ-tail-labelled-p tail))
                   (%print-char 32 stream)  ; space
                   (%print-char 46 stream)  ; .
                   (%print-char 32 stream)  ; space
                   (%write-obj tail stream next-level escape)
                   (return nil))
                  ((and plen (>= count plen))
                   (%print-string-raw " ..." stream)
                   (return nil))
                  (t
                   (%print-char 32 stream)  ; space
                   (%write-obj (car tail) stream next-level escape)
                   (setq tail (cdr tail))
                   (setq count (+ count 1))))))
            (%print-char 41 stream))))))  ; )
      ;; A PATHNAME is a %CLOS-INSTANCE vector underneath, so it fell into the
      ;; array clause below and printed as #(%CLOS-INSTANCE PATHNAME ...) --
      ;; under PRINC too, which is how the ASDF interface's PRINC-TO-STRING of a
      ;; *CENTRAL-REGISTRY* pathname never named a directory.  CLHS 22.1.3.11:
      ;; #P"..." with escaping, the namestring without.  Placed just before the
      ;; array clause so no other object pays for the test.
      ((%pathname-obj-p obj)
       ;; Readably only when the namestring parses back to it (as SBCL: a
       ;; type with no name, ".txt", reads back as a NAME).
       (when (and (symbol-value '*print-readably*)
                  (eq (aref obj 1) 'pathname)
                  (let ((back (handler-case (parse-namestring (namestring obj))
                                (error () nil))))
                    (not (and back
                              (equal (pathname-name back) (pathname-name obj))
                              (equal (pathname-type back) (pathname-type obj))))))
         (error 'print-not-readable :object obj))
       (if escape
           (progn (%print-string-raw "#P" stream)
                  (%write-obj (namestring obj) stream level t))
           (%print-string-raw (namestring obj) stream)))
      ;; A class, class proxy, generic function or method combination: an
      ;; object, not the vector it is stored as.  Name in slot 1 for all four.
      ((and (not (consp obj)) (%marked-vector-p obj))
       (let ((m (svref obj 0)))
         (%print-string-raw "#<" stream)
         (%print-string-raw (cond ((or (eq m '%clos-class) (eq m '%class-proxy))
                                   (symbol-name (%class-metaclass-name obj)))
                                  ((eq m '%generic-function) "STANDARD-GENERIC-FUNCTION")
                                  (t "METHOD-COMBINATION"))
                            stream)
         (%print-char 32 stream)
         (%write-obj (svref obj 1) stream level t)
         (%print-string-raw ">" stream)))
      ;; Array/string (non-cons)
      ((arrayp obj)
       (let ((plev (if *print-readably* nil *print-level*))
             (plen (if *print-readably* nil *print-length*)))
        (cond
         ;; *print-level* elision applies to arrays too: at depth
         ;; >= plev, print as "#" with no element walk.  (print-level.3)
         ((and plev (>= (or level 0) plev))
          (%print-char 35 stream))   ; #
         ((and (not *print-array*) (not *print-readably*))
          ;; Print as unreadable (*PRINT-READABLY* wins over *PRINT-ARRAY*)
          (%print-char 35 stream)
          (%print-char 60 stream)
          (%print-string-raw "Array" stream)
          (%print-char 62 stream))
         (t
          ;; Print #(...)
          (let ((len (array-length obj)))
            (%print-char 35 stream)
            (%print-char 40 stream)   ; #(
             (let ((i 0))
               (loop
                 (when (= i len) (return nil))
                 (when (> i 0) (%print-char 32 stream))
                 (when (and plen (>= i plen))
                   (%print-string-raw "..." stream)
                   (return nil))
                 (%write-obj (aref obj i) stream
                             (if (null level) 1 (+ level 1)) escape)
                 (setq i (+ i 1))))
             (%print-char 41 stream))))))  ; ) — close let, t, cond, let, arrayp
      ;; A function: #<FUNCTION NAME> as SBCL prints it (a generic function's
      ;; dispatch stub as #<STANDARD-GENERIC-FUNCTION NAME>), no address, so
      ;; output stays byte-stable.  It printed #<?0> / #<?CLOSURE>.
      ((functionp obj)
       (let ((nm (%function-name obj)))
         (%print-string-raw (if (%gf-stub-p obj)
                                "#<STANDARD-GENERIC-FUNCTION "
                                "#<FUNCTION ")
                            stream)
         (if nm
             (%write-obj nm stream level t)
             (%print-string-raw "{anonymous}" stream))
         (%print-string-raw ">" stream)))
      ;; Anything else — SAY WHAT IT IS.  A bare "#<?>" carried no information
      ;; at all, and this arm is exactly where a broken object arrives: a
      ;; condition whose type-name slot has gone bad prints through here, and
      ;; the report then names nothing.  Print the header SUBTAG, by name when
      ;; it is one the runtime defines and as a decimal otherwise, so two
      ;; different unprintable types can be told apart.
      ;;
      ;; THE FORWARDING CASE IS THE ONE THAT MATTERS.  The Cheney collector
      ;; leaves `new_addr | 0x0F' in a moved object's header word, and
      ;; OBJ-SUBTAG is that word's low byte — so a low nibble of #xF is not a
      ;; subtag at all, it is the tail of a forwarding pointer, and the value
      ;; being printed is a STALE reference to an object the collector already
      ;; moved.  No defined subtag has low nibble #xF (they are #x01/#x10/#x11/
      ;; #x14/#x16/#x30/#x32/#x33/#x40/#x41/#x50/#x51/#x52/#x60/#x61/#x64..66),
      ;; so the test is exact rather than a heuristic.  Printing "STALE" here
      ;; turns "some object I cannot print" into "a GC root was missed", which
      ;; is a different bug report.
      ;;
      ;; Deterministic on purpose: no address is printed, so output stays
      ;; byte-stable across runs and the printing gates keep working.
      (t
       (%print-char 35 stream)   ; #
       (%print-char 60 stream)   ; <
       (%print-char 63 stream)   ; ?
       (let ((st (obj-subtag obj)))
         (cond
           ((= (logand st 15) 15)
            (%print-string-raw "STALE-FORWARDED-" stream)
            (%print-integer-in-base st 10 stream))
           ((= st #x51) (%print-string-raw "FUNCTION" stream))
           ((= st #x52) (%print-string-raw "CLOSURE" stream))
           ((= st #x41) (%print-string-raw "HASH-TABLE" stream))
           ((= st #x16) (%print-string-raw "SAP" stream))
           ((= st #x61) (%print-string-raw "MVM-MODULE" stream))
           ((= st #x11) (%print-string-raw "U8-VECTOR" stream))
           ((= st #x14) (%print-string-raw "U64-VECTOR" stream))
           ((= st #x40) (%print-string-raw "STRUCT" stream))
           ((= st #x50) (%print-string-raw "SYMBOL" stream))
           (t (%print-integer-in-base st 10 stream))))
       (%print-char 62 stream)))))

;;; Float printing helper
(defun %ieee-float-decode-bits (f)
  "Decode IEEE 754 double-precision boxed float (subtag #x60) into
   (sign mant exp) where value = sign * mant * 2^exp, mant is a non-
   negative integer.  Returns (list sign mant exp) — :infinity for inf,
   :nan for NaN, :zero for ±0.0."
  (let* ((hi-u32 (%float-hi32 f))
         (lo (%float-lo32 f))
         (sign-bit (logand (ash hi-u32 -31) 1))
         (exp-biased (logand (ash hi-u32 -20) 2047))
         (mant-hi (logand hi-u32 1048575))
         (mant (logior (ash mant-hi 32) (logand lo 4294967295)))
         (sign (if (= sign-bit 1) -1 1)))
    (cond
      ((and (= exp-biased 0) (= mant 0)) (list sign 0 0))   ; ±0
      ((= exp-biased 2047)
       (if (= mant 0) (list sign :infinity 0) (list sign :nan 0)))
      ((= exp-biased 0)
       ;; subnormal: value = sign * mant * 2^(-1022-52)
       (list sign mant (- 0 (+ 1022 52))))
      (t
       ;; normal: value = sign * (2^52 + mant) * 2^(exp_biased - 1023 - 52)
       (list sign (+ (ash 1 52) mant) (- exp-biased 1075))))))

(defun %ieee-to-num-den (f)
  "Decode IEEE float F into (cons num den) where value = num/den.
   Special values (inf/nan) collapse to (0 . 1).  Both num and den
   are simple integers (modus bignum if needed)."
  (let* ((decoded (%ieee-float-decode-bits f))
         (sign (car decoded))
         (mant (cadr decoded))
         (e    (caddr decoded)))
    (cond
      ((or (eq mant :infinity) (eq mant :nan)) (cons 0 1))
      ((= mant 0) (cons 0 1))
      ((>= e 0) (cons (* sign mant (ash 1 e)) 1))
      (t        (cons (* sign mant) (ash 1 (- 0 e)))))))

(defun %print-fraction-digits (frac-num divisor stream)
  "Print up to 15 significant fractional digits of FRAC-NUM/DIVISOR to STREAM,
   with trailing zeros trimmed.  If all digits are zero, prints a single 0."
  (if (= frac-num 0)
      (%print-char 48 stream)
      (let ((digits nil)
            (rem frac-num)
            (div divisor)
            (count 0)
            (max-digits 15))
        (loop
          (when (or (= rem 0) (= count max-digits)) (return nil))
          (setq rem (* rem 10))
          (setq digits (cons (truncate rem div) digits))
          (setq rem (mod rem div))
          (setq count (+ count 1)))
        ;; digits is in reverse order; reverse + strip trailing zeros.
        (let ((lst digits))   ; reversed → first elt is least significant
          (loop
            (when (or (null lst) (not (= (car lst) 0))) (return nil))
            (setq lst (cdr lst)))
          (if (null lst)
              (%print-char 48 stream)
              (dolist (digit (reverse lst))
                (%print-char (+ 48 digit) stream)))))))

;;; ------------------------------------------------------------------
;;; Dragon4 free-format shortest round-trip float printer (CLHS 22.1.3.1.3)
;;;
;;; Given a positive IEEE value as MANT * 2^EXP (MANT,EXP integers, MANT
;;; the significand from %ieee-float-decode-bits), produce the SHORTEST
;;; sequence of decimal digits D1 D2 ... Dn together with an integer K
;;; such that  value = 0.D1D2...Dn * 10^K  and reading that decimal back
;;; reproduces the SAME float.  This is the Steele & White / Dragon4
;;; free-format algorithm (FPP2).
;;;
;;; PRECISION HANDLING: Modus stores every float as an IEEE double (subtag
;;; #x60), but its reader yields single-float-precision values (the source
;;; literal 1.2 becomes the double-widened single 1.2f0 = 1.2000000476...).
;;; A double-precision shortest decimal of that value would be the long
;;; "1.2000000476837158" string.  To recover "1.2" we first STRIP trailing
;;; zero bits from the significand: a widened single has >=29 trailing zero
;;; bits, so stripping leaves <=24 significant bits and the half-ulp gaps
;;; used by Dragon4 become the SINGLE-float gaps — exactly the precision at
;;; which the value round-trips.  A genuine 53-bit double (e.g. an epsilon
;;; constant) has no trailing zeros, so stripping is a no-op and full
;;; double precision is preserved.
;;; ------------------------------------------------------------------

(defun %float-bit-length (n)
  "Number of significant bits in non-negative integer N (0 -> 0)."
  (let ((c 0) (tmp n))
    (loop
      (when (= tmp 0) (return nil))
      (setq tmp (ash tmp -1))
      (setq c (+ c 1)))
    c))

(defun %dragon4-digits (mant exp &rest prec-arg)
  "MANT * 2^EXP with MANT>0 (MANT the 53-bit IEEE-double significand).
   Returns (cons digit-list k) where the value equals 0.<digits> * 10^k
   and the digit list is the shortest decimal that round-trips to this
   float.  PREC-ARG (optional) is the TRUE precision in bits — 24 for a
   single, 53 for a double — taken from the float's subtag (N1.5 typed
   floats).  When omitted, falls back to a heuristic: a value whose low 29
   significand bits are all zero is GUESSED to be a single (1.2 -> \"1.2\").
   The heuristic is WRONG for a large double that happens to have a short
   significand (e.g. 2^50, a power of two), which is why callers should pass
   the real precision; a genuine 53-bit double then keeps full precision."
  (let* ((f mant) (e exp) (p 53)
         (prec (and prec-arg (car prec-arg)))
         (want-single (if prec
                          (= prec 24)
                          (and (>= (%float-bit-length f) 53)
                               (= (logand f 536870911) 0)))))
    ;; Reduce to a 24-bit significand only when single precision is wanted
    ;; AND the low 29 bits are actually zero (true for any real single).
    (when (and want-single
               (>= (%float-bit-length f) 53)
               (= (logand f 536870911) 0))   ; 536870911 = (1<<29)-1
      (setq f (ash f -29))
      (setq e (+ e 29))
      (setq p 24))
    (let* ((f-is-pow2 (= f (ash 1 (- p 1))))
           (r 0) (s 0) (m+ 0) (m- 0))
      ;; FPP2 scaling: set up R/S/M+/M- per Steele&White.  When the
      ;; significand is an exact power of two the gap to the next-lower
      ;; float is half the gap to the next-higher one (asymmetric).
      (if (>= e 0)
          (let ((be (ash 1 e)))
            (if (not f-is-pow2)
                (progn (setq r (* f be 2)) (setq s 2)
                       (setq m+ be) (setq m- be))
                (progn (setq r (* f be 4)) (setq s 4)
                       (setq m+ (* be 2)) (setq m- be))))
          (let ((se (ash 1 (- 0 e))))
            (if (not f-is-pow2)
                (progn (setq r (* f 2)) (setq s (* se 2))
                       (setq m+ 1) (setq m- 1))
                (progn (setq r (* f 4)) (setq s (* se 4))
                       (setq m+ 2) (setq m- 1)))))
      ;; Estimate/scale K so that (R + M+)/S is in [1/10, 1).
      (let ((k 0))
        (loop
          (when (not (> (+ r m+) s)) (return nil))
          (setq s (* s 10))
          (setq k (+ k 1)))
        (loop
          (when (not (< (* (+ r m+) 10) s)) (return nil))
          (setq r (* r 10)) (setq m+ (* m+ 10)) (setq m- (* m- 10))
          (setq k (- k 1)))
        ;; Generate digits.
        (let ((digits nil) (done nil))
          (loop
            (when done (return nil))
            (setq r (* r 10)) (setq m+ (* m+ 10)) (setq m- (* m- 10))
            (let* ((d (truncate r s))
                   (nr (mod r s)))
              (setq r nr)
              (let ((low (< r m-))
                    (high (> (+ r m+) s)))
                (if (or low high)
                    (let ((dd (cond
                                ((and low (not high)) d)
                                ((and high (not low)) (+ d 1))
                                ((not (> (* r 2) s)) d)
                                (t (+ d 1)))))
                      (setq digits (cons dd digits))
                      (setq done t))
                    (setq digits (cons d digits))))))
          (cons (reverse digits) k))))))

(defun %print-float-digits (digits k stream marker)
  "Render DIGITS (list of 0-9 ints) with decimal point so that value =
   0.<digits> * 10^K, choosing positional vs exponential per the CL free
   format.  Assumes sign already emitted and DIGITS non-empty.  MARKER is
   the exponent-marker char code used when the float's declared type differs
   from *read-default-float-format* (forces a `<marker>0' suffix even in
   positional notation, per CLHS 22.1.3.1.3); NIL means the type matches the
   default — plain `e' and no positional suffix."
  (let ((ndig (length digits)))
    (cond
      ;; Positional notation when -2 <= k <= 7 (matches the common CL printer
      ;; threshold: 1000000.0 positional, 1.0e7 exponential; 0.001 positional,
      ;; 1.0e-4 exponential).
      ((and (>= k -2) (<= k 7))
       (cond
         ((<= k 0)
          ;; 0.<zeros><digits>
          (%print-char 48 stream)   ; 0
          (%print-char 46 stream)   ; .
          (let ((z (- 0 k)))
            (loop (when (<= z 0) (return nil))
                  (%print-char 48 stream) (setq z (- z 1))))
          (dolist (d digits) (%print-char (+ 48 d) stream)))
         ((>= k ndig)
          ;; <digits><zeros>.0
          (dolist (d digits) (%print-char (+ 48 d) stream))
          (let ((z (- k ndig)))
            (loop (when (<= z 0) (return nil))
                  (%print-char 48 stream) (setq z (- z 1))))
          (%print-char 46 stream)   ; .
          (%print-char 48 stream))  ; 0
         (t
          ;; first k digits, '.', rest
          (let ((i 0))
            (dolist (d digits)
              (when (= i k) (%print-char 46 stream))
              (%print-char (+ 48 d) stream)
              (setq i (+ i 1))))))
       ;; Type differs from default → append marker + 0 exponent (1.0d0).
       (when marker
         (%print-char marker stream)
         (%print-char 48 stream)))   ; 0
      (t
       ;; Exponential: D.DDDD<marker><exp>, exp = k-1.
       (let ((first t))
         (dolist (d digits)
           (%print-char (+ 48 d) stream)
           (when first
             (%print-char 46 stream)   ; .
             (setq first nil))))
       ;; If only one digit, we printed "D." — add trailing 0.
       (when (= ndig 1) (%print-char 48 stream))
       (%print-char (if marker marker 101) stream)   ; marker or `e'
       (let ((ex (- k 1)))
         (when (< ex 0)
           (%print-char 45 stream)   ; -
           (setq ex (- 0 ex)))
         (%print-decimal-to-stream ex stream))))))

(defun %float-width-class (name)
  "Modus aliases short==single and long==double in VALUE, so a float and the
   default format are the SAME printed format when they share a width class.
   NAME is a float-type symbol-name string."
  (if (or (string= name "DOUBLE-FLOAT") (string= name "LONG-FLOAT"))
      :double
      :single))

(defun %float-print-marker (f)
  "Exponent-marker char code for float F per CLHS 22.1.3.1.3: NIL when F's
   format matches *read-default-float-format* (print bare / plain e), else
   the type-specific marker (s/f/d/l).  Compares by WIDTH CLASS, not exact
   type name: short==single and long==double in Modus, so e.g. a single value
   prints bare when the default is short-float.  *read-default-float-format*
   is bound by user code to a symbol that need not be EQ to a literal here,
   so name-based comparison is required."
  (let* ((ty   (%float-declared-type f))
         (tyn  (symbol-name ty))
         (def  *read-default-float-format*)
         (defn (if (symbolp def) (symbol-name def) "SINGLE-FLOAT")))
    (if (eq (%float-width-class tyn) (%float-width-class defn))
        nil
        ;; short and long are single and double here, and print with
        ;; their markers so they read back as the same format (SBCL)
        (cond ((eq ty 'single-float) 102)   ; f
              ((eq ty 'short-float)  102)   ; f
              ((eq ty 'double-float) 100)   ; d
              ((eq ty 'long-float)   100)   ; d
              (t 100)))))

(defun float-to-string (f)
  "Convert boxed float to printed decimal representation.
   Handles both IEEE-bit subtag #x60 floats (produced by reader,
   %float-from-int, SSE2 :fadd/etc.) and legacy 2-slot rational-form
   floats (subtag #x32 with [signed-mantissa, divisor] slots).  Result
   is rendered as N.D where the integer part is always present and a
   single trailing 0 is printed when the fractional part is exactly 0."
  (let ((s (make-string-output-stream))
        (subtag (obj-subtag f)))
    (cond
      ((or (= subtag 96) (and (>= subtag 100) (<= subtag 102)))   ; #x60 + #x64..#x66 IEEE-payload floats
       ;; Real IEEE float: decode bits, render via Dragon4 free-format.
       ;; (Per-type precision + exponent marker land in N1.5; this gate
       ;;  just ensures single/short/long subtags decode like double.)
       (let* ((decoded (%ieee-float-decode-bits f))
              (sign (car decoded))
              (mant (cadr decoded))
              (e    (caddr decoded))
              (neg  (< sign 0)))
         (cond
           ;; ±0.0
           ((or (eq mant :infinity) (eq mant :nan) (= mant 0))
            (when neg (%print-char 45 s))
            (cond
              ((eq mant :infinity)
               ;; No reader syntax; emit a recognizable token.
               (%print-string-raw "#.float-infinity" s))
              ((eq mant :nan)
               (%print-string-raw "#.float-nan" s))
              (t
               ;; 0.0 — with a type marker when type != default (0.0d0 etc.)
               (%print-char 48 s) (%print-char 46 s) (%print-char 48 s)
               (let ((mk (%float-print-marker f)))
                 (when mk (%print-char mk s) (%print-char 48 s))))))
           (t
            (when neg (%print-char 45 s))
            (let* ((dk (%dragon4-digits mant e (if (single-float-p f) 24 53)))
                   (digits (car dk))
                   (k      (cdr dk)))
              (%print-float-digits digits k s (%float-print-marker f)))))))
      (t
       ;; Legacy [signed-mant, divisor] rational-form (subtag #x32).
       (let* ((smant (aref f 0))
              (divisor (aref f 1))
              (neg (< smant 0))
              (mant (if neg (- 0 smant) smant)))
         (when neg (%print-char 45 s))
         (let ((int-part (truncate mant divisor))
               (frac-num (mod mant divisor)))
           (%print-decimal-to-stream int-part s)
           (%print-char 46 s)
           (%print-fraction-digits frac-num divisor s)))))
    (get-output-stream-string s)))

(defun %print-float-to-stream (f stream escape)
  (let ((s (float-to-string f)))
    (if (stringp s)
        (%print-string-raw s stream)
        (%print-string-raw "0.0" stream))))

;;; write-to-stream: write OBJ to STREAM (prin1 style, escape=t)
(defun write-to-stream (obj stream)
  (%write-obj obj stream nil t))

;;; princ-to-stream: write OBJ to STREAM (princ style, escape=nil)
(defun princ-to-stream (obj stream)
  (%write-obj obj stream nil nil))

;;; write-to-string: return printed representation as string
(defun %write-kwargs-valid-p (args)
  "Validate a write/write-to-string keyword tail per CLHS 3.4.1.4:
   even length, every key a recognised printer keyword (unless
   :allow-other-keys is non-nil).  Signals PROGRAM-ERROR via the caller
   when invalid.  Returns T when OK, NIL when invalid."
  (let ((allow-other nil) (allow-other-set nil))
    ;; First scan for an :allow-other-keys non-nil (leftmost wins).
    (let ((scan args))
      (loop
        (when (or (null scan) (null (cdr scan))) (return))
        (when (and (eq (car scan) :allow-other-keys) (not allow-other-set))
          (setq allow-other-set t)
          (when (cadr scan) (setq allow-other t)))
        (setq scan (cddr scan))))
    (let ((rest args))
      (loop
        (when (null rest) (return t))
        ;; Odd-length tail ⇒ malformed plist ⇒ program-error.
        (when (null (cdr rest)) (return nil))
        (let ((k (car rest)))
          (unless (or allow-other
                      (eq k :escape) (eq k :base) (eq k :radix) (eq k :case)
                      (eq k :level) (eq k :length) (eq k :circle) (eq k :gensym)
                      (eq k :array) (eq k :readably) (eq k :stream)
                      (eq k :pretty) (eq k :lines) (eq k :miser-width)
                      (eq k :right-margin) (eq k :pprint-dispatch)
                      (eq k :allow-other-keys))
            (return nil)))
        (setq rest (cddr rest))))))

(defun write-to-string (obj &rest args)
  "Return string representation of OBJ. Keyword args override *print-* vars."
  ;; CLHS: a malformed (odd-length) or unrecognised keyword tail signals
  ;; PROGRAM-ERROR (write-to-string.error.2/3).
  (unless (%write-kwargs-valid-p args) (%signal-program-error))
  ;; NO KEYWORD ARGS -- which is how WRITE-TO-STRING is almost always called,
  ;; and how PRIN1-TO-STRING and PRINC-TO-STRING always call it.  The general
  ;; path below reads ten printer specials into lexicals, scans an empty
  ;; argument list, and then dynamically REBINDS all ten to the values it has
  ;; just read out of them.  Binding a special to its own value is a no-op
  ;; that costs a global write and an unwind-protect frame apiece, and the
  ;; printer never assigns a *PRINT-* variable (the only SETQs of those names
  ;; in the tree are cl-reader.lisp's boot-time defaults), so the bindings
  ;; cannot be observed.  Two reads, and go.
  (when (null args)
    (return-from write-to-string
      (let ((s (make-string-output-stream)))
        (%write-obj obj s nil (if *print-readably* t *print-escape*))
        (get-output-stream-string s))))
  (let ((s (make-string-output-stream)))
    ;; Parse keyword args
    (let ((escape *print-escape*)
          (base *print-base*)
          (radix *print-radix*)
          (pcase *print-case*)
          (level *print-level*)
          (length *print-length*)
          (circle *print-circle*)
          (gensym *print-gensym*)
          (array *print-array*)
          (readably *print-readably*)
          (stream-arg nil))
      ;; CLHS 3.4.1.4: repeated keyword args ⇒ LEFTMOST pair wins.  Track
      ;; per-key seen flags so (write-to-string 4 :base 10 :base 2) ⇒ "4".
      (let ((rest args)
            (s-escape nil) (s-base nil) (s-radix nil) (s-case nil) (s-level nil)
            (s-length nil) (s-circle nil) (s-gensym nil) (s-array nil)
            (s-readably nil) (s-stream nil))
        (loop
          (when (null rest) (return nil))
          (let ((key (car rest)) (val (cadr rest)))
            (cond
              ((eq key :escape)   (unless s-escape   (setq escape val)     (setq s-escape t)))
              ((eq key :base)     (unless s-base     (setq base val)       (setq s-base t)))
              ((eq key :radix)    (unless s-radix    (setq radix val)      (setq s-radix t)))
              ((eq key :case)     (unless s-case     (setq pcase val)      (setq s-case t)))
              ((eq key :level)    (unless s-level    (setq level val)      (setq s-level t)))
              ((eq key :length)   (unless s-length   (setq length val)     (setq s-length t)))
              ((eq key :circle)   (unless s-circle   (setq circle val)     (setq s-circle t)))
              ((eq key :gensym)   (unless s-gensym   (setq gensym val)     (setq s-gensym t)))
              ((eq key :array)    (unless s-array    (setq array val)      (setq s-array t)))
              ((eq key :readably) (unless s-readably (setq readably val)   (setq s-readably t)))
              ((eq key :stream)   (unless s-stream   (setq stream-arg val) (setq s-stream t)))
              ((eq key :pretty)   nil)  ; ignore
              ((eq key :lines)    nil)  ; ignore
              ((eq key :miser-width) nil)
              ((eq key :right-margin) nil)
              ((eq key :pprint-dispatch) nil)))
          (setq rest (cddr rest))))
      ;; Temporarily bind print variables
      (let ((*print-escape* escape)
            (*print-base* base)
            (*print-radix* radix)
            (*print-case* pcase)
            (*print-level* level)
            (*print-length* length)
            (*print-circle* circle)
            (*print-gensym* gensym)
            (*print-array* array)
            (*print-readably* readably))
        (declare (special *print-escape* *print-base* *print-radix* *print-case*
                          *print-level* *print-length* *print-circle* *print-gensym*
                          *print-array* *print-readably*))
        (%write-obj obj s nil (if readably t escape))))
    (get-output-stream-string s)))

(defun prin1-to-string (obj)
  (let ((*print-escape* t))
    (declare (special *print-escape*))
    (write-to-string obj)))

(defun princ-to-string (obj)
  (let ((*print-escape* nil)
        (*print-readably* nil))
    (declare (special *print-escape* *print-readably*))
    (write-to-string obj)))

;;; Write OBJ to STREAM, respecting *print-* vars and keyword args
(defun %write-to-stream-with-keys (obj stream args)
  "Write OBJ to STREAM with keyword arg overrides."
  ;; Same no-args fast path as WRITE-TO-STRING above, and for the same
  ;; reason: with no overrides the ten bindings below each bind a special to
  ;; the value it already holds.
  (when (null args)
    (return-from %write-to-stream-with-keys
      (%write-obj obj stream nil (if *print-readably* t *print-escape*))))
  (let ((escape *print-escape*)
        (base *print-base*)
        (radix *print-radix*)
        (pcase *print-case*)
        (level *print-level*)
        (length *print-length*)
        (circle *print-circle*)
        (gensym *print-gensym*)
        (array *print-array*)
        (readably *print-readably*))
    ;; CLHS 3.4.1.4: for repeated keyword args the LEFTMOST pair is used.
    ;; Track per-key "seen" flags so a later duplicate cannot override the
    ;; first (e.g. (write-to-string 4 :base 10 :base 2) ⇒ base 10, "4").
    (let ((rest args)
          (s-escape nil) (s-base nil) (s-radix nil) (s-case nil) (s-level nil)
          (s-length nil) (s-circle nil) (s-gensym nil) (s-array nil)
          (s-readably nil))
      (loop
        (when (null rest) (return nil))
        (let ((key (car rest)) (val (cadr rest)))
          (cond
            ((eq key :escape)   (unless s-escape   (setq escape val)   (setq s-escape t)))
            ((eq key :base)     (unless s-base     (setq base val)     (setq s-base t)))
            ((eq key :radix)    (unless s-radix    (setq radix val)    (setq s-radix t)))
            ((eq key :case)     (unless s-case     (setq pcase val)    (setq s-case t)))
            ((eq key :level)    (unless s-level    (setq level val)    (setq s-level t)))
            ((eq key :length)   (unless s-length   (setq length val)   (setq s-length t)))
            ((eq key :circle)   (unless s-circle   (setq circle val)   (setq s-circle t)))
            ((eq key :gensym)   (unless s-gensym   (setq gensym val)   (setq s-gensym t)))
            ((eq key :array)    (unless s-array    (setq array val)    (setq s-array t)))
            ((eq key :readably) (unless s-readably (setq readably val) (setq s-readably t)))
            ((eq key :stream)   nil)  ; already handled
            ((eq key :pretty)   nil)
            ((eq key :lines)    nil)
            ((eq key :miser-width) nil)
            ((eq key :right-margin) nil)
            ((eq key :pprint-dispatch) nil)
            ((eq key :allow-other-keys) nil)))
        (setq rest (cddr rest))))
    (let ((*print-escape* escape)
          (*print-base* base)
          (*print-radix* radix)
          (*print-case* pcase)
          (*print-level* level)
          (*print-length* length)
          (*print-circle* circle)
          (*print-gensym* gensym)
          (*print-array* array)
          (*print-readably* readably))
      (declare (special *print-escape* *print-base* *print-radix* *print-case*
                        *print-level* *print-length* *print-circle* *print-gensym*
                        *print-array* *print-readably*))
      (%write-obj obj stream nil (if readably t escape)))))

(defun prin1 (&rest all)
  ;; CLHS: prin1 takes (object &optional output-stream).  Missing OBJECT
  ;; or a 3rd arg signals PROGRAM-ERROR (prin1.error.1/2).
  (when (or (null all) (cddr all)) (%signal-program-error))
  (let ((obj (car all))
        (stream-arg (cdr all)))
    (let ((stream (%resolve-output-stream (if stream-arg (car stream-arg) nil)))
          (*print-escape* t))
      (declare (special *print-escape*))
      (%write-obj obj stream nil t)
      obj)))

(defun princ (&rest all)
  ;; CLHS: princ takes (object &optional output-stream).  Missing OBJECT
  ;; or a 3rd arg signals PROGRAM-ERROR (princ.error.1/2).
  (when (or (null all) (cddr all)) (%signal-program-error))
  (let ((obj (car all))
        (stream-arg (cdr all)))
    (let ((stream (%resolve-output-stream (if stream-arg (car stream-arg) nil)))
          (*print-escape* nil)
          (*print-readably* nil))
      (declare (special *print-escape* *print-readably*))
      (%write-obj obj stream nil nil)
      obj)))

(defun write (obj &rest args)
  "Write OBJ with keyword args controlling print vars.  Per CLHS
   3.4.1.4 validates kwarg shape — odd-length / unknown keys
   (without :allow-other-keys T) signal program-error."
  ;; Leftmost-wins on :allow-other-keys per CLHS 3.4.1.4.1.
  (let ((allow-other nil) (allow-other-set nil))
    (let ((scan args))
      (loop (when (or (null scan) (null (cdr scan))) (return))
        (when (and (eq (car scan) :allow-other-keys) (not allow-other-set))
          (setq allow-other-set t)
          (when (cadr scan) (setq allow-other t)))
        (setq scan (cddr scan))))
    (let ((vp args))
      (loop
        (when (null vp) (return))
        (when (null (cdr vp)) (%signal-program-error) (return))
        (let ((k (car vp)))
          (unless (or (member k '(:stream :escape :base :radix :case :level :length
                                  :circle :gensym :array :readably :pretty :lines
                                  :miser-width :right-margin :pprint-dispatch
                                  :allow-other-keys))
                      allow-other)
            (%signal-program-error)
            (return)))
        (setq vp (cddr vp)))))
  ;; Parse :stream keyword
  (let ((stream *standard-output*))
    (let ((rest args))
      (loop
        (when (null rest) (return nil))
        (when (eq (car rest) :stream)
          (setq stream (cadr rest))
          (return nil))
        (setq rest (cddr rest))))
    (let ((s (%resolve-output-stream stream)))
      ;; Remove :stream from args for %write-to-stream-with-keys
      (let ((filtered-args nil) (rest args))
        (loop
          (when (null rest) (return nil))
          (if (eq (car rest) :stream)
              (setq rest (cddr rest))
              (progn
                (setq filtered-args (cons (car rest) filtered-args))
                (when (cdr rest)
                  (setq filtered-args (cons (cadr rest) filtered-args)))
                (setq rest (cddr rest)))))
        (%write-to-stream-with-keys obj s (nreverse filtered-args))))
    obj))

(defun print (&rest all)
  ;; CLHS: print takes (object &optional output-stream).  Missing OBJECT
  ;; or a 3rd arg signals PROGRAM-ERROR (print.error.1/2).
  (when (or (null all) (cddr all)) (%signal-program-error))
  (let ((obj (car all))
        (stream-arg (cdr all)))
    (let ((stream (%resolve-output-stream (if stream-arg (car stream-arg) nil)))
          (*print-escape* t))
      (declare (special *print-escape*))
      (%write-char-to-stream 10 stream)  ; newline first
      (%write-obj obj stream nil t)
      (%write-char-to-stream 32 stream)  ; trailing space
      obj)))

;;; ============================================================
;;; Pretty-printer core: pprint-logical-block / pprint-pop /
;;; pprint-exit-if-list-exhausted machinery.
;;;
;;; The innermost block's state lives at the head of *%pp-ctx*, a
;;; stack of state arrays #(stream list count listp).  The
;;; pprint-logical-block macro (expanded by the build-side rewriter
;;; in build-x64-linux.lisp) calls %pprint-lb-begin to push a fresh
;;; state, runs the body inside a CATCH :%pp-tag, then calls
;;; %pprint-lb-end to pop — so there is no fragile rebinding of
;;; multiple non-CLHS specials.  pprint-pop / pprint-exit read the
;;; head state via the helpers below.
;;;
;;; #214: the tag is a KEYWORD, not a quoted %PP-TAG symbol.  The CATCH is
;;; emitted by the rewriter INTO a corpus file's own text, so it is read
;;; in whatever package that file declares — CL-TEST for
;;; pprint-exit-if-list-exhausted.lsp — while the THROWs below are read
;;; here, in MODUS.MVM.  Since #211 made symbol identity per-package,
;;; CL-TEST::%PP-TAG and MODUS.MVM::%PP-TAG are different objects, and
;;; CATCH compares tags with EQL: every throw escaped its own block as an
;;; uncaught SIMPLE-ERROR "throw".  A keyword prints as :%PP-TAG and reads
;;; back to the one interned keyword object from any package, so the tag
;;; is package-proof by construction.
;;;
;;;   state slot 0  resolved output stream
;;;   state slot 1  remaining list being iterated by pprint-pop
;;;   state slot 2  number of elements already popped (or :DONE for atoms)
;;;   state slot 3  T when the block object was a list (vs atom)
;;; ============================================================

(defvar *%pp-ctx* nil)    ; stack of block-state arrays
(defvar *%pp-level* 0)    ; current nesting depth (for *print-level*)

(defun %pp-check-string (x)
  "Signal a type-error unless X is a string (or NIL, meaning default)."
  (when (and x (not (stringp x)))
    (%signal-type-error x 'string))
  x)

(defun %pp-check-supplied-string (x)
  "X, a PPRINT-LOGICAL-BLOCK :PREFIX / :SUFFIX / :PER-LINE-PREFIX that was
   supplied: a TYPE-ERROR unless it is a string (NIL is not one)."
  (if (stringp x) x (%signal-type-error x 'string)))

(defun %pp-list-arg-p (obj)
  "T if OBJ is a proper-or-dotted list (cons) or NIL — i.e. pprint-pop
   should iterate it.  A non-list object is written as-is by the block
   and pprint-pop returns it once."
  (or (null obj) (consp obj)))

(defun %pp-level-deep-p ()
  "T when the current logical-block nesting depth (*%pp-level*) has met
   or exceeded *print-level* — i.e. this block prints as '#'."
  (declare (special *print-level*))
  (let ((lvl *print-level*)
        (d (or *%pp-level* 0)))
    (and lvl (integerp lvl) (>= d lvl))))

(defun %pplb-write-prefix (stream obj prefix per-line-prefix)
  "Simple-form prefix writer.  CLHS: the prefix/suffix are written only
   when OBJ is a list (cons or NIL); for a non-list OBJ they are omitted
   and OBJ is printed directly.  Always validates the string args."
  (%pp-check-string prefix)
  (%pp-check-string per-line-prefix)
  (when (%pp-list-arg-p obj)
    (let ((p (or prefix per-line-prefix)))
      (when (and p (> (length p) 0))
        (write-string p stream))))
  nil)

(defun %pplb-write-suffix (stream obj suffix)
  "Simple-form suffix writer (see %pplb-write-prefix)."
  (%pp-check-string suffix)
  (when (and (%pp-list-arg-p obj) suffix (> (length suffix) 0))
    (write-string suffix stream))
  nil)

(defun %pprint-lb-begin (stream list prefix per-line-prefix)
  "Begin a logical block; returns the stream the BODY must write to.  See
   %PP-BEGIN (the layout engine below)."
  (%pp-begin stream list prefix per-line-prefix))

(defun %pprint-lb-end (stream suffix)
  "End a logical block (writes nothing itself: the suffix is laid out with
   the rest of the block when the outermost block closes)."
  (%pp-end stream suffix))

(defun %pprint-pop-fn ()
  "pprint-pop: return the next element of the current logical block's
   list, honoring *print-length*.  For a non-list block object, return
   it once.  Writes the dotted '. tail' or '...' marker and throws to
   %pp-tag when iteration must stop."
  (declare (special *print-length*))
  ;; CLHS: pprint-pop outside a pprint-logical-block is an error.  This used
  ;; to return NIL, which the corpus never noticed because the tag mismatch
  ;; (see the header note) left blocks un-popped: *%pp-ctx* still held a stale
  ;; exhausted state, so pprint-pop.error.1 got its error from THAT.  With the
  ;; tag fixed, blocks unwind and the stack is genuinely empty here — so the
  ;; real requirement has to be met rather than met by accident.
  (when (null *%pp-ctx*)
    (error "pprint-pop used outside a pprint-logical-block"))
  (let ((st (car *%pp-ctx*)))
    (if (null st)
        nil
        (let ((stream (aref st 0))
              (plen *print-length*))
          (if (not (aref st 3))
              ;; Block object was an atom: yield it once.
              (let ((cnt (aref st 2)))
                (if (eq cnt :done)
                    nil
                    (progn (aset st 2 :done) (aref st 1))))
              ;; Block object is a (possibly dotted) list.
              (let ((lst (aref st 1))
                    (cnt (aref st 2)))
                ;; SBCL's order (CLHS 22.4 PPRINT-POP): a dotted tail first,
                ;; written ". tail" -- the caller has already written the
                ;; separating space -- then *PRINT-LENGTH* (ignored when
                ;; printing readably), then pop, counting even a pop of an
                ;; empty list (upstream PPRINT-POP.5-9,
                ;; PPRINT-EXIT-IF-LIST-EXHAUSTED.3/4).
                (cond
                  ((not (listp lst))
                   (write-string ". " stream)
                   (%write-obj lst stream nil t)
                   (throw :%pp-tag nil))
                  ((and plen (integerp plen) (>= cnt plen)
                        (not (symbol-value '*print-readably*)))
                   (write-string "..." stream)
                   (throw :%pp-tag nil))
                  ;; first *PRINT-CIRCLE* pass: a rest reached again is shared
                  ((and *%circ-scan-mode* *%circ-table* (> cnt 0) (consp lst)
                        (gethash lst *%circ-table*))
                   (setf (gethash lst *%circ-table*) :shared)
                   (throw :%pp-tag nil))
                  ;; the rest of the list is a labelled (shared) object:
                  ;; ". #n#" or ". #n=(...)" (CLHS PPRINT-POP; PPRINT-FILL.14)
                  ((and (not *%circ-scan-mode*) (> cnt 0) (consp lst)
                        (%circ-tail-labelled-p lst))
                   (write-string ". " stream)
                   (%write-obj lst stream nil t)
                   (throw :%pp-tag nil))
                  (t
                   (when (and *%circ-scan-mode* *%circ-table* (> cnt 0) (consp lst))
                     (setf (gethash lst *%circ-table*) :seen))
                   (aset st 1 (cdr lst))
                   (aset st 2 (+ cnt 1))
                   (car lst)))))))))

(defun %pprint-exit-fn ()
  "pprint-exit-if-list-exhausted: throw to %pp-tag when the current
   block's list is exhausted, or *print-length* reached (emitting
   '...').  Returns NIL otherwise."
  (declare (special *print-length*))
  ;; CLHS: pprint-exit-if-list-exhausted outside a pprint-logical-block is an
  ;; error — see the note in %pprint-pop-fn for why this was previously
  ;; satisfied only by leaked block state.
  (when (null *%pp-ctx*)
    (error "pprint-exit-if-list-exhausted used outside a pprint-logical-block"))
  (let ((st (car *%pp-ctx*)))
    (when (and st (aref st 3))
      (let ((lst (aref st 1))
            (cnt (aref st 2))
            (plen *print-length*))
        (declare (ignore cnt plen))
        ;; Only an EMPTY list exits here; *PRINT-LENGTH* is PPRINT-POP's
        ;; to enforce, after the caller's separator ("{1 ...}", not "{1...}").
        (when (null lst) (throw :%pp-tag nil)))))
  nil)

;;; ============================================================
;;; Pretty-printer LAYOUT ENGINE (CLHS 22.2).
;;;
;;; The outermost logical block on a stream CAPTURES: its body writes to a
;;; private string-output stream, and every block start/end, conditional
;;; newline, indentation and tab is recorded as a TOKEN between the runs of
;;; captured text.  When the outermost block closes, the whole block is
;;; known, so the break decisions are made by a small tree renderer instead
;;; of streaming XP: linear/fill/miser/mandatory newlines, :block/:current
;;; indentation, per-line prefixes, the four pprint-tab kinds, miser style,
;;; *print-right-margin* (default 80), *print-miser-width* and *print-lines*.
;;; A literal #\Newline in the body is a :LITERAL break (mandatory, keeps
;;; trailing blanks, re-emits only the per-line prefixes) as in SBCL.
;;; Before this, logical blocks wrote straight through and every
;;; pprint-newline was an unconditional newline (or nothing).
;;;
;;; capture record  #(target capture-stream tokens(reversed) depth start-col)
;;; tokens          (:text . "s") (:start prefix per-line-prefix)
;;;                 (:end suffix) (:nl kind) (:ind kind n) (:tab kind n inc)
;;; ============================================================

(defvar *%ppx-stack* nil)

(defun %ppx-current (stream)
  "The capture record whose private stream is STREAM, or NIL."
  (let ((c *%ppx-stack*))
    (loop
      (when (null c) (return nil))
      (when (eq (aref (car c) 1) stream) (return (car c)))
      (setq c (cdr c)))))

(defun %ppx-flush (rec)
  (let ((txt (get-output-stream-string (aref rec 1))))
    (when (> (length txt) 0)
      (aset rec 2 (cons (cons :text txt) (aref rec 2))))))

(defun %ppx-record (rec tok)
  (%ppx-flush rec)
  (aset rec 2 (cons tok (aref rec 2))))

(defun %pp-level-exceeded-p ()
  "T when a new logical block would exceed *PRINT-LEVEL* (prints as #)."
  (let ((lvl (symbol-value '*print-level*)))
    (and lvl (integerp lvl) (>= (length *%pp-ctx*) lvl))))

(defun %ppx-simple (str)
  "STR as a simple string (a prefix/suffix may carry a fill pointer, CLHS
   allows any string -- pprint-logical-block.8), or NIL."
  (if str (let ((out (make-string-output-stream))) (write-string str out)
               (get-output-stream-string out))
      nil))

(defun %pp-begin (stream obj prefix per-line-prefix)
  (%pp-check-string prefix)
  (%pp-check-string per-line-prefix)
  (let* ((s (%resolve-output-stream stream))
         (rec (%ppx-current s))
         (outer (null rec)))
    (when (null rec)
      (setq rec (make-array 5))
      (aset rec 0 s)
      (aset rec 1 (make-string-output-stream))
      (aset rec 2 nil)
      (aset rec 3 0)
      (aset rec 4 (or (%stream-column s) 0))
      (setq *%ppx-stack* (cons rec *%ppx-stack*)))
    ;; the first *PRINT-CIRCLE* pass lays out into nothing
    (when (and outer *%circ-scan-mode*)
      (aset rec 0 (make-string-output-stream)))
    ;; *PRINT-CIRCLE* (CLHS 22.1.3): a block that is not inside a printing
    ;; call starts the scan itself, and a shared block object is written
    ;; with its #n= label (PPRINT-FILL.14, FORMAT.LOGICAL-BLOCK.CIRCLE.3).
    ;; A block whose object is already labelled prints #n# and nothing else
    ;; (PPRINT-LOGICAL-BLOCK.17).
    (let ((skip nil))
      (when (and *%circ-table* (not outer) (%circ-labelable-p obj))
        (let ((e (gethash obj *%circ-table*)))
          (cond
            (*%circ-scan-mode*
             (if e
                 (progn (setf (gethash obj *%circ-table*) :shared) (setq skip t))
                 (setf (gethash obj *%circ-table*) :seen)))
            ((integerp e)
             (let ((out (aref rec 1)))
               (write-char-to-stream (code-char 35) out)
               (%print-integer-in-base e 10 out)
               (write-char-to-stream (code-char 35) out))
             (setq skip t)))))
      (when (and outer *%circ-scan-mode* *%circ-table* (%circ-labelable-p obj))
        (setf (gethash obj *%circ-table*) :seen))
      (when skip
        (let ((st (make-array 5)))
          (aset st 0 (aref rec 1))
          (aset st 1 obj)
          (aset st 2 0)
          (aset st 3 :skip)
          (aset st 4 nil)
          (setq *%pp-ctx* (cons st *%pp-ctx*)))
        (return-from %pp-begin (aref rec 1))))
    (let ((owns nil))
      (when (and (symbol-value '*print-circle*) (null *%circ-table*)
                 (%circ-labelable-p obj))
        (let ((scan (make-hash-table :test 'eq)))
          (%circ-scan obj scan 0)
          (setq owns *%circ-next*)
          (setq *%circ-next* 0)
          (setq *%circ-table* scan)))
      (when (and *%circ-table* (not *%circ-scan-mode*) (consp obj)
                 (eq (gethash obj *%circ-table*) :shared))
        (let ((n (+ *%circ-next* 1)))
          (setq *%circ-next* n)
          (setf (gethash obj *%circ-table*) n)
          ;; the outermost block's layout starts at its :START, so the label
          ;; goes straight to the real stream ahead of it
          (let ((out (if outer s (aref rec 1))))
            (write-char-to-stream (code-char 35) out)
            (%print-integer-in-base n 10 out)
            (write-char-to-stream (code-char 61) out))))
      (%ppx-record rec (list :start (%ppx-simple prefix) (%ppx-simple per-line-prefix)))
      (aset rec 3 (+ (aref rec 3) 1))
      (let ((st (make-array 5)))
        (aset st 0 (aref rec 1))
        (aset st 1 obj)
        (aset st 2 0)
        (aset st 3 (%pp-list-arg-p obj))
        ;; the *%CIRC-NEXT* to restore when this block made the table
        (aset st 4 (if owns (list owns) nil))
        (setq *%pp-ctx* (cons st *%pp-ctx*))))
    (aref rec 1)))

(defun %pp-end (cap suffix)
  (%pp-check-string suffix)
  ;; a skipped block (#n#) recorded no :START
  (when (and *%pp-ctx* (arrayp (car *%pp-ctx*)) (eq (aref (car *%pp-ctx*) 3) :skip))
    (setq *%pp-ctx* (cdr *%pp-ctx*))
    (return-from %pp-end nil))
  (when *%pp-ctx*
    (let ((st (car *%pp-ctx*)))
      ;; this block started the *PRINT-CIRCLE* scan: end it
      (when (and (arrayp st) (> (length st) 4) (consp (aref st 4)))
        (setq *%circ-table* nil)
        (setq *%circ-next* (car (aref st 4)))))
    (setq *%pp-ctx* (cdr *%pp-ctx*)))
  (let ((rec (%ppx-current cap)))
    (when rec
      (%ppx-record rec (list :end (%ppx-simple suffix)))
      (aset rec 3 (- (aref rec 3) 1))
      (when (<= (aref rec 3) 0)
        (setq *%ppx-stack* (remove rec *%ppx-stack*))
        (%ppx-layout rec))))
  nil)

(defun %ppx-op (stream tok)
  "Record TOK if STREAM is inside a logical block and *PRINT-PRETTY* is
   true; outside one, conditional newlines/indentation/tabs do nothing.
   (The printer variables are read with SYMBOL-VALUE throughout: they are
   DEFVARed in cl-reader.lisp, which loads after this file.)"
  (let ((rec (%ppx-current (%resolve-output-stream stream))))
    (when (and rec (symbol-value '*print-pretty*))
      (%ppx-record rec tok)))
  nil)

;;; --- token list -> tree ---------------------------------------------

(defun %ppx-split-text (str items)
  "Push STR onto ITEMS (reversed), turning each #\Newline into a :LITERAL
   break."
  (let ((start 0) (n (length str)) (i 0))
    (loop
      (when (>= i n) (return nil))
      (when (= (char-code (char str i)) 10)
        (when (> i start) (setq items (cons (subseq str start i) items)))
        (setq items (cons (list :nl :literal) items))
        (setq start (+ i 1)))
      (setq i (+ i 1)))
    (when (< start n) (setq items (cons (subseq str start n) items)))
    items))

(defun %ppx-parse-block (start cur)
  "START is the :start token; CUR a one-cell holder of the remaining
   tokens.  Returns #(:block prefix per-line-prefix suffix items)."
  (let ((items nil) (suffix nil))
    (loop
      (let ((toks (car cur)))
        (when (null toks) (return nil))
        (let ((tok (car toks)))
          (rplaca cur (cdr toks))
          (cond ((eq (car tok) :end) (setq suffix (cadr tok)) (return nil))
                ((eq (car tok) :start)
                 (setq items (cons (%ppx-parse-block tok cur) items)))
                ((eq (car tok) :text)
                 (setq items (%ppx-split-text (cdr tok) items)))
                (t (setq items (cons tok items)))))))
    (let ((b (make-array 5)))
      (aset b 0 :block)
      (aset b 1 (cadr start))
      (aset b 2 (caddr start))
      (aset b 3 suffix)
      (aset b 4 (nreverse items))
      b)))

(defun %ppx-hard-nl-p (item)
  (and (consp item) (eq (car item) :nl)
       (or (eq (cadr item) :mandatory) (eq (cadr item) :literal))))

(defun %ppx-width (item)
  "Flat width of ITEM; a mandatory/literal break anywhere inside makes it
   too wide for any line."
  (cond ((stringp item) (length item))
        ((consp item) (if (%ppx-hard-nl-p item) 1000000 0))
        (t (let ((w (+ (length (or (aref item 1) (aref item 2) ""))
                       (length (or (aref item 3) "")))))
             (dolist (x (aref item 4)) (setq w (+ w (%ppx-width x))))
             w))))

(defun %ppx-seg-width (items tail)
  "Width of ITEMS up to the next conditional newline; TAIL is added when
   the end of the block is reached first."
  (let ((w 0) (cur items))
    (loop
      (when (null cur) (return (+ w tail)))
      (let ((x (car cur)))
        (when (and (consp x) (eq (car x) :nl))
          (return (if (%ppx-hard-nl-p x) (+ w 1000000) w)))
        (setq w (+ w (%ppx-width x))))
      (setq cur (cdr cur)))))

;;; --- rendering -------------------------------------------------------
;;; R = #(target line(rev codes) col lines margin miser-width frames print-lines
;;;       stopped) -- STOPPED is set once *print-lines* truncates, and every
;;;       later write is dropped.
;;; frame = #(prefix-col per-line-prefix start indent suffix linear-break miser)

(defun %ppx-put (r code)
  (unless (aref r 8)
    (aset r 1 (cons code (aref r 1)))
    (aset r 2 (+ (aref r 2) 1))))

(defun %ppx-puts (r str)
  (let ((i 0) (n (length str)))
    (loop
      (when (>= i n) (return nil))
      (%ppx-put r (char-code (char str i)))
      (setq i (+ i 1)))))

(defun %ppx-pad (r n)
  (let ((i 0))
    (loop
      (when (>= i n) (return nil))
      (%ppx-put r 32)
      (setq i (+ i 1)))))

(defun %ppx-emit-line (r newline-p)
  (let ((target (aref r 0)))
    (dolist (c (reverse (aref r 1))) (%print-char c target))
    (when newline-p (%print-char 10 target)))
  (aset r 1 nil))

(defun %ppx-break (r literal-p)
  (let ((plines (aref r 7)))
    (when (and (not (aref r 8)) plines (integerp plines) (>= (+ (aref r 3) 1) plines))
      ;; CLHS *print-lines*: " .." then every pending suffix, then nothing.
      (%ppx-puts r " ..")
      (dolist (f (aref r 6)) (when (aref f 4) (%ppx-puts r (aref f 4))))
      (aset r 8 t)))
  (when (aref r 8) (return-from %ppx-break nil))
  (unless literal-p
    (let ((l (aref r 1)))
      (loop (if (and l (= (car l) 32)) (setq l (cdr l)) (return nil)))
      (aset r 1 l)))
  (%ppx-emit-line r t)
  (aset r 3 (+ (aref r 3) 1))
  (aset r 2 0)
  (dolist (f (reverse (aref r 6)))
    (when (aref f 1)
      (%ppx-pad r (- (aref f 0) (aref r 2)))
      (%ppx-puts r (aref f 1))))
  (unless literal-p
    (let ((f (car (aref r 6))))
      (when f (%ppx-pad r (- (aref f 3) (aref r 2)))))))

(defun %ppx-tab (r it sec-start)
  (let* ((kind (cadr it))
         (colnum (or (caddr it) 0))
         (colinc (or (cadddr it) 0))
         (sectionp (or (eq kind :section) (eq kind :section-relative)))
         (relp (or (eq kind :line-relative) (eq kind :section-relative)))
         (cur (- (aref r 2) (if sectionp sec-start 0)))
         (target cur))
    (if relp
        (progn
          (setq target (+ cur colnum))
          (when (> colinc 1)
            (let ((m (mod target colinc)))
              (when (> m 0) (setq target (+ target (- colinc m)))))))
        (cond ((< cur colnum) (setq target colnum))
              ((> colinc 0)
               (setq target (+ colnum (* colinc (+ 1 (floor (- cur colnum) colinc))))))
              (t nil)))
    (%ppx-pad r (- target cur))))

(defun %ppx-render-block (r b trailing)
  (let* ((prefix (aref b 1))
         (plp (aref b 2))
         (suffix (aref b 3))
         (sufw (length (or suffix "")))
         (margin (aref r 4))
         (mw (aref r 5))
         (f (make-array 7)))
    (aset f 0 (aref r 2))
    (%ppx-puts r (or prefix plp ""))
    (aset f 1 plp)
    (aset f 2 (aref r 2))
    (aset f 3 (aref r 2))
    (aset f 4 suffix)
    (aset f 5 (> (+ (aref f 0) (%ppx-width b) trailing) margin))
    (aset f 6 (and mw (integerp mw) (>= (aref f 2) (- margin mw))))
    (aset r 6 (cons f (aref r 6)))
    (let ((sec-start (aref r 2)) (sec-lines (aref r 3)) (rest (aref b 4)))
      (loop
        (when (null rest) (return nil))
        (let ((it (car rest)))
          (cond
            ((stringp it) (%ppx-puts r it))
            ((consp it)
             (let ((k (car it)))
               (cond
                 ((eq k :nl)
                  (let* ((kind (cadr it))
                         (br (cond
                               ((or (eq kind :mandatory) (eq kind :literal)) t)
                               ((eq kind :linear) (aref f 5))
                               ((eq kind :miser) (and (aref f 6) (aref f 5)))
                               ((eq kind :fill)
                                (or (> (+ (aref r 2)
                                          (%ppx-seg-width (cdr rest) (+ sufw trailing)))
                                       margin)
                                    (> (aref r 3) sec-lines)
                                    (and (aref f 6) (aref f 5))))
                               (t nil))))
                    (when br (%ppx-break r (eq kind :literal)))
                    (setq sec-start (aref r 2))
                    (setq sec-lines (aref r 3))))
                 ((eq k :ind)
                  (unless (aref f 6)
                    (aset f 3 (max 0 (+ (if (eq (cadr it) :block) (aref f 2) (aref r 2))
                                        (caddr it))))))
                 ((eq k :tab) (%ppx-tab r it sec-start))
                 (t nil))))
            (t (%ppx-render-block r it (%ppx-seg-width (cdr rest) (+ sufw trailing))))))
        (setq rest (cdr rest))))
    (%ppx-puts r (or suffix ""))
    (aset r 6 (cdr (aref r 6)))))

(defun %ppx-layout (rec)
  (%ppx-flush rec)
  (let* ((cur (list (reverse (aref rec 2))))
         (blocks nil)
         (r (make-array 9)))
    (loop
      (let ((ts (car cur)))
        (when (null ts) (return nil))
        (let ((tok (car ts)))
          (rplaca cur (cdr ts))
          (when (eq (car tok) :start)
            (setq blocks (cons (%ppx-parse-block tok cur) blocks))))))
    (aset r 0 (aref rec 0))
    (aset r 1 nil)
    (aset r 2 (aref rec 4))
    (aset r 3 0)
    (aset r 4 (let ((m (symbol-value '*print-right-margin*)))
                (if (and m (integerp m)) m 80)))
    (aset r 5 (symbol-value '*print-miser-width*))
    (aset r 6 nil)
    (aset r 7 (symbol-value '*print-lines*))
    (aset r 8 nil)
    (dolist (b (nreverse blocks)) (%ppx-render-block r b 0))
    (%ppx-emit-line r nil)))

(defun pprint (obj &rest stream-arg)
  "Pretty-print OBJ (stub: same as prin1 + newline)."
  (let ((stream (%resolve-output-stream (if stream-arg (car stream-arg) nil)))
        (*print-escape* t)
        (*print-pretty* t))
    (declare (special *print-escape* *print-pretty*))
    (%write-char-to-stream 10 stream)
    (%write-obj obj stream nil t)
    (values)))

;;; print-unreadable-object macro support
;;; (print-unreadable-object (obj stream :type t :identity t) body...)
;;; is rewritten by SBCL to (%print-unreadable-object obj stream type-p identity-p thunk)
(defun %print-unreadable-object (obj stream type-p identity-p thunk)
  "Implement print-unreadable-object, as SBCL lays it out: \"#<\", the
   TYPE-OF (then a space), the body, \" {id}\" when asked, \">\".  So :TYPE T
   with no body is \"#<NULL >\" (PRINT-UNREADABLE-OBJECT.2)."
  ;; nothing printed this way reads back (CLHS; PRINT-UNREADABLE-OBJECT.ERROR.1)
  (when (symbol-value '*print-readably*)
    (error 'print-not-readable :object obj))
  (let ((s (%resolve-output-stream stream)))
    (%print-char 35 s)  ; #
    (%print-char 60 s)  ; <
    (when type-p
      (write (type-of obj) :stream s :circle nil :level nil :length nil)
      (%print-char 32 s))
    (when thunk
      (funcall thunk))
    (when identity-p
      (when (or thunk (not type-p)) (%print-char 32 s))
      ;; Print a fake address (use object hash or 0)
      (%print-string-raw "{" s)
      (%print-decimal-to-stream 0 s)
      (%print-string-raw "}" s))
    (%print-char 62 s)   ; >
    nil))

;;; Alias: my-with-standard-io-syntax (used in printer-aux tests)
(defun my-with-standard-io-syntax (thunk)
  (%with-standard-io-syntax thunk))

;;; ============================================================
;;; format — comprehensive implementation
;;; ============================================================

;;; Parse a format directive argument (integer or nil)
(defun %fmt-parse-int (str pos end)
  "Parse optional integer at POS in STR. Returns (value . new-pos)."
  (if (>= pos end)
      (cons nil pos)
      (let ((ch (%prim-aref str pos)) (neg nil) (n 0) (found nil))   ; raw codes
        (when (= ch 45) ; -
          (setq neg t) (setq pos (+ pos 1)))
        (loop
          (when (>= pos end) (return nil))
          (let ((d (%prim-aref str pos)))
            (when (or (< d 48) (> d 57)) (return nil))
            (setq n (+ (* n 10) (- d 48)))
            (setq found t)
            (setq pos (+ pos 1))))
        (cons (if found (if neg (- 0 n) n) nil) pos))))

;;; Format ~R directive: radix, english cardinal/ordinal
(defun %format-r (n base colonp atp stream)
  (cond
    ;; ~R with base: print in that base
    (base
     (when atp (%print-char 43 stream))  ; + for positive with @
     (%print-integer-in-base n base stream))
    ;; ~R without base, no modifiers: cardinal English
    ((not colonp)
     (if atp
         (%format-ordinal n stream)
         (%format-cardinal n stream)))
    ;; ~:R: ordinal
    (colonp
     (%format-ordinal n stream))))

(defun %cardinal-ones (n stream)
  (cond
    ((= n 0) (%print-string-raw "zero" stream))
    ((= n 1) (%print-string-raw "one" stream))
    ((= n 2) (%print-string-raw "two" stream))
    ((= n 3) (%print-string-raw "three" stream))
    ((= n 4) (%print-string-raw "four" stream))
    ((= n 5) (%print-string-raw "five" stream))
    ((= n 6) (%print-string-raw "six" stream))
    ((= n 7) (%print-string-raw "seven" stream))
    ((= n 8) (%print-string-raw "eight" stream))
    ((= n 9) (%print-string-raw "nine" stream))
    ((= n 10) (%print-string-raw "ten" stream))
    ((= n 11) (%print-string-raw "eleven" stream))
    ((= n 12) (%print-string-raw "twelve" stream))
    ((= n 13) (%print-string-raw "thirteen" stream))
    ((= n 14) (%print-string-raw "fourteen" stream))
    ((= n 15) (%print-string-raw "fifteen" stream))
    ((= n 16) (%print-string-raw "sixteen" stream))
    ((= n 17) (%print-string-raw "seventeen" stream))
    ((= n 18) (%print-string-raw "eighteen" stream))
    (t (%print-string-raw "nineteen" stream))))

(defun %cardinal-tens (n stream)
  (cond
    ((= n 2) (%print-string-raw "twenty" stream))
    ((= n 3) (%print-string-raw "thirty" stream))
    ((= n 4) (%print-string-raw "forty" stream))
    ((= n 5) (%print-string-raw "fifty" stream))
    ((= n 6) (%print-string-raw "sixty" stream))
    ((= n 7) (%print-string-raw "seventy" stream))
    ((= n 8) (%print-string-raw "eighty" stream))
    (t (%print-string-raw "ninety" stream))))

(defun %format-cardinal (n stream)
  "Print N as English cardinal number."
  (cond
    ((< n 0)
     (%print-string-raw "negative " stream)
     (%format-cardinal (- 0 n) stream))
    ((= n 0) (%print-string-raw "zero" stream))
    ((< n 20) (%cardinal-ones n stream))
    ((< n 100)
     (let ((tens (truncate n 10))
           (ones (mod n 10)))
       (%cardinal-tens tens stream)
       (when (> ones 0)
         (%print-char 45 stream)
         (%cardinal-ones ones stream))))
    ((< n 1000)
     (let ((h (truncate n 100)) (r (mod n 100)))
       (%cardinal-ones h stream)
       (%print-string-raw " hundred" stream)
       (when (> r 0)
         (%print-char 32 stream)
         (%format-cardinal r stream))))
    ((< n 1000000)
     (let ((k (truncate n 1000)) (r (mod n 1000)))
       (%format-cardinal k stream)
       (%print-string-raw " thousand" stream)
       (when (> r 0)
         (%print-char 32 stream)
         (%format-cardinal r stream))))
    ((< n 1000000000)
     (let ((m (truncate n 1000000)) (r (mod n 1000000)))
       (%format-cardinal m stream)
       (%print-string-raw " million" stream)
       (when (> r 0)
         (%print-char 32 stream)
         (%format-cardinal r stream))))
    (t (%print-decimal-to-stream n stream))))

(defun %ordinal-suffix (last-word stream)
  (cond
    ((string-equal last-word "one") (%print-string-raw "first" stream))
    ((string-equal last-word "two") (%print-string-raw "second" stream))
    ((string-equal last-word "three") (%print-string-raw "third" stream))
    ((string-equal last-word "four") (%print-string-raw "fourth" stream))
    ((string-equal last-word "five") (%print-string-raw "fifth" stream))
    ((string-equal last-word "six") (%print-string-raw "sixth" stream))
    ((string-equal last-word "seven") (%print-string-raw "seventh" stream))
    ((string-equal last-word "eight") (%print-string-raw "eighth" stream))
    ((string-equal last-word "nine") (%print-string-raw "ninth" stream))
    ((string-equal last-word "ten") (%print-string-raw "tenth" stream))
    ((string-equal last-word "eleven") (%print-string-raw "eleventh" stream))
    ((string-equal last-word "twelve") (%print-string-raw "twelfth" stream))
    ((string-equal last-word "thirteen") (%print-string-raw "thirteenth" stream))
    ((string-equal last-word "fourteen") (%print-string-raw "fourteenth" stream))
    ((string-equal last-word "fifteen") (%print-string-raw "fifteenth" stream))
    ((string-equal last-word "sixteen") (%print-string-raw "sixteenth" stream))
    ((string-equal last-word "seventeen") (%print-string-raw "seventeenth" stream))
    ((string-equal last-word "eighteen") (%print-string-raw "eighteenth" stream))
    ((string-equal last-word "nineteen") (%print-string-raw "nineteenth" stream))
    ((string-equal last-word "twenty") (%print-string-raw "twentieth" stream))
    ((string-equal last-word "thirty") (%print-string-raw "thirtieth" stream))
    ((string-equal last-word "forty") (%print-string-raw "fortieth" stream))
    ((string-equal last-word "fifty") (%print-string-raw "fiftieth" stream))
    ((string-equal last-word "sixty") (%print-string-raw "sixtieth" stream))
    ((string-equal last-word "seventy") (%print-string-raw "seventieth" stream))
    ((string-equal last-word "eighty") (%print-string-raw "eightieth" stream))
    ((string-equal last-word "ninety") (%print-string-raw "ninetieth" stream))
    ((string-equal last-word "hundred") (%print-string-raw "hundredth" stream))
    ((string-equal last-word "thousand") (%print-string-raw "thousandth" stream))
    ((string-equal last-word "million") (%print-string-raw "millionth" stream))
    ((string-equal last-word "zero") (%print-string-raw "zeroth" stream))
    (t (%print-string-raw last-word stream) (%print-string-raw "th" stream))))

(defun %format-ordinal (n stream)
  "Print N as English ordinal.
   We split the cardinal form on the LAST space OR hyphen and feed
   the trailing word into %ordinal-suffix, so e.g. \"twenty-one\" →
   \"twenty-first\" and \"one hundred\" → \"one hundredth\"."
  (cond
    ((< n 0)
     (%print-string-raw "negative " stream)
     (%format-ordinal (- 0 n) stream))
    ((= n 0) (%print-string-raw "zeroth" stream))
    (t
     ;; Build cardinal string, then transform last word to ordinal
     (let ((s (make-string-output-stream)))
       (%format-cardinal n s)
       (let ((cardinal (get-output-stream-string s)))
         (let ((last-sep -1) (i 0) (len (array-length cardinal)))
           (loop
             (when (= i len) (return nil))
             (let ((c (%prim-aref cardinal i)))   ; raw code
               (when (or (= c 32) (= c 45))    ; space or hyphen
                 (setq last-sep i)))
             (setq i (+ i 1)))
           (let ((prefix (if (= last-sep -1) ""
                             (%substring cardinal 0 (+ last-sep 1))))
                 (last-word (if (= last-sep -1) cardinal
                                (%substring cardinal (+ last-sep 1) len))))
             (%print-string-raw prefix stream)
             (%ordinal-suffix last-word stream))))))))

;;; Roman numeral printing for ~@R
(defun %format-roman (n stream &optional oldp)
  "Print N as Roman numerals. OLDP=t means old-style (IIII not IV)."
  (when (<= n 0) (return-from %format-roman nil))
  (let ((vals (list 1000 900 500 400 100 90 50 40 10 9 5 4 1))
        (strs (if oldp
                  (list "M" "DCCCC" "D" "CCCC" "C" "LXXXX" "L" "XXXX"
                        "X" "VIIII" "V" "IIII" "I")
                  (list "M" "CM" "D" "CD" "C" "XC" "L" "XL"
                        "X" "IX" "V" "IV" "I"))))
    (let ((vs vals) (ss strs) (rem n))
      (loop
        (when (or (null vs) (= rem 0)) (return nil))
        (let ((v (car vs)) (s (car ss)))
          (loop
            (when (< rem v) (return nil))
            (%print-string-raw s stream)
            (setq rem (- rem v)))
          (setq vs (cdr vs))
          (setq ss (cdr ss)))))))

;;; CLHS-conformant integer formatter for ~D, ~B, ~O, ~X (and ~R with base).
;;; Params (per CLHS):
;;;   mincol   minimum column width (NIL → no padding)
;;;   padchar  fill character (default #\Space). Char OR fixnum (char-code).
;;;   commachar comma character (default #\,). Char OR fixnum.
;;;   commaint comma interval (default 3)
;;;   colonp   T = insert commachar every commaint digits
;;;   atp      T = always print sign (+ for non-negative)
;;; Non-integer falls back to ~A (princ) — no padding/commas.
(defun %fmt-integer-digits (n base)
  "The digit char codes of the non-negative integer N in BASE, most
   significant first."
  (if (and (not (bignump n)) (= n 0))
      (cons 48 nil)
      (if (bignump n) (%bignum-digit-codes n base)
      (let ((digits nil) (tmp n))
        (loop
          (when (and (not (bignump tmp)) (= tmp 0)) (return digits))
          ;; A fixnum (every digit of every ~D of one): one TRUNCATE and no
          ;; cons -- %BIGNUM-DIVMOD-FIXNUM's quotient/remainder pair was a
          ;; sixth of a (format nil "k~d" i).
          (if (fixnump tmp)
              (let ((q (truncate tmp base)))
                (setq digits (cons (%digit-char-upper (- tmp (* q base))) digits))
                (setq tmp q))
              (let* ((qr (%bignum-divmod-fixnum tmp base))
                     (q  (car qr)) (r (cdr qr)))
                (setq digits (cons (%digit-char-upper r) digits))
                (setq tmp q))))))))

(defun %fmt-integer (n base mincol padchar commachar commaint colonp atp stream)
  (cond
    ((not (integerp n))
     ;; CLHS 22.3.2.2-5: a non-integer prints as ~A in the directive's own
     ;; radix -- ~B of 3/5 is 11/101 (upstream FORMAT.B/O/X.18-21).
     (let ((*print-escape* nil) (*print-base* base) (*print-radix* nil))
       (declare (special *print-escape* *print-base* *print-radix*))
       (%write-obj n stream nil nil)))
    ;; No column and no commas: sign and digits straight to STREAM, without a
    ;; string stream of its own to build and copy out.
    ((and (not colonp) (or (null mincol) (<= mincol 0)))
     (cond
       ((< n 0) (%print-char 45 stream) (setq n (- 0 n)))
       (atp     (%print-char 43 stream)))
     (let ((dl (%fmt-integer-digits n base)))
       (loop
         (when (null dl) (return nil))
         (%print-char (car dl) stream)
         (setq dl (cdr dl)))))
    (t
     (let ((s (make-string-output-stream)))
       ;; 1. Sign — works on bignum because numeric-value-less-p +
       ;; generic-subtract are bignum-aware.
       (cond
         ((< n 0) (%print-char 45 s) (setq n (- 0 n)))
         (atp     (%print-char 43 s)))
       ;; 2. Digits — use %bignum-divmod-fixnum so bignum operands work
       ;; (raw :mod / :div IR is fixnum-only).
       (let ((digits (%fmt-integer-digits n base)))
         ;; 3. With colonp, walk digit list emitting commachar at intervals
         (cond
           (colonp
            (let ((cc (%ensure-char-code (if commachar commachar 44)))
                  (ci (if commaint commaint 3))
                  (dl digits)
                  (total 0))
              ;; total = (length digits)
              (let ((lp digits))
                (loop
                  (when (null lp) (return nil))
                  (setq total (+ total 1))
                  (setq lp (cdr lp))))
              (let ((idx 0))
                (loop
                  (when (null dl) (return nil))
                  (when (and (> idx 0)
                             (= 0 (mod (- total idx) ci)))
                    (%print-char cc s))
                  (%print-char (car dl) s)
                  (setq dl (cdr dl))
                  (setq idx (+ idx 1))))))
           (t
            (let ((dl digits))
              (loop
                (when (null dl) (return nil))
                (%print-char (car dl) s)
                (setq dl (cdr dl)))))))
       ;; 4. Apply mincol padding (left-pad to right-align)
       (let ((str (get-output-stream-string s)))
         (cond
           ((and mincol (> mincol 0))
            (let ((slen (array-length str))
                  (pc (%ensure-char-code (if padchar padchar 32))))
              (let ((pad (- mincol slen)))
                (loop
                  (when (<= pad 0) (return nil))
                  (%print-char pc stream)
                  (setq pad (- pad 1))))
              (%print-string-raw str stream)))
           (t
            (%print-string-raw str stream))))))))

;;; Pad string to minimum column
(defun %fmt-pad-aligned (str mincol colinc minpad padchar stream right-align)
  "Write STR padded to MINCOL using PADCHAR, with MINPAD minimum padding.
   RIGHT-ALIGN: T puts padding first (~@A/~@S/~D-style). NIL puts string first.
   PADCHAR can be a character object (e.g. from `v` arg) or a code; ensured
   to a code so `%print-char` gets a fixnum (was a bug: char object reaching
   `write-char-to-stream` mis-emitted, producing wrong padding chars)."
  (let ((slen (if (stringp str) (array-length str) 0))
        (mc (if mincol mincol 0))
        (ci (if colinc colinc 1))
        (mp (if minpad minpad 0))
        (pc (%ensure-char-code (if padchar padchar 32))))
    (let ((padding mp))
      ;; CLHS 22.3.5.1: MINPAD can be negative.  The grow loop must respect
      ;; that the only constraint is (>= slen+padding mincol); negative
      ;; padding is fine, and the print loop must treat padding<=0 as
      ;; "no padding chars" rather than spinning forever waiting for i to
      ;; equal a negative count.
      (loop
        (when (>= (+ slen padding) mc) (return nil))
        (setq padding (+ padding ci)))
      (when (< padding 0) (setq padding 0))
      (cond
        (right-align
         (let ((i 0))
           (loop
             (when (>= i padding) (return nil))
             (%print-char pc stream)
             (setq i (+ i 1))))
         (when (stringp str) (%print-string-raw str stream)))
        (t
         (when (stringp str) (%print-string-raw str stream))
         (let ((i 0))
           (loop
             (when (>= i padding) (return nil))
             (%print-char pc stream)
             (setq i (+ i 1)))))))))

;;; Compatibility wrapper preserving the old &rest signature so older callers
;;; that pass :right-align as a trailing keyword still work.
(defun %fmt-pad (str mincol colinc minpad padchar stream &rest opts)
  (%fmt-pad-aligned str mincol colinc minpad padchar stream
                    (and opts (eq (car opts) :right-align))))

;;; Current output column of a string-output stream (type 2).  Returns the
;;; number of chars written since the last newline, or NIL if the column is
;;; not recoverable (non-string-output stream).  The buffer's codes are read
;;; back from its end to the last newline (cl-streams.lisp %SOS-COLUMN).
(defun %stream-column (stream)
  (if (and (%native-stream-p stream) (= (%stream-type stream) 2))
      (%sos-column (%stream-data stream))
      nil))

;;; Emit N spaces to STREAM.
(defun %fmt-emit-spaces (n stream)
  (let ((i 0))
    (loop
      (when (>= i n) (return nil))
      (%print-char 32 stream)
      (setq i (+ i 1)))))

;;; Format ~T: tabulate (CLHS 22.3.6.1).
;;;   colnum default 1, colinc default 1.
;;;   ~:T (colonp) inside a logical block moves relative to the block; outside
;;;     one (which is all we support) it is a no-op.
;;;   ~@T (atp) is relative: advance to col+colnum, then round up to a multiple
;;;     of colinc.
;;;   plain ~T is absolute: pad to column colnum; if already at/past it, pad to
;;;     the next multiple of colinc past colnum.
(defun %fmt-tabulate (colnum colinc atp colonp stream)
  ;; Inside a pretty-printing logical block ~T is PPRINT-TAB (CLHS 22.3.6.1):
  ;; ~T :line, ~@T :line-relative, ~:T :section, ~:@T :section-relative.
  (when (and (%ppx-current stream) (symbol-value '*print-pretty*))
    (pprint-tab (if colonp
                    (if atp :section-relative :section)
                    (if atp :line-relative :line))
                (if colnum colnum 1) (if colinc colinc 1) stream)
    (return-from %fmt-tabulate nil))
  (if colonp
      nil  ; ~:T outside a logical block: no-op
      (let ((cn (if colnum colnum 1))
            (ci (if colinc colinc 1))
            (col (%stream-column stream)))
        (cond
          ;; Column not recoverable: best-effort, emit colnum spaces.
          ((null col)
           (%fmt-emit-spaces cn stream))
          ;; Relative (~@T): advance cn, round up to next multiple of ci.
          (atp
           (let ((new (+ col cn)))
             (when (and ci (> ci 0))
               (let ((r (mod new ci)))
                 (when (> r 0) (setq new (+ new (- ci r))))))
             (%fmt-emit-spaces (- new col) stream)))
          ;; Absolute (~T): pad to column cn, else to next colinc stop past cn.
          (t
           (if (< col cn)
               (%fmt-emit-spaces (- cn col) stream)
               (when (and ci (> ci 0))
                 (let ((r (mod (- col cn) ci)))
                   (%fmt-emit-spaces (- ci r) stream)))))))))

;;; ~^ inside ~{ ~} sets *format-iter-escape* to t — the inner %format-impl
;;; returns immediately and the iteration helper checks the flag to break out
;;; of the iteration loop. CLHS 22.3.9.2: ~^ inside an iteration terminates
;;; that iteration's loop, not the entire format.
(defvar *format-iter-escape* nil)

;;; ~:^ checks the OUTER list (the list-of-sublists for ~:{ / ~:@{), not
;;; the current sublist that's being passed as args. Bound by the
;;; ~:{ / ~:@{ helpers to the remaining outer iterations after the
;;; current one. NIL when not inside ~:{ / ~:@{ — ~:^ then has nothing
;;; useful to check; CLHS says behaviour is unspecified there.
(defvar *format-outer-rest* nil)

;;; ~{...~} helpers. Factored out of %format-impl because inlining the
;;; matching-brace scan + the per-iteration recursive call with all its
;;; nested let/loop/cond state confused the MVM register allocator
;;; (the recursive %format-impl call received the outer's arg-list
;;; instead of the lst being passed).

(defun %format-find-close-brace (control start len)
  "Scan CONTROL from START for the matching ~} (respecting nested ~{~}).
   Skips parameters (digits, commas, V, #, '<char>) and modifiers (:, @)
   between ~ and the directive char so e.g. ~1{ and ~v,3:@{ are recognized.
   Returns the position of ~ in the ~} pair, or NIL if not found.
   The caller can detect a colon-modified close (~:}) by scanning forward
   from result+1 looking for : before the } character."
  (let ((pos start) (depth 1) (result nil))
    (loop
      (when (or result (>= pos len)) (return result))
      (if (/= (%prim-aref control pos) 126)
          (setq pos (+ pos 1))
          ;; Found ~ — scan past parameters and modifiers to the directive char.
          (let ((p (+ pos 1)))
            (loop
              (when (>= p len) (return nil))
              (let ((c (%prim-aref control p)))
                (cond
                  ;; ' (apostrophe) consumes the next char as a literal param
                  ((= c 39)
                   (setq p (+ p 1))
                   (when (< p len) (setq p (+ p 1))))
                  ;; digits, minus, comma, v/V, #, :, @ — keep scanning
                  ((or (and (>= c 48) (<= c 57))
                       (= c 45) (= c 44)
                       (= c 118) (= c 86)
                       (= c 35) (= c 58) (= c 64))
                   (setq p (+ p 1)))
                  (t (return nil)))))
            (when (>= p len) (return result))
            (let ((dch (%prim-aref control p)))
              (cond
                ((= dch 123) (setq depth (+ depth 1)) (setq pos (+ p 1)))
                ((= dch 125)
                 (setq depth (- depth 1))
                 (if (= depth 0)
                     (setq result pos)
                     (setq pos (+ p 1))))
                (t (setq pos (+ p 1))))))))))

(defun %format-close-brace-colon-p (control close-pos len)
  "Return T if the ~} close at CLOSE-POS (the ~ position) had a colon
   modifier — i.e. it was actually ~:}. CLHS 22.3.7.4: ~:} forces at
   least one iteration even when the argument list is empty."
  (let ((p (+ close-pos 1)) (saw-colon nil))
    (loop
      (when (>= p len) (return saw-colon))
      (let ((c (%prim-aref control p)))
        (cond
          ((= c 58) (setq saw-colon t) (setq p (+ p 1)))   ; :
          ((= c 125) (return saw-colon))                    ; }
          ;; Skip params/at: digits, comma, V, #, ', @
          ((or (and (>= c 48) (<= c 57))
               (= c 44) (= c 118) (= c 86)
               (= c 35) (= c 64)
               (= c 39))
           (setq p (+ p 1)))
          (t (return saw-colon)))))))

(defun %format-close-brace-end (control close-pos len)
  "Return the position immediately after the closing }. CLOSE-POS points
   to the ~ in ~}. Scans forward through any modifiers (:, @) and params
   to land just past the }."
  (let ((p (+ close-pos 1)))
    (loop
      (when (>= p len) (return len))
      (let ((c (%prim-aref control p)))
        (cond
          ((= c 125) (return (+ p 1)))                       ; }
          ((or (= c 58) (= c 64)                             ; : @
               (and (>= c 48) (<= c 57))
               (= c 44) (= c 118) (= c 86)
               (= c 35) (= c 39))
           (setq p (+ p 1)))
          (t (return (+ p 1))))))))

(defun %format-iter-inside (stream body lst max-iter &optional force-once)
  "Iterate BODY over LST (the ~{...~} case). BODY is the template, LST
   is the list to feed as successive args. Stops when LST exhausted, or
   MAX-ITER reached, ~^ fires, or a pass makes no progress.
   FORCE-ONCE (set by ~:}) runs the body at least once even if LST is
   empty, unless MAX-ITER is 0."
  (let ((count 0))
    (declare (special *format-iter-escape*))
    (when (and force-once (null lst) (or (< max-iter 0) (> max-iter 0)))
      (%format-impl stream body nil))
    (loop
      (when *format-iter-escape* (setq *format-iter-escape* nil) (return nil))
      (when (null lst) (return nil))
      (when (and (>= max-iter 0) (>= count max-iter)) (return nil))
      (let ((new-lst (%format-impl stream body lst)))
        (when *format-iter-escape* (setq *format-iter-escape* nil) (return nil))
        (when (eq new-lst lst) (return nil))
        (setq lst new-lst))
      (setq count (+ count 1)))))

(defun %format-iter-remaining (stream body arg-list max-iter &optional force-once)
  "Iterate BODY consuming elements from ARG-LIST (the ~@{...~} case).
   Returns the remaining (unconsumed) arg-list. FORCE-ONCE for ~:@}."
  (let ((count 0))
    (declare (special *format-iter-escape*))
    (when (and force-once (null arg-list) (or (< max-iter 0) (> max-iter 0)))
      (%format-impl stream body nil))
    (loop
      (when *format-iter-escape* (setq *format-iter-escape* nil) (return arg-list))
      (when (null arg-list) (return arg-list))
      (when (and (>= max-iter 0) (>= count max-iter)) (return arg-list))
      ;; Inside a logical block the arguments are the block's list, and
      ;; under *PRINT-CIRCLE* a shared rest of it is written ". #n#" as
      ;; PPRINT-POP does (FORMAT.LOGICAL-BLOCK.CIRCLE.2/3).
      (when (and (> count 0) *%pp-ctx* (consp arg-list)
                 (%circ-tail-labelled-p arg-list))
        (write-string ". " stream)
        (%write-obj arg-list stream nil t)
        (return nil))
      (let ((new-args (%format-impl stream body arg-list)))
        (when *format-iter-escape* (setq *format-iter-escape* nil) (return new-args))
        ;; no progress -- but a circular list's rest can be the list itself
        ;; (FORMAT.LOGICAL-BLOCK.CIRCLE.3), which the check above ends
        (when (and (eq new-args arg-list)
                   (not (and (consp arg-list) (eq (cdr arg-list) arg-list))))
          (return arg-list))
        (setq arg-list new-args))
      (setq count (+ count 1)))))

(defun %format-iter-of-lists (stream body lst max-iter &optional force-once)
  "Iterate BODY over LST where each element of LST is itself a list of args
   passed to BODY. The ~:{...~} case. Stops when LST exhausted, MAX-ITER
   reached, or ~:^ fires. Plain ~^ (escape = T) only ends the current
   sub-iteration; ~:^ (escape = :outer) ends the outer iteration.
   Binds *format-outer-rest* so ~:^ inside the body can check the outer
   iteration state (CLHS 22.3.9.2)."
  (let ((count 0))
    (declare (special *format-iter-escape* *format-outer-rest*))
    (when (and force-once (null lst) (or (< max-iter 0) (> max-iter 0)))
      (let ((*format-outer-rest* nil))
        (declare (special *format-outer-rest*))
        (%format-impl stream body nil)))
    (loop
      (when (eq *format-iter-escape* :outer)
        (setq *format-iter-escape* nil) (return nil))
      (when *format-iter-escape* (setq *format-iter-escape* nil))
      (when (null lst) (return nil))
      (when (and (>= max-iter 0) (>= count max-iter)) (return nil))
      (let ((*format-outer-rest* (cdr lst)))
        (declare (special *format-outer-rest*))
        (%format-impl stream body (car lst)))
      (when (eq *format-iter-escape* :outer)
        (setq *format-iter-escape* nil) (return nil))
      (when *format-iter-escape* (setq *format-iter-escape* nil))
      (setq lst (cdr lst))
      (setq count (+ count 1)))))

(defun %format-iter-of-lists-rest (stream body arg-list max-iter &optional force-once)
  "Iterate BODY consuming successive args from ARG-LIST, each treated as a
   list passed to BODY as its args. The ~:@{...~} case. Returns the
   remaining (unconsumed) arg-list. Binds *format-outer-rest* for ~:^."
  (let ((count 0))
    (declare (special *format-iter-escape* *format-outer-rest*))
    (when (and force-once (null arg-list) (or (< max-iter 0) (> max-iter 0)))
      (let ((*format-outer-rest* nil))
        (declare (special *format-outer-rest*))
        (%format-impl stream body nil)))
    (loop
      (when (eq *format-iter-escape* :outer)
        (setq *format-iter-escape* nil) (return arg-list))
      (when *format-iter-escape* (setq *format-iter-escape* nil))
      (when (null arg-list) (return arg-list))
      (when (and (>= max-iter 0) (>= count max-iter)) (return arg-list))
      (let ((*format-outer-rest* (cdr arg-list)))
        (declare (special *format-outer-rest*))
        (%format-impl stream body (car arg-list)))
      (when (eq *format-iter-escape* :outer)
        (setq *format-iter-escape* nil) (return (cdr arg-list)))
      (when *format-iter-escape* (setq *format-iter-escape* nil))
      (setq arg-list (cdr arg-list))
      (setq count (+ count 1)))))

(defun %format-dispatch-brace (stream control i len arg-list colonp atp param1)
  "Handle a ~{...~} directive at position i of CONTROL.
   Finds the matching ~}, extracts the body substring, runs the iteration
   (one of ~{, ~@{, ~:{, ~:@{), and returns (cons NEW-I NEW-ARG-LIST).
   If no matching ~} is found, returns (cons i arg-list) unchanged.
   Per CLHS 22.3.7.4:
     ~{...~}    : (car arg-list) is the list, body iterates over it as args
     ~@{...~}   : rest of arg-list is consumed as iteration args
     ~:{...~}   : (car arg-list) is list of sublists; body sees each sublist as args
     ~:@{...~}  : rest of arg-list, each one a sublist; body sees its elements as args"
  (let ((end-pos (%format-find-close-brace control i len)))
    (if (null end-pos)
        (cons i arg-list)
        (let* ((raw-body (%substring control i end-pos))
               (body-empty (= (length raw-body) 0))
               (body raw-body)
               (max-iter (if param1 param1 -1))
               (force-once (%format-close-brace-colon-p control end-pos len))
               (new-i (%format-close-brace-end control end-pos len))
               (use-fn nil))
          ;; CLHS 22.3.7.4: empty ~{~} body consumes the next argument and
          ;; uses it as the body. String → reuse as control. Function (e.g.
          ;; FORMATTER closure) → iterate via %format-iter-via-fn.
          (when body-empty
            (let ((next-body (car arg-list)))
              (setq arg-list (cdr arg-list))
              (cond
                ((stringp next-body) (setq body next-body))
                ((functionp next-body) (setq use-fn next-body)))))
          (cond
            (use-fn
             (%format-iter-via-fn stream use-fn arg-list colonp atp max-iter new-i))
            ((and colonp atp)
             (cons new-i (%format-iter-of-lists-rest stream body arg-list max-iter force-once)))
            (colonp
             (let ((lst (car arg-list))
                   (rest-args (cdr arg-list)))
               (%format-iter-of-lists stream body lst max-iter force-once)
               (cons new-i rest-args)))
            (atp
             (cons new-i (%format-iter-remaining stream body arg-list max-iter force-once)))
            (t
             (let ((lst (car arg-list))
                   (rest-args (cdr arg-list)))
               (%format-iter-inside stream body lst max-iter force-once)
               (cons new-i rest-args))))))))

(defun %format-iter-via-fn (stream fn arg-list colonp atp max-iter new-i)
  "Iterate FN (a formatter-style closure) over args, the empty-body case of
   ~{~} where the body argument was a function. FN should be called as
   (funcall FN stream &rest args) per CLHS 22.3.10.2 — it returns the
   remaining args. Returns (cons NEW-I REMAINING-ARG-LIST)."
  (let ((count 0))
    (declare (special *format-iter-escape* *format-outer-rest*))
    (cond
      ((and colonp atp)
       ;; ~:@{...~} (empty-body, fn version): each remaining arg is a
       ;; sublist; pass its elements as MULTIPLE args to fn via apply.
       (loop
         (when *format-iter-escape* (setq *format-iter-escape* nil) (return nil))
         (when (null arg-list) (return nil))
         (when (and (>= max-iter 0) (>= count max-iter)) (return nil))
         (let ((*format-outer-rest* (cdr arg-list)))
           (declare (special *format-outer-rest*))
           (apply fn stream (car arg-list)))
         (when *format-iter-escape* (setq *format-iter-escape* nil) (return nil))
         (setq arg-list (cdr arg-list))
         (setq count (+ count 1)))
       (cons new-i arg-list))
      (colonp
       ;; ~:{...~} (empty-body, fn version): each element of (car arg-list)
       ;; is a sublist; pass its elements as MULTIPLE args to fn via apply.
       (let ((lst (car arg-list))
             (rest-args (cdr arg-list)))
         (loop
           (when *format-iter-escape* (setq *format-iter-escape* nil) (return nil))
           (when (null lst) (return nil))
           (when (and (>= max-iter 0) (>= count max-iter)) (return nil))
           (let ((*format-outer-rest* (cdr lst)))
             (declare (special *format-outer-rest*))
             (apply fn stream (car lst)))
           (when *format-iter-escape* (setq *format-iter-escape* nil) (return nil))
           (setq lst (cdr lst))
           (setq count (+ count 1)))
         (cons new-i rest-args)))
      (atp
       (loop
         (when *format-iter-escape* (setq *format-iter-escape* nil) (return nil))
         (when (null arg-list) (return nil))
         (when (and (>= max-iter 0) (>= count max-iter)) (return nil))
         (let ((rem (apply fn stream arg-list)))
           (when *format-iter-escape* (setq *format-iter-escape* nil) (return nil))
           (if (eq rem arg-list) (return nil) (setq arg-list rem)))
         (setq count (+ count 1)))
       (cons new-i arg-list))
      (t
       (let ((lst (car arg-list))
             (rest-args (cdr arg-list)))
         (loop
           (when *format-iter-escape* (setq *format-iter-escape* nil) (return nil))
           (when (null lst) (return nil))
           (when (and (>= max-iter 0) (>= count max-iter)) (return nil))
           (let ((rem (apply fn stream lst)))
             (when *format-iter-escape* (setq *format-iter-escape* nil) (return nil))
             (if (eq rem lst) (return nil) (setq lst rem)))
           (setq count (+ count 1)))
         (cons new-i rest-args))))))

;;; ~<...~> justification helpers (CLHS 22.3.5.2, simple justification only).
;;; We deliberately do NOT implement the ~:; column-overflow clause or the
;;; logical-block / pretty-printer variant — those tests stay failing.

(defun %format-find-close-angle (control start len)
  "Scan CONTROL from START for the matching ~> (respecting nested ~<...~>).
   Skips parameters (digits, comma, -, V/v, #, '<char>) and modifiers (:, @)
   between ~ and the directive char.  Returns the position of the ~ in the
   ~> pair, or NIL if not found."
  (let ((pos start) (depth 1) (result nil))
    (loop
      (when (or result (>= pos len)) (return result))
      (if (/= (%prim-aref control pos) 126)
          (setq pos (+ pos 1))
          (let ((p (+ pos 1)))
            (loop
              (when (>= p len) (return nil))
              (let ((c (%prim-aref control p)))
                (cond
                  ((= c 39)
                   (setq p (+ p 1))
                   (when (< p len) (setq p (+ p 1))))
                  ((or (and (>= c 48) (<= c 57))
                       (= c 45) (= c 44)
                       (= c 118) (= c 86)
                       (= c 35) (= c 58) (= c 64))
                   (setq p (+ p 1)))
                  (t (return nil)))))
            (when (>= p len) (return result))
            (let ((dch (%prim-aref control p)))
              (cond
                ((= dch 60) (setq depth (+ depth 1)) (setq pos (+ p 1)))
                ((= dch 62)
                 (setq depth (- depth 1))
                 (if (= depth 0)
                     (setq result pos)
                     (setq pos (+ p 1))))
                (t (setq pos (+ p 1))))))))))

(defun %format-close-angle-end (control close-pos len)
  "Return the position immediately after the closing >.  CLOSE-POS points
   to the ~ in ~>.  Scans forward through any modifiers/params to land just
   past the >."
  (let ((p (+ close-pos 1)))
    (loop
      (when (>= p len) (return len))
      (let ((c (%prim-aref control p)))
        (cond
          ((= c 62) (return (+ p 1)))
          ((or (= c 58) (= c 64)
               (and (>= c 48) (<= c 57))
               (= c 45) (= c 44) (= c 118) (= c 86)
               (= c 35) (= c 39))
           (setq p (+ p 1)))
          (t (return (+ p 1))))))))

(defun %format-close-angle-colon-p (control close-pos len)
  "Return T if the ~> close at CLOSE-POS (the ~ position) had a colon
   modifier — i.e. it was actually ~:>.  CLHS 22.3.5.2: ~:> closes a
   logical-block (~<...~:>) rather than a simple justification (~<...~>)."
  (let ((p (+ close-pos 1)) (saw-colon nil))
    (loop
      (when (>= p len) (return saw-colon))
      (let ((c (%prim-aref control p)))
        (cond
          ((= c 58) (setq saw-colon t) (setq p (+ p 1)))   ; :
          ((= c 62) (return saw-colon))                    ; >
          ;; Skip params/at: digits, -, comma, V, #, ', @
          ((or (and (>= c 48) (<= c 57))
               (= c 45) (= c 44) (= c 118) (= c 86)
               (= c 35) (= c 64)
               (= c 39))
           (setq p (+ p 1)))
          (t (return saw-colon)))))))

(defun %format-segment-has-directive (seg)
  "Return T if the prefix/suffix segment SEG contains any ~-directive.
   CLHS 22.3.5.2: the prefix and suffix of a logical block (~<...~:>) must
   be literal — any embedded directive is an error.  A bare ~ at the very
   end is treated as non-directive (the close ~ never appears here)."
  (let ((len (array-length seg)) (pos 0) (found nil))
    (loop
      (when (or found (>= pos len)) (return found))
      (if (= (%prim-aref seg pos) 126)
          (setq found t)
          (setq pos (+ pos 1))))))

(defun %format-control-has-lb (control start end)
  "Return T if CONTROL[START,END) contains a top-level ~<...~:> logical
   block (a ~< whose matching close is a ~:>).  Skips nested ~<...~> and
   ~{...~} bodies so only the outermost level is examined."
  (let ((pos start) (found nil))
    (loop
      (when (or found (>= pos end)) (return found))
      (if (/= (%prim-aref control pos) 126)
          (setq pos (+ pos 1))
          (let ((p (+ pos 1)) (dch nil))
            (loop
              (when (>= p end) (return nil))
              (let ((c (%prim-aref control p)))
                (cond
                  ((= c 39)
                   (setq p (+ p 1))
                   (when (< p end) (setq p (+ p 1))))
                  ((or (and (>= c 48) (<= c 57))
                       (= c 45) (= c 44)
                       (= c 118) (= c 86)
                       (= c 35) (= c 58) (= c 64))
                   (setq p (+ p 1)))
                  (t (setq dch c) (return nil)))))
            (cond
              ((null dch) (setq pos end))
              ((= dch 60)
               (let ((close (%format-find-close-angle control (+ p 1) end)))
                 (if close
                     (progn
                       (when (%format-close-angle-colon-p control close end)
                         (setq found t))
                       (setq pos (%format-close-angle-end control close end)))
                     (setq pos end))))
              ((= dch 123)
               (let ((close (%format-find-close-brace control (+ p 1) end)))
                 (if close
                     (setq pos (%format-close-brace-end control close end))
                     (setq pos end))))
              (t (setq pos (+ p 1)))))))))

(defun %format-control-has-colonsemi-justify (control start end)
  "Return T if CONTROL[START,END) contains a top-level ~<...~> simple
   justification (NON-colon close) whose body contains a top-level ~:;
   column-overflow clause.  CLHS 22.3.5.2: such a justify may not co-occur
   in the same control with ~W/~_/~I/~:T/~<...~:>."
  (let ((pos start) (found nil))
    (loop
      (when (or found (>= pos end)) (return found))
      (if (/= (%prim-aref control pos) 126)
          (setq pos (+ pos 1))
          (let ((p (+ pos 1)) (dch nil))
            (loop
              (when (>= p end) (return nil))
              (let ((c (%prim-aref control p)))
                (cond
                  ((= c 39)
                   (setq p (+ p 1))
                   (when (< p end) (setq p (+ p 1))))
                  ((or (and (>= c 48) (<= c 57))
                       (= c 45) (= c 44)
                       (= c 118) (= c 86)
                       (= c 35) (= c 58) (= c 64))
                   (setq p (+ p 1)))
                  (t (setq dch c) (return nil)))))
            (cond
              ((null dch) (setq pos end))
              ((= dch 60)
               (let ((close (%format-find-close-angle control (+ p 1) end)))
                 (if close
                     (progn
                       (when (and (not (%format-close-angle-colon-p control close end))
                                  (%format-body-has-colon-semi
                                   (%substring control (+ p 1) close)))
                         (setq found t))
                       (setq pos (%format-close-angle-end control close end)))
                     (setq pos end))))
              ((= dch 123)
               (let ((close (%format-find-close-brace control (+ p 1) end)))
                 (if close
                     (setq pos (%format-close-brace-end control close end))
                     (setq pos end))))
              (t (setq pos (+ p 1)))))))))

(defun %format-split-segments (body)
  "Split a justification BODY string on top-level ~; (code 59), respecting
   nesting of ~<...~> and ~{...~} and skipping params/modifiers/'<char>
   when scanning past each ~.  Returns a list of segment substrings."
  (let ((len (array-length body))
        (segs nil)
        (seg-start 0)
        (pos 0))
    (loop
      (when (>= pos len)
        (setq segs (cons (%substring body seg-start len) segs))
        (return (%reverse-list segs)))
      (if (/= (%prim-aref body pos) 126)
          (setq pos (+ pos 1))
          ;; ~ — scan past params/modifiers to the directive char.
          (let ((p (+ pos 1)) (dch nil))
            (loop
              (when (>= p len) (return nil))
              (let ((c (%prim-aref body p)))
                (cond
                  ((= c 39)
                   (setq p (+ p 1))
                   (when (< p len) (setq p (+ p 1))))
                  ((or (and (>= c 48) (<= c 57))
                       (= c 45) (= c 44)
                       (= c 118) (= c 86)
                       (= c 35) (= c 58) (= c 64))
                   (setq p (+ p 1)))
                  (t (setq dch c) (return nil)))))
            (cond
              ((null dch) (setq pos len))
              ((= dch 59)  ; ~; top-level segment separator
               (setq segs (cons (%substring body seg-start pos) segs))
               (setq pos (+ p 1))
               (setq seg-start pos))
              ;; Nested ~<...~> or ~{...~}: skip to matching close so an
              ;; inner ~; doesn't split us.
              ((= dch 60)
               (let ((close (%format-find-close-angle body (+ p 1) len)))
                 (if close
                     (setq pos (%format-close-angle-end body close len))
                     (setq pos len))))
              ((= dch 123)
               (let ((close (%format-find-close-brace body (+ p 1) len)))
                 (if close
                     (setq pos (%format-close-brace-end body close len))
                     (setq pos len))))
              (t (setq pos (+ p 1)))))))))

(defun %reverse-list (lst)
  (let ((r nil) (p lst))
    (loop
      (when (null p) (return r))
      (setq r (cons (car p) r))
      (setq p (cdr p)))))

(defun %format-has-wpi-toplevel (control start end)
  "Return T if CONTROL[START,END) contains a top-level ~W (87/119),
   ~_ (95), or ~I (73/105) directive.  Skips parameters/modifiers and
   '<char>, and skips past nested ~<...~> and ~{...~} bodies so an inner
   directive doesn't trip the scan.  Used to enforce CLHS 22.3.5.2:
   ~W/~_/~I are not permitted in a justification context."
  (let ((pos start) (found nil))
    (loop
      (when (or found (>= pos end)) (return found))
      (if (/= (%prim-aref control pos) 126)
          (setq pos (+ pos 1))
          ;; ~ — scan past params/modifiers to the directive char.
          (let ((p (+ pos 1)) (dch nil) (colon nil))
            (loop
              (when (>= p end) (return nil))
              (let ((c (%prim-aref control p)))
                (cond
                  ((= c 39)
                   (setq p (+ p 1))
                   (when (< p end) (setq p (+ p 1))))
                  ((or (and (>= c 48) (<= c 57))
                       (= c 45) (= c 44)
                       (= c 118) (= c 86)
                       (= c 35) (= c 58) (= c 64))
                   (when (= c 58) (setq colon t))
                   (setq p (+ p 1)))
                  (t (setq dch c) (return nil)))))
            (cond
              ((null dch) (setq pos end))
              ;; ~W / ~_ / ~I — the prohibited directives.
              ((or (= dch 87) (= dch 119) (= dch 95) (= dch 73) (= dch 105))
               (setq found t))
              ;; ~:T, the pretty tab, likewise (FORMAT.JUSTIFY.ERROR.:T.1-3)
              ((and colon (or (= dch 84) (= dch 116)))
               (setq found t))
              ;; Skip past nested ~<...~> so an inner directive is ignored.
              ((= dch 60)
               (let ((close (%format-find-close-angle control (+ p 1) end)))
                 (if close
                     (setq pos (%format-close-angle-end control close end))
                     (setq pos end))))
              ;; Skip past nested ~{...~}.
              ((= dch 123)
               (let ((close (%format-find-close-brace control (+ p 1) end)))
                 (if close
                     (setq pos (%format-close-brace-end control close end))
                     (setq pos end))))
              (t (setq pos (+ p 1)))))))))

(defun %format-body-has-colon-semi (body)
  "Return T if justification BODY contains a top-level ~:; segment
   separator (the colon-semicolon clause of CLHS 22.3.5.2).  Skips
   params/'<char> and nested ~<...~>/~{...~} bodies."
  (let ((len (array-length body)) (pos 0) (found nil))
    (loop
      (when (or found (>= pos len)) (return found))
      (if (/= (%prim-aref body pos) 126)
          (setq pos (+ pos 1))
          (let ((p (+ pos 1)) (dch nil) (sawcolon nil))
            (loop
              (when (>= p len) (return nil))
              (let ((c (%prim-aref body p)))
                (cond
                  ((= c 39)
                   (setq p (+ p 1))
                   (when (< p len) (setq p (+ p 1))))
                  ((= c 58) (setq sawcolon t) (setq p (+ p 1)))
                  ((or (and (>= c 48) (<= c 57))
                       (= c 45) (= c 44)
                       (= c 118) (= c 86)
                       (= c 35) (= c 64))
                   (setq p (+ p 1)))
                  (t (setq dch c) (return nil)))))
            (cond
              ((null dch) (setq pos len))
              ((and (= dch 59) sawcolon) (setq found t))
              ((= dch 60)
               (let ((close (%format-find-close-angle body (+ p 1) len)))
                 (if close
                     (setq pos (%format-close-angle-end body close len))
                     (setq pos len))))
              ((= dch 123)
               (let ((close (%format-find-close-brace body (+ p 1) len)))
                 (if close
                     (setq pos (%format-close-brace-end body close len))
                     (setq pos len))))
              (t (setq pos (+ p 1)))))))))

(defun %format-close-angle-at-p (control close-pos len)
  "T if the ~> close at CLOSE-POS carried an @ modifier (~:@> = fill mode)."
  (let ((p (+ close-pos 1)) (saw-at nil))
    (loop
      (when (>= p len) (return saw-at))
      (let ((c (%prim-aref control p)))
        (cond
          ((= c 64) (setq saw-at t) (setq p (+ p 1)))
          ((= c 62) (return saw-at))
          ((or (and (>= c 48) (<= c 57)) (= c 45) (= c 44) (= c 118) (= c 86)
               (= c 35) (= c 58) (= c 39))
           (setq p (+ p 1)))
          (t (return saw-at)))))))

(defun %format-first-sep-atp (body)
  "T if the FIRST top-level ~; in BODY is ~@; -- in a logical block that
   makes the prefix a PER-LINE prefix (CLHS 22.3.5.2)."
  (let ((len (array-length body)) (pos 0))
    (loop
      (when (>= pos len) (return nil))
      (if (/= (%prim-aref body pos) 126)
          (setq pos (+ pos 1))
          (let ((p (+ pos 1)) (dch nil) (at nil))
            (loop
              (when (>= p len) (return nil))
              (let ((c (%prim-aref body p)))
                (cond
                  ((= c 39) (setq p (+ p 2)))
                  ((= c 64) (setq at t) (setq p (+ p 1)))
                  ((or (and (>= c 48) (<= c 57)) (= c 45) (= c 44)
                       (= c 118) (= c 86) (= c 35) (= c 58))
                   (setq p (+ p 1)))
                  (t (setq dch c) (return nil)))))
            (cond
              ((null dch) (return nil))
              ((= dch 59) (return at))
              ((= dch 60)
               (let ((close (%format-find-close-angle body (+ p 1) len)))
                 (setq pos (if close (%format-close-angle-end body close len) len))))
              ((= dch 123)
               (let ((close (%format-find-close-brace body (+ p 1) len)))
                 (setq pos (if close (%format-close-brace-end body close len) len))))
              (t (setq pos (+ p 1)))))))))

(defun %format-insert-fill-newlines (body)
  "~:@> fill mode (CLHS 22.3.5.2): a ~:_ after every group of blanks
   immediately contained in BODY (not inside a directive, and not the blanks
   a ~<Newline> directive leaves)."
  (let ((out (make-string-output-stream))
        (len (array-length body)) (pos 0))
    (loop
      (when (>= pos len) (return nil))
      (let ((c (%prim-aref body pos)))
        (cond
          ((= c 126)
           ;; copy the whole directive (through a nested ~<..~> / ~{..~})
           (let ((p (+ pos 1)) (dch nil))
             (loop
               (when (>= p len) (return nil))
               (let ((d (%prim-aref body p)))
                 (cond
                   ((= d 39) (setq p (+ p 2)))
                   ((or (and (>= d 48) (<= d 57)) (= d 45) (= d 44)
                        (= d 118) (= d 86) (= d 35) (= d 58) (= d 64))
                    (setq p (+ p 1)))
                   (t (setq dch d) (return nil)))))
             (let ((end (cond ((null dch) len)
                              ((= dch 60)
                               (let ((close (%format-find-close-angle body (+ p 1) len)))
                                 (if close (%format-close-angle-end body close len) len)))
                              ((= dch 123)
                               (let ((close (%format-find-close-brace body (+ p 1) len)))
                                 (if close (%format-close-brace-end body close len) len)))
                              (t (+ p 1)))))
               (if (and dch (= dch 123)
                        (%format-find-close-brace body (+ p 1) len))
                   ;; ~{...~}: its body's blanks get fill newlines too, as
                   ;; SBCL does -- "~:@<~@{~A~^ ~}~:@>" at margin 2 breaks
                   ;; between the elements (upstream FORMAT.LOGICAL-BLOCK.22,
                   ;; .25, .27-.29).
                   (let ((close (%format-find-close-brace body (+ p 1) len))
                         (k pos))
                     (loop (when (> k p) (return nil))
                       (%print-char (%prim-aref body k) out) (setq k (+ k 1)))
                     (%print-string-raw
                      (%format-insert-fill-newlines (subseq body (+ p 1) close)) out)
                     (setq k close)
                     (loop (when (>= k (min end len)) (return nil))
                       (%print-char (%prim-aref body k) out) (setq k (+ k 1))))
                   (let ((k pos))
                     (loop (when (>= k (min end len)) (return nil))
                       (%print-char (%prim-aref body k) out) (setq k (+ k 1)))))
               ;; ~<Newline> swallows the following blanks itself
               (when (and dch (= dch 10))
                 (loop (when (or (>= end len) (/= (%prim-aref body end) 32)) (return nil))
                   (%print-char 32 out) (setq end (+ end 1))))
               (setq pos end))))
          ((= c 32)
           (loop (when (or (>= pos len) (/= (%prim-aref body pos) 32)) (return nil))
             (%print-char 32 out) (setq pos (+ pos 1)))
           (%print-char 126 out) (%print-char 58 out) (%print-char 95 out))
          (t (%print-char c out) (setq pos (+ pos 1))))))
    (get-output-stream-string out)))

(defun %format-logical-block (stream body arg-list colonp atp &optional fillp)
  "Render a ~<...~:> logical block (CLHS 22.3.5.2) as a real pretty-printer
   logical block (%PP-BEGIN / %PP-END): ~_ ~I ~T inside it are laid out.

   COLONP = ~:< (default prefix/suffix \"(\"/\")\"); ATP = ~@< (the block's
   list is the WHOLE remaining arg-list); FILLP = closed with ~:@> (a fill
   newline after every blank group).  BODY splits on top-level ~; into
   (body), (prefix body) or (prefix body suffix); a prefix ended by ~@; is a
   PER-LINE prefix.  Returns the remaining (unconsumed) arg-list."
  (declare (special *format-iter-escape*))
  (let* ((segs (%format-split-segments body))
         (nsegs (length segs))
         (prefix nil) (suffix nil) (inner nil)
         (per-line (and (>= nsegs 2) (%format-first-sep-atp body))))
    (cond
      ((>= nsegs 3)
       (setq prefix (nth 0 segs))
       (setq inner (nth 1 segs))
       (setq suffix (nth 2 segs)))
      ((= nsegs 2)
       (setq prefix (nth 0 segs))
       (setq inner (nth 1 segs)))
      (t
       (setq inner (if segs (car segs) ""))))
    ;; CLHS: prefix/suffix segments must be literal — embedded directives err.
    (when (and prefix (%format-segment-has-directive prefix))
      (error "Logical-block (~~<...~~:>) prefix must not contain directives."))
    (when (and suffix (%format-segment-has-directive suffix))
      (error "Logical-block (~~<...~~:>) suffix must not contain directives."))
    (when fillp (setq inner (%format-insert-fill-newlines inner)))
    (when (and colonp (null prefix)) (setq prefix "("))
    (when (and colonp (null suffix)) (setq suffix ")"))
    ;; ~@< iterates over the WHOLE remaining arg-list; otherwise the block
    ;; consumes exactly one arg, and a non-list atom is printed with ~A with
    ;; the prefix/suffix/body skipped.
    (if (and (not atp) (car arg-list) (not (consp (car arg-list))))
        (progn
          (princ-to-stream (car arg-list) stream)
          (cdr arg-list))
        (let* ((sub (if atp arg-list (car arg-list)))
               (cap (%pp-begin stream sub
                               (if per-line nil prefix)
                               (if per-line prefix nil)))
               (rest-args nil))
          ;; CLHS 22.3.5.2: ~^ inside the block ends the body only.
          (setq *format-iter-escape* nil)
          (setq rest-args (%format-impl cap inner sub))
          (setq *format-iter-escape* nil)
          (%pp-end cap suffix)
          (if atp rest-args (cdr arg-list))))))

(defvar *format-justify-spare* 0
  "The SPARE parameter (the first) of the ~spare,width:; clause last read by
   %FORMAT-JUSTIFY-OVERFLOW-WIDTH.")

(defun %format-justify-overflow-width (body)
  "If the FIRST top-level segment of justification BODY is terminated by a
   ~:; (colon-semicolon, the CLHS 22.3.5.3 line-overflow clause) rather than a
   plain ~;, return the WIDTH parameter of that ~:; (its second param) — or
   T when the ~:; carries no width param (meaning 'use the line width').
   Return NIL when the body has no leading ~:; overflow clause.

   Scans the first ~-directive that is a top-level `;' (59); if it had a `:'
   modifier it is the overflow clause.  Nested ~<...~> / ~{...~} are skipped so
   an inner ~; / ~:; does not match.  Honors V/# only as literal placeholders
   (returns T for a non-literal width since we cannot resolve the arg here)."
  (let ((len (array-length body)) (pos 0) (result :none))
    (loop
      (when (or (not (eq result :none)) (>= pos len)) (return (if (eq result :none) nil result)))
      (if (/= (%prim-aref body pos) 126)
          (setq pos (+ pos 1))
          (let ((p (+ pos 1)) (dch nil) (sawcolon nil)
                (cur 0) (have-cur nil) (pidx 0) (width nil) (spare nil))
            (loop
              (when (>= p len) (return nil))
              (let ((c (%prim-aref body p)))
                (cond
                  ((= c 39)            ; '<char> — char param
                   (setq p (+ p 1))
                   (when (< p len) (setq p (+ p 1)))
                   (when (= pidx 1) (setq width t))
                   (setq pidx (+ pidx 1)) (setq have-cur nil))
                  ((and (>= c 48) (<= c 57))   ; digit
                   (setq cur (+ (* cur 10) (- c 48)))
                   (setq have-cur t) (setq p (+ p 1)))
                  ((= c 44)            ; , — param separator
                   (when (and (= pidx 1) have-cur) (setq width cur))
                   (when (and (= pidx 0) have-cur) (setq spare cur))
                   (setq pidx (+ pidx 1)) (setq cur 0) (setq have-cur nil)
                   (setq p (+ p 1)))
                  ((or (= c 118) (= c 86) (= c 35))  ; V / # — runtime param
                   (when (= pidx 1) (setq width t))
                   (setq pidx (+ pidx 1)) (setq have-cur nil) (setq p (+ p 1)))
                  ((= c 58) (setq sawcolon t) (setq p (+ p 1)))   ; :
                  ((= c 64) (setq p (+ p 1)))                     ; @
                  ((= c 45) (setq p (+ p 1)))                     ; -
                  (t (setq dch c) (return nil)))))
            (cond
              ((null dch) (setq pos len))
              ;; First top-level `;' decides: ~:; → overflow clause.
              ((= dch 59)
               (when (and (= pidx 1) have-cur) (setq width cur))
               (when (and (= pidx 0) have-cur) (setq spare cur))
               (setq *format-justify-spare* (if spare spare 0))
               (if sawcolon
                   (setq result (if width width t))
                   (setq result nil)))
              ;; Skip nested ~<...~> / ~{...~} so their inner ~; is ignored.
              ((= dch 60)
               (let ((close (%format-find-close-angle body (+ p 1) len)))
                 (if close
                     (setq pos (%format-close-angle-end body close len))
                     (setq pos len))))
              ((= dch 123)
               (let ((close (%format-find-close-brace body (+ p 1) len)))
                 (if close
                     (setq pos (%format-close-brace-end body close len))
                     (setq pos len))))
              (t (setq pos (+ p 1)))))))))

(defun %format-justify (stream body arg-list colonp atp param1 param2 param3 param4)
  "Render a simple ~<...~> justification.  BODY is the substring between
   ~< and ~>.  Returns the remaining arg-list.
   PARAM1=mincol(0) PARAM2=colinc(1) PARAM3=minpad(0) PARAM4=padchar(#\\Space).
   Honors ~^ (escape in segment k drops segments k..N)."
  (declare (special *format-iter-escape* *print-right-margin*))
  (let* ((mincol (if param1 param1 0))
         (colinc (if param2 param2 1))
         (minpad (if param3 param3 0))
         (padcode (%ensure-char-code (if param4 param4 32)))
         (segs (%format-split-segments body))
         ;; CLHS 22.3.5.3: when the FIRST clause is terminated by ~:; it is the
         ;; line-overflow indicator, NOT a justified segment.  It is printed only
         ;; if the line would overflow; its ~spare,width:; WIDTH (or the line
         ;; width when absent) bounds the justified content.  We have no true
         ;; column engine (Tier-1, margin 100), so we approximate: render the
         ;; remaining clauses, and emit the overflow prefix iff their combined
         ;; text length reaches WIDTH.
         (overflow-w (%format-justify-overflow-width body))
         (overflow-prefix nil)
         (rendered nil)   ; reversed list of segment strings (kept ones)
         (args arg-list)
         (escaped nil))
    (when (or (null colinc) (= colinc 0)) (setq colinc 1))
    ;; Pop the overflow-indicator clause off the front and render it; the
    ;; justification math below then runs over the REMAINING clauses only.
    (when (and overflow-w segs)
      (let ((s (make-string-output-stream)))
        (setq *format-iter-escape* nil)
        (setq args (%format-impl s (car segs) args))
        (setq *format-iter-escape* nil)
        (setq overflow-prefix (get-output-stream-string s)))
      (setq segs (cdr segs)))
    ;; Render each segment, threading args.  ~^ in a segment drops it and
    ;; all following segments.
    (let ((p segs))
      (loop
        (when (or (null p) escaped) (return nil))
        (let ((s (make-string-output-stream)))
          (setq *format-iter-escape* nil)
          (setq args (%format-impl s (car p) args))
          (if *format-iter-escape*
              (progn (setq *format-iter-escape* nil) (setq escaped t))
              (setq rendered (cons (get-output-stream-string s) rendered))))
        (setq p (cdr p))))
    (let* ((kept (%reverse-list rendered))
           (nsegs (length kept))
           (text-len 0))
      (let ((k kept))
        (loop
          (when (null k) (return nil))
          (setq text-len (+ text-len (array-length (car k))))
          (setq k (cdr k))))
      ;; Emit the line-overflow indicator (the leading ~:; clause) BEFORE the
      ;; justified content, but only when the content reaches the overflow
      ;; width.  WIDTH = T means "use the line width" (no explicit param), for
      ;; which we use *print-right-margin* (defaulting to a wide line) so short
      ;; content never trips it.  With an explicit numeric WIDTH (e.g. ~0,3:;)
      ;; the prefix fires once the content is at least that wide.
      ;; Number of inter-segment gaps that receive padding.
      ;; N segments → N-1 internal gaps; : adds a leading gap, @ a trailing.
      (let* ((internal-gaps (if (> nsegs 1) (- nsegs 1) 0))
             ;; GAPS = number of padding insertion points used for
             ;; distributing the justification padding.
             (gaps (cond
                     ((= nsegs 1)
                      (cond ((and colonp atp) 2)
                            (colonp 1)
                            (atp 1)
                            (t 1)))   ; default: pad before (right justify)
                     (t (+ internal-gaps
                           (if colonp 1 0)
                           (if atp 1 0)))))
             ;; MINPAD-GAPS = number of gaps that get at least MINPAD chars.
             ;; CLHS 22.3.5.2: minpad is a minimum BETWEEN segments — it does
             ;; NOT apply to the lone right-justify pad point of a single
             ;; segment with no : or @ modifier (format.justify.8).  A :
             ;; (leading) or @ (trailing) gap does count.
             (minpad-gaps (cond
                            ((= nsegs 1)
                             (+ (if colonp 1 0) (if atp 1 0)))
                            (t (+ internal-gaps
                                  (if colonp 1 0)
                                  (if atp 1 0))))))
        ;; CLHS 22.3.5.2: field width = smallest value of the form
        ;; mincol + k*colinc (k >= 0) that is >= text + minpad*minpad-gaps.
        (let ((needed (+ text-len (* minpad minpad-gaps)))
              (total mincol))
          (loop
            (when (>= total needed) (return nil))
            (setq total (+ total colinc)))
          ;; The overflow clause is printed when the justified field would
          ;; pass WIDTH from the current column: COLUMN + SPARE + FIELD > WIDTH
          ;; (as SBCL; format.justify.38/40).
          (when overflow-prefix
            (let* ((rm *print-right-margin*)
                   (w (cond ((integerp overflow-w) overflow-w)
                            ((integerp rm) rm)
                            (t 72)))
                   (col (%stream-column stream)))
              (when (> (+ (if (integerp col) col 0) *format-justify-spare* total) w)
                (%print-string-raw overflow-prefix stream))))
          (let* ((pad-total (- total text-len))
                 (gapn gaps))
            (when (< pad-total 0) (setq pad-total 0))
            (when (= gapn 0) (setq gapn 1))
            ;; Distribute pad-total across gapn gaps, the extra to the
            ;; RIGHTMOST gaps (as SBCL: ~15<AA~;BBBB~;CCCC~> pads 1 then 2).
            (let* ((base (%floordiv pad-total gapn))
                   (extra (- pad-total (* base gapn))))
              (%format-emit-justified stream kept nsegs colonp atp
                                      base (- gapn extra) padcode))))))
    args))

(defun %floordiv (a b)
  (if (= b 0) 0 (truncate a b)))

(defun %format-emit-pad (n code stream)
  (let ((i 0))
    (loop
      (when (>= i n) (return nil))
      (%print-char code stream)
      (setq i (+ i 1)))))

(defun %format-emit-justified (stream segs nsegs colonp atp base first-extra padcode)
  "Emit the kept SEGS interleaved with padding gaps.  BASE is the base pad
   per gap; the gaps from index FIRST-EXTRA on get one more.  Gap layout:
     nsegs=1: one gap, placed before/after/both per : @.
     nsegs>1: internal gaps (nsegs-1), plus a leading gap if :, trailing if @."
  ;; gap-sizes computed on the fly; we track which gap index we're at.
  (let ((gap-idx 0))
    (flet ((gap-size ()
             (let ((sz base))
               (when (>= gap-idx first-extra) (setq sz (+ sz 1)))
               (setq gap-idx (+ gap-idx 1))
               sz)))
      (cond
        ((= nsegs 0)
         ;; No segments (e.g. ~<~>): one gap.
         (%format-emit-pad (gap-size) padcode stream))
        ((= nsegs 1)
         (let ((seg (car segs)))
           (cond
             ((and colonp atp)
              (%format-emit-pad (gap-size) padcode stream)
              (%print-string-raw seg stream)
              (%format-emit-pad (gap-size) padcode stream))
             (atp
              (%print-string-raw seg stream)
              (%format-emit-pad (gap-size) padcode stream))
             (t  ; colonp or plain: pad before (right justify)
              (%format-emit-pad (gap-size) padcode stream)
              (%print-string-raw seg stream)))))
        (t
         ;; Leading gap if colonp.
         (when colonp (%format-emit-pad (gap-size) padcode stream))
         (let ((p segs) (first t))
           (loop
             (when (null p) (return nil))
             (when (not first)
               (%format-emit-pad (gap-size) padcode stream))
             (%print-string-raw (car p) stream)
             (setq first nil)
             (setq p (cdr p))))
         ;; Trailing gap if atp.
         (when atp (%format-emit-pad (gap-size) padcode stream)))))))

;;; ============================================================
;;; ~F fixed-format floating point (CLHS 22.3.3.1)
;;; ============================================================

(defun %pow10 (n)
  "10^N as an exact rational (a ratio when N<0)."
  (if (>= n 0)
      (expt 10 n)
      (%make-rat 1 (expt 10 (- 0 n)))))

(defun %fmt-real-to-rat (x)
  "Exact rational value of real X (integer / ratio / IEEE float)."
  (cond ((integerp x) x)
        ((%ieee-float-p x) (%ieee-float-to-rat x))
        (t x)))                              ; ratio is already rational

(defun %decimal-digit-count (n)
  "Number of decimal digits in non-negative integer N (0 -> 1)."
  (if (= n 0)
      1
      (let ((c 0) (m n))
        (loop (when (= m 0) (return c))
              (setq m (truncate m 10))
              (setq c (+ c 1))))))

(defun %print-zero-padded (n width s)
  "Print non-negative integer N in decimal to stream S, left-padded with
   '0' to at least WIDTH characters."
  (let ((dc (%decimal-digit-count n)))
    (when (< dc width)
      (let ((i 0))
        (loop (when (>= i (- width dc)) (return nil))
              (%print-char 48 s) (setq i (+ i 1)))))
    (%print-decimal-to-stream n s)))

(defun %format-f-core (x d scale atp)
  "Return the core ~F rendering of real X as a string: optional sign, the
   integer part, a '.', and the fraction.  D = fixed number of fraction
   digits (NIL = shortest round-trip, >=1 digit).  SCALE = decimal scale
   factor k (value printed is X*10^scale).  ATP forces a leading '+'."
  (let* ((rat (%fmt-real-to-rat x))
         ;; Sign from the float's sign BIT (so -0.0 prints "-0.0"); the
         ;; rational of -0.0 is plain 0 and would lose the sign.
         (neg (if (%ieee-float-p x)
                  (< (car (%ieee-float-decode-bits x)) 0)
                  (< rat 0)))
         (arat (if (< rat 0) (- 0 rat) rat))
         (s (make-string-output-stream)))
    (cond (neg (%print-char 45 s))            ; -
          (atp (%print-char 43 s)))           ; +
    (if d
        ;; Fixed D decimals: round(|x| * 10^(d+scale)) to an integer, then
        ;; split off the last D digits as the fraction.
        (let* ((p (+ d scale))
               (scaled (round (* arat (%pow10 p))))
               (tens (expt 10 d))
               (ipart (truncate scaled tens))
               (fpart (- scaled (* ipart tens))))
          (%print-decimal-to-stream ipart s)
          (%print-char 46 s)                  ; .
          (when (> d 0) (%print-zero-padded fpart d s)))
        ;; Shortest round-trip digits, positional, >=1 fraction digit.
        (let* ((fobj (%fmt-x-as-float x))
               (dec (%ieee-float-decode-bits fobj))
               (mant (cadr dec)) (e (caddr dec)))
          (if (or (eq mant :infinity) (eq mant :nan) (= mant 0))
              (progn (%print-char 48 s) (%print-char 46 s) (%print-char 48 s))
              (let* ((dk (%dragon4-digits mant e (if (single-float-p fobj) 24 53)))
                     (digits (car dk))
                     (k (+ (cdr dk) scale)))
                (%format-f-positional digits k s)))))
    (get-output-stream-string s)))

(defun %fmt-x-as-float (x)
  "Coerce real X to an IEEE float for shortest-digit rendering."
  (if (%ieee-float-p x) x (%any-to-float x)))

(defun %format-f-positional (digits k s)
  "Write DIGITS (0-9 ints) positionally to stream S with value 0.<digits>*10^k,
   always fixed notation, always at least one digit after the point."
  (let ((ndig (length digits)))
    (cond
      ((<= k 0)
       (%print-char 48 s) (%print-char 46 s)   ; 0.
       (let ((z (- 0 k)))
         (loop (when (<= z 0) (return nil))
               (%print-char 48 s) (setq z (- z 1))))
       (dolist (d digits) (%print-char (+ 48 d) s)))
      ((>= k ndig)
       (dolist (d digits) (%print-char (+ 48 d) s))
       (let ((z (- k ndig)))
         (loop (when (<= z 0) (return nil))
               (%print-char 48 s) (setq z (- z 1))))
       (%print-char 46 s) (%print-char 48 s))  ; .0
      (t
       (let ((i 0))
         (dolist (d digits)
           (when (= i k) (%print-char 46 s))
           (%print-char (+ 48 d) s)
           (setq i (+ i 1))))))))

(defun %fmt-real-negative-p (x)
  "Sign-aware negativity: a float's sign BIT (so -0.0 counts), else value<0."
  (if (%ieee-float-p x)
      (< (car (%ieee-float-decode-bits x)) 0)
      (< x 0)))

(defun %round-real-to-decimals (x scale deff)
  "Exact rational of X*10^scale rounded to DEFF decimal places (sign kept)."
  (let* ((rat (%fmt-real-to-rat x))
         (srat (* rat (%pow10 scale)))
         (tens (%pow10 deff))
         (scaled (round (* srat tens))))      ; nearest integer, ties to even
    (if (= scaled 0) 0 (%make-rat scaled tens))))

(defun %format-fixed-float (x w d scale ovf pad atp stream)
  "~w,d,k,ovf,padF — emit X in fixed format right-justified in width W.
   Drops the leading 0 before the point to help fit W; if still too wide and
   OVF is supplied, emits W copies of OVF."
  (let* ((scale (if scale scale 0))
         (core (%format-f-core x d scale atp))
         (padc (if pad pad 32)))             ; default pad = space
    ;; CLHS 22.3.3.1: when D is omitted and the shortest form overflows W,
    ;; reduce the fraction to the largest D (>=0) that fits, rounding the
    ;; value; a reduced-to-zero fraction still prints one digit (1.1 -> "1.0").
    (when (and w (null d) (> (length core) w))
      (let* ((asrat (let ((r (%fmt-real-to-rat x)))
                      (* (if (< r 0) (- 0 r) r) (%pow10 scale))))
             (ipart (truncate asrat))
             (intdigits (if (= ipart 0) 1 (%decimal-digit-count ipart)))
             (sw (if (or (%fmt-real-negative-p x) atp) 1 0))
             (deff (- w sw intdigits 1)))
        (when (< deff 0) (setq deff 0))
        (let ((rcore (%format-f-core (%round-real-to-decimals x scale deff)
                                     nil 0 atp)))
          (when (<= (length rcore) (length core)) (setq core rcore)))))
    (if (not w)
        (%print-string-raw core stream)
        (let ((len (length core)))
          ;; Leading-zero drop: if too wide and core is "0.xxx" or "-0."/"+0.",
          ;; remove the 0 before the decimal point to try to fit W.
          ;; ... but never down to a bare "." with no digit at all ("~0,0f"
          ;; of 0.01 is "0.", FORMAT.F.46B; "~1f" of it is ".0").
          (when (and (> len w)
                     (let ((dp (%string-find-char core 46)))
                       (and dp (< (+ dp 1) len))))
            (let* ((dotpos (%string-find-char core 46))
                   (zpos (if (and dotpos (> dotpos 0)) (- dotpos 1) -1)))
              (when (and (>= zpos 0)
                         (= (char-code (char core zpos)) 48)
                         (or (= zpos 0)
                             (let ((c (char-code (char core (- zpos 1)))))
                               (or (= c 45) (= c 43)))))  ; preceded by sign or start
                (setq core (%string-delete-at core zpos))
                (setq len (- len 1)))))
          (if (and ovf (> len w))
              (let ((i 0)) (loop (when (>= i w) (return nil))
                                 (%print-char ovf stream) (setq i (+ i 1))))
              (progn
                (when (< len w)
                  (let ((i 0)) (loop (when (>= i (- w len)) (return nil))
                                     (%print-char padc stream) (setq i (+ i 1)))))
                (%print-string-raw core stream)))))))

;;; ============================================================
;;; ~E / ~G floating point (CLHS 22.3.3.2 / 22.3.3.3)
;;; ============================================================

(defun %fe-shortest (f)
  "(digits . k): the shortest round-trip digits of non-zero float F, value
   = 0.<digits> * 10^k (the digits the printer itself uses)."
  (let* ((dec (%ieee-float-decode-bits f)))
    (%dragon4-digits (cadr dec) (caddr dec) (if (single-float-p f) 24 53))))

(defun %fe-zero-string (n)
  (let ((s (make-string-output-stream)) (i 0))
    (loop (when (>= i n) (return nil)) (%print-char 48 s) (setq i (+ i 1)))
    (get-output-stream-string s)))

(defun %format-exp-float (x w d e k ovf pad expch atp stream)
  "~w,d,e,k,overflowchar,padchar,exptcharE.  A rational argument is printed
   as a single float (CLHS)."
  (let* ((fx (if (%ieee-float-p x) x (float x 1.0)))
         (dec (%ieee-float-decode-bits fx))
         (neg (< (car dec) 0))
         (zero (eql (cadr dec) 0))
         (rat (%fmt-real-to-rat fx))
         (arat (if (< rat 0) (- 0 rat) rat))
         (k (if k k 1))
         (e10 0)
         (ds ""))
    (cond
      (d
       (let ((nsig (if (> k 0) (+ d 1) (+ d k))))
         (when (< nsig 0) (setq nsig 0))
         (if zero
             (setq ds (%fe-zero-string nsig))
             (progn
               (setq e10 (- (cdr (%fe-shortest fx)) 1))
               (loop (when (< arat (%pow10 (+ e10 1))) (return nil)) (setq e10 (+ e10 1)))
               (loop (when (>= arat (%pow10 e10)) (return nil)) (setq e10 (- e10 1)))
               (let ((scaled (round (* arat (%pow10 (- (- nsig 1) e10))))))
                 (when (>= scaled (expt 10 nsig))
                   (setq e10 (+ e10 1))
                   (setq scaled (round (* arat (%pow10 (- (- nsig 1) e10))))))
                 (let ((sd (make-string-output-stream)))
                   (when (> nsig 0) (%print-zero-padded scaled nsig sd))
                   (setq ds (get-output-stream-string sd))))))))
      (zero (setq ds "0"))
      (t
       (let* ((dk (%fe-shortest fx))
              (sd (make-string-output-stream)))
         (setq e10 (- (cdr dk) 1))
         (dolist (dg (car dk)) (%print-char (+ 48 dg) sd))
         (setq ds (get-output-stream-string sd)))))
    ;; Without D, keep K digits before the point and at least one after.
    (when (and (null d) (> k 0) (<= (length ds) k))
      (setq ds (concatenate 'string ds (%fe-zero-string (- (+ k 1) (length ds))))))
    (let* ((expo (- (+ e10 1) k))
           (mant (if (> k 0)
                     (concatenate 'string (subseq ds 0 (min k (length ds))) "."
                                  (if (> (length ds) k) (subseq ds k) ""))
                     (concatenate 'string "0." (%fe-zero-string (- 0 k)) ds)))
           (ed (let ((sx (make-string-output-stream)))
                 (%print-decimal-to-stream (if (< expo 0) (- 0 expo) expo) sx)
                 (get-output-stream-string sx)))
           (ed (if (and e (< (length ed) e))
                   (concatenate 'string (%fe-zero-string (- e (length ed))) ed)
                   ed))
           (mk (if expch
                   (if (characterp expch) (char-code expch) expch)
                   (let ((m (%float-print-marker fx))) (if m m 101))))
           (sign (cond (neg "-") (atp "+") (t "")))
           (padc (if pad (if (characterp pad) (char-code pad) pad) 32))
           (ovc (if ovf (if (characterp ovf) (char-code ovf) ovf) nil))
           (body (concatenate 'string sign mant (string (code-char mk))
                              (if (< expo 0) "-" "+") ed)))
      ;; Too wide: drop the leading 0 of "0.", as ~F does.
      (when (and w (> (length body) w) (> (length mant) 1)
                 (string= (subseq mant 0 2) "0."))
        (setq body (concatenate 'string sign (subseq mant 1) (string (code-char mk))
                                (if (< expo 0) "-" "+") ed)))
      ;; Still too wide with no D: the single 0 after the point was only
      ;; padding, so drop it -- (format nil "~5e" 1.0) is "1.e+0" (CLHS
      ;; 22.3.3.2; upstream FORMAT.E.4/.5/.7-.9).
      (let ((ml (length mant)))
        (when (and w (null d) (> (length body) w) (> ml 1)
                   (char= (char mant (- ml 1)) #\0)
                   (char= (char mant (- ml 2)) #\.))
          (setq mant (subseq mant 0 (- ml 1)))
          (setq body (concatenate 'string sign mant (string (code-char mk))
                                  (if (< expo 0) "-" "+") ed))))
      (if (and ovc (or (and w (> (length body) w))
                       (and e (> (length ed) e))))
          (let ((i 0)) (loop (when (>= i (if w w 0)) (return nil))
                             (%print-char ovc stream) (setq i (+ i 1))))
          (progn
            (when (and w (< (length body) w))
              (let ((i 0)) (loop (when (>= i (- w (length body))) (return nil))
                                 (%print-char padc stream) (setq i (+ i 1)))))
            (%print-string-raw body stream))))))

(defun %format-general-float (x w d e k ovf pad expch atp stream)
  "~w,d,e,k,overflowchar,padchar,exptcharG (CLHS 22.3.3.3): ~F with the
   exponent's width in trailing spaces when the value suits it, else ~E."
  (let* ((fx (if (%ieee-float-p x) x (float x 1.0)))
         (dec (%ieee-float-decode-bits fx))
         (zero (eql (cadr dec) 0))
         (dk (if zero nil (%fe-shortest fx)))
         (n (if zero 0 (cdr dk)))
         (q (if zero 1 (length (car dk))))
         (d (if d d (max q (min n 7))))
         (ee (if e (+ e 2) 4))
         (ww (if w (- w ee) nil))
         (dd (- d n)))
    (if (and (<= 0 dd) (<= dd d))
        (progn
          (%format-fixed-float fx ww dd nil ovf pad atp stream)
          (let ((i 0)) (loop (when (>= i ee) (return nil))
                             (%print-char 32 stream) (setq i (+ i 1)))))
        (%format-exp-float x w d e k ovf pad expch atp stream))))

(defun %string-find-char (str ch)
  "Index of first char CH (code) in STR, or NIL."
  (let ((n (length str)) (i 0))
    (loop (when (>= i n) (return nil))
          (when (= (char-code (char str i)) ch) (return i))
          (setq i (+ i 1)))))

(defun %string-delete-at (str pos)
  "Copy of STR with the char at POS removed."
  (let ((n (length str)) (s (make-string-output-stream)) (i 0))
    (loop (when (>= i n) (return nil))
          (unless (= i pos) (%print-char (char-code (char str i)) s))
          (setq i (+ i 1)))
    (get-output-stream-string s)))

(defun %format-call-user-fn (stream control fn-start fn-end arg-list colonp atp
                             plist)
  "FORMAT ~/NAME/ (CLHS 22.3.5.4): call NAME with the stream, the next arg,
   colon-p, at-sign-p and the directive's parameters.  NAME (CONTROL[FN-START
   ..FN-END)) is read as if upper case; unqualified names are in CL-USER.
   Returns the remaining arg list.  (It used to skip the argument and print
   nothing: format-slash 0/19.)  A separate function, not inline in
   %FORMAT-IMPL: inlined there it made every ~/ signal PROGRAM-ERROR."
  (let ((pkg-out (make-string-output-stream))
        (sym-out (make-string-output-stream))
        (seen-colon nil) (just-colon nil)
        (k fn-start))
    ;; Split at the first ':' ("PKG:NAME" / "PKG::NAME"), upcasing.  Later
    ;; colons belong to the name (FORMAT./.11: "cL-tESt:FUNCTION:FOR::...").
    (loop
      (when (>= k fn-end) (return nil))
      (let ((c (%prim-aref control k)))
        (cond
          ((and (= c 58) (not seen-colon)) (setq seen-colon t just-colon t))
          ((and (= c 58) just-colon) (setq just-colon nil))
          (t (setq just-colon nil)
             (%print-char (%code-upcase c)
                          (if seen-colon sym-out pkg-out)))))
      (setq k (+ k 1)))
    (let* ((first-part (get-output-stream-string pkg-out))
           (second-part (get-output-stream-string sym-out))
           (pkg (find-package (if seen-colon first-part "COMMON-LISP-USER")))
           (sym-name (if seen-colon second-part first-part))
           (sym (and pkg (find-symbol sym-name pkg)))
           (params (let ((r (reverse plist)))
                     ;; the directive's parameters, trailing unsupplied ones dropped
                     (loop (if (and r (null (car r))) (setq r (cdr r)) (return nil)))
                     (reverse r))))
      (unless (and sym (fboundp sym))
        (error "FORMAT ~~/~A/: undefined function" sym-name))
      (if params
          (apply (symbol-function sym)
                 (cons stream (cons (car arg-list) (cons colonp (cons atp params)))))
          (funcall (symbol-function sym) stream (car arg-list) colonp atp))
      (cdr arg-list))))

;;; Main format implementation
;;; Returns remaining args (for use by formatter)
(defun %fmt-skip-params (control j len)
  "Index of the directive character of the FORMAT directive whose parameters
   start at J (just after the tilde): skips prefix parameters (digits, signs,
   commas, V, #, 'c) and the : / @ modifiers."
  (loop
    (when (>= j len) (return j))
    (let ((c (%prim-aref control j)))
      (cond
        ((= c 39) (setq j (+ j 2)))                     ; 'c -- a quoted char
        ((or (and (>= c 48) (<= c 57))                  ; digit
             (= c 44) (= c 43) (= c 45)                 ; , + -
             (= c 86) (= c 118) (= c 35)                ; V v #
             (= c 58) (= c 64))                         ; : @
         (setq j (+ j 1)))
        (t (return j))))))

(defun %format-impl (stream control args &optional (origin args))
  "Core format. Returns remaining unused args.
   ORIGIN is the argument list of the directive level CONTROL belongs to: ARGS itself, except
   for a clause of ~[...~], which is the SAME level as its ~[ (CLHS 22.3.7.2) -- it is handed
   the args left at the ~[ and ORIGIN, so ~:* and ~@* inside it count from where the level
   began, not from the clause."
  ;; CLHS 22.3: a format control may be a FUNCTION (the result of FORMATTER)
  ;; instead of a string.  When so, it consumes the stream + args and returns
  ;; the unused tail — exactly the formatter-closure contract.  Detect and
  ;; delegate before touching array-length (which would read garbage off a
  ;; closure object).
  (when (functionp control)
    (return-from %format-impl (apply control stream args)))
  (let ((len (array-length control))
        (i 0)
        (arg-list args)
        ;; Tracks the last arg consumed by the most recent value-printing
        ;; directive — used by ~:P / ~:@P which look BACKWARDS at the
        ;; previous arg (CLHS 22.3.3.4) without consuming a new one.
        (prev-arg nil))
    (loop
      (when (>= i len) (return arg-list))
      (let ((ch (%prim-aref control i)))
        (if (not (= ch 126))  ; not ~
            (progn
              (%print-char ch stream)
              (setq i (+ i 1)))
            ;; Parse directive
            (let ((pos (+ i 1))
                  (param1 nil) (param2 nil) (param3 nil) (param4 nil)
                  (param5 nil) (param6 nil) (param7 nil)
                  ;; every parameter, 'c ones as CHARACTERS: what ~/ passes
                  (all-params nil) (char-idxs nil)
                  (colonp nil) (atp nil))
              ;; Parse parameters (comma-separated integers or v/V/# placeholders)
              (let ((params nil) (pcount 0))
                (loop
                  (when (>= pos len) (return nil))
                  (let ((c (%prim-aref control pos)))
                    (cond
                      ;; v or V: next argument as parameter
                      ((or (= c 118) (= c 86))
                       (setq params (cons (car arg-list) params))
                       (setq arg-list (cdr arg-list))
                       (setq pos (+ pos 1))
                       (setq pcount (+ pcount 1))
                       ;; check for comma
                       (when (and (< pos len) (= (%prim-aref control pos) 44))
                         (setq pos (+ pos 1))))
                      ;; # : remaining arg count
                      ((= c 35)
                       (setq params (cons (length arg-list) params))
                       (setq pos (+ pos 1))
                       (setq pcount (+ pcount 1))
                       (when (and (< pos len) (= (%prim-aref control pos) 44))
                         (setq pos (+ pos 1))))
                      ;; ' : character parameter
                      ((= c 39)  ; '
                       (setq pos (+ pos 1))
                       (when (< pos len)
                         (setq char-idxs (cons pcount char-idxs))
                         (setq params (cons (%prim-aref control pos) params))
                         (setq pos (+ pos 1))
                         (setq pcount (+ pcount 1)))
                       (when (and (< pos len) (= (%prim-aref control pos) 44))
                         (setq pos (+ pos 1))))
                      ;; Integer parameter (supports leading + or -)
                      ((or (= c 43) (= c 45) (and (>= c 48) (<= c 57)))
                       (when (= c 43) (setq pos (+ pos 1)))
                       (let ((pr (%fmt-parse-int control pos len)))
                         (setq params (cons (car pr) params))
                         (setq pos (cdr pr))
                         (setq pcount (+ pcount 1)))
                       ;; skip comma
                       (when (and (< pos len) (= (%prim-aref control pos) 44))
                         (setq pos (+ pos 1))))
                      ;; Comma alone: nil parameter
                      ((= c 44)
                       (setq params (cons nil params))
                       (setq pos (+ pos 1))
                       (setq pcount (+ pcount 1)))
                      ;; End of params
                      (t (return nil)))))
                ;; params is reversed, get first 4
                (setq params (nreverse params))
                (setq param1 (if (>= pcount 1) (nth 0 params) nil))
                (setq param2 (if (>= pcount 2) (nth 1 params) nil))
                (setq param3 (if (>= pcount 3) (nth 2 params) nil))
                (setq param4 (if (>= pcount 4) (nth 3 params) nil))
                (setq param5 (if (>= pcount 5) (nth 4 params) nil))
                (setq param6 (if (>= pcount 6) (nth 5 params) nil))
                (setq param7 (if (>= pcount 7) (nth 6 params) nil))
                (let ((k 0))
                  (dolist (p params)
                    (setq all-params
                          (cons (if (and (integerp p) (member k char-idxs)) (code-char p) p)
                                all-params))
                    (setq k (+ k 1))))
                (setq all-params (nreverse all-params)))
              ;; Parse modifiers : and @
              (loop
                (when (>= pos len) (return nil))
                (let ((c (%prim-aref control pos)))
                  (cond
                    ((= c 58) (setq colonp t) (setq pos (+ pos 1)))   ; :
                    ((= c 64) (setq atp t) (setq pos (+ pos 1)))       ; @
                    (t (return nil)))))
              ;; Directive character
              (when (>= pos len) (return arg-list))
              (let ((dir (%prim-aref control pos))
                    (before-arg-list arg-list))
                (declare (special *format-iter-escape*))
                (setq i (+ pos 1))
                (cond
                  ;; ~A — aesthetic. The `:` modifier (~:A) prints NIL
                  ;; as "()" instead of "nil"/"NIL"/"Nil".
                  ((or (= dir 65) (= dir 97))
                   (let ((obj (car arg-list)))
                     (setq arg-list (cdr arg-list))
                     (let ((s (make-string-output-stream))
                           (*print-escape* nil))
                       (declare (special *print-escape*))
                       (if (and colonp (null obj))
                           (progn (%print-char 40 s) (%print-char 41 s))
                           (%write-obj obj s nil nil))
                       (let ((str (get-output-stream-string s)))
                         (if (or param1 param2 param3 param4)
                             (if atp
                                 (%fmt-pad-aligned str param1 param2 param3 (if param4 param4 32) stream t)
                                 (%fmt-pad-aligned str param1 param2 param3 (if param4 param4 32) stream nil))
                             (%print-string-raw str stream))))))
                  ;; ~S — standard. ~:S also prints NIL as "()".
                  ((or (= dir 83) (= dir 115))
                   (let ((obj (car arg-list)))
                     (setq arg-list (cdr arg-list))
                     (let ((s (make-string-output-stream))
                           (*print-escape* t))
                       (declare (special *print-escape*))
                       (if (and colonp (null obj))
                           (progn (%print-char 40 s) (%print-char 41 s))
                           (%write-obj obj s nil t))
                       (let ((str (get-output-stream-string s)))
                         (if (or param1 param2 param3 param4)
                             (if atp
                                 (%fmt-pad-aligned str param1 param2 param3 (if param4 param4 32) stream t)
                                 (%fmt-pad-aligned str param1 param2 param3 (if param4 param4 32) stream nil))
                             (%print-string-raw str stream))))))
                  ;; ~W — write (like ~S but respects all print vars)
                  ((or (= dir 87) (= dir 119))
                   (let ((obj (car arg-list)))
                     (setq arg-list (cdr arg-list))
                     (%write-obj obj stream nil *print-escape*)))
                  ;; ~D — decimal. CLHS params: mincol,padchar,commachar,commaint
                  ;; Numeric directives right-align (left-pad). Non-integer falls
                  ;; back to ~A (princ) per ANSI. ":" inserts commas, "@" forces sign.
                  ((or (= dir 68) (= dir 100))
                   (let ((n (car arg-list)))
                     (setq arg-list (cdr arg-list))
                     (%fmt-integer n 10 param1 param2 param3 param4
                                   colonp atp stream)))
                  ;; ~B — binary
                  ((or (= dir 66) (= dir 98))
                   (let ((n (car arg-list)))
                     (setq arg-list (cdr arg-list))
                     (%fmt-integer n 2 param1 param2 param3 param4
                                   colonp atp stream)))
                  ;; ~O — octal
                  ((or (= dir 79) (= dir 111))
                   (let ((n (car arg-list)))
                     (setq arg-list (cdr arg-list))
                     (%fmt-integer n 8 param1 param2 param3 param4
                                   colonp atp stream)))
                  ;; ~X — hexadecimal
                  ((or (= dir 88) (= dir 120))
                   (let ((n (car arg-list)))
                     (setq arg-list (cdr arg-list))
                     (%fmt-integer n 16 param1 param2 param3 param4
                                   colonp atp stream)))
                  ;; ~R — radix. ~radix,mincol,padchar,commachar,commaintR
                  ;; mirrors ~D except RADIX is the FIRST parameter (so ~D's
                  ;; param1=mincol shifts to param2 here).
                  ((or (= dir 82) (= dir 114))
                   (let ((n (car arg-list)))
                     (setq arg-list (cdr arg-list))
                     (cond
                       ;; ~@R: Roman numerals (new-style)
                       ((and atp (not colonp) (not param1))
                        (%format-roman n stream nil))
                       ;; ~:@R or ~@:R: Roman numerals old-style
                       ((and atp colonp (not param1))
                        (%format-roman n stream t))
                       ;; ~:R: ordinal English
                       ((and colonp (not atp) (not param1))
                        (%format-ordinal n stream))
                       ;; ~R with no params: cardinal English
                       ((and (not colonp) (not atp) (not param1))
                        (%format-cardinal n stream))
                       ;; ~NR / ~N,M,'cR: base N w/ mincol,padchar,commachar,commaint
                       ;; Note: for ~R, params shift left by one (radix is param1).
                       (param1
                        (%fmt-integer n param1 param2 param3 param4 param5
                                      colonp atp stream))
                       (t
                        (%format-cardinal n stream)))))
                  ;; ~F — fixed-format float. ~w,d,k,overflowchar,padcharF
                  ((or (= dir 70) (= dir 102))
                   (let ((n (car arg-list)))
                     (setq arg-list (cdr arg-list))
                     (if (or (integerp n) (ratiop n) (%ieee-float-p n))
                         (%format-fixed-float n param1 param2 param3
                                              param4 param5 atp stream)
                         ;; Non-real arg: ~F prints it as if by ~A (CLHS 22.3.3.1).
                         (let ((s (make-string-output-stream))
                               (*print-escape* nil))
                           (declare (special *print-escape*))
                           (%write-obj n s nil nil)
                           (%print-string-raw (get-output-stream-string s) stream)))))
                  ;; ~E — exponential float, ~w,d,e,k,ovf,pad,exptcharE
                  ;; (CLHS 22.3.3.2) and ~G — general float (22.3.3.3).  Both
                  ;; were MISSING: (format nil "~e" 1.5) returned "~e".
                  ((or (= dir 69) (= dir 101) (= dir 71) (= dir 103))
                   (let ((n (car arg-list)))
                     (setq arg-list (cdr arg-list))
                     (if (or (integerp n) (ratiop n) (%ieee-float-p n))
                         (if (or (= dir 69) (= dir 101))
                             (%format-exp-float n param1 param2 param3 param4
                                                param5 param6 param7 atp stream)
                             (%format-general-float n param1 param2 param3 param4
                                                    param5 param6 param7 atp stream))
                         (let ((s (make-string-output-stream))
                               (*print-escape* nil))
                           (declare (special *print-escape*))
                           (%write-obj n s nil nil)
                           (%print-string-raw (get-output-stream-string s) stream)))))
                  ;; ~$ — monetary floating point: ~d,n,w,padchar$
                  ;; (CLHS 22.3.3.3).  D = fraction digits (default 2);
                  ;; W/pad map onto the fixed-float printer; N (minimum
                  ;; integer digits) beyond the default is not simulated.
                  ;; Was MISSING entirely: quicklisp's progress line
                  ;; ("~D bytes in ~$ seconds") errored per update inside
                  ;; the progress handler, and the recovery path consumed
                  ;; one per-fork handler frame per occurrence — the
                  ;; install-context frame drain (task #278).
                  ((= dir 36)
                   (let ((n (car arg-list)))
                     (setq arg-list (cdr arg-list))
                     (if (or (integerp n) (ratiop n) (%ieee-float-p n))
                         (%format-fixed-float n param3
                                              (if param1 param1 2)
                                              nil nil param4 atp stream)
                         (let ((s (make-string-output-stream))
                               (*print-escape* nil))
                           (declare (special *print-escape*))
                           (%write-obj n s nil nil)
                           (%print-string-raw (get-output-stream-string s)
                                              stream)))))
                  ;; ~C — character
                  ((or (= dir 67) (= dir 99))
                   (let ((c (car arg-list)))
                     (setq arg-list (cdr arg-list))
                     (let ((code (if (characterp c) (char-code c) c)))
                       (cond
                         ;; ~:C: spell out character name
                         (colonp
                          (cond
                            ((= code 32)  (%print-string-raw "Space" stream))
                            ((= code 10)  (%print-string-raw "Newline" stream))
                            ((= code 9)   (%print-string-raw "Tab" stream))
                            ((= code 13)  (%print-string-raw "Return" stream))
                            ((= code 12)  (%print-string-raw "Page" stream))
                            ((= code 8)   (%print-string-raw "Backspace" stream))
                            ((and (or (< code 32) (and (> code 126) (< code 160)))
                                  (%code-char-name code))
                             (%print-string-raw (%code-char-name code) stream))
                            (t (%print-char code stream))))
                         ;; ~@C: #\Name style
                         (atp
                          (%print-char 35 stream) (%print-char 92 stream)
                          (cond
                            ((= code 32)  (%print-string-raw "Space" stream))
                            ((= code 10)  (%print-string-raw "Newline" stream))
                            ((= code 9)   (%print-string-raw "Tab" stream))
                            ((= code 13)  (%print-string-raw "Return" stream))
                            ((= code 12)  (%print-string-raw "Page" stream))
                            ((= code 8)   (%print-string-raw "Backspace" stream))
                            ((and (or (< code 32) (and (> code 126) (< code 160)))
                                  (%code-char-name code))
                             (%print-string-raw (%code-char-name code) stream))
                            (t (%print-char code stream))))
                         ;; Plain ~C: print char
                         (t (%print-char code stream))))))
                  ;; ~% — newline
                  ((= dir 37)
                   (let ((count (if param1 param1 1)) (j 0))
                     (loop
                       (when (= j count) (return nil))
                       (%print-char 10 stream)
                       (setq j (+ j 1)))))
                  ;; ~& — fresh-line.  CLHS 22.3.1.3:
                  ;;   ~&    writes a newline iff not at the start of a line.
                  ;;   ~N&   does ~& once, then writes (N-1) additional newlines.
                  ;;         If N=0, writes nothing at all.
                  ;; So at start-of-line, ~N& prints (N-1) newlines; otherwise N.
                  ((= dir 38)
                   (let ((count (if param1 param1 1)))
                     (when (> count 0)
                       ;; Fresh-line step first — only newline if not at BOL.
                       (unless (%stream-at-bol-p stream)
                         (%print-char 10 stream))
                       ;; Then (count-1) further newlines.
                       (let ((j 1))
                         (loop
                           (when (>= j count) (return nil))
                           (%print-char 10 stream)
                           (setq j (+ j 1)))))))
                  ;; ~~ — tilde
                  ((= dir 126)
                   (let ((count (if param1 param1 1)) (j 0))
                     (loop
                       (when (= j count) (return nil))
                       (%print-char 126 stream)
                       (setq j (+ j 1)))))
                  ;; ~| — page
                  ((= dir 124)
                   (let ((count (if param1 param1 1)) (j 0))
                     (loop
                       (when (= j count) (return nil))
                       (%print-char 12 stream)
                       (setq j (+ j 1)))))
                  ;; ~T — tabulate
                  ((or (= dir 84) (= dir 116))
                   (%fmt-tabulate param1 param2 atp colonp stream))
                  ;; ~? — recursive format.  CLHS 22.3.7.1.
                  ;; ~?      : next arg is control string, arg after is arg-list (a list)
                  ;; ~@?     : next arg is control string, use remaining args directly
                  ;;
                  ;; CLHS 22.3.9.2: ~^ inside a ~? sub-control terminates
                  ;; the sub-control only, NOT the surrounding format.  We
                  ;; clear *format-iter-escape* after the recursive call so
                  ;; an escape that fired inside ctrl doesn't unwind here.
                  ((= dir 63)
                   (let ((ctrl (car arg-list)))
                     (setq arg-list (cdr arg-list))
                     (cond
                       (atp
                        (setq arg-list (%format-impl stream ctrl arg-list)))
                       (t
                        (let ((sub-args (car arg-list)))
                          (setq arg-list (cdr arg-list))
                          (%format-impl stream ctrl sub-args))))
                     (setq *format-iter-escape* nil)))
                  ;; ~* — goto
                  ((= dir 42)
                   (cond
                     ;; ~@N* / ~@*: absolute goto — set arg-list to (nthcdr N args)
                     (atp
                      (let ((n (if param1 param1 0)))
                        (let ((cur origin) (j 0))
                          (loop
                            (when (or (null cur) (= j n)) (return nil))
                            (setq cur (cdr cur))
                            (setq j (+ j 1)))
                          (setq arg-list cur))))
                     ;; ~:N* / ~:*: go back N args (default 1)
                     (colonp
                      (let ((n (if param1 param1 1)))
                        ;; consumed = (length args) - (length arg-list)
                        ;; new pos = consumed - n  (clamped to 0)
                        (let ((consumed 0) (al origin))
                          (loop (when (eq al arg-list) (return nil))
                                (when (null al) (return nil))
                                (setq consumed (+ consumed 1))
                                (setq al (cdr al)))
                          (let ((new-pos (- consumed n)))
                            (when (< new-pos 0) (setq new-pos 0))
                            (let ((cur origin) (j 0))
                              (loop
                                (when (or (null cur) (= j new-pos)) (return nil))
                                (setq cur (cdr cur))
                                (setq j (+ j 1)))
                              (setq arg-list cur))))))
                     ;; ~N*: skip N args (default 1)
                     (t
                      (let ((n (if param1 param1 1)) (j 0))
                        (loop
                          (when (or (null arg-list) (= j n)) (return nil))
                          (setq arg-list (cdr arg-list))
                          (setq j (+ j 1)))))))
                  ;; ~? — indirection
                  ((= dir 63)
                   (let ((sub-control (car arg-list))
                         (sub-args (cadr arg-list)))
                     (setq arg-list (cddr arg-list))
                     (if atp
                         ;; ~@?: consume remaining args
                         (setq arg-list (%format-impl stream sub-control arg-list))
                         ;; ~?: use sub-args
                         (%format-impl stream sub-control sub-args))))
                  ;; ~P — plural. ~:P / ~:@P use the previously printed
                  ;; arg without consuming a new one (CLHS 22.3.3.4).
                  ((or (= dir 80) (= dir 112))
                   (let ((n (if colonp prev-arg (car arg-list))))
                     (unless colonp (setq arg-list (cdr arg-list)))
                     (let ((val (if (integerp n) n 2)))
                       (if atp
                           (if (= val 1) (%print-char 121 stream)  ; y
                               (%print-string-raw "ies" stream))
                           (if (/= val 1) (%print-char 115 stream))))))  ; s
                  ;; ~newline — discard literal newline and following whitespace.
                  ;;   ~newline    : discard the newline AND following whitespace (default)
                  ;;   ~@newline   : KEEP the newline, discard following whitespace
                  ;;   ~:newline   : discard the newline only, KEEP the whitespace
                  ((= dir 10)
                   (when atp
                     (%print-char 10 stream))
                   (unless colonp
                     (loop
                       (when (>= i len) (return nil))
                       (let ((wc (%prim-aref control i)))
                         (when (not (or (= wc 32) (= wc 9) (= wc 10) (= wc 13)))
                           (return nil)))
                       (setq i (+ i 1)))))
                  ;; ~( ~) — case conversion
                  ((or (= dir 40) (= dir 41))
                   ;; ~(: start case conversion. ~): end.
                   ;; Find matching ~)
                   (when (= dir 40)
                     (let ((end-pos i) (depth 1))
                       (loop
                         (when (>= end-pos len) (return nil))
                         (when (= (%prim-aref control end-pos) 126)
                           ;; Skip the directive's PARAMETERS and MODIFIERS
                           ;; before reading its character: an inner ~:( or
                           ;; ~@( was not recognised as nested, so its ~)
                           ;; closed THIS block and the rest of the outer
                           ;; text went unconverted (format.paren.9-25).
                           (let* ((dj (%fmt-skip-params control (+ end-pos 1) len))
                                  (nc (if (< dj len) (%prim-aref control dj) 0)))
                             (cond
                               ((or (= nc 40) (= nc 41)) ; nested (  )
                                (setq depth (if (= nc 40) (+ depth 1) (- depth 1)))
                                (when (= depth 0)
                                  ;; Found end: process substring
                                  (let ((sub (%substring control i end-pos))
                                        (s2 (make-string-output-stream)))
                                    ;; CLHS 22.3.8.4 — ~( ... ~) consumes
                                    ;; whatever args its body would consume.
                                    ;; Capture and propagate the remaining
                                    ;; arg-list so directives outside the ~(
                                    ;; see the post-body state.
                                    (setq arg-list (%format-impl s2 sub arg-list))
                                    (let ((result (get-output-stream-string s2)))
                                      (let ((converted
                                             (cond
                                               ((and colonp atp)
                                                (string-upcase result))
                                               (colonp
                                                ;; capitalize each word
                                                (string-capitalize result))
                                               (atp
                                                ;; ~@(...~): uppercase the FIRST alpha
                                                ;; character, lowercase everything else.
                                                (if (> (array-length result) 0)
                                                    (let ((r (%make-string-array (array-length result))))
                                                      (let ((first-done nil) (k 0))
                                                        (loop
                                                          (when (= k (array-length result)) (return nil))
                                                          (let ((c (%prim-aref result k)))   ; raw code
                                                            (let ((upper (%code-upper-p c))
                                                                  (lower (%code-lower-p c)))
                                                              (cond
                                                                ((and (not first-done) (or upper lower))
                                                                 (aset r k (if lower (%code-upcase c) c))
                                                                 (setq first-done t))
                                                                (upper
                                                                 (aset r k (%code-downcase c)))
                                                                (t
                                                                 (aset r k c)))))
                                                          (setq k (+ k 1))))
                                                      r)
                                                    result))
                                               (t
                                                (string-downcase result)))))
                                        (%print-string-raw converted stream))))
                                  (setq i (+ dj 1))
                                  (return nil)))
                               (t nil))))
                         (setq end-pos (+ end-pos 1))))))
                  ;; ~[ ~] — conditional
                  ((or (= dir 91) (= dir 93))
                   (when (= dir 91)
                     ;; Find matching ~]
                     ;; Parse sections separated by ~;
                     ;; ~[: numeric selection by first arg
                     ;; ~@[: boolean test on first arg (true = process, false = skip + consume)
                     ;; ~:[: boolean test (false=first clause, true=second)
                     ;; The default-section marker is ~:; (a ~; with a colon
                     ;; modifier). We treat that specially below.
                     (let ((sections (list)) (default-idx nil) (start i) (depth 1) (pos2 i))
                       (loop
                         (when (>= pos2 len)
                           (setq sections (cons (%substring control start pos2) sections))
                           (return nil))
                         (if (/= (%prim-aref control pos2) 126)
                             (setq pos2 (+ pos2 1))
                             ;; At ~: scan past parameters/modifiers to directive char.
                             (let ((p (+ pos2 1)) (saw-colon nil))
                               (loop
                                 (when (>= p len) (return nil))
                                 (let ((c (%prim-aref control p)))
                                   (cond
                                     ((= c 39)  ; ' literal-char param
                                      (setq p (+ p 1))
                                      (when (< p len) (setq p (+ p 1))))
                                     ((or (and (>= c 48) (<= c 57))
                                          (= c 45) (= c 44)
                                          (= c 118) (= c 86)
                                          (= c 35) (= c 64))
                                      (setq p (+ p 1)))
                                     ((= c 58)
                                      (setq saw-colon t)
                                      (setq p (+ p 1)))
                                     (t (return nil)))))
                               (if (>= p len)
                                   (setq pos2 p)
                                   (let ((nc (%prim-aref control p)))
                                     (cond
                                       ;; Every bracketing directive nests,
                                       ;; not just ~[: a ~; or ~:; inside a
                                       ;; nested ~<...~>, ~{...~} or ~(...~)
                                       ;; belongs to THAT construct.  RT's own
                                       ;; report, ~@[~<~%~:; ~:@(~S~)~>~], split
                                       ;; at the justification's ~:; and printed
                                       ;; "~<" + newline for every test.
                                       ((or (= nc 91) (= nc 60) (= nc 123) (= nc 40))
                                        (setq depth (+ depth 1)) (setq pos2 (+ p 1)))
                                       ((or (= nc 62) (= nc 125) (= nc 41))
                                        (setq depth (- depth 1)) (setq pos2 (+ p 1)))
                                       ((= nc 93)
                                        (setq depth (- depth 1))
                                        (cond
                                          ((= depth 0)
                                           (setq sections (cons (%substring control start pos2) sections))
                                           (setq i (+ p 1))
                                           (return nil))
                                          (t (setq pos2 (+ p 1)))))
                                       ((and (= nc 59) (= depth 1))  ; ~; or ~:;
                                        ;; Push the section preceding ~; first;
                                        ;; default-idx then points to the NEXT
                                        ;; section (the one after ~:;), which
                                        ;; is the default clause.
                                        (setq sections (cons (%substring control start pos2) sections))
                                        (when saw-colon
                                          ;; sections accumulates in reverse; after
                                          ;; final nreverse, the next pushed section
                                          ;; will occupy position (length sections).
                                          (setq default-idx (length sections)))
                                        (setq pos2 (+ p 1))
                                        (setq start pos2))
                                       (t (setq pos2 (+ p 1)))))))))
                       (setq sections (nreverse sections))
                       (cond
                         ;; ~@[: boolean conditional
                         (atp
                          (let ((val (car arg-list)))
                            (if val
                                (progn
                                  ;; Don't consume arg — process section with arg still there
                                  (setq arg-list (%format-impl stream (car sections) arg-list origin)))
                                (setq arg-list (cdr arg-list)))))
                         ;; ~:[: boolean second-arg style
                         (colonp
                          (let ((val (car arg-list)))
                            (setq arg-list (cdr arg-list))
                            ;; The clause's arguments are the level's: what it consumes stays
                            ;; consumed after the ~].
                            (let ((sel (if (not val) (car sections) (cadr sections))))
                              (when sel (setq arg-list (%format-impl stream sel arg-list origin))))))
                         ;; ~[: numeric selection.  If a prefix parameter
                         ;; was given (~N[), use N directly without consuming
                         ;; an arg.  Otherwise consume the next arg.  If
                         ;; idx out of range and a ~:; default exists, use it.
                         (t
                          (let ((idx (if (integerp param1)
                                         param1
                                         (let ((v (car arg-list)))
                                           (setq arg-list (cdr arg-list))
                                           v))))
                            (cond
                              ((and (integerp idx) (>= idx 0) (< idx (length sections)))
                               (let ((selected (nth idx sections)))
                                 (when selected
                                   (setq arg-list (%format-impl stream selected arg-list origin)))))
                              ;; Out of range with default section
                              (default-idx
                               (let ((selected (nth default-idx sections)))
                                 (when selected
                                   (setq arg-list (%format-impl stream selected arg-list origin))))))))))))
                  ;; ~<...~> — justification (simple variant) OR
                  ;; ~<...~:> — logical block (CLHS 22.3.5.2).  The close
                  ;; modifier selects: a colon on the close (~:>) means the
                  ;; logical-block variant; a plain ~> means simple justify.
                  ;; Params (justify only): mincol(0) colinc(1) minpad(0) pad(#\Space).
                  ((= dir 60)
                   (let ((close (%format-find-close-angle control i len)))
                     (if (null close)
                         ;; No matching ~> — echo the directive literally.
                         (progn (%print-char 126 stream) (%print-char dir stream))
                         (let* ((body (%substring control i close))
                                (new-i (%format-close-angle-end control close len))
                                (lb (%format-close-angle-colon-p control close len))
                                (lb-fill (and lb (%format-close-angle-at-p control close len))))
                           ;; CLHS 22.3.5.2 cross-directive errors (apply to
                           ;; both variants, scanned over the whole control):
                           ;; a ~<...~:;...~> simple-justify may not co-occur
                           ;; with a ~<...~:> logical block in the same string.
                           (when (and (%format-control-has-lb control 0 len)
                                      (%format-control-has-colonsemi-justify control 0 len))
                             (error "~~<...~~:;...~~> may not co-occur with ~~<...~~:> in one control."))
                           (if lb
                               ;; Logical-block variant (~<...~:>).
                               (setq arg-list
                                     (%format-logical-block stream body arg-list
                                                            colonp atp lb-fill))
                               ;; Simple justification (~<...~>).
                               (progn
                                 ;; ~W, ~_, ~I are not permitted in a justify
                                 ;; context (directly, or — with a ~:; clause —
                                 ;; anywhere in the control).  A nested logical
                                 ;; block (~<...~:>) inside a justify is also an
                                 ;; error (format.logical-block.error.25).
                                 (when (or (%format-has-wpi-toplevel body 0
                                              (array-length body))
                                           (and (%format-body-has-colon-semi body)
                                                (%format-has-wpi-toplevel control 0 len))
                                           (%format-control-has-lb body 0
                                              (array-length body)))
                                   (error "~~W, ~~_, ~~I, or a nested logical block are not permitted in a justification (~~<...~~>) context."))
                                 (setq arg-list
                                       (%format-justify stream body arg-list
                                                        colonp atp
                                                        param1 param2 param3 param4))))
                           (setq i new-i)))))
                  ;; ~> — close justification (consumed by ~< handler; no-op
                  ;; if reached standalone)
                  ((= dir 62) nil)
                  ;; ~{ ~} — iteration (with optional :, @, or :@ flags)
                  ((= dir 123)
                   (let ((new-i-and-args
                          (%format-dispatch-brace stream control i len
                                                  arg-list colonp atp param1)))
                     (setq i (car new-i-and-args))
                     (setq arg-list (cdr new-i-and-args))))
                  ((= dir 125) nil)
                  ;; ~^ — escape upward (CLHS 22.3.9.2)
                  ;; ~^        : exit if no remaining args
                  ;; ~N^       : exit if N is zero
                  ;; ~N,M^     : exit if N = M
                  ;; ~N,M,K^   : exit if N <= M <= K
                  ;; Sets *format-iter-escape* so the surrounding ~{ ~}
                  ;; iteration loop can terminate. If we're not inside an
                  ;; iteration the flag still gets cleared next time.
                  ((= dir 94)
                   (declare (special *format-iter-escape* *format-outer-rest*))
                   (let* ((p1 (cond ((characterp param1) (char-code param1))
                                    (t param1)))
                          (p2 (cond ((characterp param2) (char-code param2))
                                    (t param2)))
                          (p3 (cond ((characterp param3) (char-code param3))
                                    (t param3)))
                          (should-escape
                           (cond
                             ;; ~N,M,K^ — escape iff N <= M <= K.  Use NUMBERP
                             ;; (not INTEGERP) so BIGNUM params (e.g. from
                             ;; ~0,v,v^ with (1+ most-positive-fixnum)) are
                             ;; accepted — the compiled INTEGERP primitive is
                             ;; fixnum-only, and <= is bignum-aware.
                             (p3
                              (and (numberp p1) (numberp p2) (numberp p3)
                                   (<= p1 p2) (<= p2 p3)))
                             (p2
                              (and (numberp p1) (numberp p2)
                                   (= p1 p2)))
                             (p1
                              (and (numberp p1) (= p1 0)))
                             ;; ~:^ — escape if outer iteration list exhausted.
                             ;; CLHS 22.3.9.2: ~:^ checks the list passed to ~:{,
                             ;; not the inner sublist passed to the body.
                             (colonp (null *format-outer-rest*))
                             (t (null arg-list)))))
                     (when should-escape
                       ;; Distinguish ~^ (end current sub-iteration) from
                       ;; ~:^ (end outer iteration entirely) so ~:{~A~^~A~A~}
                       ;; correctly resumes after each sublist's ~^.
                       (setq *format-iter-escape* (if colonp :outer t))
                       (return arg-list))))
                  ;; ~_ — conditional newline (CLHS 22.3.5.1): ~_ linear,
                  ;; ~:_ fill, ~@_ miser, ~:@_ mandatory.
                  ((= dir 95)
                   (pprint-newline (cond ((and colonp atp) :mandatory)
                                         (colonp :fill)
                                         (atp :miser)
                                         (t :linear))
                                   stream))
                  ;; ~I / ~:I — PPRINT-INDENT :block / :current by PARAM1
                  ;; (default 0).  It takes NO format argument (CLHS
                  ;; 22.3.5.3); this arm used to consume one.
                  ((or (= dir 73) (= dir 105))
                   (pprint-indent (if colonp :current :block) (or param1 0) stream))
                  ;; ~/ — call function
                  ((= dir 47)
                   ;; Find end of function name (next /)
                   (let ((fn-start i) (fn-end i))
                     (loop
                       (when (>= fn-end len) (return nil))
                       (when (= (%prim-aref control fn-end) 47) (return nil))
                       (setq fn-end (+ fn-end 1)))
                     (setq i (+ fn-end 1))
                     ;; CLHS 22.3.5.4: call NAME with the stream, the next
                     ;; arg, colon-p, at-sign-p and the directive's params.
                     ;; NAME is read as if upper case; an unqualified name
                     ;; is in CL-USER, "PKG:NAME" / "PKG::NAME" otherwise.
                     ;; (This used to skip the argument and print nothing:
                     ;; format-slash 0/19.)
                     (setq arg-list
                           (%format-call-user-fn stream control fn-start fn-end
                                                 arg-list colonp atp
                                                 all-params))))
                  ;; Unknown directive
                  (t
                   (%print-char 126 stream)
                   (%print-char dir stream)))
                ;; Update prev-arg if this directive consumed any arg.
                (when (and (consp before-arg-list)
                           (not (eq before-arg-list arg-list)))
                  (setq prev-arg (car before-arg-list)))
                ;; If a sub-directive (~( ... ~^ ... ~), ~[ ... ~^ ... ~],
                ;; ~? body with ~^ at top, etc.) set *format-iter-escape*
                ;; via an up-and-out, stop processing the rest of THIS
                ;; control string too — CLHS 22.3.9.2's "up and out" is
                ;; not blocked by ~(, ~), ~[, ~], so the surrounding ~{
                ;; iteration body must exit and let the iteration loop see
                ;; the flag.  ~? and ~/ are NOT named in CLHS's "blocks"
                ;; list either, but the standard test suite treats ~? as
                ;; a fresh scope (format.^.?.* re-enter outer after ~?).
                ;; %format-impl's ~? handler clears the flag itself before
                ;; returning so this generic check is safe.
                (when *format-iter-escape* (return arg-list)))))))
    arg-list))

;;; format: the main user-facing function
(defun format (stream control &rest args)
  "Format output. STREAM: nil=return string, t=*standard-output*.
   Returns nil for stream output, string for nil stream."
  (declare (special *format-iter-escape*))
  (setq *format-iter-escape* nil)
  (if (null stream)
      ;; Return string
      (let ((s (make-string-output-stream)))
        (%format-impl s control args)
        (setq *format-iter-escape* nil)
        (get-output-stream-string s))
      ;; Output to stream
      (let ((s (if (eq stream t) (%resolve-output-stream nil) (%resolve-output-stream stream))))
        (%format-impl s control args)
        (setq *format-iter-escape* nil)
        nil)))

;;; formatter: returns a closure that takes (stream &rest args) and
;;; applies the format control string.
;;;
;;; The closure mirrors what (formatter STR) is supposed to do per ANSI
;;; CLHS — return a function consuming a stream + arguments and
;;; returning the unused tail.  Test-site calls look like
;;;   (let ((fn (formatter STR))) ... (apply fn stream args) ...)
;;;
;;; Bumped the apply dispatch (above; see prelude.lisp) from 4 args to
;;; 8 so formatter tests with several args succeed.
(defun formatter (control)
  "Return a function (stream &rest args) that formats using CONTROL."
  (declare (special *format-iter-escape*))
  (lambda (stream &rest args)
    (declare (special *format-iter-escape*))
    (setq *format-iter-escape* nil)
    (let ((remaining (%format-impl (%resolve-output-stream stream) control args)))
      (setq *format-iter-escape* nil)
      remaining)))

;;; Extended apply that handles up to 8 spread args (prelude APPLY tops
;;; out at 4, silently dropping trailing args for any formatter call
;;; with 4+ format arguments — which is most of the format-d tests).
(defun apply (fn &optional (a nil) (b nil b-p) (c nil c-p) &rest more)
  "ANSI apply.  Up to three arguments after FN come in registers: a &REST list of them was
   consed only to be taken apart.  And (APPLY F A LIST), (APPLY F A B LIST) of up to four
   arguments in all pass them on as they are: a list of them all is made only for more
   (%APPLY-LIST)."
  ;; CLHS: APPLY accepts function DESIGNATORS -- resolve a symbol to its
  ;; global function.  Compiled call sites resolve constant designators
  ;; statically, so only this runtime path ever sees a bare symbol
  ;; (interpreted code, sequence fns spreading #'sym, ql-dist's funcall
  ;; of hook symbols).  Without this the funcall dispatch below routes
  ;; the symbol to %SIGNAL-TYPE-ERROR -- the task-#278 silent
  ;; frame-drain that blocked ql:quickload's gunzip step.
  (when (and fn (symbolp fn))
    ;; as FUNCALL finds it, through its cache
    (setq fn (if (%cl-sym-p fn) (%native-sym-resolve fn) (symbol-function fn))))
  ;; an object that is no function is refused here: 68k's FUNCALL jumped into it
  (when (and (= (%lowtag fn) 9)
             (not (let ((st (obj-subtag fn))) (or (= st #x52) (= st #x51) (= st #x32)))))
    (%signal-type-error fn 'function))
  ;; every FUNCALL is in tail position, so FN's values pass through
  (cond
    ((not b-p) (%apply-list fn a))
    ;; an interp-closure (a cons), or no function: %APPLY-LIST's
    ((or (consp fn) (fixnump fn) more)
     (%apply-list fn (cond ((not c-p) (cons a b))
                           ((null more) (cons a (cons b c)))
                           (t (cons a (cons b (cons c (%apply-last-list more))))))))
    ((not c-p)
     (if (null b)
         (funcall fn a)
         (let ((r (cdr b)))
           (if (null r)
               (funcall fn a (car b))
               (let ((r2 (cdr r)))
                 (cond ((null r2) (funcall fn a (car b) (car r)))
                       ((null (cdr r2)) (funcall fn a (car b) (car r) (car r2)))
                       (t (%apply-list fn (cons a b)))))))))
    ((null c) (funcall fn a b))
    (t (let ((r (cdr c)))
         (cond ((null r) (funcall fn a b (car c)))
               ((null (cdr r)) (funcall fn a b (car c) (car r)))
               (t (%apply-list fn (cons a (cons b c)))))))))

(defun %apply-last-list (more)
  "MORE's last element is a list: that list with the elements before it in front."
  (let ((individual nil) (cur more))
    (loop
      (when (null (cdr cur))
        (return (let ((all (car cur)))
                  (loop
                    (when (null individual) (return all))
                    (setq all (cons (car individual) all))
                    (setq individual (cdr individual))))))
      (setq individual (cons (car cur) individual))
      (setq cur (cdr cur)))))

(defun %apply-list (fn all-args)
  "Call the function FN with the elements of ALL-ARGS.

   Detects interp-closures (consp + car=%interp-closure) and routes
   them through %call-interp-closure — compiled funcall doesn't know
   how to call cons-tagged closures, but methods installed by runtime
   (eval `(defmethod ...))) live as interp-closures and need to be
   invoked via apply from %gf-dispatch."
  (progn
    (when (fixnump fn) (%signal-type-error fn 'function))
    ;; Interp-closure dispatch — fast path for runtime-eval'd lambdas.
    (when (and (consp fn) (eq (car fn) '%interp-closure))
      (return-from %apply-list (%call-interp-closure fn all-args)))
    ;; UP TO FOUR ARGUMENTS -- nearly every APPLY -- call directly: the ladder
    ;; below evaluates its 96 bindings on every call whatever the count, which
    ;; was most of a two-argument APPLY (100 ns of 140).  In tail position, so
    ;; FN's values pass through as from the ladder's COND.
    (if (or (null all-args) (null (cdr all-args)) (null (cdr (cdr all-args)))
            (null (cdr (cdr (cdr all-args)))) (null (cdr (cdr (cdr (cdr all-args))))))
        (cond
          ((null all-args) (funcall fn))
          ((null (cdr all-args)) (funcall fn (car all-args)))
          ((null (cdr (cdr all-args))) (funcall fn (car all-args) (car (cdr all-args))))
          ((null (cdr (cdr (cdr all-args))))
           (funcall fn (car all-args) (car (cdr all-args)) (car (cdr (cdr all-args)))))
          (t (funcall fn (car all-args) (car (cdr all-args)) (car (cdr (cdr all-args)))
                      (car (cdr (cdr (cdr all-args)))))))
    ;; five to eight the same way, for the same reason
    (let* ((b0 (car all-args)) (s1 (cdr all-args)) (b1 (car s1)) (s2 (cdr s1)) (b2 (car s2))
           (s3 (cdr s2)) (b3 (car s3)) (s4 (cdr s3)) (b4 (car s4)) (s5 (cdr s4)))
      (cond
        ((null s5) (funcall fn b0 b1 b2 b3 b4))
        ((null (cdr s5)) (funcall fn b0 b1 b2 b3 b4 (car s5)))
        ((null (cdr (cdr s5))) (funcall fn b0 b1 b2 b3 b4 (car s5) (car (cdr s5))))
        ((null (cdr (cdr (cdr s5))))
         (funcall fn b0 b1 b2 b3 b4 (car s5) (car (cdr s5)) (car (cdr (cdr s5)))))
        (t
    (let* ((a0 (and all-args (car all-args)))
           (r1 (and all-args (cdr all-args)))
           (a1 (and r1 (car r1)))
           (r2 (and r1 (cdr r1)))
           (a2 (and r2 (car r2)))
           (r3 (and r2 (cdr r2)))
           (a3 (and r3 (car r3)))
           (r4 (and r3 (cdr r3)))
           (a4 (and r4 (car r4)))
           (r5 (and r4 (cdr r4)))
           (a5 (and r5 (car r5)))
           (r6 (and r5 (cdr r5)))
           (a6 (and r6 (car r6)))
           (r7 (and r6 (cdr r6)))
           (a7 (and r7 (car r7)))
           (r8 (and r7 (cdr r7)))
           (a8 (and r8 (car r8)))
           (r9 (and r8 (cdr r8)))
           (a9 (and r9 (car r9)))
           (r10 (and r9 (cdr r9)))
           (a10 (and r10 (car r10)))
           (r11 (and r10 (cdr r10)))
           (a11 (and r11 (car r11)))
           (r12 (and r11 (cdr r11)))
           ;; Ladder extended 12 → 20 (2026-06-01) — funcall n=13..16
           ;; verified working; apply truncating at 12 was blocking
           ;; number-comparison `(apply #'= (N args))` tests and
           ;; plus.8 `(apply #'+ args)` arithmetic.  Beyond 20 still
           ;; truncates; a real %spread-call primitive remains the
           ;; right long-term fix.
           (a12 (and r12 (car r12)))
           (r13 (and r12 (cdr r12)))
           (a13 (and r13 (car r13)))
           (r14 (and r13 (cdr r13)))
           (a14 (and r14 (car r14)))
           (r15 (and r14 (cdr r14)))
           (a15 (and r15 (car r15)))
           (r16 (and r15 (cdr r15)))
           (a16 (and r16 (car r16)))
           (r17 (and r16 (cdr r16)))
           (a17 (and r17 (car r17)))
           (r18 (and r17 (cdr r17)))
           (a18 (and r18 (car r18)))
           (r19 (and r18 (cdr r18)))
           (a19 (and r19 (car r19)))
           (r20 (and r19 (cdr r19)))
           ;; Ladder extended 20 → 32 to match the &rest-rebuild cap
           ;; raised in translate-x64.lisp + compiler.lisp.  Covers
           ;; plus.8 / =.N / etc. up to 32-element arglists.  Beyond 32
           ;; still truncates (compile-funcall's &rest list-build caps
           ;; at 32 too).
           (a20 (and r20 (car r20))) (r21 (and r20 (cdr r20)))
           (a21 (and r21 (car r21))) (r22 (and r21 (cdr r21)))
           (a22 (and r22 (car r22))) (r23 (and r22 (cdr r22)))
           (a23 (and r23 (car r23))) (r24 (and r23 (cdr r23)))
           (a24 (and r24 (car r24))) (r25 (and r24 (cdr r24)))
           (a25 (and r25 (car r25))) (r26 (and r25 (cdr r25)))
           (a26 (and r26 (car r26))) (r27 (and r26 (cdr r26)))
           (a27 (and r27 (car r27))) (r28 (and r27 (cdr r27)))
           (a28 (and r28 (car r28))) (r29 (and r28 (cdr r28)))
           (a29 (and r29 (car r29))) (r30 (and r29 (cdr r29)))
           (a30 (and r30 (car r30))) (r31 (and r30 (cdr r30)))
           (a31 (and r31 (car r31))) (r32 (and r31 (cdr r31)))
           ;; Ladder extended 32 → 48 (CALL-ARGUMENTS-LIMIT).  reel's 47-slot
           ;; DEC struct constructor is a >32-arg call reached through this
           ;; runtime APPLY (the interp bridge's `(apply fn args)` with a
           ;; variable fn); the old 32 cap truncated it, corrupting slots 32+.
           ;; Capped at 48 (not higher) because this let* binds a0..aN + r1..rN+1
           ;; = 2N+2 slots, and *let-binding-limit* is 120: 48 → 96 bindings is
           ;; safe, 64 → 128 overflowed the frame and broke boot.  This is ONE
           ;; function, so the extra cases cost O(1) image size.
           (a32 (and r32 (car r32))) (r33 (and r32 (cdr r32)))
           (a33 (and r33 (car r33))) (r34 (and r33 (cdr r33)))
           (a34 (and r34 (car r34))) (r35 (and r34 (cdr r34)))
           (a35 (and r35 (car r35))) (r36 (and r35 (cdr r35)))
           (a36 (and r36 (car r36))) (r37 (and r36 (cdr r36)))
           (a37 (and r37 (car r37))) (r38 (and r37 (cdr r37)))
           (a38 (and r38 (car r38))) (r39 (and r38 (cdr r38)))
           (a39 (and r39 (car r39))) (r40 (and r39 (cdr r39)))
           (a40 (and r40 (car r40))) (r41 (and r40 (cdr r40)))
           (a41 (and r41 (car r41))) (r42 (and r41 (cdr r41)))
           (a42 (and r42 (car r42))) (r43 (and r42 (cdr r42)))
           (a43 (and r43 (car r43))) (r44 (and r43 (cdr r43)))
           (a44 (and r44 (car r44))) (r45 (and r44 (cdr r44)))
           (a45 (and r45 (car r45))) (r46 (and r45 (cdr r45)))
           (a46 (and r46 (car r46))) (r47 (and r46 (cdr r46)))
           (a47 (and r47 (car r47))) (r48 (and r47 (cdr r47))))
      (cond
        ((null all-args) (funcall fn))
        ((null r1) (funcall fn a0))
        ((null r2) (funcall fn a0 a1))
        ((null r3) (funcall fn a0 a1 a2))
        ((null r4) (funcall fn a0 a1 a2 a3))
        ((null r5) (funcall fn a0 a1 a2 a3 a4))
        ((null r6) (funcall fn a0 a1 a2 a3 a4 a5))
        ((null r7) (funcall fn a0 a1 a2 a3 a4 a5 a6))
        ((null r8) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7))
        ((null r9) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8))
        ((null r10) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9))
        ((null r11) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10))
        ((null r12) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))
        ((null r13) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))
        ((null r14) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13))
        ((null r15) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14))
        ((null r16) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15))
        ((null r17) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16))
        ((null r18) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17))
        ((null r19) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18))
        ((null r20) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19))
        ((null r21) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20))
        ((null r22) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21))
        ((null r23) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22))
        ((null r24) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23))
        ((null r25) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24))
        ((null r26) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25))
        ((null r27) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26))
        ((null r28) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27))
        ((null r29) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28))
        ((null r30) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29))
        ((null r31) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30))
        ((null r32) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31))
        ((null r33) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32))
        ((null r34) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33))
        ((null r35) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34))
        ((null r36) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35))
        ((null r37) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36))
        ((null r38) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37))
        ((null r39) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38))
        ((null r40) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39))
        ((null r41) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40))
        ((null r42) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41))
        ((null r43) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42))
        ((null r44) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43))
        ((null r45) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44))
        ((null r46) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45))
        ((null r47) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46))
        ((null r48) (funcall fn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47))
        ;; Past the ladder: spread with a runtime LOOP (%APPLY-SPREAD, compiler.lisp).
        ;; The ladder used to end in a 48-arg FUNCALL that silently dropped the rest.
        ;; More than 120 (+APPLY-SPREAD-MAX+): 120 positional arguments and then
        ;; the list of the rest as a 121st word, which %APPLY-SPREAD passes with
        ;; nargs +REST-TAIL-NARGS+ and an &rest prologue takes as its tail.  So
        ;; CALL-ARGUMENTS-LIMIT is MOST-POSITIVE-FIXNUM, as in SBCL; a callee
        ;; with no &rest signals its arity error.  (It was a hard 120: reel's
        ;; codec constructors and upstream STRUCT-TEST-65 passed more.)
        (t (let ((%asn (length all-args)))
             (if (> %asn 120)
                 (let ((%ast (nthcdr 120 all-args)) (%asr nil) (%asi 0) (%asc all-args))
                   (loop
                     (when (= %asi 120) (return nil))
                     (setq %asr (cons (car %asc) %asr))
                     (setq %asc (cdr %asc))
                     (setq %asi (+ %asi 1)))
                   (%apply-spread fn (cons %ast %asr) 121))
                 (let ((%asr (reverse all-args)))
                   (%apply-spread fn %asr %asn)))))))))))))

;;; FUNCALL AS A FUNCTION OBJECT.
;;;
;;; `(funcall f x)` in operator position is compiled inline by
;;; compile-form (op-name 73964256 → COMPILE-FUNCALL) and never reaches a
;;; callee, so Modus shipped with NO function named FUNCALL at all:
;;; `#'funcall` evaluated to NIL and `(fboundp 'funcall)` answered NIL,
;;; while its sibling APPLY (defined just above) worked.  CLHS requires
;;; FUNCALL to be an ordinary function, and `#'funcall` is idiomatic —
;;; cl-utilities' COMPOSE is literally
;;;     (lambda (x) (reduce #'funcall functions :initial-value x :from-end t))
;;; so every COMPOSEd function died with UNDEFINED-FUNCTION, taking
;;; WITH-COLLECTORS' expander (which COMPOSEs GENSYM) down with it.
;;; `(mapcar #'funcall fns args)` was equally dead.
;;;
;;; Defining it changes nothing about the inline path — compile-form still
;;; intercepts FUNCALL in operator position before compile-call — it only
;;; gives `(function funcall)` something to resolve to.
(defun funcall (fn &rest args)
  "CLHS FUNCALL: apply FN to ARGS.  Exists so #'FUNCALL is a real
   function object; calls in operator position are compiled inline."
  (apply fn args))

(defun terpri (&rest stream-arg)
  ;; CLHS: terpri takes at most one arg (the stream).  Extra positional
  ;; args signal program-error.  (terpri.error.1)
  (when (cdr stream-arg) (%signal-program-error))
  (let ((s (%resolve-output-stream (if stream-arg (car stream-arg) nil))))
    (if (and (streamp s) (not (= (%stream-type s) 8)))
        (%write-char-to-stream 10 s)
        (%write-code-serial 10)))
  nil)

(defun fresh-line (&rest stream-arg)
  "Write newline only if not at beginning of line. Returns nil if at BOL, non-nil otherwise."
  ;; CLHS: fresh-line takes at most one arg (the stream).  Extra positional
  ;; args signal program-error.  (fresh-line.error.1)
  (when (cdr stream-arg) (%signal-program-error))
  (let ((s (%resolve-output-stream (if stream-arg (car stream-arg) nil))))
    (if (and (streamp s) (not (= (%stream-type s) 8)))
        (if (%stream-at-bol-p s)
            nil
            (progn (%write-char-to-stream 10 s) t))
        ;; Serial output: the console remembers whether its last character was a newline
        (if *serial-at-bol* nil (progn (%write-code-serial 10) t)))))

(defun %stream-at-bol-p (s)
  "Check if stream is at beginning of line (last char was newline or nothing written)."
  (if (streamp s)
      (let ((ty (%stream-type s)))
        (cond
          ((= ty 2) ;; string-output: nothing written, or the last was a newline
           (let ((c (%sos-last (%stream-data s))))
             (or (null c) (= c 10))))
          ((= ty 4) ;; two-way: check output side
           (%stream-at-bol-p (cdr (%stream-data s))))
          ((= ty 3) ;; echo: check output side
           (%stream-at-bol-p (cdr (%stream-data s))))
          ((= ty 5) ;; broadcast: check first stream
           (if (%stream-data s)
               (%stream-at-bol-p (car (%stream-data s)))
               t))
          ((= ty 8) *serial-at-bol*)        ;; serial: the console's own record
          ((= ty 9) (%fs-at-bol-p s))       ;; file, pipe, socket: the stream's record
          ((= ty 7)                         ;; synonym: the stream it names
           (let ((tg (%stream-data s)))
             (and (symbolp tg) (boundp tg) (%stream-at-bol-p (symbol-value tg)))))
          (t nil)))
      nil))

;; ANSI: (write-string str &optional stream &key start end)
;; Honor :start/:end for substring writes.
(defun %sos-push-codes (data str start end)
  "Append the codes of plain string STR[START,END) (%PLAIN-STRING-P) to
   string-output DATA: as many as fit into its current vector at a time.  A wide
   string's words are its codes and are copied as a block; a 32-bit or narrow
   one's are widened."
  (let ((i start))
    (loop
      (when (>= i end) (return nil))
      (let* ((b (%sos-room data)) (v (car b)) (r (cdr b)) (n (car r))
             (k (min (- end i) (- (%prim-array-length v) n))))
        (cond ((%prim-string32-p v)
               ;; a 32-bit buffer: a 32-bit or narrow string in one piece
               (unless (%string-bulk-copy v n str i k)
                 (let ((j 0))
                   (declare (type fixnum j))
                   (loop (when (>= j k) (return nil))
                     (%c32-set v (+ n j) (%word-aref str (+ i j)))
                     (setq j (+ j 1))))))
              ((%prim-string32-p str)
               (let ((j 0))
                 (declare (type fixnum j))
                 (loop (when (>= j k) (return nil))
                   (%word-aset v (+ n j) (%c32-ref str (+ i j)))
                   (setq j (+ j 1)))))
              ((%prim-base-string-p str)
               (let ((j 0))
                 (declare (type fixnum j))
                 (loop (when (>= j k) (return nil))
                   (%word-aset v (+ n j) (%u8-ref str (+ i j)))
                   (setq j (+ j 1)))))
              (t (%bulk-copy v n str i k)))
        (set-car r (+ n k))
        (setq i (+ i k))))))

(defun %write-string-pos (str stream start end)
  "(WRITE-STRING STR STREAM :START START :END END), what the compiler makes of that call."
  (if (and (consp stream) (eq (car stream) (%marker :stream)) (consp (cdr stream))
           (eq (car (cdr stream)) 2) (%plain-string-p str))
      (let* ((n (array-length str)) (e (if end end n)))
        (if (and (fixnump start) (fixnump e) (<= 0 start) (<= start e) (<= e n))
            (progn (%sos-push-codes (cdr (cdr stream)) str start e) str)
            (%write-string-by-name str stream start end)))
      (%write-string-by-name str stream start end)))
(defun %write-string-by-name (str stream start end)
  (funcall (%stream-fn 'write-string (function write-string)) str stream :start start :end end))

(defun write-string (str &rest args)
  ;; FAST PATH: a plain string onto a string-output stream, with no keywords
  ;; or only :START / :END (fixnums in range) -- the shape of every
  ;; serializer's flush.  The general path below validated the plist twice,
  ;; resolved the stream and pushed each character through two calls.
  (let ((sa (car args)))
    (when (and (consp sa) (eq (car sa) (%marker :stream)) (consp (cdr sa)) (eq (car (cdr sa)) 2)
               (%plain-string-p str))
      (let ((kw (cdr args)) (start 0) (end nil) (start-set nil) (end-set nil) (ok t))
        (loop
          (when (null kw) (return nil))
          (unless (consp (cdr kw)) (setq ok nil) (return nil))
          (cond ((eq (car kw) :start) (unless start-set (setq start (car (cdr kw))) (setq start-set t)))
                ((eq (car kw) :end) (unless end-set (setq end (car (cdr kw))) (setq end-set t)))
                (t (setq ok nil) (return nil)))
          (setq kw (cdr (cdr kw))))
        (when ok
          (let ((n (array-length str)))
            (when (null end) (setq end n))
            (when (and (fixnump start) (fixnump end) (<= 0 start) (<= start end) (<= end n))
              (%sos-push-codes (cdr (cdr sa)) str start end)
              (return-from write-string str)))))))
  ;; CLHS 3.4.1.4 kwarg validation for the post-stream tail.  Recognised
  ;; keys: :start :end :allow-other-keys.  (write-string.error.3/4)
  (when args
    (let ((kwargs (cdr args)))
      (let ((allow-other nil) (allow-other-set nil))
        (let ((scan kwargs))
          (loop (when (or (null scan) (null (cdr scan))) (return))
            (when (and (eq (car scan) :allow-other-keys) (not allow-other-set))
              (setq allow-other-set t)
              (when (cadr scan) (setq allow-other t)))
            (setq scan (cddr scan))))
        (let ((vp kwargs))
          (loop
            (when (null vp) (return))
            (when (null (cdr vp)) (%signal-program-error) (return))
            (let ((k (car vp)))
              (unless (or (eq k :start) (eq k :end)
                          (eq k :allow-other-keys) allow-other)
                (%signal-program-error)
                (return)))
            (setq vp (cddr vp)))))))
  (let ((stream-arg (if args (car args) nil))
        (start 0)
        (start-set nil)
        (end nil)
        (end-set nil))
    ;; Parse keyword args from args[1..] (post-stream).  CLHS 3.4.1.4:
    ;; when a keyword appears more than once, the LEFTMOST occurrence
    ;; supplies the value (write-string.10).
    (let ((cur (if args (cdr args) nil)))
      (loop
        (when (null cur) (return nil))
        (let ((k (car cur)) (v (cadr cur)))
          (cond
            ((eq k :start) (unless start-set (setq start v) (setq start-set t)))
            ((eq k :end)   (unless end-set (setq end v) (setq end-set t)))))
        (setq cur (cddr cur))))
    (let* ((s (%resolve-output-stream stream-arg))
           (len (length str))
           (eff-end (if end end len)))
      (if (and (streamp s) (not (= (%stream-type s) 8)))
          (if (and (= (%stream-type s) 2) (%plain-string-p str)
                   (fixnump start) (fixnump eff-end) (<= 0 start) (<= eff-end len))
              ;; A plain string onto a string-output stream: push the code
              ;; words straight onto its list (two calls and a generic AREF
              ;; per character before).
              (%sos-push-codes (%stream-data s) str start eff-end)
              ;; a cabinet file: the whole slice in one call (cl-fileio %FS-WRITE-STRING-CAB)
              (unless (and (= (%stream-type s) 9) (stringp str)
                           (fixnump start) (fixnump eff-end) (<= 0 start) (<= start eff-end)
                           (<= eff-end len)
                           (%fs-write-string-cab s str start eff-end))
                (let ((i start) (fs-run t))
                  (loop
                    (when (>= i eff-end) (return nil))
                    ;; an ASCII run straight into a buffered file's buffer
                    (when (and fs-run (= (%stream-type s) 9))
                      (let ((j (%fs-write-string-run s str i eff-end)))
                        (if (= j i) (setq fs-run nil) (setq i j)))
                      (when (>= i eff-end) (return nil)))
                    (%write-char-to-stream (%ensure-char-code (aref str i)) s)
                    (setq i (+ i 1))))))
          ;; Serial fallback only handles whole-string writes; emulate.
          (let ((i start))
            (loop
              (when (>= i eff-end) (return nil))
              (when (and (fixnump i) (<= 0 i) (fixnump eff-end) (<= eff-end len))
                (setq i (%console-write-run str i eff-end))
                (when (>= i eff-end) (return nil)))
              (%write-code-serial (%ensure-char-code (aref str i)))   ; UTF-8, and the newline record
              (setq i (+ i 1)))))))
  str)

(defun write-line (str &rest args)
  ;; CLHS 3.4.1.4 kwarg validation for the post-stream tail.  Recognised
  ;; keys: :start :end :allow-other-keys.  (write-line.error.3/4)
  (when args
    (let ((kwargs (cdr args)))
      (let ((allow-other nil) (allow-other-set nil))
        (let ((scan kwargs))
          (loop (when (or (null scan) (null (cdr scan))) (return))
            (when (and (eq (car scan) :allow-other-keys) (not allow-other-set))
              (setq allow-other-set t)
              (when (cadr scan) (setq allow-other t)))
            (setq scan (cddr scan))))
        (let ((vp kwargs))
          (loop
            (when (null vp) (return))
            (when (null (cdr vp)) (%signal-program-error) (return))
            (let ((k (car vp)))
              (unless (or (eq k :start) (eq k :end)
                          (eq k :allow-other-keys) allow-other)
                (%signal-program-error)
                (return)))
            (setq vp (cddr vp)))))))
  (let ((stream-arg (if args (car args) nil))
        (start 0) (start-set nil)
        (end nil) (end-set nil))
    ;; the FIRST occurrence of a keyword wins (CLHS 3.4.1.4; WRITE-LINE.10)
    (let ((cur (if args (cdr args) nil)))
      (loop
        (when (null cur) (return nil))
        (let ((k (car cur)) (v (cadr cur)))
          (cond
            ((and (eq k :start) (not start-set)) (setq start v start-set t))
            ((and (eq k :end) (not end-set))   (setq end v end-set t))))
        (setq cur (cddr cur))))
    (let* ((s (%resolve-output-stream stream-arg))
           (len (length str))
           (eff-end (if end end len)))
      (if (and (streamp s) (not (= (%stream-type s) 8)))
          (progn
            (let ((i start))
              (loop
                (when (>= i eff-end) (return nil))
                (%write-char-to-stream (%ensure-char-code (aref str i)) s)
                (setq i (+ i 1))))
            (%write-char-to-stream 10 s))
          (progn
            (let ((i start))
              (loop
                (when (>= i eff-end) (return nil))
                (%write-code-serial (%ensure-char-code (aref str i)))
                (setq i (+ i 1))))
            (%write-code-serial 10)))))
  str)

(defun %ensure-char-code (x)
  "If x is a character, return char-code. Otherwise return x unchanged.
   Avoids compiler bug with inline characterp + char-code."
  (if (fixnump x) x (char-code x)))

(defun %write-char-2 (ch sa)
  "(WRITE-CHAR CH SA), what the compiler makes of that call: onto a string-output stream here, any
   other through WRITE-CHAR as it is now -- Gray streams replace it (net/sb-gray-shim.lisp)."
  (if (and (characterp ch)
           (consp sa) (eq (car sa) (%marker :stream)) (consp (cdr sa)) (eq (car (cdr sa)) 2))
      (progn (%sos-add (cdr (cdr sa)) (char-code ch)) ch)
      (funcall (%stream-fn 'write-char (function write-char)) ch sa)))

(defun write-char (ch &optional sa (extra nil extra-p) &rest more)
  "Write character CH to stream. Stream designator: nil=*standard-output*, t=*terminal-io*."
  ;; CLHS: write-char takes char + optional stream — at most one trailing
  ;; arg; a 3rd signals PROGRAM-ERROR (write-char.error.2).  The stream is an
  ;; &OPTIONAL, not the head of a &REST list: that list was a cons per character
  ;; (MORE is only ever consed for a call that is an error anyway).
  (declare (ignore extra))
  (when (or extra-p more) (modus.runtime::%signal-program-error))
  (let* ((code (if (characterp ch) (char-code ch) (%ensure-char-code ch))))
    ;; A string-output stream takes the code inline (it went through
    ;; %RESOLVE-OUTPUT-STREAM and %WRITE-CHAR-TO-STREAM's dispatch).
    (if (and (consp sa) (eq (car sa) (%marker :stream)) (consp (cdr sa)) (eq (car (cdr sa)) 2))
        (%sos-add (cdr (cdr sa)) code)
        (%write-char-to-stream code (%resolve-output-stream sa))))
  ch)



(defun clear-output (&rest args)
  "CLHS: takes at most one argument (the stream).  Extra signal
   program-error.  Modus's stub is a no-op otherwise."
  (when (cdr args) (%signal-program-error))
  (when args (%check-stream-designator (car args)))
  nil)
(defun clear-input (&rest args)
  "CLHS: takes at most one argument (the stream).  Extra positional
   args signal program-error.  Modus's stub is a no-op otherwise."
  (when (cdr args) (%signal-program-error))
  (when args (%check-stream-designator (car args)))
  nil)
(defun listen (&rest args)
  "Check if input is available on stream."
  ;; CLHS: listen takes at most one arg (the stream).  Extra positional
  ;; args signal program-error.  (listen.error.1/2)
  (when (cdr args) (%signal-program-error))
  (let ((s (%resolve-input-stream (if args (car args) nil))))
    (if (streamp s)
        (let ((ty (%stream-type s)))
          (cond
            ;; String-input: check if there's data or unread char
            ((= ty 1)
             (let ((data (%stream-data s)))
               (let ((str (car data))
                     (pos-cell (cdr data)))
                 (if (cdr pos-cell)
                     t  ;; unread char available
                     (if (< (car pos-cell) (length str)) t nil)))))
            ;; Two-way: check input side
            ((= ty 4) (listen (car (%stream-data s))))
            ;; Echo: check input side
            ((= ty 3) (listen (car (%stream-data s))))
            ;; Synonym: resolve the target symbol's value and delegate.
            ;; (mirrors %read-char-from-stream's ty 7 resolution).  Without
            ;; this case make-synonym-stream.3 + the listen variants of
            ;; make-concatenated-stream.28/.30 fell to the (t nil) default.
            ((= ty 7)
             (let ((target (%stream-data s)))
               (let ((target-stream (cond ((symbolp target) (symbol-value target))
                                          ((stringp target) (symbol-value (intern target)))
                                          (t target))))
                 (listen target-stream))))
            ;; Concatenated: T if a pushed-back char exists, else if any
            ;; remaining constituent stream has input available.
            ((= ty 6)
             (let ((data (%stream-data s)))
               (if (cdr data)
                   t
                   (let ((streams (car data)) (found nil))
                     (loop
                       (when (null streams) (return found))
                       (when (listen (car streams)) (setq found t) (return t))
                       (setq streams (cdr streams)))))))
            ;; File stream: buffered data first, then ASK THE KERNEL.
            ;; The buffer check must come first and cannot be replaced by the
            ;; poll: bytes already pulled out of the fd are ready to read and
            ;; the fd itself has nothing left to say about them.
            ((= ty 9)
             (let ((bpos (%fs-bpos s))
                   (blen (%fs-blen s)))
               (if (< bpos blen) t
                   (let ((fd (%fs-fd s)))
                     (if (< fd 0)
                         nil
                         ;; a seekable file: data iff the offset is short of
                         ;; the end (poll says "ready" at EOF too; LISTEN.7)
                         ;; A socket on bare metal (%NET-FD-P) is never
                         ;; seekable and must not reach lseek: there it is
                         ;; a syscall with no OS behind it, which faults
                         ;; (ILLEGAL-INSTRUCTION-ERROR), and LISTEN on every
                         ;; desk socket stream did.  Its readiness and its
                         ;; read below go through *NET-FD-CALL*.
                         (let ((cur (if (%net-fd-p fd) -1 (%sys-lseek fd 0 1))))
                           (if (and (integerp cur) (>= cur 0))
                               (< cur (%sys-fstat-size fd))
                               ;; a socket or pipe: poll says "ready" at EOF
                               ;; too, so READ what it has into the buffer (it
                               ;; cannot block now).  0 bytes is EOF, and
                               ;; LISTEN is false there (CLHS; SBCL answers NIL
                               ;; for a peer that sent and closed).
                               (and (%fd-input-ready-p fd)
                                    (let ((n (progn (%fs-oflush s)
                                                    (%sys-read-into-buf fd (%fs-buf s) 4096))))
                                      (when (and (integerp n) (> n 0))
                                        (%fs-set-bpos s 0)
                                        (%fs-set-blen s n)
                                        t))))))))))
            (t nil)))
        nil)))
(defun %substring (str start end)
  "Extract a substring from STR between START and END, preserving string subtag."
  (let ((len (- end start))
        (result (%make-string-array (- end start))))
    (let ((i 0))
      (when (and (<= 0 start) (<= start end) (%plain-string-p str) (<= end (array-length str))
                 (%string-bulk-copy result 0 str start len))
        (return-from %substring result))
      ;; Codes copied directly into a word string (#x31) from a word or a
      ;; narrow (#x13) source.  Through AREF / ASET a narrow source sent
      ;; every character to %ASET-SLOW: a fifth of cl-bench COMPILER on the
      ;; narrow-string web image.
      (when (%prim-simple-string-p result)
        (cond ((%prim-simple-string-p str)
               (loop (when (= i len) (return-from %substring result))
                 (%word-aset result i (%word-aref str (+ start i)))
                 (setq i (+ i 1))))
              ((%prim-base-string-p str)
               (loop (when (= i len) (return-from %substring result))
                 (%word-aset result i (%u8-ref str (+ start i)))
                 (setq i (+ i 1))))))
      (loop
        (when (= i len) (return result))
        (aset result i (aref str (+ start i)))
        (setq i (+ i 1))))))

(defun read-line (&rest args)
  "Read a line from a stream. Args: [stream [eof-error-p [eof-value [recursive-p]]]].
   Per CLHS arity is at most 4 positional args — a 5th signals
   program-error."
  (when (> (length args) 4) (%signal-program-error))
  (let ((stream-arg (if args (car args) nil))
        (eof-error-p (if (cdr args) (cadr args) t))
        (eof-value (if (cddr args) (caddr args) nil)))
    (let ((s (%resolve-input-stream stream-arg)))
      ;; A file stream with the whole line in its buffer: no per-character loop.
      (when (and (%native-stream-p s) (= (%stream-type s) 9))
        (let ((fast (%fs-read-line-fast s)))
          (unless (eq fast :slow)
            (return-from read-line (values fast nil)))))
      ;; Use read-char to read characters until newline or EOF
      (let ((chars nil)
            (found-newline nil)
            (hit-eof nil))
        (loop
          (let ((ch (%read-char-from-stream s nil :eof-sentinel-7770002)))
            (cond
              ((eq ch :eof-sentinel-7770002)
               (setq hit-eof t)
               (return nil))
              ((char= ch #\Newline)
               (setq found-newline t)
               (return nil))
              (t (setq chars (cons (char-code ch) chars))))))
        (if (and hit-eof (null chars))
            ;; EOF with nothing read
            (if eof-error-p
                ;; CLHS: signal END-OF-FILE when eof-error-p is true and
                ;; no chars were read before EOF (read-line.error.2-4).
                (error 'end-of-file :stream s)
                (values eof-value t))
            ;; Build string from collected chars
            (let ((result-chars (nreverse chars)))
              (let ((len (list-length result-chars)))
                (let ((str (%make-string-array len))
                      (i 0)
                      (cur result-chars))
                  (loop
                    (when (null cur) (return nil))
                    (aset str i (car cur))
                    (setq cur (cdr cur))
                    (setq i (+ i 1)))
                  (values str (if found-newline nil (if hit-eof t nil)))))))))))

(defun %input-stream-reads-chars-p (stream)
  "Return T if STREAM is a CHARACTER input stream (its elements are
   characters), NIL if it is a binary/byte stream.  Used by read-sequence
   to decide whether to read CHARACTERs or bytes — CLHS specifies the
   element type comes from the STREAM, not the destination sequence.
   In Modus all composite streams (string-input, echo, two-way,
   concatenated, synonym, serial) are character streams; only file
   streams can be binary, and STREAM-ELEMENT-TYPE reports their type."
  (let ((s (%resolve-input-stream stream)))
    (if (streamp s)
        (let ((ty (%stream-type s)))
          (if (= ty 9)
              ;; File stream: trust stream-element-type (CHARACTER vs a
              ;; byte type).  Modus currently reports CHARACTER for all
              ;; file streams; if binary tracking lands, this picks it up.
              (let ((et (stream-element-type s)))
                (if (eq et 'character) t nil))
              ;; A composite stream reads what its input side reads: an echo
              ;; or concatenated stream over binary files is binary
              ;; (upstream MAKE-CONCATENATED-STREAM.22-24, MAKE-ECHO-STREAM.9
              ;; read characters out of them).
              (let ((data (ignore-errors (%stream-data s))))
                (cond ((and (or (= ty 3) (= ty 4)) (consp data) (streamp (car data)))
                       (%input-stream-reads-chars-p (car data)))
                      ((and (= ty 6) (consp data) (consp (car data)) (streamp (car (car data))))
                       (%input-stream-reads-chars-p (car (car data))))
                      (t t)))))
        ;; Non-stream designator resolved to a serial/terminal fallback —
        ;; treat as character.
        t)))

;;; read-sequence: read N elements from stream into seq starting at start
;;;
;;; CLHS: the element type read is determined by the STREAM, not by SEQ.
;;; A character stream yields CHARACTERs; a binary stream yields integers.
;;; The old code keyed off (stringp seq) and so always read BYTES into a
;;; general (non-string) vector — wrong for (read-sequence #(...) char-stream),
;;; which must store CHARACTER objects (make-two-way-stream.11,
;;; read-sequence.list/vector tests).  Now we dispatch on the resolved
;;; stream's element-type: char streams read via %read-char-from-stream and
;;; store the CHARACTER (string dests coerce to code via aset); byte streams
;;; read via %fs-read-byte.
(defun %rw-seq-bounds (args)
  "Parse the &KEY plist of READ-SEQUENCE / WRITE-SEQUENCE (CLHS: both take
   &KEY START END) and return (START . END), END NIL meaning `to the end'.

   Both callers used to read ARGS POSITIONALLY — `(car args)' as START and
   `(cadr args)' as END — so the ordinary CL spelling put a KEYWORD in the
   index variable:
     (write-sequence buf out :end 3)   =>  start = :END, end = 3
   and the very first `(>= i actual-end)' compared :END against a fixnum and
   signalled.  Every alexandria COPY-STREAM / READ-STREAM-CONTENT-INTO-STRING
   call went through this path.
   Per CLHS 3.4.1.4.1 the LEFTMOST occurrence of a duplicated keyword wins,
   hence the seen-flags rather than plain overwrite.

   Argument VALIDATION (CLHS 3.4.1.4 / the READ-SEQUENCE and WRITE-SEQUENCE
   dictionary entries) also lives here: an odd-length keyword plist or an
   unrecognised keyword is a PROGRAM-ERROR (unless :ALLOW-OTHER-KEYS is
   true), and :START / :END must be an UNSIGNED-BYTE (:END may also be NIL)
   or it is a TYPE-ERROR.  This is not gold-plating: while the bounds were
   read positionally, EVERY keyword call signalled, so the whole
   read-sequence.error.* / write-sequence.error.* family passed for the
   wrong reason.  Parsing the keywords correctly removes that accidental
   error, so the validation has to be real."
  ;; Pass 1: is :ALLOW-OTHER-KEYS true anywhere?  (CLHS 3.4.1.4.1 — it is
  ;; honoured wherever it appears, and its own leftmost value wins.)
  (let ((allow nil) (scan args))
    (loop
      (when (null scan) (return nil))
      (when (null (cdr scan)) (return nil))
      (when (eq (car scan) :allow-other-keys)
        (when (cadr scan) (setq allow t))
        (return nil))
      (setq scan (cddr scan)))
    (let ((start nil) (start-seen nil)
          (end nil) (end-seen nil)
          (cur args))
      (loop
        (when (null cur) (return nil))
        (when (null (cdr cur))
          (error 'program-error))
        (let ((k (car cur)))
          (cond ((eq k :start)
                 (unless start-seen (setq start (cadr cur)) (setq start-seen t)))
                ((eq k :end)
                 (unless end-seen (setq end (cadr cur)) (setq end-seen t)))
                ((eq k :allow-other-keys) nil)
                (t (unless allow (error 'program-error)))))
        (setq cur (cddr cur)))
      (when (and start-seen (not (and (integerp start) (>= start 0))))
        (error 'type-error :datum start :expected-type 'unsigned-byte))
      (when (and end-seen end (not (and (integerp end) (>= end 0))))
        (error 'type-error :datum end :expected-type 'unsigned-byte))
      (cons (or start 0) end))))

(defun %rs-read-byte (stream)
  "READ-SEQUENCE's byte read: a file stream directly, a composite one through
   READ-BYTE (which reads through echo / concatenated / two-way streams)."
  (cond ((not (streamp stream)) :eof-sentinel-7770002)
        ((= (%stream-type stream) 9) (%fs-read-byte stream nil :eof-sentinel-7770002))
        (t (read-byte stream nil :eof-sentinel-7770002))))

(defun read-sequence (seq stream &rest args)
  "Read elements from STREAM into SEQ. Returns end position."
  (%require-sequence seq)
  (let* ((%bounds (%rw-seq-bounds args))
         (start (car %bounds))
         (end (cdr %bounds)))
    (let ((actual-end (if end end (length seq)))
          (i start)
          (in (%resolve-input-stream stream))
          (char-stream (%input-stream-reads-chars-p stream)))
      ;; A LIST: fill its cells in place (upstream READ-SEQUENCE.LIST.*;
      ;; ASET on a cons signalled "0 is not of type (INTEGER 0 -1)").
      (when (listp seq)
        (let ((cell (nthcdr start seq)))
          (loop
            (when (or (>= i actual-end) (null cell)) (return-from read-sequence i))
            (let ((x (if char-stream
                         (%read-char-from-stream in nil :eof-sentinel-7770002)
                         (%rs-read-byte stream))))
              (when (eq x :eof-sentinel-7770002) (return-from read-sequence i))
              (rplaca cell x))
            (setq cell (cdr cell))
            (setq i (+ i 1)))))
      ;; bytes from a plain binary file into a packed byte vector: in bulk
      (when (and (not char-stream) (streamp in) (= (%stream-type in) 9)
                 (%u8-bare-p seq)
                 (let ((spec (%fs-elt-spec in))) (and (= (car spec) 1) (not (cdr spec)))))
        (setq i (%fs-read-u8-bulk in seq i actual-end)))
      ;; characters from a file into a simple string: in bulk too
      (when (and char-stream (streamp in) (= (%stream-type in) 9)
                 (%fs-chars-bulk-target-p seq))
        (setq i (%fs-read-chars-bulk in seq i actual-end)))
      (loop
        (when (>= i actual-end) (return i))
        (if char-stream
            (let ((ch (%read-char-from-stream in nil :eof-sentinel-7770002)))
              (if (eq ch :eof-sentinel-7770002)
                  (return i)
                  ;; aset coerces a CHARACTER to its code for string dests
                  ;; (CLHS string element access) and stores the CHARACTER
                  ;; object unchanged into a general vector.
                  (aset seq i ch)))
            (let ((b (%rs-read-byte stream)))
              (if (eq b :eof-sentinel-7770002)
                  (return i)
                  (aset seq i b))))
        (setq i (+ i 1))))))

;;; write-sequence: write elements from seq to stream
(defun write-sequence (seq stream &rest args)
  "Write elements from SEQ to STREAM.  CLHS: &KEY START END — see
   %RW-SEQ-BOUNDS for why these are no longer read positionally."
  (%require-sequence seq)
  (let* ((%bounds (%rw-seq-bounds args))
         (start (car %bounds))
         (end (cdr %bounds)))
    (let ((actual-end (if end end (length seq)))
          (i start)
          (s (%resolve-output-stream stream)))
      ;; a plain string onto a string-output stream: its codes appended at once
      ;; (%SOS-PUSH-CODES, as WRITE-STRING), not a dispatched write per character
      (when (and (%plain-string-p seq) (consp s) (eq (car s) (%marker :stream))
                 (consp (cdr s)) (eql (car (cdr s)) 2)
                 (fixnump i) (fixnump actual-end) (<= 0 i) (<= i actual-end)
                 (<= actual-end (array-length seq)))
        (%sos-push-codes (cdr (cdr s)) seq i actual-end)
        (return-from write-sequence seq))
      ;; a byte vector to a 1-byte file stream: bulk (cl-fileio %FS-WRITE-BYTES)
      (when (%fs-write-bytes s seq i actual-end)
        (return-from write-sequence seq))
      ;; Dispatch on the ELEMENT, not on STRINGP: a fill-pointer / adjustable
      ;; string is a character vector but not STRINGP here, and it went down
      ;; the byte path -- %FS-WRITE-BYTE on a string-output stream, a file
      ;; primitive writing into a stream that is not a file.  Nothing reached
      ;; the output (WRITE-SEQUENCE.FILL-VECTOR.7 read back "") and the stray
      ;; write intermittently broke the NEXT test in the same process
      ;; (WRITE-SEQUENCE.BV.1: "end of file" in some gate runs, not others).
      (loop
        (when (>= i actual-end) (return seq))
        (let ((e (if (listp seq) (nth i seq) (aref seq i))))
          (if (or (stringp seq) (characterp e))
              (%write-char-to-stream (%ensure-char-code e) s)
              (if (streamp s)
                  ;; WRITE-BYTE routes an echo / two-way / broadcast /
                  ;; synonym stream to its output (MAKE-ECHO-STREAM.16)
                  ;; and everything else through WRITE-BYTE too, which
                  ;; refuses a stream that takes no bytes: a string INPUT
                  ;; stream went to %FS-WRITE-BYTE, whose fd test on the
                  ;; string answered false, and the bytes were dropped
                  (write-byte e s)
                  (write-char-serial e))))
        (setq i (+ i 1)))))
  seq)

(defun %equalp-array-elt (seq i)
  "Read element i from seq (vector or string) — coerce string bytes to chars."
  ;; AREF already yields a CHARACTER for strings (compiled code-char would
  ;; re-shift an already-character value), so just return it.
  (aref seq i))

(defun %equalp-array-array (a b)
  "Element-wise equalp over two non-cons sequences (vectors or strings).
   Uses LENGTH (fill-pointer aware) instead of ARRAY-LENGTH so a
   fill-pointered vector compares against its logical length, not
   its underlying storage size.  (equalp.11)"
  (let ((la (length a))
        (lb (length b)))
    (if (= la lb)
        (let ((i 0) (ok t))
          (loop
            (when (or (not ok) (= i la)) (return ok))
            (unless (equalp-impl (%equalp-array-elt a i)
                                  (%equalp-array-elt b i))
              (setq ok nil))
            (setq i (+ i 1))))
        nil)))

(defun %equalp-strict-ht-p (x)
  "True ONLY for a MODERN tagged hash-table (cons alist (cons %ht-tag meta)).
   Plain HASH-TABLE-P also accepts the LEGACY (cons alist nil) shape, which
   is indistinguishable from an ordinary 1-element list like (2) — using it
   in EQUALP-IMPL would misclassify list tails as hash-tables and crash when
   %equalp-hash-table iterated their non-alist contents.  EQUALP only needs
   to recognise tables built by MAKE-HASH-TABLE, which are always modern."
  (and (consp x)
       (let ((c (cdr x)))
         (and (consp c) (eql (car c) (%ht-tag))))))

(defun %equalp-ht-key-eq (test ka kb)
  "Compare two hash keys under TEST (a test designator EQ/EQL/EQUAL/EQUALP)."
  (if (eql test 'eq) (eq ka kb)
    (if (eql test 'eql) (eql ka kb)
      (if (eql test 'equal) (equal ka kb)
        (if (eql test 'equalp) (equalp-impl ka kb)
          (eql ka kb))))))

(defun %equalp-ht-find-value (test key alist)
  "Search ALIST (list of (k . v)) for KEY under TEST.  Returns the matching
   (k . v) pair, or NIL if no key matches."
  (let ((cur alist) (hit nil))
    (loop
      (when (or hit (null cur)) (return hit))
      (let ((pair (car cur)))
        (when (%equalp-ht-key-eq test key (car pair))
          (setq hit pair)))
      (setq cur (cdr cur)))))

(defun %equalp-hash-table (a b)
  "EQUALP for two hash-tables (CLHS 3.2.4.7 / equalp spec): same TEST, same
   entry count, and every key in A has a key in B (matched under the test)
   whose value is EQUALP to A's value."
  (if (eql (hash-table-test a) (hash-table-test b))
      (if (= (hash-table-count a) (hash-table-count b))
          (let ((test (hash-table-test a))
                (b-pairs (%ht-pairs b))
                (cur (%ht-pairs a))
                (ok t))
            (loop
              (when (or (not ok) (null cur)) (return ok))
              (let* ((pa (car cur))
                     (pb (%equalp-ht-find-value test (car pa) b-pairs)))
                (if pb
                    (unless (equalp-impl (cdr pa) (cdr pb))
                      (setq ok nil))
                    (setq ok nil)))
              (setq cur (cdr cur))))
          nil)
      nil))

(defun %equalp-struct-struct (a b)
  "EQUALP for two struct instances (CLHS: structures are EQUALP iff they
   are of the same type and corresponding slots are EQUALP).  Struct
   instances are subtag-#x32 arrays: slot 0 = '%struct-instance marker,
   slot 1 = type-name symbol, slots 2.. = user slot values.  Compare the
   type by NAME-HASH (robust across native-MVM-sym / CL-sym-wrapper) and
   then the user slots element-wise."
  (let ((ha (%struct-name-hash (%struct-type-name a)))
        (hb (%struct-name-hash (%struct-type-name b))))
    (if (and ha hb (= ha hb))
        (let ((la (array-length a))
              (lb (array-length b)))
          (if (= la lb)
              (let ((i 2) (ok t))
                (loop
                  (when (or (not ok) (= i la)) (return ok))
                  (unless (equalp-impl (aref a i) (aref b i))
                    (setq ok nil))
                  (setq i (+ i 1))))
              nil))
        nil)))

(defun equalp-impl (a b)
  (if (eql a b) t
    (if (and (characterp a) (characterp b))
        (char-equal a b)
      (if (and (%equalp-strict-ht-p a) (%equalp-strict-ht-p b))
          (%equalp-hash-table a b)
      (if (and (%struct-instance-p a) (%struct-instance-p b))
          (%equalp-struct-struct a b)
      (if (consp a)
          (if (consp b)
              (if (equalp-impl (car a) (car b))
                  (equalp-impl (cdr a) (cdr b))
                  nil)
              nil)
          ;; Numeric mixed-type equality: int vs float, float vs ratio,
          ;; etc.  Per CLHS, EQUALP compares numbers via numeric =
          ;; ignoring type.  (= 3 3.0) is T, so (equalp 3 3.0) is T.
          (if (and (or (integerp a) (floatp-impl a) (ratiop a))
                   (or (integerp b) (floatp-impl b) (ratiop b)))
              (numeric-equal-p a b)
          ;; A complex is a number, not the vector it is stored as: =
          ;; across types, (equalp #c(1 2) #c(1.0 2.0)) => T (CLHS EQUALP).
          (if (or (%complex-p a) (%complex-p b))
              (and (numberp a) (numberp b) (= a b))
          ;; Pathnames: EQUALP is EQUAL (CLHS).  A pathname is an instance
          ;; underneath, which is no longer compared as an array.
          (if (and (pathnamep a) (pathnamep b))
              (equal a b)
              ;; ANSI equalp: arrays of any type compare element-wise.
              (if (and (or (stringp a) (arrayp a))
                       (or (stringp b) (arrayp b)))
                  (%equalp-array-array a b)
                  nil))))))))))


;;; ============================================================
;;; pprint-newline — stub (pretty-printer not supported)
;;; ============================================================

;;; Pretty-printer — best-effort impl.  pprint-newline emits an actual
;;; newline; pprint-tab pads to a column; pprint-indent / pprint-fill /
;;; pprint-linear / pprint-tabular just write the list space-separated.
;;; The full PPRINT-LOGICAL-BLOCK / pprint-dispatch table machinery is
;;; far more complex (40-page spec); we cover the common-case calls.
(defun pprint-newline (kind &rest args)
  "CLHS 22.4 PPRINT-NEWLINE: a conditional newline of KIND (:LINEAR :FILL
   :MISER :MANDATORY) in the innermost logical block on STREAM, decided by
   the layout engine (cl-printer.lisp) when that block closes.  Outside a
   logical block, or with *PRINT-PRETTY* false, it does nothing."
  (unless (or (eq kind :linear) (eq kind :fill) (eq kind :miser) (eq kind :mandatory))
    (%signal-type-error kind '(member :linear :fill :miser :mandatory)))
  (%ppx-op (if args (car args) nil) (list :nl kind)))

(defun pprint-tab (kind colnum colinc &rest args)
  "CLHS 22.4 PPRINT-TAB (:LINE :SECTION :LINE-RELATIVE :SECTION-RELATIVE)."
  (unless (or (eq kind :line) (eq kind :section)
              (eq kind :line-relative) (eq kind :section-relative))
    (%signal-type-error kind '(member :line :section :line-relative :section-relative)))
  (%ppx-op (if args (car args) nil) (list :tab kind colnum colinc)))

(defun pprint-indent (relative-to n &rest args)
  "CLHS 22.4 PPRINT-INDENT: :BLOCK = N past the block's start column,
   :CURRENT = N past the current column.  Ignored in miser style."
  (unless (or (eq relative-to :block) (eq relative-to :current))
    (%signal-type-error relative-to '(member :block :current)))
  (%ppx-op (if args (car args) nil) (list :ind relative-to (floor n))))

(defun %pprint-seq (stream object colon-p kind tabsize)
  "PPRINT-FILL / -LINEAR / -TABULAR, as CLHS 22.4 defines them: a logical
   block (parenthesised when COLON-P) whose elements are separated by a
   space, a tab to the next TABSIZE column (tabular only) and a KIND
   conditional newline.  A non-list OBJECT is printed as if by WRITE."
  (let ((s (%resolve-output-stream stream)))
    ;; %RT-LISTP, not LISTP: image code's LISTP is the raw tag test, which calls a
    ;; hash table (a tagged cons) a list and printed its cells (upstream
    ;; PPRINT-FILL/LINEAR/TABULAR.1-2 once runtime LISTP said HASH-TABLE).
    (if (not (%rt-listp object))
        (write-to-stream object s)
        (let ((cap (%pp-begin s object (if colon-p "(" "") nil)))
          (catch :%pp-tag
            (%pprint-exit-fn)
            (loop
              (write-to-stream (%pprint-pop-fn) cap)
              (%pprint-exit-fn)
              (write-char-to-stream (code-char 32) cap)
              (when tabsize (pprint-tab :section-relative 0 tabsize cap))
              (pprint-newline kind cap)))
          (%pp-end cap (if colon-p ")" "")))))
  nil)

(defun pprint-fill (stream object &optional (colon-p t) at-sign-p)
  (declare (ignore at-sign-p))
  (%pprint-seq stream object colon-p :fill nil))

(defun pprint-linear (stream object &optional (colon-p t) at-sign-p)
  (declare (ignore at-sign-p))
  (%pprint-seq stream object colon-p :linear nil))

(defun pprint-tabular (stream object &optional (colon-p t) at-sign-p (tabsize 16))
  (declare (ignore at-sign-p))
  (%pprint-seq stream object colon-p :fill (or tabsize 16)))

;;; PPRINT DISPATCH TABLES (CLHS 22.2.1.4).  A table is (:%PPD-TABLE . entries),
;;; each entry (TYPE-SPEC FUNCTION PRIORITY).  NIL in *PRINT-PPRINT-DISPATCH*
;;; is the initial table, which has no entries: the printer's own pretty
;;; printing is the standard behaviour.  Copy-pprint-dispatch used to hand
;;; back a gensym and SET-PPRINT-DISPATCH to push onto one global list that
;;; the printer never consulted (upstream PPRINT-DISPATCH.*,
;;; COPY-PPRINT-DISPATCH.1-4).
(defvar *%pprint-dispatch-table* nil)

(defun %ppd-table-p (x) (and (consp x) (eq (car x) :%ppd-table)))

(defun copy-pprint-dispatch (&optional (table *print-pprint-dispatch* table-p))
  "A fresh table with TABLE's entries; NIL means the initial table."
  (when (and table-p table (not (%ppd-table-p table)))
    (%signal-type-error table '(or null (satisfies %ppd-table-p))))
  (cons :%ppd-table
        (if (%ppd-table-p table)
            (mapcar (lambda (e) (copy-list e)) (cdr table))
            nil)))

(defun set-pprint-dispatch (type-spec function &optional (priority 0)
                                                 (table *print-pprint-dispatch*))
  "Make FUNCTION (a function designator, or NIL to remove the entry) print
   objects of TYPE-SPEC in TABLE at PRIORITY.  Returns NIL."
  (unless (realp priority) (%signal-type-error priority 'real))
  (unless (%ppd-table-p table)
    ;; The initial table is not to be modified; give the current binding a
    ;; table of its own rather than signal.
    (setq table (copy-pprint-dispatch nil))
    (setq *print-pprint-dispatch* table))
  (let ((kept (remove-if (lambda (e) (equal (car e) type-spec)) (cdr table))))
    (rplacd table (if function
                      (cons (list type-spec function priority) kept)
                      kept)))
  nil)

(defun %ppd-lookup (object table)
  "The highest-priority entry of TABLE whose type OBJECT is of, or NIL."
  (let ((best nil))
    (when (%ppd-table-p table)
      (dolist (e (cdr table))
        (when (and (or (null best) (> (caddr e) (caddr best)))
                   (handler-case (typep object (car e)) (t (c) nil)))
          (setq best e))))
    best))

(defun pprint-dispatch (object &optional (table *print-pprint-dispatch*))
  "(values function found-p) for OBJECT in TABLE.  With no entry the
   function prints the object the standard way."
  (let ((e (%ppd-lookup object table)))
    (if e
        (values (let ((f (cadr e))) (if (symbolp f) (symbol-function f) f)) t)
        (values (lambda (stream obj) (let ((*print-pretty* nil)) (write obj :stream stream)))
                nil))))

(defun %ppd-print (obj stream)
  "When *PRINT-PRETTY* is on and the current dispatch table has an entry for
   OBJ, print OBJ through it and return T; else NIL."
  (let ((table *print-pprint-dispatch*))
    (when (and (%ppd-table-p table) (cdr table) *print-pretty*)
      (let ((e (%ppd-lookup obj table)))
        (when e
          (funcall (cadr e) stream obj)
          t)))))

;;; ============================================================
;;; PPRINT-LOGICAL-BLOCK stub
;;; ============================================================
(defun pprint-logical-block (stream-and-opts object-list &rest body-args)
  "Stub: just evaluate body (already handled by rewriter, this is fallback)."
  nil)

;;; ============================================================
;;; DESCRIBE, APROPOS (stubs)
;;; ============================================================
(defun describe (object &optional stream)
  "Default DESCRIBE — dispatches to DESCRIBE-OBJECT.  Per CLHS, DESCRIBE
   is a regular function that calls the DESCRIBE-OBJECT generic.  We
   default the stream to NIL (caller's responsibility to bind a real
   one if they need formatted output)."
  ;; CLHS 21.1.4: NIL means *STANDARD-OUTPUT*, T means *TERMINAL-IO*; and
  ;; DESCRIBE returns no values (upstream DESCRIBE.1-5).
  (describe-object object (cond ((null stream) *standard-output*)
                                ((eq stream t) *terminal-io*)
                                (t stream)))
  (values))
