;;;; install-tarball.lisp — install a Common Lisp library from a .tar.gz.
;;;;
;;;; Pipeline:  read file bytes -> chipz gunzip -> tar-extract -> find the .asd
;;;;            -> parse its :components (recursing into :module) -> topologically
;;;;            order the .lisp files by :depends-on (defaulting to declared order
;;;;            / :serial) -> read+eval each file's forms in order.
;;;;
;;;; This is the OFFLINE install path (no network).  It does NOT implement full
;;;; ASDF; it implements the "read the .asd's :components, load files in order"
;;;; subset that suffices for a flat/modular pure-CL library like alexandria.
;;;;
;;;; Depends on: lib/tar.lisp (tar-extract, tar-bytes-to-string) and chipz
;;;; (chipz:decompress) — the caller must have loaded chipz first.
;;;;
;;;; Public API:
;;;;   (install-tarball path)           -> install the (single) system in PATH.
;;;;   (install-tarball path sysname)   -> install the named system.
;;;;   Returns the system name (string) on success.

;;; --- file slurp -------------------------------------------------------------

(defun %it-slurp-bytes (path)
  "Read all bytes of PATH into a fresh (unsigned-byte 8) vector."
  (let ((s (open path :direction :input :element-type '(unsigned-byte 8))))
    (unwind-protect
         (let* ((len (file-length s))
                (buf (make-array len :element-type '(unsigned-byte 8)))
                (n (read-sequence buf s)))
           (if (= n len) buf (%tar-slice buf 0 n)))
      (close s))))

(defun %it-utf8-at (bytes i n)
  "The character at I of BYTES, N of them, as its code * 8 + the octets it takes.  A malformed
   sequence is its first byte, as a Latin-1 character."
  (let* ((b0 (aref bytes i))
         (k (cond ((< b0 #x80) 0)
                  ((= (logand b0 #xE0) #xC0) 1)
                  ((= (logand b0 #xF0) #xE0) 2)
                  ((= (logand b0 #xF8) #xF0) 3)
                  (t 0)))
         (c (cond ((= k 1) (logand b0 #x1F)) ((= k 2) (logand b0 #x0F)) (t (logand b0 #x07))))
         (ok (and (> k 0) (< (+ i k) n)))
         (m 1))
    (loop
      (when (or (not ok) (> m k)) (return nil))
      (let ((b (aref bytes (+ i m))))
        (if (= (logand b #xC0) #x80)
            (setq c (logior (ash c 6) (logand b #x3F)))
            (setq ok nil)))
      (setq m (+ m 1)))
    (if (and ok (< c #x110000) (not (and (>= c #xD800) (<= c #xDFFF))))
        (+ (* c 8) k 1)
        (+ (* b0 8) 1))))

(defun %it-utf8-bytes-to-string (bytes)
  "BYTES decoded as UTF-8 into a string, LENIENTLY: a malformed sequence yields
   its first byte as a Latin-1 character and decoding resynchronises, so a
   Latin-1 source still loads.  Library sources are UTF-8, and decoding them
   one char per byte turned every non-ASCII literal into mojibake and every
   #\<non-ASCII> into a reader error (quill's own test file could not load).
   Measured first, then made once at its own size, a byte a character where that
   will do: the text is held for as long as the file loads."
  (let ((n (length bytes)) (i 0) (j 0) (narrow (%narrow-strings-p)))
    (loop
      (when (>= i n) (return nil))
      (if (< (aref bytes i) #x80)
          (setq i (+ i 1))
          (let ((c (%it-utf8-at bytes i n)))
            (when (>= c 2048) (setq narrow nil)) ; a code of 256 or more
            (setq i (+ i (logand c 7)))))
      (setq j (+ j 1)))
    (let ((out (if narrow (%make-base-string j) (make-string j))))
      (setq i 0 j 0)
      (loop
        (when (>= i n) (return out))
        (let ((code (aref bytes i)))
          (if (< code #x80)
              (setq i (+ i 1))
              (let ((c (%it-utf8-at bytes i n)))
                (setq code (ash c -3) i (+ i (logand c 7)))))
          (if narrow (%u8-set out j code) (%prim-aset out j code)))
        (setq j (+ j 1))))))

(defun %it-slurp-text (path)
  "Whole contents of PATH as a STRING.  The on-disk twin of the
   TAR-BYTES-TO-STRING call the archive path makes on a tar entry, so the
   directory-backed loader (ASDF:LOAD-SYSTEM) and the archive-backed loader
   (INSTALL-TARBALL) hand IDENTICAL text to %IT-EVAL-SOURCE."
  (%it-utf8-bytes-to-string (%it-slurp-bytes path)))

(defun %it-file-exists-p (path)
  "True when PATH can be opened for input.  OPEN-and-CLOSE rather than
   PROBE-FILE: this is the same syscall the loader is about to make anyway,
   so a file that probes but cannot be read never reaches %IT-EVAL-SOURCE."
  (handler-case
      (let ((s (open path :direction :input :element-type '(unsigned-byte 8))))
        (close s)
        t)
    (t (c) nil)))

;;; --- string helpers ---------------------------------------------------------

(defun %it-suffix-p (str suffix)
  "True if STR ends with SUFFIX."
  (let ((ls (length str)) (lf (length suffix)))
    (and (>= ls lf)
         (string= (subseq str (- ls lf) ls) suffix))))

(defun %it-last-slash (path)
  "Index of the last #\/ in PATH, or NIL.  Manual scan — the compiled
   POSITION with :from-end t wedged on the bare-metal image."
  (let ((i 0) (n (length path)) (last nil))
    (loop
      (when (>= i n) (return last))
      (when (char= (char path i) #\/) (setq last i))
      (setq i (+ i 1)))))

(defun %it-basename (path)
  "Last /-separated component of PATH."
  (let ((slash (%it-last-slash path)))
    (if slash (subseq path (+ slash 1) (length path)) path)))

(defun %it-dirname (path)
  "Directory part of PATH, INCLUDING the trailing \"/\" (\"\" if there is no
   slash).  ASDF's SYSTEM-SOURCE-DIRECTORY of a .asd is exactly this."
  (let ((slash (%it-last-slash path)))
    (if slash (subseq path 0 (+ slash 1)) "")))

;;; --- version arithmetic (UIOP's PARSE-VERSION / VERSION< / VERSION<=) -------
;;;
;;; Two ladder systems refuse to be READ without these: split-sequence and
;;; bordeaux-threads both open with
;;;   #.(unless (or #+asdf3.1 (version<= "3.1" (asdf-version)))
;;;        (error "You need ASDF >= 3.1 …"))
;;; — a READ-TIME call, so the functions must exist before their .asd can be
;;; parsed at all.  Implemented here (compiled) and exposed under their ASDF /
;;; UIOP names by net/asdf-interface.lisp.

(defun %it-parse-version (s)
  "UIOP:PARSE-VERSION — a dotted version STRING to a list of integers.
   A component that is not a run of digits yields NIL for the whole version
   (UIOP treats an unparsable version as \"no version\", and every caller
   here already guards on NIL)."
  (let ((n (length s)) (i 0) (acc nil) (cur 0) (digits 0) (bad nil))
    (loop
      (when (or bad (> i n)) (return nil))
      (if (or (= i n) (char= (char s i) #\.))
          (progn
            (if (= digits 0) (setq bad t) (setq acc (cons cur acc)))
            (setq cur 0) (setq digits 0))
          (let ((d (digit-char-p (char s i))))
            (if (null d)
                (setq bad t)
                (progn (setq cur (+ (* cur 10) d))
                       (setq digits (+ digits 1))))))
      (setq i (+ i 1)))
    (if bad nil (nreverse acc))))

(defun %it-lexicographic< (x y)
  "UIOP:LEXICOGRAPHIC< specialised to integer lists: a strict prefix is LESS."
  (cond ((null y) nil)
        ((null x) t)
        ((< (car x) (car y)) t)
        ((< (car y) (car x)) nil)
        (t (%it-lexicographic< (cdr x) (cdr y)))))

(defun %it-version< (x y)
  "UIOP:VERSION< on version STRINGS.  NIL (unparsable / absent) is never <."
  (let ((px (and x (%it-parse-version x)))
        (py (and y (%it-parse-version y))))
    (and px py (%it-lexicographic< px py))))

(defun %it-version<= (x y)
  "UIOP:VERSION<= on version STRINGS — (not (version< y x)), UIOP's own
   definition, so \"3.1\" <= \"3.3.7\" and \"3.1\" <= \"3.1\" both hold."
  (let ((px (and x (%it-parse-version x)))
        (py (and y (%it-parse-version y))))
    (and px py (not (%it-lexicographic< py px)))))

(defun %it-string-designator (x)
  "Coerce an ASDF name designator to a string, ASDF's way (COERCE-NAME):
   a STRING is taken verbatim, a SYMBOL is DOWNCASED.

   The downcase is load-bearing, not cosmetic.  trivial-features declares
   `(:module src ...)` with a bare symbol, which reads as SRC; without the
   downcase every component resolved to \"SRC/tf-genera.lisp\" and the
   tarball holds \"src/tf-genera.lisp\", so the whole module went
   \"(missing: …)\".  Same rule makes `(defsystem :ieee-floats …)` match the
   caller's \"ieee-floats\" in %IT-FIND-DEFSYSTEM."
  (cond ((stringp x) x)
        ((symbolp x) (string-downcase (symbol-name x)))
        (t (princ-to-string x))))

;;; --- reading forms from an in-memory source string --------------------------

(defun %it-read-asd-forms (source-string &optional path)
  "%IT-READ-FORMS for a SYSTEM DEFINITION, with the reader's lenient
   missing-package mode ON (*READER-MISSING-PACKAGE-LENIENT*, cl-reader.lisp:25).

   A .asd is not ordinary source: it is metadata about a system, and it
   routinely names packages that only a running ASDF provides.  Because
   %IT-READ-FORMS reads the WHOLE file before %IT-FIND-DEFSYSTEM picks a
   form, ONE unreadable qualifier anywhere in the file lost the entire
   system definition.  Measured on the ladder tarballs (probes/asd.lisp):
   md5 / parse-float / documentation-utils / salza2 all begin
   `(asdf:defsystem …)`, and ieee-floats / iterate read fine until their
   TRAILING test-system form says `uiop:symbol-call` — six of 22 systems
   lost to a qualifier in a form we never even use.

   Lenient mode interns the bare name in *PACKAGE*, so `asdf:defsystem'
   reads as DEFSYSTEM — which is exactly what %IT-FIND-DEFSYSTEM matches on
   (by SYMBOL-NAME, already package-blind).  Scoped to the .asd read only:
   library SOURCE keeps strict CLHS behaviour, and so does everything else
   in the image (the flag defaults NIL; the ANSI gate never sees it set).
   Restored escape-safely, like the *PACKAGE* bind above.

   *PACKAGE* IS BOUND TO ASDF-USER when that package exists.  This is what
   real ASDF does — LOAD-ASD reads a system definition with *PACKAGE* bound
   to ASDF-USER, which :USEs CL, ASDF and UIOP — and it is what makes the
   read-time `#.(version<= \"3.1\" (asdf-version))' guard at the head of
   split-sequence.asd and bordeaux-threads.asd resolve to real functions
   instead of unbound symbols in whatever package the CALLER happened to be
   in.  When net/asdf-interface.lisp has not been installed the package does
   not exist and the read happens in the caller's package exactly as before,
   so this is a no-op on images without the ASDF interface."
  (let ((saved *reader-missing-package-lenient*)
        (saved-package *package*)
        (asdf-user (find-package "ASDF-USER")))
    (unwind-protect
         (progn (setq *reader-missing-package-lenient* t)
                (when asdf-user (setq *package* asdf-user))
                (%it-read-asd-forms-evaluating source-string path))
      (setq *reader-missing-package-lenient* saved)
      (setq *package* saved-package))))

(defun %it-asd-form-evaluable-p (form)
  "Whether a top-level .asd form is evaluated as it is read: the forms that set
   up the READING of what follows -- packages, variables, features, helper
   functions and macros -- and nothing that drives ASDF itself.  DEFSYSTEM
   stays data (the caller registers it), and DEFMETHOD / DEFCLASS / operation
   calls are skipped: this facade never runs PERFORM, and global-vars.asd's
   `(defmethod perform ... (eql (find-system :global-vars)))' re-entered
   FIND-SYSTEM for the very system being registered."
  (and (consp form) (symbolp (car form))
       (member (symbol-name (car form))
               '("DEFPACKAGE" "IN-PACKAGE" "DEFVAR" "DEFPARAMETER" "DEFCONSTANT"
                 "EVAL-WHEN" "PROGN" "DEFUN" "DEFMACRO" "PUSHNEW" "PUSH"
                 "SETF" "SETQ" "WHEN" "UNLESS" "LET" "LET*"
                 ;; a helper file beside the .asd, as queues' asdf-header.lisp
                 "LOAD")
               :test #'string=)))

(defun %it-asd-defsystem-expansion (form)
  "FORM, or -- when it calls a macro the .asd defined itself that expands
   into a DEFSYSTEM -- that DEFSYSTEM.  queues.asd says (QUICK-DEFSYSTEM
   :NAME QUEUES ...), a macro from its asdf-header.lisp, and no system was
   found.  Only macros outside COMMON-LISP and ASDF are expanded, at most a
   few levels; an expansion that fails leaves FORM as it was."
  (let ((f form))
    (dotimes (i 4 form)
      (unless (and (consp f) (symbolp (car f)) (car f)
                   (not (member (package-name (symbol-package (car f)))
                                '("COMMON-LISP" "ASDF") :test #'string=))
                   (macro-function (car f)))
        (return form))
      (setq f (handler-case (macroexpand-1 f) (error (c) (return form))))
      (when (and (consp f) (symbolp (car f))
                 (string= (symbol-name (car f)) "DEFSYSTEM"))
        (return f)))))

(defun %it-read-asd-forms-evaluating (source-string &optional path)
  "Read the forms of a .asd the way LOAD does -- READ one, EVALUATE it, read
   the next -- and return them all.  A system definition is a program, not a
   data file: quicklisp.asd DEFVARs ql-info:*version* and then reads
   `#.ql-info:*version*' inside its defsystem, and a common idiom is
   `(defpackage :foo-asd ...) (in-package :foo-asd)' ahead of the defsystem.
   Read all-then-pick saw neither.  Which forms run: %IT-ASD-FORM-EVALUABLE-P.
   They run with the lenient reader flag OFF,
   so a load it triggers reads library source strictly.  A form that errors
   is skipped: one DEFMETHOD on an ASDF class the facade lacks must not cost
   the whole system definition.

   PATH, when known, is bound as *LOAD-PATHNAME* and *LOAD-TRUENAME* for the
   duration, as LOAD would: quicklisp.asd finds its version.txt by merging
   against *LOAD-TRUENAME*."
  (let ((s (make-string-input-stream source-string))
        (eof (list 'eof))
        (acc nil)
        (saved-lp *load-pathname*)
        (saved-lt *load-truename*))
    (when path
      (setq *load-pathname* (pathname path))
      (setq *load-truename* (pathname path)))
    (unwind-protect
         (%it-read-asd-forms-loop s eof acc)
      (setq *load-pathname* saved-lp)
      (setq *load-truename* saved-lt))))

(defun %it-read-asd-forms-loop (s eof acc)
  (loop
    (let ((form (read s nil eof)))
      (when (eq form eof) (return))
      (setq form (%it-asd-defsystem-expansion form))
      (setq acc (cons form acc))
      (when (%it-asd-form-evaluable-p form)
        (let ((lenient *reader-missing-package-lenient*))
          (unwind-protect
               (progn (setq *reader-missing-package-lenient* nil)
                      (handler-case (eval form)
                        (serious-condition (c) nil)))
            (setq *reader-missing-package-lenient* lenient))))))
  (nreverse acc))

(defun %it-read-forms (source-string)
  "Read every top-level form from SOURCE-STRING; return them in a list.
   Persistent string-input stream + READ (the standard loader path).  The
   :start keyword variant of READ-FROM-STRING wedged the bare-metal image;
   a single stream read repeatedly reads cleanly."
  (let ((s (make-string-input-stream source-string))
        (eof (list 'eof))
        (acc nil))
    (loop
      (let ((form (read s nil eof)))
        (when (eq form eof) (return))
        (setq acc (cons form acc))))
    (nreverse acc)))

;;; Count of files truncated by a read error during the current install.
;;; A DEFUN accessor, not a bare read of the global: a defvar initform does not
;;; run in-image (MVM Active Limitation #7), so *IT-READ-ERRORS* can be UNBOUND
;;; on a fresh image and a plain read would fail rather than return 0.  Every
;;; install resets it via %IT-RESET-READ-ERRORS before doing any work.
(defvar *it-read-errors* 0)
(defun %it-read-errors ()
  (handler-case (if (integerp *it-read-errors*) *it-read-errors* 0)
    (t (c) 0)))
(defun %it-reset-read-errors () (setq *it-read-errors* 0))

(defun %it-eval-source (source-string tag)
  "Read+eval every top-level form of SOURCE-STRING with *PACKAGE* and
   *READTABLE* BOUND, per CLHS 24.2 (LOAD): \"load binds *readtable* and
   *package* to the values they held before loading the file\".  A loaded
   file's `(in-package :foo)` must NOT escape to the caller.

   THIS IS A REAL, ESCAPE-SAFE BIND, deliberately hand-rolled:
   `(let ((*package* ...)) ...)` compiles via COMPILE-LET-WITH-SPECIALS,
   which emits save / set / body / restore with NO unwind-protect — a
   throw or an escaping error out of the body SKIPS the restore (probe
   /home/claude/ws-loader/probes/p1.lisp, P4: *package* stays KEYWORD after
   a throw).  Same class of defect as the %WITH-HANDLER-BIND leak fixed in
   279f2cc; same remedy: lexical save + UNWIND-PROTECT + setq restore,
   which is verified escape-safe for throw, ERROR and UNDEFINED-FUNCTION
   (probes p2.lisp P5-P10).

   Before this, install-tarball loaded alexandria, whose last file does
   `(in-package :alexandria-2)`, and returned with *PACKAGE* still
   ALEXANDRIA-2 — so the CALLER's next form read `LF-GCN` as
   ALEXANDRIA-2::LF-GCN and died UNDEFINED-FUNCTION."
  (let ((saved-package *package*)
        (saved-readtable *readtable*))
    (unwind-protect
         ;; A file is a compilation unit, as COMPILE-FILE's on SBCL: a function
         ;; a later form defines is not warned of (%CALL-WITH-COMPILATION-UNIT).
         (%call-with-compilation-unit
          (lambda () (%it-eval-source-1 source-string tag)) nil)
      (setq *package* saved-package)
      (setq *readtable* saved-readtable))))

(defvar *%it-source-file* nil "The file %IT-EVAL-SOURCE-1 is reading (its path in the tarball).")
(defvar *%it-form-index* nil "The top-level form %IT-EVAL-SOURCE-1 is on.")
(defvar *%it-form-offset* nil "Its character offset in the file, or NIL.")

(defun %it-eval-source-1 (source-string tag)
  "The read+eval loop itself (see %it-eval-source for the binding contract).
   INTERLEAVES read and eval one form at a time from a single stream — this
   is essential: a leading `(in-package :foo)` must take effect (it side-
   effects *package* at eval time) BEFORE the file's remaining forms are READ,
   or those symbols intern in the wrong package.  Reading the whole file up
   front (the old path) left symbols split across packages across files.  An
   error in one form is reported but does not abort the whole file."
  (let ((saved-file (and (boundp (quote *%it-source-file*)) *%it-source-file*)))
    (unwind-protect
         (%it-eval-source-2 source-string tag)
      ;; a later REPL DEFUN must not be credited to this file
      (setq *%it-source-file* saved-file))))

(defun %it-situation-p (situations names)
  (dolist (x situations nil)
    (when (and (symbolp x) (member (symbol-name x) names :test #'string=)) (return t))))

(defun %it-compiled-situations (form)
  "FORM, a file's top-level form, as a file that was COMPILED AND LOADED treats it: ASDF does that
to a system, and this loader stands in for it.  An EVAL-WHEN of :COMPILE-TOPLEVEL or :LOAD-TOPLEVEL
without :EXECUTE is then run, where loading the source alone skips it (CLHS 3.2.3.1) -- and Lem's
DEFINE-COMMAND helpers, in one, were never defined.  Looked for in PROGN, as top level goes on there."
  (cond ((not (and (consp form) (symbolp (car form)))) form)
        ((and (string= (symbol-name (car form)) "EVAL-WHEN") (consp (cdr form)) (listp (cadr form))
              (not (%it-situation-p (cadr form) '("EXECUTE" "EVAL")))
              (%it-situation-p (cadr form) '("LOAD-TOPLEVEL" "LOAD" "COMPILE-TOPLEVEL" "COMPILE")))
         (cons (car form) (cons (cons :execute (cadr form)) (mapcar #'%it-compiled-situations (cddr form)))))
        ((or (string= (symbol-name (car form)) "PROGN") (string= (symbol-name (car form)) "EVAL-WHEN"))
         (let ((same t) (new nil))
           (dolist (f (cdr form))
             (let ((g (%it-compiled-situations f))) (unless (eq g f) (setq same nil)) (push g new)))
           (if same form (cons (car form) (nreverse new)))))
        (t form)))

(defun %it-eval-source-2 (source-string tag)
  (let ((s (make-string-input-stream source-string))
        (eof (list 'eof))
        (count 0)
        ;; FASL cache (mvm/fasl.lisp): replay this file's modules, or record them
        (fx (%fasl-open source-string))
        (read-failed nil))
    (loop
      ;; where this form starts, for the JIT's source links (mvm-eval.lisp
      ;; *JIT-SOURCE-LINKS*): its index always, its character offset when read
      ;; from the source text (the FASL cache has no text position)
      (setq *%it-source-file* tag)
      (setq *%it-form-index* count)
      (setq *%it-form-offset* (if fx nil (handler-case (file-position s) (t (c) nil))))
      (let ((form (handler-case (if fx (%fasl-read fx eof) (read s nil eof))
                    (t (c)
                      ;; A READ error ENDS THE FILE (an EVAL error, below, just
                      ;; prints and continues).  That asymmetry is correct — a
                      ;; half-read form leaves the stream at an unknown offset —
                      ;; but it means the rest of the file VANISHES.  Record it
                      ;; so the install cannot then report plain success:
                      ;; 2026-08-30 a bare-metal FP trap made `read' fail on the
                      ;; first float literal in pagetree/src/btree.lisp, silently
                      ;; discarding every definition after line 1040 while
                      ;; install-tarball still printed "done, system=cabstack".
                      ;; The truncation was invisible until something called a
                      ;; missing function much later, and the honest error line
                      ;; here read as noise next to a success report.
                      (setq *it-read-errors* (+ 1 (%it-read-errors)))
                      (write-string-serial "  !! read error in ")
                      (write-string-serial tag) (write-string-serial ": ")
                      (handler-case (write-object c) (t (c2) (write-string-serial "<err>")))
                      ;; WHERE: the form's start and the offset the reader stopped
                      ;; at, and the text there -- a READER-ERROR's own report is
                      ;; often just its type
                      (handler-case
                          (let ((at (file-position s)))
                            (write-string-serial " form ")
                            (write-object count)
                            (write-string-serial " from char ")
                            (write-object *%it-form-offset*)
                            (write-string-serial ", stopped at ")
                            (write-object at)
                            (write-string-serial " near ")
                            (write-object (subseq source-string (max 0 (- at 60))
                                                  (min (length source-string) (+ at 20)))))
                        (t (c3) nil))
                      (write-string-serial "  -- REST OF FILE DISCARDED")
                      (write-char-serial 10)
                      (setq read-failed t)
                      eof))))     ; a read error ends the file
        (when (eq form eof)
          (%fasl-close fx (not read-failed))
          (return count))
        (handler-case
            (progn (setq form (%it-compiled-situations form))
                   (if fx (%fasl-eval fx form) (eval form)) (setq count (+ count 1)))
          (t (c)
            (write-string-serial "  !! form eval error in ")
            (write-string-serial tag) (write-string-serial ": ")
            (handler-case (write-object c) (t (c2) (write-string-serial "<err>")))
            (write-char-serial 10)
            ;; NAME THE FORM, as LOAD's swallow does: a condition TYPE alone
            ;; does not say which of a file's forms failed.
            (handler-case
                (progn
                  (write-string-serial "     in form: ")
                  (write-object (if (consp form)
                                    (list (car form)
                                          (if (consp (cdr form)) (cadr form) '|...|))
                                    form))
                  (write-char-serial 10))
              (t (c2) nil))))))))

;;; --- .asd parsing -----------------------------------------------------------
;;;
;;; A component is one of:
;;;   (:file NAME . plist)            -> a source file NAME.lisp
;;;   (:module NAME :components (...) . plist)
;;;   (:static-file NAME . plist)     -> ignored (data file)
;;; We flatten the tree into an ordered list of (RELATIVE-PATH . DEPENDS-LIST)
;;; where RELATIVE-PATH is the module-prefixed base name (no extension) and
;;; DEPENDS-LIST is the module-local :depends-on names.

(defstruct it-file
  path        ; module-prefixed base name, e.g. "alexandria-1/package"
  name        ; local base name, e.g. "package"
  deps        ; list of local dependency base names
  abs-deps)   ; dependencies inherited from enclosing MODULES' :depends-on,
              ; as keys already resolved in the module's parent scope

;;; MODULES AS DEPENDENCY TARGETS.  A :depends-on may name a sibling MODULE, not
;;; just a file -- quri's (:file "quri" :depends-on ("uri-classes" …)) -- and a
;;; module may carry its own :depends-on, which ASDF applies to everything in it.
;;; Both were ignored: the collector flattened modules to files and the sort only
;;; resolved file names, so quri.lisp loaded BEFORE uri/*.lisp, its DEFPACKAGE
;;; :USE silently dropped the four packages that did not exist yet, and every
;;; (quri:uri "http://…") died calling NIL.  *IT-MODULES* maps a module's key
;;; (its parent's path prefix + its NAME -- the same shape a sibling's dep name
;;; resolves to) to the paths of every file inside it.
(defvar *it-modules* nil)

(defun %it-plist-get (plist key)
  "Fetch KEY from a component plist (the cddr of a component form)."
  (let ((cur plist))
    (loop
      (when (null cur) (return nil))
      (when (eq (car cur) key) (return (cadr cur)))
      (setq cur (cddr cur)))))

(defvar *it-archive-system-dirs* nil
  "(NAME . DIRECTORY) for each system an archive installed from memory defined:
   the archive-relative directory of its .asd (\"quri/\"), the source directory
   ASDF:SYSTEM-RELATIVE-PATHNAME answers when there is no .asd on disk.")

(defvar *it-masked-features* nil
  "Feature names (lower case, as %IT-STRING-DESIGNATOR gives them) that a component's
   :IF-FEATURE sees as ABSENT, though they are on *FEATURES*.  ASDF:LOAD-SYSTEM sets it
   for one system's own files from ASDF::*SYSTEM-FEATURE-MASKS*: modus advertises
   :GENERA, and a library whose Genera branch cannot work here must not take it.")

(defun %it-feature-name-p (x)
  "True when the feature-expression atom X is currently on *FEATURES*, and not masked
   (*IT-MASKED-FEATURES*).  Compared by NAME, not identity: an .asd read in CL-USER
   interns `:sbcl' as a keyword, and Modus's *FEATURES* holds keywords too, but
   a designator may also arrive as an ordinary symbol."
  (let ((want (%it-string-designator x)) (found nil))
    (when (member want *it-masked-features* :test #'string=)
      (return-from %it-feature-name-p nil))
    (dolist (f *features*)
      (when (and (not found)
                 (symbolp f)
                 (string= (%it-string-designator f) want))
        (setq found t)))
    found))

(defun %it-feature-true-p (expr)
  "Evaluate an ASDF :IF-FEATURE feature expression against *FEATURES*.
   Grammar (ASDF 3 / CLHS 24.1.2.1 shape): an atom is a feature name, and
   (:AND e*) / (:OR e*) / (:NOT e) combine.  NIL means \"no :if-feature\"
   -> always true (the caller passes the plist value, absent = NIL)."
  (cond
    ((null expr) t)
    ((consp expr)
     (let ((op (car expr)) (args (cdr expr)))
       (cond
         ((and (symbolp op) (string= (%it-string-designator op) "and"))
          (let ((r t))
            (dolist (a args) (unless (%it-feature-true-p a) (setq r nil)))
            r))
         ((and (symbolp op) (string= (%it-string-designator op) "or"))
          (let ((r nil))
            (dolist (a args) (when (%it-feature-true-p a) (setq r t)))
            r))
         ((and (symbolp op) (string= (%it-string-designator op) "not"))
          (not (%it-feature-true-p (car args))))
         ;; Unknown operator: be conservative and INCLUDE the component.
         (t t))))
    (t (%it-feature-name-p expr))))

(defun %it-dir-prefix (s)
  "Normalise a component :PATHNAME designator to a directory prefix ending
   in exactly one \"/\" (\"\" for an empty/NIL designator)."
  (cond
    ((null s) "")
    (t (let ((str (%it-string-designator s)))
         (cond ((= (length str) 0) "")
               ((char= (char str (- (length str) 1)) #\/) str)
               (t (concatenate 'string str "/")))))))

(defun %it-strip-dot-dirs (dir)
  "DIR without its leading \"./\" segments: ASDF reads a module named (or
   :PATHNAME'd) \".\" as the directory it is in, so warp-media's
   `(:module \".\" ...)' is the system's own directory.  Kept as \"./\" the
   files resolved to \"warp-media/./package.lisp\", which is not a tarball
   entry, and the whole system installed as \"(missing: ...)\"."
  (loop (if (and (>= (length dir) 2) (char= (char dir 0) #\.) (char= (char dir 1) #\/))
            (setq dir (subseq dir 2))
            (return dir))))

(defun %it-collect-components (components prefix acc)
  "Recurse over a :components list, appending it-file structs to ACC (a
   reversed accumulator list) in declared order.  PREFIX is the current
   module path prefix (\"\" at top level).

   Honours two ASDF component options that the ladder's real (install-
   tarball) path cannot be measured without:

     :IF-FEATURE  — ASDF omits the component entirely when the feature
                    expression is false.  Without this we unconditionally
                    loaded every per-implementation file: bordeaux-threads
                    apiv1 alone has 16 mutually exclusive impl-* files
                    (impl-clisp, impl-allegro, …) and trivial-features has
                    12 tf-* files.  Loading them all is not \"a stricter
                    test\", it is loading code for a different Lisp.

     :PATHNAME    — the directory a module (or the system) actually lives
                    in, which is NOT always the module NAME: bordeaux-
                    threads' module \"api-v1\" has :pathname \"apiv1/\",
                    and named-readtables' whole system has :pathname
                    \"src\".  Without it every component resolved to a
                    path that is not in the tarball and the install
                    reported \"(missing: …)\" for all of them."
  (dolist (comp components)
    (when (and (consp comp)
               (%it-feature-true-p (%it-plist-get (cddr comp) :if-feature)))
      (let* ((kind (car comp))
             (name (%it-string-designator (cadr comp)))
             (plist (cddr comp)))
        (cond
          ((eq kind :file)
           (let ((deps (mapcar #'%it-string-designator
                               (%it-plist-get plist :depends-on))))
             (setq acc
                   (cons (make-it-file
                          :path (if (> (length prefix) 0)
                                    (concatenate 'string prefix name)
                                    name)
                          :name name
                          :deps deps)
                         acc))))
          ((eq kind :module)
           (let* ((sub (%it-plist-get plist :components))
                  (pn (%it-plist-get plist :pathname))
                  (dir (%it-strip-dot-dirs
                        (if pn (%it-dir-prefix pn)
                            (concatenate 'string name "/"))))
                  (new-prefix (concatenate 'string prefix dir))
                  (before (length acc)))
             (setq acc (%it-collect-components sub new-prefix acc))
             ;; The files this module contributed are the first (length acc) -
             ;; BEFORE entries of the reversed accumulator.
             (let ((mine nil) (cur acc) (k (- (length acc) before))
                   (mdeps (mapcar (lambda (d) (concatenate 'string prefix
                                                           (%it-string-designator d)))
                                  (%it-plist-get plist :depends-on))))
               (loop (when (<= k 0) (return nil))
                 (setq mine (cons (car cur) mine))
                 (when mdeps
                   (setf (it-file-abs-deps (car cur))
                         (append mdeps (it-file-abs-deps (car cur)))))
                 (setq cur (cdr cur))
                 (setq k (- k 1)))
               (setq *it-modules*
                     (cons (cons (concatenate 'string prefix name)
                                 (mapcar #'it-file-path mine))
                           *it-modules*)))))
          ;; :static-file and anything else: ignore.
          (t nil)))))
  acc)

(defun %it-find-defsystem (asd-forms sysname &optional strict)
  "From the forms of an .asd, return the (defsystem ...) form for SYSNAME,
   or the FIRST defsystem if SYSNAME is NIL or names none of them -- unless
   STRICT, when a SYSNAME the file does not define is NIL.  ASDF:FIND-SYSTEM
   asks strictly: \"spool/nonsense\" is not spool.asd's first system."
  (let ((first-ds nil))
    (dolist (form asd-forms)
      (when (and (consp form)
                 (symbolp (car form))
                 (string= (symbol-name (car form)) "DEFSYSTEM"))
        (let ((this-name (%it-string-designator (cadr form))))
          (when (null first-ds) (setq first-ds form))
          (when (and sysname (string= this-name sysname))
            (return-from %it-find-defsystem form)))))
    (if (and strict sysname) nil first-ds)))

;;; --- topological sort by module-local deps ----------------------------------
;;;
;;; A file's :depends-on names are LOCAL to the file's own module.  Two modules
;;; can each declare a file with the same local name (alexandria has
;;; alexandria-1/package AND alexandria-2/package), so dedup / dependency
;;; resolution MUST key on the full PATH, and a dep name must resolve to a file
;;; in the SAME module (same path prefix), not the first same-named file found.

(defun %it-module-prefix (path)
  "The module-directory prefix of PATH (everything up to and incl. the last
   \"/\"), or \"\" for a top-level file."
  (let ((slash (%it-last-slash path)))
    (if slash (subseq path 0 (+ slash 1)) "")))

(defun %it-dep-targets (files key)
  "The files a dependency KEY (already prefixed) names: the file at that path,
   else every file of the module with that key, else nothing."
  (let ((f (%it-file-by-dep files "" key)))
    (if f
        (list f)
        (let ((m (assoc key *it-modules* :test #'string=)) (acc nil))
          (dolist (p (cdr m) (nreverse acc))
            (let ((mf (%it-file-by-dep files "" p)))
              (when mf (setq acc (cons mf acc)))))))))

(defun %it-file-by-dep (files prefix name)
  "Resolve dependency NAME (module-local) to the it-file at PREFIX+NAME."
  (let ((want (concatenate 'string prefix name))
        (cur files) (found nil))
    (loop
      (when (or found (null cur)) (return found))
      (when (string= (it-file-path (car cur)) want) (setq found (car cur)))
      (setq cur (cdr cur)))))

(defvar *it-emitted* nil)
(defvar *it-emitted-paths* nil)
(defvar *it-visiting* nil)

(defun %it-toposort (files)
  "Return FILES ordered so every file follows its :depends-on files.  Declared
   order is preserved among independent files (stable).  Missing deps are
   ignored; a dependency cycle degrades gracefully to declared order.  Recursive
   post-order DFS keyed on PATH.  The accumulators are specials reset with SETQ
   (defvar init-thunks don't run at boot in Modus, and dynamic LET-rebinding of
   a special is avoided — this fn is not re-entrant, which is fine here)."
  (setq *it-emitted* nil)
  (setq *it-emitted-paths* nil)
  (setq *it-visiting* nil)
  (dolist (root files)
    (%it-visit root files))
  (nreverse *it-emitted*))

(defun %it-visit (f files)
  "Post-order DFS visit of file F, emitting its deps first."
  (let ((path (it-file-path f)))
    (unless (or (member path *it-emitted-paths* :test #'string=)
                (member path *it-visiting* :test #'string=))
      (setq *it-visiting* (cons path *it-visiting*))
      (let ((prefix (%it-module-prefix path)))
        (dolist (dname (it-file-deps f))
          (dolist (df (%it-dep-targets files (concatenate 'string prefix dname)))
            (%it-visit df files)))
        (dolist (key (it-file-abs-deps f))
          (dolist (df (%it-dep-targets files key))
            (%it-visit df files))))
      (setq *it-visiting* (%it-remove-str path *it-visiting*))
      (setq *it-emitted* (cons f *it-emitted*))
      (setq *it-emitted-paths* (cons path *it-emitted-paths*)))))

(defun %it-ordered-paths (ds)
  "The component load order of DEFSYSTEM form DS: a list of module-prefixed
   base names, no \".lisp\" extension, dependency-ordered.

   Extracted so the ARCHIVE loader (INSTALL-TARBALL) and the DIRECTORY loader
   (ASDF:LOAD-SYSTEM, net/asdf-interface.lisp) walk components through exactly
   ONE implementation.  A second component walker is precisely the \"second
   system loader in the image\" this work exists to avoid."
  (setq *it-modules* nil)
  (let* ((comps (%it-plist-get (cddr ds) :components))
         (files (nreverse (%it-collect-components comps "" nil)))
         (acc nil))
    (dolist (f (%it-toposort files))
      (setq acc (cons (it-file-path f) acc)))
    (nreverse acc)))

(defun %it-remove-str (s list)
  "Remove the first occurrence of string S from LIST (string= compare)."
  (let ((acc nil) (cur list) (removed nil))
    (loop
      (when (null cur) (return (nreverse acc)))
      (if (and (not removed) (string= (car cur) s))
          (setq removed t)
          (setq acc (cons (car cur) acc)))
      (setq cur (cdr cur)))))

;;; --- driver -----------------------------------------------------------------

;;; Called as (funcall hook NAME DEFSYSTEM-FORM SOURCE-FILE) after a system's
;;; components have been loaded.  NIL = nobody is keeping a registry, which is
;;; the state of every image that does not install net/asdf-interface.lisp.
;;; MVM Active Limitation 7: this defvar's init-thunk does NOT run at boot, so
;;; the quiescent value is NIL — which is the value we want — and the ASDF
;;; interface SETQs it explicitly when it installs.
(defvar *it-register-hook* nil)
(defvar *it-define-hook* nil
  "NIL, or a function of (NAME DEFSYSTEM-FORM): define a system an archive's .asd
   defines, not loaded, before its files load -- as ASDF has every system of a
   .asd defined first.  str asks (ASDF:FIND-SYSTEM \"str\") while it loads.")

(defvar *it-quiet* nil
  "T: say nothing of an install that goes well.  On a bare machine what is said goes to its text
   screen, which each line scrolls: a third of the time of installing a library on a running desk.")
(defun %it-progress (&rest parts)
  "PARTS, strings and numbers, as a line of the console's, unless *IT-QUIET*."
  (unless *it-quiet*
    (dolist (p parts) (if (integerp p) (print-dec p) (write-string-serial p)))
    (write-char-serial 10)))

(defun install-tarball-from-bytes (gz &optional sysname)
  "Install a Common Lisp system from an in-memory .tar.gz byte vector GZ
   (an (unsigned-byte 8) vector — e.g. the body returned by HTTP-FETCH).
   Same pipeline as INSTALL-TARBALL but with no file read, so it works on
   bare metal where the fetched archive lives only in RAM.  If SYSNAME is
   given, install that system; otherwise install the first defsystem found.
   Returns the installed system name (string)."
  (%it-progress "install-tarball-from-bytes: " (length gz) " bytes")
  (%it-install-from-gz-bytes gz sysname))

(defun install-tarball (path &optional sysname)
  "Install a Common Lisp system from the .tar.gz at PATH.  If SYSNAME is given,
   install that system; otherwise install the first defsystem found in the
   first .asd.  Returns the installed system name (string)."
  (%it-progress "install-tarball: " path)
  (%it-install-from-gz-bytes (%it-slurp-bytes path) sysname))

(defun install-from-entries (entries systems)
  "Install SYSTEMS, a list of names, from an archive already taken apart:
   ENTRIES is a list of (PATH . OCTETS), where a function in place of the octets
   is called for them each time they are read -- so a machine short of memory
   holds one file at a time (a pea's source layer: lib/pea.lisp).  A system the
   archive's own .asd files define and one of SYSTEMS depends on is installed
   before it; each is installed once.  Returns the names installed, in order."
  (%it-installing
   (lambda ()
     ;; before the first .asd is read: one may read a file of its own (str's long description,
     ;; #.(uiop:read-file-string ... "README.md"))
     (setq modus.runtime::*%memory-files* (%it-memory-files entries))
     (let* ((asds (list nil)) (order (%it-own-order entries systems asds)))
       (dolist (s order order)
         (setq *it-masked-features* nil)   ; the last system's
         (%it-install-entries entries s asds))))))

(defun %it-install-from-gz-bytes (gz sysname)
  "Install SYSNAME from the archive GZ (%IT-INSTALLING)."
  (%it-installing (lambda () (%it-install-from-gz-bytes-1 gz sysname))))

(defun %it-installing (thunk)
  "Call THUNK, which installs, with *PACKAGE* / *READTABLE* bound around the WHOLE
   install (outer belt to %it-eval-source's per-file braces).  ASDF's
   LOAD-SYSTEM does not change its caller's *PACKAGE* either, and the .asd
   itself is READ here — so a .asd that switches packages, or an abort
   between two component files, must not leak out.  Escape-safe by
   construction (lexical save + unwind-protect + setq), NOT (let ((*package*
   ...))) — see %it-eval-source's docstring for why that is not enough."
  (%it-reset-read-errors)   ; per-install; the final report reads this
  ;; The boot-time surfaces (Genera / SB-* / ASDF interface) are installed on
  ;; first use, and an install is about to read an .asd that asks for
  ;; ASDF-USER.  Install them HERE, outside any READ: triggered from inside
  ;; the .asd read -- lenient reader mode on, this file's load state bound --
  ;; the ASDF interface died mid-install with %THROW-IN-FLIGHT.  A no-op when
  ;; nothing is deferred (and in every image but the CLI).
  (%force-deferred-installs)
  ;; Gray streams are installed on first use (net/sb-gray-shim.lisp), as
  ;; ASDF:LOAD-SYSTEM does -- a bare image installs through HERE, not ASDF,
  ;; so without this seal's TLS-STREAM got anonymous superclasses and every
  ;; READ-BYTE / WRITE-SEQUENCE on it was "not a stream".  Looked up at RUN
  ;; time: this file is baked, and the installer is published into CL-USER's
  ;; symbol cell at boot -- a quoted (fboundp '...) here never saw it.
  (let ((s (find-symbol "%ENSURE-GRAY-STREAMS" "COMMON-LISP-USER")))
    (when (and s (fboundp s)) (funcall s)))
  (let ((saved-package *package*)
        (saved-readtable *readtable*)
        (saved-memory-files modus.runtime::*%memory-files*)
        (saved-masks *it-masked-features*))
    (unwind-protect
         (funcall thunk)
      (setq *it-masked-features* saved-masks)
      (setq modus.runtime::*%memory-files* saved-memory-files)
      (setq *package* saved-package)
      (setq *readtable* saved-readtable))))

(defun %it-memory-files (entries)
  "A *%MEMORY-FILES* function over ENTRIES ((name . octets) ...): a namestring
   that is an entry's name, or ends in /name, answers its text."
  (lambda (name)
    ;; a bare file name is beside the file being loaded
    (unless (find #\/ name)
      (let* ((lp (and *load-pathname* (ignore-errors (namestring *load-pathname*))))
             (slash (and lp (position #\/ lp :from-end t))))
        (when slash (setq name (concatenate 'string (subseq lp 0 (1+ slash)) name)))))
    (let ((n (length name)))
      (dolist (e entries nil)
        (let* ((en (car e)) (k (length en)))
          (when (and (<= k n) (string= en name :start2 (- n k))
                     (or (= k n) (char= (char name (- n k 1)) #\/)))
            (return (%it-utf8-bytes-to-string (%it-entry-octets e)))))))))

(defun %it-entry-octets (e)
  "The octets of the archive entry E, (NAME . OCTETS) or (NAME . FUNCTION)."
  (if (functionp (cdr e)) (funcall (cdr e)) (cdr e)))

(defun %it-install-from-gz-bytes-1 (gz sysname)
  "Core installer: GZ is a .tar.gz (or plain .tar) byte vector already in
   memory.  gunzip -> untar -> parse .asd -> load files in order."
  ;; 1. gunzip
  (let* ((gzp (and (>= (length gz) 2) (= (aref gz 0) 31) (= (aref gz 1) 139)))
         (tarbytes (if gzp
                       (chipz:decompress nil 'chipz:gzip gz)
                       gz)))              ; allow a plain .tar too
    (%it-progress "  gunzipped to " (length tarbytes) " bytes")
    ;; 2. untar
    (%it-install-entries (tar-extract tarbytes) sysname (list nil))))

(defun %it-asd-entry (entries sysname &optional strict)
  "The entry of the .asd that defines SYSNAME, else -- unless STRICT -- the first
   .asd.  A slash names a SECONDARY system, which ASDF finds in its PRIMARY's
   .asd: glass/fb is in glass.asd.  Matched by its full name instead, it matched
   nothing, and the first .asd in the archive won -- for glass,
   mcclim-glass.asd, whose first system is the McCLIM backend, so installing
   glass/fb loaded src/backend/wm.lisp."
  (let ((first-asd nil)
        (want (and sysname
                   (concatenate 'string
                                (let ((slash (position #\/ sysname)))
                                  (if slash (subseq sysname 0 slash) sysname))
                                ".asd"))))
    (dolist (e entries (if strict nil first-asd))
      (let ((base (%it-basename (car e))))
        (when (%it-suffix-p base ".asd")
          (when (null first-asd) (setq first-asd e))
          (when (and want (string= base want)) (return e)))))))

(defun %it-asd-entry-forms (e asds)
  "The forms of the .asd entry E, read once: ASDS is a list whose cdr keeps them."
  (cdr (or (assoc (car e) (cdr asds) :test #'string=)
           ;; read with *LOAD-PATHNAME* naming the .asd, as LOAD would
           (let ((new (cons (car e)
                            (%it-read-asd-forms (%it-utf8-bytes-to-string (%it-entry-octets e))
                                                (car e)))))
             (setf (cdr asds) (cons new (cdr asds)))
             new))))

(defun %it-dependency-name (dep)
  "The system name in DEP, an element of a system's :DEPENDS-ON, or NIL when a
   (:FEATURE EXPR DEP) does not hold here."
  (cond ((atom dep) (%it-string-designator dep))
        ((eq (car dep) :version) (%it-string-designator (cadr dep)))
        ((eq (car dep) :feature)
         (and (%it-feature-true-p (cadr dep)) (%it-dependency-name (caddr dep))))
        (t nil)))

(defvar *it-present* nil
  "Names of systems that are loaded already, which INSTALL-FROM-ENTRIES leaves alone, as
   ASDF:LOAD-SYSTEM does: those a pea's dependencies brought from the same repository.")

(defun %it-own-order (entries systems asds)
  "SYSTEMS and every system ENTRIES' own .asd files define that they depend on,
   dependencies first, each once.  What the archive does not define is left out:
   it is another archive's; so is what is loaded already (*IT-PRESENT*)."
  (let ((seen (append *it-present* nil)) (order nil))
    (labels ((visit (name asked)
               (unless (member name seen :test #'string=)
                 (let* ((e (%it-asd-entry entries name t))
                        (ds (and e (%it-find-defsystem (%it-asd-entry-forms e asds) name t))))
                   (when (or ds asked)
                     (setq seen (cons name seen))
                     (dolist (d (and ds (%it-plist-get (cddr ds) :depends-on)))
                       (let ((n (%it-dependency-name d)))
                         (when n (visit n nil))))
                     (setq order (cons name order)))))))
      (dolist (s systems) (visit (%it-string-designator s) t)))
    (nreverse order)))

(defun %it-install-entries (entries sysname asds)
  "Load SYSNAME's files, in order, from ENTRIES.  ASDS: %IT-ASD-ENTRY-FORMS."
  (setq modus.runtime::*%memory-files* (%it-memory-files entries))
  (%it-progress "  extracted " (length entries) " files")
  ;; 3. locate the .asd (prefer one matching SYSNAME)
  (let ((asd-entry (%it-asd-entry entries sysname)))
    (when (null asd-entry)
      (error "install-tarball: no .asd file found in archive"))
    (%it-progress "  using asd: " (car asd-entry))
    ;; The .asd lives in a directory; source files are relative to that dir.
    (let* ((asd-path (car asd-entry))
           (asd-dir (let ((slash (%it-last-slash asd-path)))
                      (if slash (subseq asd-path 0 (+ slash 1)) "")))
           (asd-forms (%it-asd-entry-forms asd-entry asds))
           (ds (%it-find-defsystem asd-forms sysname)))
      (when (null ds)
        (error "install-tarball: no defsystem found in asd"))
      ;; the system's feature masks, as ASDF:LOAD-SYSTEM applies them, before its
      ;; components' :IF-FEATUREs are read (usocket must not take its Genera backend)
      (let ((masks (find-symbol "*SYSTEM-FEATURE-MASKS*" "ASDF")))
        (setq *it-masked-features*
              (and masks (boundp masks)
                   (cdr (assoc (%it-string-designator (cadr ds)) (symbol-value masks)
                               :test #'string-equal)))))
      (let* ((this-sysname (%it-string-designator (cadr ds)))
             ;; System-level :PATHNAME — the subdirectory the components
             ;; live in relative to the .asd.  named-readtables declares
             ;; :pathname "src"; without honouring it every component
             ;; resolved to <asd-dir>/package.lisp, which is not in the
             ;; tarball, and the whole system loaded as 6 "(missing: …)".
             (sys-dir (concatenate 'string asd-dir
                                   (%it-dir-prefix
                                    (%it-plist-get (cddr ds) :pathname))))
             (ordered (%it-ordered-paths ds)))
        (%it-progress "  system: " this-sysname)
        (%it-progress "  load order:")
        ;; Before any file loads: every system this .asd defines answers
        ;; ASDF:SYSTEM-RELATIVE-PATHNAME with the archive's directory (quri's
        ;; etld.lisp reads its data file so at READ time, lem's version.lisp
        ;; asks for :LEM), which *%MEMORY-FILES* then serves.
        (dolist (f asd-forms)
          (when (and (consp f) (symbolp (car f)) (consp (cdr f))
                     (string= (symbol-name (car f)) "DEFSYSTEM"))
            (let ((n (ignore-errors (%it-string-designator (cadr f)))))
              (when (and n *it-define-hook*)
                (handler-case (funcall *it-define-hook* n f) (error (c) nil)))
              (when n
                (setq *it-archive-system-dirs*
                      (cons (cons n asd-dir)
                            (remove n *it-archive-system-dirs*
                                    :key #'car :test #'string-equal)))))))
        ;; 4. load each file's source, in order
        (dolist (p ordered)
          (let* ((rel (concatenate 'string sys-dir p ".lisp"))
                 (ent (assoc rel entries :test #'string=)))
            (cond
              ((null ent)
               (write-string-serial "    (missing: ")
               (write-string-serial rel) (write-string-serial ")") (write-char-serial 10))
              (t
               (%it-progress "    " rel)
               ;; REL, the file's path in the archive ("cl-nostr/src/relay.lisp"):
               ;; it names the file in read-error reports and the JIT's source
               ;; links (*%IT-SOURCE-FILE*), where P ("src/relay") is ambiguous
               ;; the load pathnames name the file, as LOAD's would: a #. that
               ;; reads a file beside it (cl-mustache's version file) finds it
               (let ((saved-lp *load-pathname*) (saved-lt *load-truename*))
                 (unwind-protect
                      (progn (setq *load-pathname* (pathname rel)
                                   *load-truename* (pathname rel))
                             (%it-eval-source (%it-utf8-bytes-to-string (%it-entry-octets ent)) rel))
                   (setq *load-pathname* saved-lp
                         *load-truename* saved-lt)))))))
        ;; 5. announce the system to whoever is keeping the registry.
        ;;    ASDF's LOAD-SYSTEM leaves the system REGISTERED and marked
        ;;    loaded, and mgl-pax's autoload stubs call ASDF:LOAD-SYSTEM
        ;;    expecting exactly that.  The hook keeps the registry itself
        ;;    in net/asdf-interface.lisp (whose symbols live in a package
        ;;    this file cannot name at build time) while the fact "this
        ;;    system is now loaded" originates HERE, where it is true.
        ;;    SOURCE-FILE is NIL: an archive install has no on-disk .asd.
        (when *it-register-hook*
          (handler-case (funcall *it-register-hook* this-sysname ds nil)
            (t (c) nil)))
        ;; Report TRUNCATION, loudly, instead of a bare "done".  An install
        ;; that lost whole files is not a success, and saying so here is the
        ;; difference between a one-line diagnosis and a multi-hour hunt.
        (if (zerop (%it-read-errors))
            (progn
              (%it-progress "install-tarball: done, system=" this-sysname))
            (progn
              (write-string-serial
               "install-tarball: INCOMPLETE -- files were TRUNCATED by read errors: ")
              (print-dec (%it-read-errors))
              (write-char-serial 10)
              (write-string-serial
               "  the system is only PARTIALLY loaded; later UNDEFINED-FUNCTION")
              (write-char-serial 10)
              (write-string-serial
               "  errors are a CONSEQUENCE of this, not an independent bug.  system=")
              (write-string-serial this-sysname) (write-char-serial 10)))
        this-sysname))))
