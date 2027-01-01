;;;; build-compiler-module.lisp -- MODUS_COMPILER=module: an image that leaves the
;;;; compiler out of itself and loads it, as a pea, the first time something has to
;;;; be compiled.
;;;;
;;;; Loaded by build-cli-common.lisp only when the flag is set; never part of an
;;;; image, and without the flag every image is what it was.  MODUS_NO_COMPILER
;;;; (build-no-compiler.lisp) is for an image that never compiles; this one keeps
;;;; the evaluator, the bytecode interpreter, the fasl loader and the native
;;;; translator, so it installs peas as any other, and only mvm/compiler.lisp is
;;;; divided:
;;;;
;;;;   the BASE keeps what the rest of the image reaches with the compiler's entry
;;;;   points (*CM-ENTRIES*) cut, and a stand-in for each entry point;
;;;;   the MODULE is every other definition, written to MODUS_COMPILER_MODULE_OUT
;;;;   (a file of source, in the file's order) for a hosted image to compile.
;;;;
;;;; %NEED-COMPILER, called where the evaluator is about to compile, runs
;;;; *COMPILER-LOADER*: whoever starts the image says where the module is.
;;;;
;;;; References are found TEXTUALLY, as in build-no-compiler.lisp: that errs
;;;; toward a bigger base, never a missing function.

(in-package :cl-user)

(defparameter *cm-entries*
  '("MVM-COMPILE-TOPLEVEL" "REGISTER-MVM-BOOTSTRAP-MACROS" "%RT-IR-PASSES"
    "%RT-IR-PASSES-WANTED-P" "EMIT-BYTECODE-FOR-IR" "FUSE-GC-CHECKS"
    "COMPUTE-LABEL-POSITIONS" "IR-INSTRUCTION-SIZE")
  "What the evaluator calls to compile.  In the module; the base has stand-ins.")

(defparameter *cm-ensured-at*
  '(("(defun %mvm-eval-forms-2 (forms)" "(setq %fslot (and *fasl-slot*")
    ("(defun %mvm-eval-compile-tuple (forms)" "(let ((*functions* (make-hash-table"))
  "Where the evaluator is about to compile: (FUNCTION FORM), the module is loaded before
   FORM of it.  Past where it runs a module of a fasl or a pea, which needs no compiler
   and is how this one arrives; before it binds the compiler's variables.")

(defun %cm-defs (text)
  "((HEAD NAME START . END) ...) of TEXT's top-level forms."
  (mapcar (lambda (sp)
            (multiple-value-bind (head name) (%nc-head-and-name (subseq text (car sp) (cdr sp)))
              (list* head name sp)))
          (%nc-form-spans text)))

(defun %cm-ensure (text)
  "TEXT (mvm-eval.lisp) with %NEED-COMPILER called at each of *CM-ENSURED-AT*."
  (dolist (x *cm-ensured-at* text)
    (let* ((f (or (search (first x) text) (error "MODUS_COMPILER=module: no ~A in the evaluator" (first x))))
           (p (search (second x) text :start2 f)) (end (search (format nil "~%(def") text :start2 (1+ f))))
      (unless (and p (< p end)) (error "MODUS_COMPILER=module: no ~A in ~A" (second x) (first x)))
      (setq text (concatenate 'string (subseq text 0 p) (format nil "(%need-compiler)~%  ") (subseq text p))))))

(defun %cm-stand-ins (entries)
  "Source of the loader and of a stand-in for each of ENTRIES.  *COMPILER-LOADER* is
   a function, or a list of one and its arguments."
  (with-output-to-string (o)
    (format o "
(defvar *compiler-loader* nil)
(defvar *compiler-here* nil)
(defvar *compiler-waiting* nil)
(defun %call-with-eval-lock (fn)
  \"FN called as the one thread that compiles (mvm-eval.lisp, THE EVAL LOCK, which is recursive).\"
  (let ((depth (%eval-lock-acquire)))
    (unwind-protect (funcall fn)
      (when (and (> depth 0) (eql (mem-ref #x10000EB8 :u32) (%eval-lock-me))
                 (>= (mem-ref #x10000EC0 :u32) depth))
        (%eval-lock-release)))))
(defun %need-compiler ()
  (unless (eq *compiler-here* t) (%call-with-eval-lock (function %load-compiler)))
  t)
(defun %load-compiler ()
  ;; (another thread may have loaded it while this one waited for the lock)
  (unless (eq *compiler-here* t)
    (cond ((eq *compiler-here* :loading)
           (error \"the compiler was asked for while its module was being loaded\"))
          ((null *compiler-loader*)
           (error \"this image has no compiler, and nothing says where its module is (MODUS.MVM::*COMPILER-LOADER*)\"))
          ;; a hosted thread has a heap of its own, and nothing in it may become the image's
          ((modus-int::%own-region-object-p (list nil))
           (error \"the compiler is not loaded yet, and only the main thread can load it: call (MODUS.MVM::%NEED-COMPILER) there first\"))
          (t (setq *compiler-here* :loading)
             ;; What asked may be a form of a file whose compiled form is being recorded, read with
             ;; its own readtable: all of that is put aside, as for a surface installed on demand
             ;; (build-cli-common.lisp, %RUN-DEFERRED-INSTALLS).  Nor does asking for a package the
             ;; image has as source install it now.
             (let ((installing *%deferred-installing*) (slot *fasl-slot*) (effects *fasl-effects*)
                   (only *fasl-compile-only*) (suspended *fasl-suspended*) (surface *fasl-surface-cache*)
                   (taint *fasl-taint*) (package *package*) (table *readtable*)
                   (lenient *reader-missing-package-lenient*)
                   (undefined *%deferred-undefined*) (unit *%unit-defined*))
               (unwind-protect
                    (progn
                      (setq *%deferred-installing* t *fasl-slot* nil *fasl-effects* nil *fasl-compile-only* nil
                            *fasl-suspended* :supplied *fasl-surface-cache* nil
                            *package* (find-package \"COMMON-LISP-USER\") *reader-missing-package-lenient* nil
                            *%deferred-undefined* nil *%unit-defined* nil)
                      (when *standard-readtable* (setq *readtable* *standard-readtable*))
                      (if (consp *compiler-loader*)
                          (apply (car *compiler-loader*) (cdr *compiler-loader*))
                          (funcall *compiler-loader*)))
                 (setq *%deferred-installing* installing *fasl-slot* slot *fasl-effects* effects
                       *fasl-compile-only* only *fasl-suspended* suspended *fasl-surface-cache* surface
                       *fasl-taint* taint *package* package *readtable* table
                       *reader-missing-package-lenient* lenient
                       *%deferred-undefined* undefined *%unit-defined* unit)
                 (when (eq *compiler-here* :loading) (setq *compiler-here* nil))))
             (unless (eq *compiler-here* t)
               (error \"the compiler's module did not load\"))
             (let ((l (reverse *compiler-waiting*)))
               (setq *compiler-waiting* nil)
               (dolist (f l) (funcall f))))))
  t)
(in-package :modus.runtime)
(defun %compiler-ready-p () (eq modus.mvm::*compiler-here* t))
;; A package made from here on is one a library made, as the compiler would say: its SCL::MAKE-HASH-TABLE
;; is not CL's (cl-packages.lisp %MARK-RUNTIME-BORN-PKG).
(defun %eval-before-compile () (setq modus.mvm::*mvm-eval-runtime-p* t))
(defun %compiler-loading-p () (eq modus.mvm::*compiler-here* :loading))
(defun %tw-wanted-p () (not (%compiler-ready-p)))
(defun %require-compiler () (modus.mvm::%need-compiler))
(defun %with-compiler (fn)
  (modus.mvm::%call-with-eval-lock (lambda () (modus.mvm::%need-compiler) (funcall fn))))
(defun %when-compiler-ready (fn)
  (if (%compiler-ready-p) (funcall fn) (push fn modus.mvm::*compiler-waiting*)))
(in-package :modus.mvm)
")
    (dolist (e entries)
      (format o "(defun ~(~A~) (&rest args)
  (if (eq *compiler-here* t)
      (error \"~A: the compiler's module does not define it\")
      (progn (%need-compiler) (apply (symbol-function '~(~A~)) args))))~%" e e e))))

(defun %cm-split (compiler before after emitted)
  "COMPILER: the text of mvm/compiler.lisp.  BEFORE, AFTER: lists of the texts the
   image has before and after it.  EMITTED: names compiled code calls without its
   source naming them.  Returns (values BASE MODULE BASE-COUNT MODULE-COUNT)."
  (let ((defs (%cm-defs compiler)) (by-name (make-hash-table :test #'equal))
        (outside (make-hash-table :test #'equal)) (twice (make-hash-table :test #'equal))
        (need (make-hash-table :test #'equal)) (structs nil) (work nil))
    ;; (a DEFPACKAGE's exports name the whole compiler, and are no use of it)
    ;; TWICE: a function some other file defines too.  Which definition wins is the
    ;; image's business (the last), and the module, loaded later, must not decide it again
    (dolist (x (append before after))
      (dolist (d (%cm-defs x))
        (destructuring-bind (head name . sp) d
          (unless (equal head "DEFPACKAGE") (%nc-add-symbols (subseq x (car sp) (cdr sp)) outside))
          (when (and name (string= head "DEFUN")) (setf (gethash name twice) t)))))
    (dolist (d defs)
      (destructuring-bind (head name . sp) d
        (when (and name (not (member head *nc-always-kept-heads* :test #'string=)))
          (push sp (gethash name by-name))
          (when (string= head "DEFSTRUCT")
            (push name structs)
            (dolist (a (list (format nil "MAKE-~A" name) (format nil "COPY-~A" name) (format nil "~A-P" name)))
              (push sp (gethash a by-name)))))))
    (labels ((entry-p (n) (member n *cm-entries* :test #'string=))
             (want (n)
               (unless (gethash n by-name)
                 (let ((s (find-if (lambda (s) (and (> (length n) (1+ (length s))) (string= s n :end2 (length s))
                                                    (char= (char n (length s)) #\-)))
                                   structs)))
                   (when s (setf n s))))
               (unless (or (gethash n need) (entry-p n) (not (gethash n by-name)))
                 (setf (gethash n need) t) (push n work))))
      (maphash (lambda (n v) (declare (ignore v)) (when (or (gethash n outside) (gethash n twice)) (want n))) by-name)
      (dolist (e emitted)
        (if (consp e)
            (maphash (lambda (n v) (declare (ignore v))
                       (when (and (> (length n) (length (second e))) (string= (second e) n :end2 (length (second e)))) (want n)))
                     by-name)
            (want e)))
      (loop while work
            do (dolist (sp (gethash (pop work) by-name))
                 (let ((refs (make-hash-table :test #'equal)))
                   (%nc-add-symbols (subseq compiler (car sp) (cdr sp)) refs)
                   (maphash (lambda (r v) (declare (ignore v)) (want r)) refs)))))
    (let ((base (make-string-output-stream)) (module (make-string-output-stream)) (nb 0) (nm 0))
      (flet ((out (o sp) (write-string compiler o :start (car sp) :end (cdr sp)) (terpri o)))
        (dolist (d defs)
          (destructuring-bind (head name . sp) d
            (cond ((member head *nc-always-kept-heads* :test #'string=)
                   (out base sp)
                   (unless (string= head "%SOURCE-FILE") (out module sp)))
                  ((and name (gethash name need)) (incf nb) (out base sp))
                  (t (incf nm) (out module sp))))))
      (values (get-output-stream-string base) (get-output-stream-string module) nb nm))))

(defun %cm-emitted (text)
  "Names TEXT -- the compiler, a translator -- can put into the code it makes: each
   quoted symbol, each string that spells one, and each symbol of a backquoted form
   outside its commas.  (%NC-EMITTED-CALLEE-ROOTS takes the commas' code as well,
   and #'NAME: that is the compiler calling itself, four fifths of what it found.)"
  (let ((out (make-hash-table :test #'equal)) (n (length text)) (i 0)
        (stack nil) (bq nil))             ; STACK: BQ outside each open parenthesis
    (flet ((note (tok)
             (let* ((tok (string-upcase tok)) (c (position #\: tok :from-end t))
                    (tok (if c (subseq tok (1+ c)) tok)) (d (search "~D" tok)))
               (cond ((and d (> d 1)) (setf (gethash (list :prefix (subseq tok 0 d)) out) t))
                     ((and (plusp (length tok)) (every #'%nc-symbol-char-p tok)) (setf (gethash tok out) t)))))
           (symbol-end (i) (or (position-if-not #'%nc-symbol-char-p text :start i) n)))
      (loop
        (when (>= i n)
          (return (let ((l nil)) (maphash (lambda (k v) (declare (ignore v)) (push k l)) out) l)))
        (let ((c (char text i)) (next (if (< (1+ i) n) (char text (1+ i)) #\Space)))
          (cond
            ((char= c #\;) (setf i (or (position #\Newline text :start i) n)))
            ((and (char= c #\#) (char= next #\|)) (setf i (let ((e (search "|#" text :start2 (+ i 2)))) (if e (+ e 2) n))))
            ((and (char= c #\#) (char= next #\\)) (setf i (%nc-skip-atom-char text i n)))
            ((and (char= c #\#) (char= next #\') (not bq))
             (setf i (let ((j (+ i 2))) (if (%nc-symbol-char-p (char text j)) (symbol-end j) j))))
            ((char= c #\")
             (let ((j (1+ i)))
               (loop while (and (< j n) (char/= (char text j) #\")) do (incf j (if (char= (char text j) #\\) 2 1)))
               (note (subseq text (1+ i) (min j n))) (setf i (1+ j))))
            ((char= c #\() (push bq stack) (when (eq bq :next) (setf bq t)) (when (eq bq :comma) (setf bq nil)) (incf i))
            ;; a comma's datum ends with its parenthesis: back to what was round it
            ((char= c #\)) (let ((was (pop stack))) (setf bq (case was (:next nil) (:comma t) (t was)))) (incf i))
            ((char= c #\`) (setf bq (if (char= next #\() :next bq)) (incf i))
            ((and (char= c #\,) bq)
             (incf i) (when (find (char text i) "@.") (incf i))
             (loop while (find (char text i) "'#`") do (incf i))
             (if (char= (char text i) #\() (setf bq :comma) (setf i (max (1+ i) (symbol-end i)))))
            ((and (char= c #\') (%nc-symbol-char-p next))
             (let ((e (symbol-end (1+ i)))) (note (subseq text (1+ i) e)) (setf i e)))
            ((%nc-symbol-char-p c)
             (let ((e (symbol-end i))) (when (eq bq t) (note (subseq text i e))) (setf i e)))
            (t (incf i))))))))

(defvar *cm-constant-definer* "
(defun %cm-constant (name value)
  \"What DEFCONSTANT does, as a call: an image that has no compiler yet runs it.  Where there is one,
   the code compiled from here on reads a literal.\"
  (proclaim (list 'special name))
  (set name value)
  (when (fboundp '%runtime-fold-constant) (%runtime-fold-constant name)))
(defun %cm-getenv (name)
  \"The compiler's MODUS_* knobs are a build's; the one in an image has its defaults.\"
  (declare (ignore name))
  nil)
")

(defun %cm-module-text (module)
  "MODULE with its DEFCONSTANTs made calls, and the build's environment knobs answered by %CM-GETENV."
  (let ((at 0))
    (setq module
          (with-output-to-string (o)
            (loop for (head nil . (start . end)) in (%cm-defs module)
                  when (equal head "DEFCONSTANT")
                    do (write-string module o :start at :end start)
                       (%cm-constant-calls (subseq module start end) o)
                       (setq at end))
            (write-string module o :start at))))
  (let ((from "(sb-ext:posix-getenv ") (at 0))
    (with-output-to-string (o)
      (loop for p = (search from module :start2 at)
            while p
            do (write-string module o :start at :end p)
               (write-string "(%cm-getenv " o)
               (setq at (+ p (length from))))
      (write-string module o :start at))))

(defun %cm-constant-calls (text out)
  "TEXT's DEFCONSTANT forms written to OUT as calls of %CM-CONSTANT."
  (let ((*package* (find-package :modus.mvm)) (*print-pretty* nil) (*print-case* :downcase))
    (with-input-from-string (in text)
      (loop for form = (read in nil in)
            until (eq form in)
            do (assert (and (consp form) (string= (car form) "DEFCONSTANT")))
               (format out "(%cm-constant '~S ~S)~%" (second form) (third form))))))

(defun %cm-header (module compiler before after)
  "What MODULE needs said before its first definition, to be compiled by itself: an
   image keeps no compile-time knowledge of its own source.  The target's width
   constants and the DEFCONSTANTs MODULE uses, and those these use; the compiler's
   structures (their accessors are inline in whoever was built with them, and there is
   nothing to call); and which of the image's variables it binds are special."
  (let ((refs (make-hash-table :test #'equal)) (constants nil) (vars nil) (structs nil) (seen (make-hash-table :test #'equal)))
    (%nc-add-symbols module refs)
    (dolist (x (append before (list compiler) after))
      (dolist (d (%cm-defs x))
        (destructuring-bind (head name . sp) d
          (cond ((null name))
                ((string= head "DEFCONSTANT") (push (cons name (subseq x (car sp) (cdr sp))) constants))
                ((member head '("DEFVAR" "DEFPARAMETER") :test #'string=)
                 (when (and (gethash name refs) (not (gethash name seen))) (setf (gethash name seen) t) (push name vars)))
                ((and (string= head "DEFSTRUCT")
                      (or (eq x compiler) (member name '("OPCODE-INFO" "MVM-BUFFER") :test #'string=)))
                 (push (subseq x (car sp) (cdr sp)) structs))))))
    ;; a constant's value may name others, and those come before it
    (dolist (c constants) (when (gethash (car c) refs) (%nc-add-symbols (cdr c) refs)))
    (with-output-to-string (o)
      (format o "(in-package :modus.mvm)~%~A" *cm-constant-definer*)
      (%cm-constant-calls (modus.mvm::width-constants-source) o)
      (dolist (c (reverse constants)) (when (gethash (car c) refs) (%cm-constant-calls (cdr c) o)))
      (format o "(proclaim '(special~{ ~(~A~)~}))~%" (reverse vars))
      (dolist (x (reverse structs)) (write-line x o)))))
