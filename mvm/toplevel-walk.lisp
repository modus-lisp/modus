;;;; toplevel-walk.lisp -- EVAL of a toplevel form WITHOUT the compiler, for the
;;;; small Macs (MODUS_TOPLEVEL_WALK=1, a Mac 68k image only).
;;;;
;;;; WHY.  On a 4 MB Mac the cold code area holds ~1.2 MB of native code, and
;;;; compiling one REPL form reads ~2 MB of the compiler: (LET ((S 0)) (DOTIMES
;;;; (I 1) ...) S) ended !COLD-FULL.  Running such a form needs none of it --
;;;; its LET, SETQ and TAGBODY, and calls of compiled functions.
;;;;
;;;; NOT A SECOND EVALUATOR.  Modus has one (WS3: the tree-walker was deleted,
;;;; 22575546), and this is not it back: a SUBSET, decided before anything
;;;; runs.  %TW-PREP-TOP macroexpands FORM with the runtime's own MACROEXPAND-1
;;;; and accepts it only when everything in it is
;;;;   an atom; a lexical variable of the form, or a global's value;
;;;;   QUOTE, (FUNCTION global-fn), IF, PROGN, LET, LET*, SETQ, BLOCK,
;;;;   RETURN-FROM, TAGBODY, GO, THE, LOCALLY;
;;;;   a call of a global FUNCTION (%SIMPLE-OP-P: not a macro, not a special
;;;;   operator, FBOUNDP) -- the compiled function, as EVAL'S %EVAL-SIMPLE does.
;;;; Anything else -- a LAMBDA, FLET, a special binding, a SPECIAL declaration,
;;;; MULTIPLE-VALUE-*, UNWIND-PROTECT, DEFUN's expansion ... -- answers NIL and
;;;; EVAL compiles the form as ever.  Nothing has run when that is decided.
;;;;
;;;; A LET binds only variables that are certainly lexical: not BOUNDP, not
;;;; proclaimed special, not named *LIKE-THIS*; else the compiler, which knows
;;;; specials.  BLOCK and TAGBODY are CATCH tags made per entry.
;;;;
;;;; AN IMAGE WHOSE COMPILER IS A MODULE (MODUS_COMPILER=module, mvm/build-compiler-module.lisp) has
;;;; it too, and until the module is loaded more forms are the walker's (%TW-REWRITE): what a
;;;; compiled library still keeps as source -- DEFPACKAGE, DEFCONSTANT, DECLAIM ... -- are calls.
;;;;
;;;; Replaces cl-eval.lisp's %TW-PREP-TOP / %TW-RUN stubs by last-defun-wins, so it is
;;;; in cl-eval's package: in another, they would be two functions.

(in-package :modus.runtime)

(defun %tw-special-name-p (s)
  (let ((n (symbol-name s)))
    (and (> (length n) 1)
         (char= (char n 0) #\*) (char= (char n (- (length n) 1)) #\*))))

(defun %tw-lexical-name-ok-p (s)
  "S may be bound lexically by the walker: certainly not special."
  (and s (symbolp s) (not (eq s t)) (not (keywordp s))
       (not (constantp s))
       (not (boundp s))
       (not (%tw-special-name-p s))
       (not (modus-int::%proclaimed-special-p s))))

(defun %tw-op (form name)
  (and (consp form) (symbolp (car form)) (string= (symbol-name (car form)) name)
       (eq (symbol-package (car form)) (find-package "COMMON-LISP"))))

(defun %tw-decls (body)
  "BODY's leading DECLAREs stripped: (VALUES REST OK), OK NIL when one says
   SPECIAL (the compiler's)."
  (let ((ok t))
    (loop while (and (consp body) (%tw-op (car body) "DECLARE"))
          do (dolist (spec (cdr (car body)))
               (when (and (consp spec) (symbolp (car spec))
                          (string= (symbol-name (car spec)) "SPECIAL"))
                 (setq ok nil)))
             (setq body (cdr body)))
    (values body ok)))

(defun %tw-prep-list (forms lex blocks tags depth)
  "Each of FORMS prepared: (VALUES LIST OK)."
  (let ((out nil))
    (dolist (f forms (values (nreverse out) t))
      (multiple-value-bind (x ok) (%tw-prep f lex blocks tags depth)
        (unless ok (return (values nil nil)))
        (push x out)))))

(defun %tw-prep-body (body lex blocks tags depth)
  "A body: its declarations stripped, the rest as a PROGN.  (VALUES FORM OK)."
  (multiple-value-bind (rest ok) (%tw-decls body)
    (if (not ok)
        (values nil nil)
        (multiple-value-bind (xs ok2) (%tw-prep-list rest lex blocks tags depth)
          (values (cons 'progn xs) ok2)))))

(defun %tw-eval-in (form package)
  "EVAL of FORM with *PACKAGE* as it was when FORM was met."
  (let ((old *package*))
    (setq *package* package)
    (unwind-protect (eval form) (setq *package* old))))

(defun %tw-later (form)
  "FORM concerns what is compiled from here on: evaluated when there is a compiler."
  (let ((package *package*))
    (%when-compiler-ready (lambda () (%tw-eval-in form package))))
  (car (cdr form)))

;;; A DEFINITION kept as source stands in for what it defines: its first use loads the compiler
;;; and compiles it.  Most are never used -- a macro's or a type's expander least of all, by
;;; code that is compiled already.

;;; Two threads may come to one first use together, so it is one thread's at a time (%WITH-COMPILER).
;;; And a hosted thread other than the main one may not define anything for the others (its heap is
;;; its own): it compiles the definition for itself, each time, until the main thread has used it.

(defun %tw-private-p () (modus-int::%own-region-object-p (list nil)))

(defun %tw-lambda-form (name params body)
  "(FUNCTION (LAMBDA ...)) of a DEFUN's parts."
  (let ((head nil))
    (loop while (and (consp body)
                     (or (%tw-op (car body) "DECLARE") (and (stringp (car body)) (cdr body))))
          do (push (pop body) head))
    `(function (lambda ,params ,@(nreverse head)
                       (block ,(if (consp name) (cadr name) name) ,@body)))))

(defun %tw-defun (form)
  (let* ((package *package*) (name (cadr form)) (own (list nil)) (busy (list nil)))
    (set-fdefinition
     name
     (lambda (&rest args)
       (let ((fn nil))
         (%with-compiler
          (lambda ()
            ;; NAME may have been defined again since, or by another thread just now
            (when (eq (fdefinition name) (car own))
              (if (%tw-private-p)
                  (setq fn (%tw-eval-in (%tw-lambda-form name (caddr form) (cdddr form)) package))
                  (progn
                    (when (car busy) (error "~s is used by its own definition" name))
                    (setf (car busy) t)
                    (unwind-protect (%tw-eval-in form package) (setf (car busy) nil))
                    (when (eq (fdefinition name) (car own))
                      (error "~s was not defined by its DEFUN" name)))))))
         (apply (or fn (fdefinition name)) args))))
    (setf (car own) (fdefinition name))
    name))

(defun %tw-expand (form &rest extra)
  "A DEFMACRO's stand-in, closed over ((EXPANDER PACKAGE . DEFMACRO form) . :%ARGFN), EXPANDER NIL
   until the first use: see %PACKED-MACRO-SHIM."
  (declare (ignore extra))
  (let* ((cell (car (modus-int::%get-cenv))) (fn (car cell)))
    (unless fn
      (%with-compiler
       (lambda ()
         (setq fn (car cell))
         (unless fn
           ;; taken from the definition, not from the macro's name: it may be defined again since
           (let ((got (list nil)))
             (let ((*macro-capture* got)) (%tw-eval-in (cddr cell) (cadr cell)))
             (setq fn (car got))
             (unless (%tw-private-p) (setf (car cell) fn)))))))
    (funcall fn form nil)))

(defun %tw-defmacro (form)
  (set-macro-function (cadr form)
                      (modus-int::%make-closure (function %tw-expand)
                                                (cons (list* nil *package* form) :%argfn)))
  (cadr form))

(defun %tw-deftype (form)
  (let ((params (caddr form)) (body (cdddr form)) (package *package*) (fn nil))
    (when (and (stringp (car body)) (cdr body)) (setq body (cdr body)))
    (%runtime-register-deftype
     (cadr form) params (cdddr form)
     (if (and (null params) (null (cdr body)) (or (atom (car body)) (%tw-op (car body) "QUOTE"))
              (not (and (symbolp (car body)) (car body))))
         (let ((type (if (consp (car body)) (cadr (car body)) (car body))))
           (lambda () type))
         (lambda (&rest args)
           (let ((f fn))
             (unless f
               (setq f (%with-compiler
                        (lambda ()
                          (%tw-eval-in `(function (lambda ,(%deftype-star-defaults params)
                                                    (block ,(cadr form) ,@body)))
                                       package))))
               (unless (%tw-private-p) (setq fn f)))
             (apply f args)))))))

(defun %tw-rewrite (form top)
  "With no compiler loaded (TOP: in no lexical environment): FORM, a definition or a conditional of COMMON-LISP, as calls and special
   forms the walker runs, as the compiler's own macros have it (compiler.lisp); or NIL."
  (let ((n (and (symbolp (car form)) (eq (symbol-package (car form)) (find-package "COMMON-LISP"))
                (consp (cdr form)) (symbol-name (car form))))
        (a (cdr form)))
    (cond
      ((null n) nil)
      ((string= n "IN-PACKAGE") `(%in-package-1 ',(car a)))
      ((string= n "DEFPACKAGE") `(%defpackage-impl ',(car a) ',(cdr a)))
      ((string= n "DECLAIM") `(progn ,@(mapcar (lambda (d) `(proclaim ',d)) a) nil))
      ((string= n "DEFCONSTANT")
       `(progn (%eval-set-global ',(car a) ,(cadr a)) (%mark-constant-var ',(car a))
               ,(if (stringp (caddr a)) `(set-documentation ',(car a) 'variable ,(caddr a)) nil)
               ',(car a)))
      ((or (string= n "DEFVAR") (string= n "DEFPARAMETER"))
       `(progn (proclaim '(special ,(car a)))
               ,(cond ((null (cdr a)) nil)
                      ((string= n "DEFVAR")
                       `(if (boundp ',(car a)) nil (%eval-set-global ',(car a) ,(cadr a))))
                      (t `(%eval-set-global ',(car a) ,(cadr a))))
               ,(if (stringp (caddr a)) `(set-documentation ',(car a) 'variable ,(caddr a)) nil)
               ',(car a)))
      ((and top (string= n "DEFUN")) `(%tw-defun ',form))
      ((and top (string= n "DEFMACRO")) `(%tw-defmacro ',form))
      ((and top (string= n "DEFTYPE")) `(%tw-deftype ',form))
      ((member n '("DEFSETF" "DEFINE-SETF-EXPANDER" "DEFINE-MODIFY-MACRO" "DEFINE-COMPILER-MACRO"
                   "DEFINE-SYMBOL-MACRO")
               :test #'string=)
       `(%tw-later ',form))
      ((string= n "EVAL-WHEN")
       (if (or (member :execute (car a)) (member 'eval (car a))) `(progn ,@(cdr a)) '(progn)))
      ((string= n "WHEN") `(if ,(car a) (progn ,@(cdr a)) nil))
      ((string= n "UNLESS") `(if ,(car a) nil (progn ,@(cdr a))))
      ((string= n "AND") (if (cdr a) `(if ,(car a) (and ,@(cdr a)) nil) (car a)))
      (t nil))))

(defun %tw-prep (form lex blocks tags depth)
  "FORM as the walker runs it -- macros expanded, THE and declarations gone --
   and T, or NIL NIL when it is not the walker's.  LEX: the lexical variables
   in scope; BLOCKS, TAGS: the BLOCK names and GO tags."
  (cond
    ((> depth 200) (values nil nil))
    ((symbolp form)
     (if (or (null form) (eq form t) (keywordp form) (member form lex :test #'eq))
         (values form t)
         ;; a global: not a symbol macro
         (if (nth-value 1 (macroexpand-1 form)) (values nil nil) (values form t))))
    ((atom form) (values form t))
    ((not (symbolp (car form))) (values nil nil))
    ((not (listp (cdr form))) (values nil nil))
    (t
     (let ((op (car form)) (args (cdr form)) (d (+ depth 1)))
       (cond
         ((%tw-op form "QUOTE") (values form (and (consp args) (null (cdr args)))))
         ((%tw-op form "FUNCTION")
          (let ((f (car args)))
            (values form (and (null (cdr args))
                              (if (consp f)
                                  (and (%tw-op f "SETF") (consp (cdr f)) (symbolp (cadr f)) (null (cddr f)) (fboundp f) t)
                                  (and (symbolp f) f (%simple-op-p f)))))))
         ((%tw-op form "IF")
          (if (and (consp args) (consp (cdr args)) (null (cdr (cdr (cdr args)))))
              (multiple-value-bind (xs ok) (%tw-prep-list args lex blocks tags d)
                (values (cons 'if xs) ok))
              (values nil nil)))
         ((%tw-op form "PROGN")
          (multiple-value-bind (xs ok) (%tw-prep-list args lex blocks tags d)
            (values (cons 'progn xs) ok)))
         ((%tw-op form "LOCALLY") (%tw-prep-body args lex blocks tags d))
         ((%tw-op form "THE")
          (if (and (consp args) (consp (cdr args)) (null (cdr (cdr args))))
              (%tw-prep (car (cdr args)) lex blocks tags d)
              (values nil nil)))
         ((or (%tw-op form "LET") (%tw-op form "LET*"))
          (let ((star (%tw-op form "LET*")) (vars nil) (inits nil) (inner lex))
            (unless (and (consp args) (listp (car args))) (return-from %tw-prep (values nil nil)))
            (dolist (b (car args))
              (let ((v (if (consp b) (car b) b))
                    (init (if (and (consp b) (consp (cdr b))) (car (cdr b)) nil)))
                (unless (and (%tw-lexical-name-ok-p v)
                             (or (atom b) (null (cdr b)) (null (cdr (cdr b)))))
                  (return-from %tw-prep (values nil nil)))
                (multiple-value-bind (x ok) (%tw-prep init (if star inner lex) blocks tags d)
                  (unless ok (return-from %tw-prep (values nil nil)))
                  (push v vars) (push x inits)
                  (when star (push v inner)))))
            (unless star (setq inner (append vars lex)))
            (multiple-value-bind (body ok) (%tw-prep-body (cdr args) inner blocks tags d)
              (values (list (if star '%tw-let* '%tw-let) (nreverse vars) (nreverse inits) body)
                      ok))))
         ((%tw-op form "SETQ")
          (let ((out nil) (a args))
            (loop
              (when (null a) (return (values (cons 'setq (nreverse out)) t)))
              (unless (and (consp a) (consp (cdr a)) (symbolp (car a)) (car a)
                           (not (eq (car a) t)) (not (keywordp (car a)))
                           (or (member (car a) lex :test #'eq)
                               (not (nth-value 1 (macroexpand-1 (car a))))))
                (return (values nil nil)))
              (multiple-value-bind (x ok) (%tw-prep (car (cdr a)) lex blocks tags d)
                (unless ok (return (values nil nil)))
                (push (car a) out) (push x out))
              (setq a (cdr (cdr a))))))
         ((%tw-op form "BLOCK")
          (if (and (consp args) (symbolp (car args)))
              (multiple-value-bind (xs ok)
                  (%tw-prep-list (cdr args) lex (cons (car args) blocks) tags d)
                (values (cons 'block (cons (car args) xs)) ok))
              (values nil nil)))
         ((%tw-op form "RETURN-FROM")
          (if (and (consp args) (member (car args) blocks :test #'eq) (null (cdr (cdr args))))
              (multiple-value-bind (x ok)
                  (%tw-prep (if (cdr args) (car (cdr args)) nil) lex blocks tags d)
                (values (list 'return-from (car args) x) ok))
              (values nil nil)))
         ((%tw-op form "TAGBODY")
          (let ((mine nil) (out nil))
            (dolist (s args)
              (when (atom s)
                (unless (or (symbolp s) (integerp s)) (return-from %tw-prep (values nil nil)))
                (push s mine)))
            (let ((inner (append mine tags)))
              (dolist (s args)
                (if (atom s)
                    (push s out)
                    (multiple-value-bind (x ok) (%tw-prep s lex blocks inner d)
                      (unless ok (return-from %tw-prep (values nil nil)))
                      (push x out))))
              (values (cons 'tagbody (nreverse out)) t))))
         ((%tw-op form "GO")
          (values form (and (consp args) (null (cdr args))
                            (member (car args) tags :test #'eql) t)))
         ;; The compiler expands these itself (no runtime expansion): a SIMPLE
         ;; LOOP, and PROG / PROG*.  An extended LOOP stays the compiler's.
         ((%tw-op form "LOOP")
          (if (every #'consp args)
              (let ((top (make-symbol "LOOP")))
                (%tw-prep `(block nil (tagbody ,top ,@args (go ,top))) lex blocks tags d))
              (values nil nil)))
         ((or (%tw-op form "PROG") (%tw-op form "PROG*"))
          (if (and (consp args) (listp (car args)))
              (let ((decls nil) (body (cdr args)))
                (loop while (and (consp body) (%tw-op (car body) "DECLARE"))
                      do (push (pop body) decls))
                (%tw-prep `(block nil (,(if (%tw-op form "PROG") 'let 'let*) ,(car args)
                                        ,@(nreverse decls) (tagbody ,@body)))
                          lex blocks tags d))
              (values nil nil)))
         ((and (not (%compiler-ready-p)) (%tw-rewrite form (not (or lex blocks tags))))
          (%tw-prep (%tw-rewrite form (not (or lex blocks tags))) lex blocks tags d))
         ((special-operator-p op) (values nil nil))
         ((%raw-macro-expander op)
          (multiple-value-bind (x expanded) (macroexpand-1 form)
            (if expanded (%tw-prep x lex blocks tags d) (values nil nil))))
         ((%simple-op-p op)
          (multiple-value-bind (xs ok) (%tw-prep-list args lex blocks tags d)
            (values (cons op xs) ok)))
         (t (values nil nil)))))))

(defun %tw-prep-top (form)
  "FORM prepared for %TW-RUN, and T; or NIL NIL: compile it."
  (if (%tw-wanted-p) (%tw-prep form nil nil nil 0) (values nil nil)))

;;; ---- running a prepared form.  ENV: an alist of (VAR . VALUE) cells;
;;; BLK: (NAME . catch tag); GTAGS: (TAG . the TAGBODY's catch tag).

(defun %tw-progn (forms env blk gtags)
  (cond ((null forms) nil)
        ((null (cdr forms)) (%tw-ev (car forms) env blk gtags))
        (t (%tw-ev (car forms) env blk gtags)
           (%tw-progn (cdr forms) env blk gtags))))

(defun %tw-tagbody (stmts env blk gtags)
  (let ((id (list 'tagbody)) (pc stmts))
    (dolist (s stmts)
      (when (atom s) (setq gtags (cons (cons s id) gtags))))
    (loop
      (let ((target (catch id
                      (loop
                        (when (null pc) (return '%tw-done))
                        (let ((s (car pc)))
                          (setq pc (cdr pc))
                          (unless (atom s) (%tw-ev s env blk gtags)))))))
        (if (eq target '%tw-done)
            (return nil)
            (setq pc (cdr (member target stmts :test #'eql))))))))

(defun %tw-ev (x env blk gtags)
  (cond
    ((symbolp x)
     (if (or (null x) (eq x t) (keywordp x))
         x
         (let ((cell (assoc x env :test #'eq)))
           (if cell (cdr cell) (symbol-value x)))))
    ((atom x) x)
    (t
     (let ((op (car x)))
       (cond
         ((eq op 'quote) (car (cdr x)))
         ((eq op 'function) (fdefinition (car (cdr x))))
         ((eq op 'if)
          (if (%tw-ev (car (cdr x)) env blk gtags)
              (%tw-ev (car (cdr (cdr x))) env blk gtags)
              (%tw-ev (car (cdr (cdr (cdr x)))) env blk gtags)))
         ((eq op 'progn) (%tw-progn (cdr x) env blk gtags))
         ((eq op '%tw-let)
          (let ((vals nil) (e env))
            (dolist (i (car (cdr (cdr x)))) (push (%tw-ev i env blk gtags) vals))
            (setq vals (nreverse vals))
            (dolist (v (car (cdr x))) (setq e (cons (cons v (car vals)) e)) (setq vals (cdr vals)))
            (%tw-ev (car (cdr (cdr (cdr x)))) e blk gtags)))
         ((eq op '%tw-let*)
          (let ((e env) (inits (car (cdr (cdr x)))))
            (dolist (v (car (cdr x)))
              (setq e (cons (cons v (%tw-ev (car inits) e blk gtags)) e))
              (setq inits (cdr inits)))
            (%tw-ev (car (cdr (cdr (cdr x)))) e blk gtags)))
         ((eq op 'setq)
          (let ((a (cdr x)) (v nil))
            (loop
              (when (null a) (return v))
              (setq v (%tw-ev (car (cdr a)) env blk gtags))
              (let ((cell (assoc (car a) env :test #'eq)))
                (if cell (setf (cdr cell) v) (set (car a) v)))
              (setq a (cdr (cdr a))))))
         ((eq op 'block)
          (let ((tag (list (car (cdr x)))))
            (catch tag
              (%tw-progn (cdr (cdr x)) env (cons (cons (car (cdr x)) tag) blk) gtags))))
         ((eq op 'return-from)
          (throw (cdr (assoc (car (cdr x)) blk :test #'eq))
            (%tw-ev (car (cdr (cdr x))) env blk gtags)))
         ((eq op 'tagbody) (%tw-tagbody (cdr x) env blk gtags))
         ((eq op 'go)
          (throw (cdr (assoc (car (cdr x)) gtags :test #'eql)) (car (cdr x))))
         (t
          (let ((args nil))
            (dolist (a (cdr x)) (push (%tw-ev a env blk gtags) args))
            (apply (fdefinition op) (nreverse args)))))))))

(defun %tw-run (x) (%tw-ev x nil nil nil))
