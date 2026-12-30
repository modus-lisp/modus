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
            (values form (and (symbolp f) f (%simple-op-p f) (null (cdr args))))))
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
  (%tw-prep form nil nil nil 0))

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
