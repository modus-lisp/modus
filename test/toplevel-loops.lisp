;;;; toplevel-loops.lisp -- a top-level form that loops runs native on every tier
;;;; (%NATIVE-THUNK-RUN, mvm/mvm-eval.lisp), its code given back after: the values, conditions
;;;; and exits are right, what the form leaves behind goes on working when later code has taken
;;;; its place, and it is as fast as the same loop in a function.
(defvar *bad* 0)
(defun check (name got want)
  (unless (equal got want)
    (setq *bad* (+ *bad* 1))
    (format t "~&FAIL ~a: ~s, not ~s~%" name got want)))
(defvar *r* nil)
(defun add (x n) (+ x n))

(let ((s 0)) (dotimes (i 1000) (setq s (add s i))) (setq *r* s))
(check "sum" *r* 499500)
(check "values" (multiple-value-list (eval '(let ((s 0)) (dotimes (i 5) (incf s i)) (values s :b "c")))) '(10 :b "c"))
(check "no values" (multiple-value-list (eval '(progn (dotimes (i 3)) (values)))) nil)
(check "condition" (handler-case (eval '(dotimes (i 5) (when (= i 3) (error "at ~d" i))))
                     (error (c) (princ-to-string c))) "at 3")
(check "throw" (catch 'out (eval '(dotimes (i 5) (when (= i 2) (throw 'out (list i)))))) '(2))
(check "after them" (eval '(let ((l nil)) (dotimes (i 3 l) (push i l)))) '(2 1 0))

;; what a loop makes outlives its code: closures, a local function, literals
(defvar *fs* nil)
(dotimes (i 3) (let ((k i)) (push (lambda () (incf k 10)) *fs*)))
(flet ((g (x) (* x 7))) (dotimes (i 2) (push #'g *fs*)))
(defvar *lit* nil)
(dotimes (i 2) (push '("a literal" (1 2.5d0)) *lit*))
(progn (defun made (x) (list :made x)) (dotimes (i 2) (made i)))
;; forms enough to write over all that was given back
(dotimes (k 60)
  (eval `(let ((v ,k) (w "other ~d")) (dotimes (i 4) (setq v (add v (length w)))) (setq *r* (list v ',k)))))
(check "forms in its place" *r* (list (+ 59 (* 4 8)) 59))
(check "closures" (mapcar (lambda (f) (funcall f)) (cddr *fs*)) '(12 11 10))
(check "local function" (list (funcall (first *fs*) 6) (funcall (second *fs*) 1)) '(42 7))
(check "literals" *lit* '(("a literal" (1 2.5d0)) ("a literal" (1 2.5d0))))
(check "function" (made 4) '(:made 4))

;; a loop that calls what has not run yet: translated meanwhile, so nothing is given back
(defun late-1 (x) (list x 1))
(defun late-2 (x) (append (late-1 x) (list 2)))
(dotimes (i 3) (setq *r* (late-2 i)))
(dotimes (i 3) (setq *lit* (late-1 i)))
(check "first calls inside" (list *r* *lit* (late-2 9)) '((2 1 2) (2 1) (9 1 2)))
;; loops inside loops, each a form of its own
(dotimes (i 3) (eval '(dotimes (j 3) (eval '(let ((n 0)) (dotimes (k 3) (incf n)) (push n *r*))))))
(check "nested" (list (length *r*) (first *r*)) '(12 3))
(let ((v (make-array 3))) (dotimes (i 200) (setf (aref v (mod i 3)) (make-string 20000))) (setq *r* (length v)))
(check "under a collection" *r* 3)

;; speed, where functions are native: the form's loop against the same one in a function
(defun loop-fn (n) (let ((s 0)) (dotimes (i n s) (setq s (logand 65535 (add s i))))))
(defvar *t* nil)
(defun now () (get-internal-real-time))
(loop-fn 100)
(defun ask (name) (let ((s (find-symbol name "MODUS-INT"))) (and s (fboundp s) (funcall s))))
(defvar *mark* (ask "%NATIVE-SCRATCH-MARK"))
(dotimes (i 5) (add i i))
(dotimes (i 5) (add i 1))
(check "area given back" (car (ask "%NATIVE-SCRATCH-MARK")) (car *mark*))
;; The best of three: Linux may stop a run for tens of ms to make a huge page, in the timed
;; form or not; a form that is interpreted is slow every time.
(defvar *timed* (or *mark* (ask "%JIT-ACTIVE-P")))
(defvar *best* nil)
(defun note-form () (setq *r* (- (now) *r*)) (when (or (null *best*) (< *r* *best*)) (setq *best* *r*)))
(when *timed*
  (dotimes (i 3)
    (let ((a (now))) (loop-fn 200000) (setq a (- (now) a)) (when (or (null *t*) (< a *t*)) (setq *t* a)))))
(setq *r* (now))
(let ((s 0)) (dotimes (i 200000) (setq s (logand 65535 (add s i)))) s)
(note-form)
(setq *r* (now))
(let ((s 1)) (dotimes (i 200000) (setq s (logand 65535 (add s i)))) s)
(note-form)
(setq *r* (now))
(let ((s 2)) (dotimes (i 200000) (setq s (logand 65535 (add s i)))) s)
(note-form)
(when *timed*
  (check "the form's loop is native" (< *best* (+ 100000 (* 20 *t*))) t)
  (format t "~&function ~d, form ~d clock units~%" *t* *best*))
(format t "~&TOPLEVEL-LOOPS ~a~%" (if (zerop *bad*) "ALL PASS" (format nil "~d FAILED" *bad*)))
(when (> *bad* 0) (sb-ext:exit :code 1 :abort t))
