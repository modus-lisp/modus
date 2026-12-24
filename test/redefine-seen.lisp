;;;; test/redefine-seen.lisp -- #'NAME sees NAME's later definitions, native or not when the
;;;; site was compiled.  Run: ./modus --load test/redefine-seen.lisp   (SBCL agrees)
;;;; Prints one line per failure and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name want got)
  (unless (equal want got)
    (incf *fails*) (format t "~&FAIL ~a: ~s, wanted ~s~%" name got want) (finish-output)))
(defmacro try (form) `(handler-case ,form (error (c) (list :error (type-of c)))))
(declaim (notinline f1 f2 f3 f4 f5 f6 f7 f8 fa fb self))

(defun f1 () 1) (compile 'f1) (defun g1 () (funcall #'f1)) (check "compiled" 1 (g1))
(defun f1 () 2) (check "a DEFUN after COMPILE" 2 (try (g1)))
(compile 'f1) (check "and compiled again" 2 (try (g1)))
(setf (fdefinition 'f1) (lambda () 7)) (check "(SETF FDEFINITION)" 7 (try (g1)))
(setf (symbol-function 'f1) (lambda () 8)) (check "(SETF SYMBOL-FUNCTION)" 8 (try (g1)))

(defun f2 () 1) (compile 'f2) (defun g2 () (funcall #'f2)) (compile 'g2) (g2)
(defun f2 () 2) (check "both compiled" 2 (try (g2)))

(defun f3 (x) (list 1 x)) (compile 'f3) (defun g3 (l) (mapcar #'f3 l)) (dotimes (i 100) (g3 '(1)))
(defun f3 (x) (list 2 x)) (check "MAPCAR, hot" '((2 a)) (try (g3 '(a))))

(defun f4 () 1) (compile 'f4) (defun g4 () #'f4) (let ((old (g4)))
  (check "EQ to FDEFINITION" t (eq (g4) (fdefinition 'f4)))
  (setf (fdefinition 'f4) (lambda () (list :wrapped (funcall old))))
  (check "the wrapper idiom" '(:wrapped 1) (try (funcall (g4)))))

(defun f5 () 1) (compile 'f5) (defun g5 () #'f5) (g5) (fmakunbound 'f5)
(check "FMAKUNBOUND" :undefined (handler-case (progn (funcall (g5)) :no-error) (undefined-function () :undefined)))
(defun f5 () 3) (check "defined again" 3 (try (funcall (g5))))

(defun f6 () 1) (compile 'f6) (defvar *c6* (compile nil '(lambda () (funcall #'f6)))) (funcall *c6*)
(defun f6 () 2) (check "in (COMPILE NIL ..)" 2 (try (funcall *c6*)))

(defun f7 () 1) (compile 'f7) (defun g7 () (let ((k 1)) (flet ((h () (+ k (funcall #'f7)))) (h)))) (g7)
(defun f7 () 2) (check "in a closure" 3 (try (g7)))

(defun self (n) (if (= n 0) :old (funcall #'self (- n 1)))) (compile 'self) (defvar *self* #'self)
(defun self (n) (list :new n)) (check "a function's #' of itself" '(:new 2) (try (funcall *self* 3)))

(progn (defun fa () 1) (defun fb () (funcall #'fa))) (compile 'fa) (compile 'fb) (fb)
(defun fa () 2) (check "two DEFUNs in one form" 2 (try (fb)))

(let ((k 1)) (defun fc () k) (defun fd (n) (if (= n 0) (list :old k) (funcall #'fd (- n 1))))) (check "defined inside a LET" '(1 (:old 1)) (list (fc) (try (fd 2))))
(defvar *fd* #'fd) (defun fd (n) (list :new n)) (check "... redefined" '(:new 2) (try (funcall *fd* 3)))
(check "a LABELS function of a global's name" :local (try (funcall (compile nil '(lambda () (labels ((fa () :local)) (funcall #'fa)))))))
(check "defined and used in one form" '(5 6) (try (eval '(progn (defun fnew () 5) (defun fnew2 () (+ 1 (funcall #'fnew))) (list (funcall #'fnew) (funcall #'fnew2))))))
(defun f8 () 1) (compile 'f8) (defun g8 () (apply #'f8 nil)) (g8)
(defun f8 () 2) (check "APPLY" 2 (try (g8)))
(check "a standard function" '(1 2) (list (funcall (compile nil '(lambda () (funcall #'car '(1))))) (funcall (compile nil '(lambda () (apply #'+ '(1 1)))))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
