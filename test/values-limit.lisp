;;;; values-limit.lisp -- MORE VALUES THAN THERE ARE SLOTS IS AN ERROR.
;;;;
;;;;   ./modus --script test/values-limit.lisp        (any image; no threads)
;;;;
;;;; The values after the first wait in 20 fixed slots (+MV-EXTRAS-MAX+), so 21 values can be
;;;; returned; MULTIPLE-VALUES-LIMIT is 20.  Every way to return one more must signal a
;;;; PROGRAM-ERROR and touch nothing: past the slots are the closure environment, the keyword
;;;; table and the code bounds.  Each check runs compiled and interpreted.

(defvar *fail* 0)
(defvar *checks* 0)
(defun chk (name got want)
  (setq *checks* (+ *checks* 1))
  (unless (equal got want)
    (setq *fail* (+ *fail* 1))
    (format t "  FAIL ~a: got ~s want ~s~%" name got want)))
(defvar *n* 0)
(defun iota (n) (loop for i below n collect i))
(defun result (form)
  "The list of FORM's values, or :PROGRAM-ERROR."
  (handler-case (funcall (compile nil `(lambda () (multiple-value-list ,form))))
    (program-error () :program-error)
    (type-error () :type-error)
    (error (c) (list :error (type-of c)))))
(defun both-sides (name form)
  "FORM, or what it returns for N, has the values 0 to N-1: an error when that is more than 21."
  (dolist (n '(0 1 2 3 5 19 20 21 22 23 24 30 100 130))
    (setq *n* n)
    (chk (list name n) (result (if (functionp form) (funcall form n) form))
         (if (<= n 21) (iota n) :program-error))
    ;; a write past the slots took the closure environment first
    (chk (list name n :then) (mapcar (lambda (y) (+ n y)) '(1 2)) (list (+ n 1) (+ n 2)))))

(defun values-list-checks ()
  (both-sides "values-list" '(values-list (iota *n*)))
  (both-sides "funcall 'values-list" '(funcall 'values-list (iota *n*)))
  (both-sides "apply #'values-list" '(apply #'values-list (list (iota *n*))))
  ;; what holds a form's values as a list and gives them back that way
  (both-sides "m-v-prog1" '(multiple-value-prog1 (values-list (iota *n*)) (floor 7 2)))
  (both-sides "through a cleanup" '(block b (unwind-protect (return-from b (values-list (iota *n*))) (floor 7 2))))
  (both-sides "throw" '(catch 'a (throw 'a (values-list (iota *n*)))))
  (chk "not a list" (result '(values-list (car (list 5)))) :type-error)
  (chk "a dotted list" (result '(values-list (cons 1 2))) :type-error))

(defun values-function-checks ()
  (both-sides "apply #'values" '(apply #'values (iota *n*)))
  (both-sides "apply 'values" '(apply 'values (iota *n*)))
  (both-sides "apply a variable" '(let ((f (car (list #'values)))) (apply f (iota *n*))))
  (both-sides "m-v-call #'values"
              (lambda (n) `(multiple-value-call #'values
                             ,@(loop for i from 0 below n by 10
                                     collect `(values ,@(loop for j from i below (min n (+ i 10)) collect j)))))))

(defun literal-checks ()
  (flet ((lits (n) (loop for i below n collect `(car (list ,i)))))
    (both-sides "(values a b ...)" (lambda (n) `(values ,@(lits n))))
    (both-sides "a function's (values a b ...)"
                (lambda (n) `(flet ((f () (values ,@(lits n)))) (declare (notinline f)) (f))))
    (both-sides "m-v-prog1 (values a b ...)" (lambda (n) `(multiple-value-prog1 (values ,@(lits n)) (floor 7 2))))
    (both-sides "return-from (values a b ...)" (lambda (n) `(block b (list (return-from b (values ,@(lits n)))))))
    (setq *n* nil)
    (result '(values (push 1 *n*) (push 2 *n*) 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 (push 22 *n*)))
    (chk "the arguments are evaluated, in order" *n* '(22 2 1))))

(defun all-checks ()
  (values-list-checks)
  (values-function-checks)
  (literal-checks))
(all-checks)
(format t "compiled: ~d checks, ~d failed~%" *checks* *fail*)
#+modus (progn (setq modus-int::*use-jit* nil) (all-checks))
(format t "and interpreted: ~d checks, ~d failed~%" *checks* *fail*)
(format t "values-limit: ~a~%" (if (eql *fail* 0) "PASS" "FAIL"))
(sb-ext:exit :code (if (eql *fail* 0) 0 1))
