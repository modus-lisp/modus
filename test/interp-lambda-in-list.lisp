;;;; test/interp-lambda-in-list.lisp -- a lambda inside a returned LIST can be called.
;;;;   modus --non-interactive --load test/interp-lambda-in-list.lisp   => INTERP-LAMBDA-IN-LIST PASS
;;;; Interpreted code holds its lambdas as bytecode offsets and turns one into a real function when it
;;;; leaves the module.  Inside a list it left as the offset, and the caller jumped there.
;;;; Everything here runs interpreted: where there is a native compiler, it is turned off.
#+modus (let ((s (find-symbol "*USE-JIT*" "MODUS-INT"))) (when s (set s nil)))
(defvar *bad* 0)
(defun check (name got want)
  (unless (equal got want) (incf *bad*) (format t "~&FAIL ~a: ~s, want ~s~%" name got want)))
(defmacro try (form) `(handler-case ,form (error (e) (list :error (type-of e)))))
(defvar *hook* nil)
(defun one () (list (lambda (a) (list a 1))))
(defun dotted () (cons 1 (lambda (a) (list a 2))))
(defun nested (k) (list 1 (list 2 (lambda (a) (list a k)))))
(defun second-value () (values 1 (list (lambda () 4))))
(defun first-hook () (funcall (car *hook*) 5))
(defun bound () (let ((*hook* (list (lambda (a) (list a 5))))) (first-hook)))
(defun same () (let ((f (lambda () 1))) (list f f)))
(check "list" (try (funcall (car (one)) 0)) '(0 1))
(check "dotted" (try (funcall (cdr (dotted)) 0)) '(0 2))
(check "nested" (try (funcall (second (second (nested 3))) 0)) '(0 3))
(check "second value" (try (funcall (car (nth-value 1 (second-value))))) 4)
(check "in a special" (try (bound)) '(5 5))
(check "one lambda, one function" (try (let ((l (same))) (eq (first l) (second l)))) t)
(format t "~&INTERP-LAMBDA-IN-LIST ~:[FAIL~;PASS~]~%" (zerop *bad*))
#+modus (sb-ext:exit :code (if (zerop *bad*) 0 1) :abort t)
