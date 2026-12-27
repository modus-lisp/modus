;;;; With COMMON-LISP locked, a program may still add methods to the functions
;;;; that are generic in the standard library -- CLOSE, INPUT-STREAM-P,
;;;; DOCUMENTATION -- and may not define any other.  And CLOSE of what is not a
;;;; stream is a TYPE-ERROR.  Runs on SBCL too.
(defpackage :cl-gf (:use :cl))
(in-package :cl-gf)
#+sbcl (sb-ext:lock-package :common-lisp)
#-sbcl (setf (symbol-value (find-symbol "*%PACKAGE-LOCKS-ON*" "MODUS-INT")) t)
(defvar *bad* 0)
(defmacro check (what want &body b)
  `(let ((got (handler-case (progn ,@b) (type-error () :type-error) (error () :refused))))
     (unless (equal got ,want)
       (incf *bad*) (format t "FAIL ~a: ~s, want ~s~%" ,what got ,want))))
(defclass c () ())
(defvar *c* (make-instance 'c))
(defvar *log* nil)
(check "close, no method" :type-error (close *c*))
(check "close 5" :type-error (close 5))
(check "defmethod close" :ok
  (eval '(defmethod close ((o c) &key abort) (push abort *log*) :mine)) :ok)
(dolist (n '(stream-element-type input-stream-p output-stream-p open-stream-p interactive-stream-p))
  (check n (list n)
    (eval `(defmethod ,n ((o c)) (list ',n)))
    (funcall n *c*)))
(check "print-object" :ok
  (eval '(defmethod print-object ((o c) s) (write-string "a c" s))) :ok)
(check "documentation" "doc" (eval '(defmethod documentation ((o c) ty) "doc")) (documentation *c* t))
(check "called" '(:mine :mine) (list (close *c*) (close *c* :abort t)))
(eval '(defun wos (x) (with-open-stream (y x) 1)))
(check "with-open-stream closes" '(1 3) (list (wos *c*) (length *log*)))
;; the standard behaviour stays, for everything else
(check "a string stream" '(t t nil)
  (let ((s (make-string-input-stream "abc")))
    (list (input-stream-p s) (and (close s) t) (open-stream-p s))))
(check "close 5, a method defined" :type-error (close 5))
(check "input-stream-p 5" :type-error (input-stream-p 5))
;; and the lock still holds
(check "defmethod car" :refused (eval '(defmethod car ((o c)) 1)))
(check "defmethod length" :refused (eval '(defmethod length ((o c)) 1)))
(check "defun close" :refused (eval '(defun close (x) x)))
(check "defun car" :refused (eval '(defun car (x) x)))
(check "defun after a defmethod" :refused (progn (eval '(defmethod close ((o symbol) &key abort) abort)) (eval '(defun cdr (x) x))))
(check "still" '(1 2 :mine) (list (car '(1 2)) (length '(1 2)) (close *c*)))
(if (zerop *bad*) (format t "cl-generic-methods: PASS~%") (format t "cl-generic-methods: ~a FAILED~%" *bad*))
