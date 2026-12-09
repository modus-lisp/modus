;;;; test/inline-index.lisp — declaimed-INLINE DEFUNs found through *INLINE-FN-INDEX*:
;;;; expanded at call sites, the newest definition wins, NOTINLINE takes one back, and a
;;;; thousand of them do not change what a call computes.
;;;; Run: ./modus --load test/inline-index.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(declaim (inline ii-add))
(defun ii-add (a b) (+ a b))
(defun ii-use (x) (ii-add x 10))
(check "an inline function's caller computes its value" (= (ii-use 5) 15))

(declaim (inline ii-twice))
(defun ii-twice (x) (* 2 x))
(defun ii-twice (x) (* 3 x))
(defun ii-use2 (x) (ii-twice x))
(check "the newest inline definition is the one used" (= (ii-use2 7) 21))

(dotimes (i 1000)
  (eval `(declaim (inline ,(intern (format nil "II-F~d" i)))))
  (eval `(defun ,(intern (format nil "II-F~d" i)) (x) (+ x ,i))))
(defun ii-use3 (x) (+ (ii-f0 x) (ii-f999 x) (ii-f500 x)))
(check "with a thousand inline functions, calls to three of them" (= (ii-use3 1) (+ 1 1000 501)))

(declaim (inline ii-r))
(defun ii-r (x) (list :old x))
(declaim (notinline ii-r))
(defun ii-r (x) (list :new x))
(defun ii-caller-new (x) (ii-r x))
(check "after NOTINLINE a new caller calls the current definition" (equal (ii-caller-new 1) '(:new 1)))

(defpackage :ii-a (:use :cl))
(defpackage :ii-b (:use :cl))
(eval (read-from-string "(progn (declaim (inline ii-a::f)) (defun ii-a::f (x) (list :a x)))"))
(eval (read-from-string "(progn (declaim (inline ii-b::f)) (defun ii-b::f (x) (list :b x)))"))
(check "two packages' inline F stay two functions"
       (equal (eval (read-from-string "(list (funcall (lambda (y) (ii-a::f y)) 1) (funcall (lambda (y) (ii-b::f y)) 2))"))
              '((:a 1) (:b 2))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
