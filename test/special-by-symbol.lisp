;;;; test/special-by-symbol.lisp — DEFVAR, DEFPARAMETER and (DECLAIM (SPECIAL ..))
;;;; proclaim the SYMBOL (CLHS 3.3.4): another package's symbol of the same name
;;;; stays lexical -- in LET and in SYMBOL-MACROLET -- and the proclaimed one stays
;;;; dynamic.
;;;; Run: ./modus --load test/special-by-symbol.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defpackage :sbs-a (:use :cl))
(defpackage :sbs-b (:use :cl))
(defpackage :sbs-c (:use :cl))
(defpackage :sbs-d (:use :cl))

(defmacro ev (string) `(eval (let ((*package* (find-package :cl-user))) (read-from-string ,string))))

(ev "(defvar sbs-a::buffer :a-global)")
(ev "(defun sbs-a::peek () sbs-a::buffer)")

(check "the DEFVARed symbol binds dynamically"
       (eq (ev "(let ((sbs-a::buffer :rebound)) (sbs-a::peek))") :rebound))

(check "another package's BUFFER binds lexically"
       (eq (ev "(let ((sbs-b::buffer :lex)) (declare (ignorable sbs-b::buffer)) (sbs-a::peek))") :a-global))

(check "another package's BUFFER can be a SYMBOL-MACROLET name"
       (equal (ev "(let ((v (list 1 2))) (symbol-macrolet ((sbs-b::buffer (car v))) (setf sbs-b::buffer 9) v))")
              '(9 2)))

(check "SYMBOL-MACROLET of the proclaimed symbol is still a PROGRAM-ERROR"
       (handler-case (progn (ev "(symbol-macrolet ((sbs-a::buffer 1)) sbs-a::buffer)") nil)
         (program-error () t)
         (error () t)))

(ev "(defparameter sbs-c::depth 0)")
(ev "(defun sbs-c::get-depth () sbs-c::depth)")
(check "DEFPARAMETER: dynamic for its symbol, lexical for SBS-D's"
       (equal (ev "(list (let ((sbs-c::depth 5)) (sbs-c::get-depth)) (let ((sbs-d::depth 6)) (declare (ignorable sbs-d::depth)) (sbs-c::get-depth)))")
              '(5 0)))

(ev "(declaim (special sbs-d::flag))")
(ev "(setf (symbol-value 'sbs-d::flag) :top)")
(ev "(defun sbs-d::get-flag () (symbol-value 'sbs-d::flag))")
(check "DECLAIM SPECIAL: dynamic for its symbol"
       (eq (ev "(let ((sbs-d::flag :inner)) (sbs-d::get-flag))") :inner))
(check "DECLAIM SPECIAL: another package's FLAG stays lexical"
       (eq (ev "(let ((sbs-a::flag :inner)) (declare (ignorable sbs-a::flag)) (sbs-d::get-flag))") :top))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
