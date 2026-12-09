;;;; test/cond-reg-index.lisp — condition types found through *%COND-REG-INDEX*:
;;;; TYPEP, SUBTYPEP, HANDLER-CASE and redefinition give the same answers with
;;;; hundreds of condition types defined, and two packages' same-named
;;;; conditions stay two types.
;;;; Run: ./modus --load test/cond-reg-index.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(define-condition cri-base (error) ((x :initarg :x :reader cri-x)))
(define-condition cri-kid (cri-base) ())
(check "TYPEP of a condition against its own type and its parent"
       (let ((c (make-condition 'cri-kid :x 1)))
         (and (typep c 'cri-kid) (typep c 'cri-base) (typep c 'error) (not (typep c 'warning)))))
(check "SUBTYPEP between condition types"
       (and (subtypep 'cri-kid 'cri-base) (subtypep 'cri-kid 'error) (not (subtypep 'cri-base 'cri-kid))))

(dotimes (i 300)
  (eval `(define-condition ,(intern (format nil "CRI-MANY-~d" i)) (cri-base) ())))
(check "with 300 more condition types, the first still resolves"
       (and (typep (make-condition 'cri-kid :x 2) 'cri-base) (subtypep 'cri-many-0 'cri-base)
            (subtypep 'cri-many-299 'error)))
(check "HANDLER-CASE selects by condition type"
       (eq (handler-case (error 'cri-many-150 :x 3) (cri-kid () :kid) (cri-base () :base)) :base))
(check "a non-condition type name is not a condition type"
       (and (typep 5 'integer) (not (typep 5 'cri-base)) (not (subtypep 'integer 'cri-base))))

(define-condition cri-redef (error) ())
(define-condition cri-redef (warning) ())
(check "a redefined condition takes its new parent"
       (and (subtypep 'cri-redef 'warning) (not (subtypep 'cri-redef 'error))))

(defpackage :cri-a (:use :cl))
(defpackage :cri-b (:use :cl))
(eval (read-from-string "(define-condition cri-a::oops (error) ())"))
(eval (read-from-string "(define-condition cri-b::oops (warning) ())"))
(check "two packages' OOPS are two condition types"
       (eval (read-from-string "(and (subtypep 'cri-a::oops 'error) (not (subtypep 'cri-a::oops 'warning)) (subtypep 'cri-b::oops 'warning) (not (subtypep 'cri-b::oops 'error)))")))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
