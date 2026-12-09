;;;; (SETF NAME) functions found through the registry's index: the newest definition
;;;; wins, a site compiled before the definition finds it, two packages' (SETF FOO) are
;;;; two functions, and places that are no (SETF NAME) function still store.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defun sfl-cell (c) (car c))
(defun (setf sfl-cell) (v c) (setf (car c) (list :first v)))
(check "a (SETF NAME) function is called"
       (equal (let ((c (list 0))) (setf (sfl-cell c) 1) c) '((:first 1))))

(defun (setf sfl-cell) (v c) (setf (car c) (list :second v)))
(check "the newest definition wins"
       (equal (let ((c (list 0))) (setf (sfl-cell c) 2) c) '((:second 2))))

(defun sfl-early (c) (setf (sfl-late c) 3) c)       ; compiled before (SETF SFL-LATE) exists
(defun sfl-late (c) (car c))
(defun (setf sfl-late) (v c) (setf (car c) (list :late v)))
(check "a site compiled before the definition finds it"
       (equal (sfl-early (list 0)) '((:late 3))))

(defpackage :sfl-a (:use :cl))
(defpackage :sfl-b (:use :cl))
(eval (read-from-string "(defun (setf sfl-a::acc) (v c) (setf (car c) (list :a v)))"))
(eval (read-from-string "(defun (setf sfl-b::acc) (v c) (setf (car c) (list :b v)))"))
(check "two packages' (SETF ACC) are two functions"
       (equal (eval (read-from-string
                     "(let ((x (list 0)) (y (list 0))) (setf (sfl-a::acc x) 1) (setf (sfl-b::acc y) 2) (list x y))"))
              '(((:a 1)) ((:b 2)))))

(check "ordinary places still store"
       (let ((v (vector 1 2)) (l (list 1 2)) (h (make-hash-table)))
         (setf (aref v 0) :a (car l) :b (gethash 1 h) :c)
         (equal (list (aref v 0) (car l) (gethash 1 h)) '(:a :b :c))))

(check "FDEFINITION of (SETF NAME)"
       (functionp (fdefinition '(setf sfl-cell))))

(dotimes (i 300) (eval `(defun (setf ,(intern (format nil "SFL-MANY-~d" i))) (v c) (setf (car c) v))))
(check "many (SETF NAME) functions, the last one called"
       (equal (eval (read-from-string "(let ((c (list 0))) (setf (sfl-many-299 c) :z) c)")) '(:z)))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
