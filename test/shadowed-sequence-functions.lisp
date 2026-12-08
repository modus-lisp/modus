;;;; A package's own FILL, REPLACE, LENGTH, EVERY and SOME -- shadowing Common Lisp's -- are
;;;; the functions its code calls, however the call is written.  The compiler open-codes
;;;; Common Lisp's; it used to do that for any operator SPELLED like them.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defpackage :ssf-test (:use :cl) (:shadow #:fill #:replace #:length #:every #:some))
(in-package :ssf-test)
(defun fill (&rest a) (declare (ignore a)) :my-fill)
(defun replace (&rest a) (declare (ignore a)) :my-replace)
(defun length (&rest a) (declare (ignore a)) :my-length)
(defun every (&rest a) (declare (ignore a)) :my-every)
(defun some (&rest a) (declare (ignore a)) :my-some)

(defmacro same (name want lambda &rest args)
  `(let ((got (handler-case (funcall (compile nil ',lambda) ,@args)
                (error (c) (list :error (princ-to-string c))))))
     (cl-user::check ,name (equal got ,want))
     (unless (equal got ,want) (format t "~&        want ~s~%        got  ~s~%" ,want got))))

(same "FILL with keyword bounds" :my-fill
      (lambda (v) (fill v nil :start 0 :end 66)) (make-array 5 :fill-pointer 0))
(same "FILL, no keywords" :my-fill (lambda (v) (fill v nil)) (make-array 3))
(same "FILL over a declared simple vector" :my-fill
      (lambda (v) (declare (type (simple-array t (*)) v)) (fill v nil :start 0 :end 2)) (make-array 3))
(same "REPLACE with keyword bounds" :my-replace
      (lambda (a b) (replace a b :start1 0 :end1 2)) (make-array 3) (make-array 3))
(same "REPLACE over declared simple vectors" :my-replace
      (lambda (a b) (declare (type (simple-array t (*)) a b)) (replace a b)) (make-array 3) (make-array 3))
(same "LENGTH of a declared simple vector" :my-length
      (lambda (v) (declare (type (simple-array t (*)) v)) (length v)) (make-array 3))
(same "EVERY over a declared simple vector" :my-every
      (lambda (v) (declare (type (simple-array t (*)) v)) (every #'identity v)) (make-array 3))
(same "SOME over a declared simple vector" :my-some
      (lambda (v) (declare (type (simple-array t (*)) v)) (some #'identity v)) (make-array 3))

(in-package :cl-user)
(defmacro same-cl (name want form)
  `(let ((got (handler-case (funcall (compile nil '(lambda () ,form)))
                (error (c) (list :error (princ-to-string c))))))
     (check ,name (equalp got ,want))
     (unless (equalp got ,want) (format t "~&        want ~s~%        got  ~s~%" ,want got))))
(same-cl "Common Lisp's FILL still fills" #(0 7 7 0)
         (fill (make-array 4 :initial-element 0) 7 :start 1 :end 3))
(same-cl "Common Lisp's REPLACE still replaces" #(1 2 0)
         (replace (make-array 3 :initial-element 0) '(1 2) :start1 0))
(same-cl "Common Lisp's FILL past the fill pointer still refuses" :refused
         (handler-case (progn (fill (make-array 5 :fill-pointer 0) nil :end 3) :filled)
           (error () :refused)))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
