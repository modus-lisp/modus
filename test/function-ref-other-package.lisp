;;; #'OTHER::F inside this package's own F is OTHER's F, not a self-reference (compiler.lisp
;;; %E2-FN-IN-MODULE-P).  On the 32-bit native tiers it was wrapped as if it were a code address
;;; and the call jumped into the heap.  Prints ((:A 1 2) ((:A 3)) (:A 4) (:B 5)).
(defpackage :fnref-a (:use :cl)) (defpackage :fnref-b (:use :cl))
(defun fnref-a::callee (&rest a) (cons :a a))
(defun fnref-b::callee (&rest a) (apply #'fnref-a::callee a))
(defun fnref-b::two (x) (mapcar #'fnref-a::callee (list x)))
(progn (defun fnref-b::late (x) (funcall #'fnref-a::later x)) (defun fnref-b::later (x) (list :b x)))
(defun fnref-a::later (x) (list :a x))
(print (list (fnref-b::callee 1 2) (fnref-b::two 3) (fnref-b::late 4) (fnref-b::later 5)))
(terpri)
