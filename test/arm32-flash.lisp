;;;; test/arm32-flash.lisp -- writes the pea test/arm32-flash.py puts in a board's flash.
;;;;   HOSTED-IMAGE --eval '(defvar *out* "DIR/")' --load test/arm32-flash.lisp

(load (merge-pathnames "../lib/pea.lisp" *load-truename*))
(require "asdf")

(defun put (rel text)
  (let ((p (concatenate 'string *out* "flashlib/" rel)))
    (ensure-directories-exist p)
    (with-open-file (s p :direction :output :if-exists :supersede) (write-string text s))))

;; FLASHLIB needs two systems of its own .asd; the locks and the unset variable are what
;; natrium's first install on a board without files or threads fell over
(put "flashlib.asd" "(defsystem \"flashlib\" :depends-on (\"flashlib/mid\")
  :components ((:module \"src\" :components ((:file \"top\")))))
(defsystem \"flashlib/low\" :components ((:module \"src\" :components ((:file \"low\")))))
(defsystem \"flashlib/mid\" :depends-on (\"flashlib/low\") :components ((:module \"src\" :components ((:file \"mid\")))))
")
(put "src/low.lisp" "(defpackage :flashlib (:use :cl) (:export #:run #:unset #:never #:locked))
(in-package :flashlib)
(defvar *lock* (sb-thread:make-mutex :name \"flashlib\"))
(defvar *unset*)
(defstruct point (x 1) (y 2))
(defun low (n) (let ((p (make-point :x n))) (list (point-x p) (point-y p))))
(defun locked () (sb-thread:with-mutex (*lock*) :locked))
")
(put "src/mid.lisp" "(in-package :flashlib)
(defmacro twice (x) `(* 2 ,x))
(defun mid (n) (mapcar (lambda (v) (twice (+ v n))) (low n)))
(defun unset () (handler-case (list :set *unset*) (unbound-variable () :unbound)))
")
(put "src/top.lisp" "(in-package :flashlib)
(defun run (n) (list (mid n) (format nil \"~r\" n) (position #\\c \"abcd\")))
(defun never () (list :never \"not called before the core was saved\"))
")

(let ((lib (concatenate 'string *out* "flashlib/")) (out (concatenate 'string *out* "flashlib.pea")))
  (pushnew lib asdf:*central-registry* :test #'equal)
  (pea-pack out lib :name "flashlib" :systems '("flashlib")
                    :layers (list (pea-mvm-layer lib '("flashlib"))))
  (format t "~&PEA ~d~%" (length (%pea-read-file out))))
