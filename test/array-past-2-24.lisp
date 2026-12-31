;;;; test/array-past-2-24.lisp -- arrays of more than 2^24 elements, on a 64-bit processor with the heap for
;;;; them: their length, their last element, and what a collection leaves of them.  32 bits: refused.
(defvar *bad* 0) (defvar *n* 0) (defvar *v* nil)
(defun is (what want got) (incf *n*) (unless (equal got want) (incf *bad*) (format t "FAIL ~a => ~s, not ~s~%" what got want)))
(defparameter *wide* (> most-positive-fixnum (expt 2 40)))
(defparameter *k* (if *wide* (+ (expt 2 24) 77) 5000))
(defun ends (v x y) (setf (aref v 0) x (aref v (1- *k*)) y) (list (length v) (aref v 0) (aref v 1) (aref v (1- *k*))))
(defun collect () #+(or sbcl modus) (sb-ext:gc :full t))
;; bytes and objects, a collection between; nothing filled or searched: this runs under emulators too
(setq *v* (make-array *k* :element-type '(unsigned-byte 8)))
(is "bytes" (list *k* 7 0 200) (ends *v* 7 200)) (collect) (is "bytes, collected" (list *k* 7 0 200) (list (length *v*) (aref *v* 0) (aref *v* 1) (aref *v* (1- *k*))))
(setq *v* (make-array *k*)) (setf (aref *v* 1) :e) (is "any object" (list *k* 'a :e '(b)) (ends *v* 'a (list 'b)))
(is "past its end" :error (handler-case (aref *v* *k*) (error () :error))) (is "a string's length" *k* (length (make-string *k*)))
(setq *v* nil) (collect)
(is "a size past the limit" :error (handler-case (length (make-array (* 4 array-dimension-limit))) (error () :error)))
(format t "~d checks, ~d failed~%" *n* *bad*)
(when (/= *n* 6) (error "expected 6 checks, not ~d" *n*))
(if (= 0 *bad*) (format t "ARRAY-PAST-2-24 PASS~%") (error "ARRAY-PAST-2-24 FAIL"))
