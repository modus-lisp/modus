;;;; test/known-calls.lisp -- the compiler remembers which operators are no macros, and which are.
;;;; A name may change from one to the other; every EVAL here is of the program as it then stands.
(defvar *bad* 0) (defvar *n* 0)
(defmacro is (want form)
  `(let ((got (handler-case ,form (error (e) (list :error (type-of e)))))) (incf *n*)
     (unless (equal got ,want) (incf *bad*) (format t "FAIL ~s => ~s, not ~s~%" ',form got ,want))))
(defun ev (x) (eval (copy-tree x)))
(defun kc (x) (list :function x))
(is '(:function 3) (ev '(let ((a 3)) (kc a))))
(ev '(fmakunbound 'kc)) (ev '(defmacro kc (x) `(list :macro ',x)))
(is '(:macro a) (ev '(let ((a 3)) (kc a))))
(ev '(fmakunbound 'kc)) (ev '(defun kc (x) (list :again x)))
(is '(:again 3) (ev '(let ((a 3)) (kc a))))
;; in one form: the local macro, then the function
(is '((:again 1) (:local 2) (:again 3)) (ev '(list (kc 1) (macrolet ((kc (x) `(list :local ,x))) (kc 2)) (kc 3))))
(is '((:local 2) (:again 3)) (ev '(list (macrolet ((kc (x) `(list :local ,x))) (kc 2)) (kc 3))))
(defmacro km (x) `(list :outer ,x))
(is '((:outer 1) (:flet 2) (:outer 3)) (ev '(list (km 1) (flet ((km (x) (list :flet x))) (km 2)) (km 3))))
(is '((:outer 1) (:labels 2) (:inner 3) (:outer 4))
    (ev '(list (km 1) (labels ((km (x) (list :labels x))) (km 2)) (macrolet ((km (x) `(list :inner ,x))) (km 3)) (km 4))))
;; a definition in the middle of a PROGN at top level
(is '((:f 1) (:m 1)) (ev '(progn (defun kp (x) (list :f x)) (defparameter *kp* (list (kp 1))) (fmakunbound 'kp)
                            (defmacro kp (x) `(list :m ,x)) (append *kp* (list (kp 1))))))
;; one name, two packages
(defpackage :kc-a (:use)) (defpackage :kc-b (:use))
(ev `(progn (defmacro ,(intern "TWO" :kc-a) (x) `(list :a ,x)) (defun ,(intern "TWO" :kc-b) (x) (list :b x))))
(is '((:b 1) (:a 2) (:b 3)) (ev `(list (,(intern "TWO" :kc-b) 1) (,(intern "TWO" :kc-a) 2) (,(intern "TWO" :kc-b) 3))))
(is '((:a 1) (:b 2) (:a 3)) (ev `(list (,(intern "TWO" :kc-a) 1) (,(intern "TWO" :kc-b) 2) (,(intern "TWO" :kc-a) 3))))
;; the forms the expander itself rewrites
(is '(2 9 (1 9 3) (0 9 (9))) (ev '(let ((v (vector 1 2 3)) (y 9)) (list (aref (the simple-vector v) 1) (setf (aref (the simple-vector v) 1) y) (coerce v 'list) `(0 ,y (,@(list y)))))))
;; collections while a big form is compiled: the memo is keyed by address
(is 2400 (ev `(let ((s 0)) (flet ((add (x) (incf s x))) ,@(loop repeat 400 collect '(progn (add (car (list 1))) (when t (add (length (make-string 2)))) (cond ((null s) (kc s)) (t (add (max 1 2 3)))))) s))))
(defmacro gcs (x) #+sbcl (sb-ext:gc) #-sbcl (make-array 300000) `(+ 1 ,x))
(is 40 (ev (let ((f 0)) (dotimes (i 40 f) (setq f `(gcs (identity ,f)))))))
(format t "~d checks, ~d failed~%" *n* *bad*)
(when (/= *n* 13) (error "expected 13 checks"))
(if (= 0 *bad*) (format t "KNOWN-CALLS PASS~%") (error "KNOWN-CALLS FAIL"))
