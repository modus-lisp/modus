;;;; test/shared-constants.lisp -- standard macros that write a constant out twice.
;;;;   modus --non-interactive --load test/shared-constants.lisp   => SHARED-CONSTANTS PASS, exit 0
;;;; A record of compiled code cannot hold two constants that share a list, and keeps the form as
;;;; source.  ETYPECASE, CTYPECASE, HANDLER-CASE, ASSERT and DEFMETHOD each made such a pair, and the
;;;; functions they are in were compiled again at every load (compiler.lisp %UNSHARED-COPY).
(defvar *bad* 0)
(defvar *file* (format nil "~ashared-constants-~d.lisp"
                       (let ((d (or #-sbcl (modus-int::%cli-getenv "TMPDIR") "/tmp"))) (concatenate 'string d "/"))
                       (get-universal-time)))
(defvar *forms*
  '((defun sc-etype (x) (etypecase x (null :null) ((vector (unsigned-byte 8)) :octets) ((or string (integer 0 9)) :other)))
    (defun sc-ctype (x) (ctypecase x (null :null) ((or string (integer 0 9)) :other)))
    (defun sc-hcase (f) (handler-case (funcall f) ((or warning type-error) (c) (type-of c)) (error () :error)))
    (defun sc-assert (x) (assert (member x '(1 2))) x)
    (defun sc-assert2 (x) (assert (member x '((a b) (c d)) :test 'equal) (x) "bad: ~a" x) x)
    (defmethod sc-method ((x integer) &key (style '(:gravity :center))) (list x style))))
(defun sources () #-sbcl (getf (modus-int::fasl-stats) :sources) #+sbcl 0)
(defun check (name got want)
  (unless (equal got want) (incf *bad*) (format t "~&FAIL ~a: ~s~%  want ~s~%" name got want)))
(with-open-file (o *file* :direction :output :if-exists :supersede)
  (with-standard-io-syntax (dolist (f *forms*) (print f o))))
;; twice: recorded, then replayed from the record
(dotimes (pass 2)
  (let ((before (sources)))
    (load *file*)
    (check (list :kept-as-source pass) (- (sources) before) 0))
  (check :etypecase (mapcar 'sc-etype (list nil (make-array 2 :element-type '(unsigned-byte 8)) "a" 7)) '(:null :octets :other :other))
  (check :expected (handler-case (sc-etype 'q) (type-error (c) (list (type-error-datum c) (typep "s" (type-error-expected-type c)) (typep 'q (type-error-expected-type c)))))
         '(q t nil))
  (check :ctypecase (list (sc-ctype nil) (sc-ctype 3)
                          (let ((new "s")) (handler-bind ((type-error (lambda (c) (store-value new c)))) (sc-ctype 'q))))
         '(:null :other :other))
  (check :handler-case (list (sc-hcase (lambda () 1)) (sc-hcase (lambda () (error 'type-error :datum 1 :expected-type 'cons))) (sc-hcase (lambda () (error "x"))))
         '(1 type-error :error))
  (check :assert (list (sc-assert 2) (handler-case (sc-assert 3) (error (c) (and (search "MEMBER" (princ-to-string c)) t)))) '(2 t))
  (check :assert2 (list (sc-assert2 '(a b)) (handler-case (sc-assert2 3) (error (c) (princ-to-string c)))) '((a b) "bad: 3"))
  (check :method (list (sc-method 1) (sc-method 1 :style 2)) '((1 (:gravity :center)) (1 2))))
;; a literal that is circular is still an assertion's to test
(let ((l (list 1 2))) (setf (cddr l) l)
  (check :circular (funcall (compile nil `(lambda (x) (assert (eq x ',l)) (car x))) l) 1))
(delete-file *file*)
(format t "~&SHARED-CONSTANTS ~a~%" (if (zerop *bad*) "PASS" "FAIL"))
(unless (zerop *bad*) (error "shared-constants: ~d failed" *bad*))
