;;;; test/fn-ref-cell.lisp -- #'NAME reads NAME's definition of the moment, however it was made,
;;;; changed or removed, though the site keeps what it found; and it is not a lookup by name.
;;;; Run: ./modus --load test/fn-ref-cell.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defun frc-a (x) (list :a x))
(defun frc-b (x) (list :b x))
(defun get-a () #'frc-a)
(defun get-b () #'frc-b)
(defun map-a (l) (mapcar #'frc-a l))
(dotimes (i 50) (get-a) (get-b) (map-a '(1)))                      ; warm: cells filled, sites hot

(check "#'NAME is EQ to its FDEFINITION and SYMBOL-FUNCTION"
       (and (eq (get-a) (fdefinition 'frc-a)) (eq (get-a) (symbol-function 'frc-a)) (eq (get-a) (get-a))))
(check "two names keep their own functions"
       (and (equal (funcall (get-a) 1) '(:a 1)) (equal (funcall (get-b) 1) '(:b 1)) (equal (map-a '(1 2)) '((:a 1) (:a 2)))))
(let ((old (get-a)))
  (eval '(defun frc-a (x) (list :a2 x)))
  (check "after a DEFUN again: the new definition, from every site"
         (and (equal (funcall (get-a) 1) '(:a2 1)) (equal (map-a '(1)) '((:a2 1))) (eq (get-a) (fdefinition 'frc-a))))
  (check "a #'NAME taken before still calls the old one" (equal (funcall old 1) '(:a 1))))
(let ((old (get-a)))
  (setf (fdefinition 'frc-a) (lambda (x) (cons :wrapped (funcall old x))))
  (check "the wrapper idiom over #'NAME does not recurse"
         (and (equal (funcall (get-a) 1) '(:wrapped :a2 1)) (eq (get-a) (fdefinition 'frc-a)))))
(setf (symbol-function 'frc-a) #'frc-b)
(check "(SETF SYMBOL-FUNCTION)" (and (eq (get-a) (get-b)) (equal (map-a '(1)) '((:b 1)))))
(fmakunbound 'frc-a)
(check "FMAKUNBOUND: signals UNDEFINED-FUNCTION, each time, naming it"
       (loop repeat 3 always (handler-case (progn (get-a) nil)
                               (undefined-function (c) (eq (cell-error-name c) 'frc-a)))))
(eval '(defun frc-a (x) (list :a3 x)))
(check "defined again after FMAKUNBOUND" (and (equal (funcall (get-a) 1) '(:a3 1)) (equal (map-a '(1)) '((:a3 1)))))
(dotimes (i 5)
  (eval `(defun frc-a (x) (list ,i x)))
  (unless (equal (map-a '(9)) (list (list i 9))) (check (format nil "redefinition ~d is seen" i) nil)))

(defgeneric frc-g (x))
(defmethod frc-g ((x integer)) :int)
(defun get-g () #'frc-g)
(dotimes (i 50) (get-g))
;; Not checked, modus differs from SBCL here with or without the cell: #'G is not EQ to
;; (FDEFINITION 'G) for a generic function, and #'NAME in a compiled function, NAME not yet
;; defined, answers a late-binding stub instead of signalling UNDEFINED-FUNCTION.
(check "a generic function's #' is a generic function"
       (and (typep (get-g) 'generic-function) (eq (funcall (get-g) 1) :int)))
(defmethod frc-g ((x string)) :string)
(check "... and sees a method added later" (eq (funcall (get-g) "s") :string))

(defpackage "FRC-P1" (:use "COMMON-LISP")) (defpackage "FRC-P2" (:use "COMMON-LISP"))
(eval (read-from-string "(progn (defun frc-p1::same () 1) (defun frc-p2::same () 2) (defun frc-p1::ref () #'frc-p1::same) (defun frc-p2::ref () #'frc-p2::same))"))
(check "one name in two packages is two functions"
       (loop repeat 5 always (and (eql 1 (funcall (funcall (read-from-string "frc-p1::ref"))))
                                  (eql 2 (funcall (funcall (read-from-string "frc-p2::ref")))))))
(defun later-ref () #'frc-later)
(eval '(defun frc-later () :later))
(check "a name defined after the function that refers to it is found"
       (eq :later (funcall (later-ref))))
(check "FLET and LABELS still shadow"
       (equal '(:flet :labels) (list (flet ((frc-a (x) x :flet)) (funcall #'frc-a 1)) (labels ((frc-a (x) x :labels)) (funcall #'frc-a 1)))))

;; through a compiled file, loaded twice: the site's memory is not part of the file
(let* ((src (format nil "/tmp/modus-fn-ref-cell-~36r.lisp" (random (expt 2 60) (make-random-state t)))))
  (with-open-file (o src :direction :output :if-exists :supersede)
    (format o "(in-package \"COMMON-LISP-USER\")~%(defun frc-f () #'frc-b)~%(dotimes (i 20) (frc-f))~%"))
  (let ((fasl (compile-file src)))
    (check "in a compiled file" (and (load fasl) (eq (frc-f) (fdefinition 'frc-b))))
    (eval '(defun frc-b (x) (list :b2 x)))
    (check "... after a redefinition" (equal (funcall (frc-f) 1) '(:b2 1)))
    (check "... and loaded again" (and (load fasl) (equal (funcall (frc-f) 1) '(:b2 1)) (eq (frc-f) (fdefinition 'frc-b))))
    (ignore-errors (delete-file fasl)) (ignore-errors (delete-file src))))

(defun frc-loop (n) (let ((k 0)) (dotimes (i n k) (when (eq #'frc-b #'frc-a) (incf k)))))
(frc-loop 1000)
(let ((t0 (get-internal-run-time)))
  (frc-loop 500000)
  (let ((ns (/ (* 1e9 (/ (- (get-internal-run-time) t0) internal-time-units-per-second)) 1000000)))
    (format t "~&  note  ~,1f ns a #'NAME~%" ns)
    (check "a #'NAME takes under 60 ns" (< ns 60))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
