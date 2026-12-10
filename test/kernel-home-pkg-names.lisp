;;;; test/kernel-home-pkg-names.lisp — %KERNEL-HOME-PKG-NAME-P: which packages
;;;; the image defines functions in, asked by every %USER-OWN-FUNCTION-P.  The
;;;; same answers as the specs give, and cheap: it rebuilt every kernel
;;;; package's export list per call (12.7 us).
;;;; Run: ./modus --load test/kernel-home-pkg-names.lisp
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(if (not (find-package "MODUS-INT"))
    (format t "~&  skip  not a modus image~%")
    (let ((f (find-symbol "%KERNEL-HOME-PKG-NAME-P" "MODUS-INT"))
          (specs (funcall (find-symbol "%KERNEL-PACKAGE-SPECS" "MODUS-INT"))))
      (check "every runtime package is a kernel home"
             (every (lambda (n) (funcall f n))
                    '("MODUS-INT" "COMMON-LISP" "MODUS.ASM" "MODUS.RUNTIME" "MODUS.MVM.X64" "MODUS.MVM.I386")))
      (check "every package of %KERNEL-PACKAGE-SPECS is one"
             (every (lambda (s) (funcall f (car s))) specs))
      (check "a fresh copy of a name is one (the test is STRING=, not EQ)"
             (funcall f (copy-seq "MODUS.RUNTIME")))
      (check "a program's packages are not"
             (notany (lambda (n) (funcall f n)) '("CL-USER" "COMMON-LISP-USER" "KEYWORD" "TV" "MODUS" "modus-int" "")))
      (check "NIL is not, and the answers are T or NIL"
             (and (null (funcall f nil)) (eq (funcall f "MODUS-INT") t)))
      (defpackage "KHPN-OWN" (:use "COMMON-LISP"))
      (eval (read-from-string "(defun khpn-own::car-ish (x) (list :mine x))"))
      (check "a program function named like an intrinsic is still its own"
             (equal (eval (read-from-string "(khpn-own::car-ish 1)")) '(:mine 1)))
      (let ((t0 (get-internal-run-time)))
        (dotimes (i 100000) (funcall f "TV"))
        (check "100,000 misses take under 100 ms"
               (< (- (get-internal-run-time) t0) (* 0.1 internal-time-units-per-second))))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
