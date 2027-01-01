;;;; sap-in-region.lisp -- A SAP IS AS BIG AS ITS HEADER SAYS.
;;;;
;;;;   ./modus --script test/sap-in-region.lisp
;;;;
;;;; A SAP took 16 bytes, but its header gives it 32 by the rule every walk of the heap uses
;;;; (translate-x64, SAP).  Copying only made it grow.  But a collection of the main heap walks
;;;; a worker's own heap IN PLACE, and there the walk stepped over the object after the SAP: a
;;;; cons whose pointer into the main heap was then never updated.  Here a worker makes a SAP and
;;;; such a cons side by side, waits while main collects, and looks where the cons points.

(defvar *target* (list 11 22 33))
(defvar *go* nil)
(defvar *ready* nil)
(defun with-sap ()  (let* ((s (make-sap 4096)) (c (cons *target* nil)) (d (cons 1 2)) (e (cons 3 4))) (list c s d e)))
(defun with-cons () (let* ((s (cons 7 8))      (c (cons *target* nil)) (d (cons 1 2)) (e (cons 3 4))) (list c s d e)))
(defun work (mk)
  (let ((r (funcall mk)))
    (setq *ready* t)
    (loop until *go* do (sleep 0.005))
    (let ((x (car (car r))))
      (cond ((eq x *target*) :same) ((consp x) :another-cons) (t :not-a-cons)))))
(defun churn () (dotimes (i 200000) (list i i i)))
(mapc #'compile '(with-sap with-cons work churn))

(defvar *ok* t)
(dolist (mk '(with-cons with-sap))
  (setq *go* nil *ready* nil)
  (let ((th (sb-thread:make-thread (lambda () (work mk)))))
    (loop until *ready* do (sleep 0.005))
    ;; the churn before moves the target; the churn after writes over where it was
    (dotimes (i 2) (churn) (sb-ext:gc) (churn))
    (setq *go* t)
    (let ((r (sb-thread:join-thread th)))
      (unless (eq r :same) (setq *ok* nil))
      (format t "  ~:[FAIL~;ok  ~] ~(~a~): the worker's cons points at ~(~a~)~%" (eq r :same) mk r))))
(format t "sap-in-region: ~a~%" (if *ok* "PASS" "FAIL"))
(sb-ext:exit :code (if *ok* 0 1))
