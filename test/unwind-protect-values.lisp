;;;; unwind-protect-values.lisp -- THE VALUES OF UNWIND-PROTECT ARE THE PROTECTED FORM'S.
;;;;
;;;;   ./modus --script test/unwind-protect-values.lisp        (any image; no threads)
;;;;
;;;; A form with one value came back from UNWIND-PROTECT with the other values of the last call
;;;; inside it.  Each check runs compiled and interpreted.

(defvar *fail* 0)
(defvar *checks* 0)
(defun chk (name got want)
  (setq *checks* (+ *checks* 1))
  (unless (equal got want)
    (setq *fail* (+ *fail* 1))
    (format t "  FAIL ~a: got ~s want ~s~%" name got want)))
(defun other-values () (values-list (loop for i from 100 below 121 collect i)))
(defun values-of (form) (funcall (compile nil `(lambda () (multiple-value-list ,form)))))

(defun all-checks ()
  ;; a form with one value does not come back with those of a call inside it
  (dolist (form '((progn (other-values) 0) (let ((x (other-values))) x) (car (list (other-values)))
                  (list (other-values)) (if (other-values) 5 6)))
    (let ((want (if (eq (car form) 'list) '((100)) (list (case (car form) (progn 0) (if 5) (t 100))))))
      (chk (list :one-value form) (values-of `(unwind-protect ,form (list 1))) want)
      (chk (list :one-value-more form) (values-of `(unwind-protect ,form (other-values))) want))))
(all-checks)
(format t "compiled: ~d checks, ~d failed~%" *checks* *fail*)
#+modus (progn (setq modus-int::*use-jit* nil) (all-checks))
(format t "and interpreted: ~d checks, ~d failed~%" *checks* *fail*)
(format t "unwind-protect-values: ~a~%" (if (eql *fail* 0) "PASS" "FAIL"))
(sb-ext:exit :code (if (eql *fail* 0) 0 1))
