;;;; test/undefined-names.lisp -- a call of an undefined function names it, and its restarts work.
;;;;   => UNDEFINED-NAMES PASS, exit 0
;;;; The native tiers (i386, PowerPC, arm32, riscv64) reported "The function NIL is undefined".
(defvar *bad* 0)
(defun check (name got want)
  (unless (equal got want) (incf *bad*) (format t "~&FAIL ~a: ~s, want ~s~%" name got want)))
(defun call-it (a) (list :got (no-such-function a 2 3 4 5 6)))
(defun name-of (f) (handler-case (funcall f) (undefined-function (e) (cell-error-name e))))
(check "name" (name-of (lambda () (call-it 1))) 'no-such-function)
(check "again" (name-of (lambda () (call-it 1))) 'no-such-function)
(check "use-value"
       (handler-bind ((undefined-function (lambda (e) (declare (ignore e)) (invoke-restart 'use-value #'list))))
         (call-it 1))
       '(:got (1 2 3 4 5 6)))
(check "defined by the handler"
       (handler-bind ((undefined-function
                        (lambda (e) (declare (ignore e))
                          (setf (symbol-function 'no-such-function) (lambda (&rest r) (reverse r)))
                          (invoke-restart 'continue))))
         (call-it 1))
       '(:got (6 5 4 3 2 1)))
(check "defined now" (call-it 0) '(:got (6 5 4 3 2 0)))
(defun no-such-function (&rest r) (length r))
(check "defined again" (call-it 0) '(:got 6))
(format t "~&UNDEFINED-NAMES ~:[FAIL~;PASS~]~%" (zerop *bad*))
#+modus (sb-ext:exit :code (if (zerop *bad*) 0 1) :abort t)
