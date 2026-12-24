;;;; test/condition-survives-signalling.lisp -- a HANDLER-CASE gets the condition that was signalled,
;;;; whatever other conditions came and went on the way to it.
;;;;   => CONDITION-SURVIVES-SIGNALLING PASS, exit 0
;;;; The condition goes to the handler in a global.  One signalled meanwhile -- by a HANDLER-BIND
;;;; function, or by code compiled on first use -- replaced it: a call of an undefined NOSUCHFN was
;;;; reported as "undefined function: MODUS-INT::%SBS-SETOPT".
(defvar *bad* 0)
(defun check (name got want)
  (unless (equal got want) (incf *bad*) (format t "~&FAIL ~a: ~s, want ~s~%" name got want)))
(defun noise (c) (declare (ignore c)) (ignore-errors (error "noise")) nil)
(defun opaque (x) x)
(check "error" (handler-case (handler-bind ((error (function noise))) (error "signal"))
                 (error (e) (princ-to-string e))) "signal")
(check "catch-all" (handler-case (handler-bind ((error (function noise))) (error "signal"))
                     (t (e) (princ-to-string e))) "signal")
(check "beside a signal nobody handles"
       (handler-case (handler-bind ((error (lambda (c) (declare (ignore c)) (signal "more noise")))) (error "signal"))
         (error (e) (princ-to-string e))) "signal")
(check "cerror beside one"
       (handler-case (handler-bind ((error (lambda (c) (declare (ignore c)) (signal "more noise")))) (cerror "go on" "signal"))
         (error (e) (princ-to-string e))) "signal")
(check "cerror" (handler-case (handler-bind ((error (function noise))) (cerror "go on" "signal"))
                  (error (e) (princ-to-string e))) "signal")
(check "from the runtime" (handler-case (handler-bind ((error (function noise))) (car (opaque 5)))
                            (type-error (e) (type-error-datum e)) (error (e) (princ-to-string e))) 5)
(format t "~&CONDITION-SURVIVES-SIGNALLING ~:[FAIL~;PASS~]~%" (zerop *bad*))
#+modus (sb-ext:exit :code (if (zerop *bad*) 0 1) :abort t)
