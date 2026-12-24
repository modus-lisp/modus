;;;; test/worker-restart-case.lisp -- RESTART-CASE around a signal, on a worker.
;;;;
;;;;   ./modus --script test/worker-restart-case.lisp      (and sbcl --script)
;;;;
;;;; A RESTART-CASE whose form is a call of ERROR, SIGNAL, CERROR or WARN notes that its
;;;; restarts go with that condition, and WITH-CONDITION-RESTARTS notes the same.  Both
;;;; lists were main's, not each thread's own, so on a worker the note was refused and the
;;;; handler got that error in place of the one signalled.  Reading an unbound variable
;;;; is such a RESTART-CASE.
(defvar *fail* 0)
(defvar *checks* 0)
(defvar *u*)
(defun chk (name got want)
  (incf *checks*)
  (if (equal got want) (format t "  ok   ~A~%" name)
      (progn (incf *fail*) (format t "  FAIL ~A: got ~S want ~S~%" name got want))))
(defun th (f)
  (handler-case (sb-thread:join-thread (sb-thread:make-thread f)) (error () :thread-died)))
(defmacro def-case (name want form)
  `(progn (chk ,(concatenate 'string name ", worker") (th (lambda () ,form)) ,want)
          (chk ,(concatenate 'string name ", main") ,form ,want)))
(def-case "an unbound variable" :unbound
  (handler-case *u* (unbound-variable () :unbound) (error () :other)))
(def-case "SYMBOL-VALUE of one" :unbound
  (handler-case (symbol-value '*u*) (unbound-variable () :unbound) (error () :other)))
(def-case "USE-VALUE" 7
  (handler-bind ((unbound-variable (lambda (c) (use-value 7 c)))) *u*))
(def-case "ERROR in a RESTART-CASE" :type
  (handler-case (restart-case (error 'type-error :datum 1 :expected-type 'cons) (foo () 1))
    (type-error () :type) (error () :other)))
(def-case "its restart, by condition" '(foo 3)
  (handler-bind ((type-error (lambda (c) (invoke-restart (find-restart 'foo c) 3))))
    (restart-case (error 'type-error :datum 1 :expected-type 'cons) (foo (x) (list 'foo x)))))
(def-case "CERROR" :continued
  (handler-bind ((error #'continue)) (cerror "a" "b") :continued))
(def-case "WITH-CONDITION-RESTARTS" '(t nil)
  (let ((c1 (make-condition 'error)) (c2 (make-condition 'error)))
    (restart-case
        (with-condition-restarts c1 (list (find-restart 'foo))
          (list (and (find-restart 'foo c1) t) (find-restart 'foo c2)))
      (foo () 1))))
(format t "~D checks, ~D failed~%WORKER-RESTART-CASE: ~A~%" *checks* *fail* (if (zerop *fail*) "PASS" "FAIL"))
