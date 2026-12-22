;;;; thread-abort-restart.lisp — a thread MAKE-THREAD started has an ABORT restart.
;;;;
;;;;   ./modus --script test/thread-abort-restart.lisp      Prints PASS or FAIL last.
;;;;
;;;; (ABORT) on a thread signalled CONTROL-ERROR: there was no restart.  micros' panic
;;;; handler ends with (ABORT CONDITION), so its control thread fell into the debugger hook
;;;; and closed the connection over and over.  On SBCL the thread's ABORT ends the thread.

(defvar *fail* 0)
(defvar *checks* 0)

(defun chk (name got want)
  (setq *checks* (+ *checks* 1))
  (if (equal got want)
      (format t "  ok   ~A = ~S~%" name got)
      (progn (setq *fail* (+ *fail* 1))
             (format t "  FAIL ~A: got ~S want ~S~%" name got want))))

(defun run (fn) (sb-thread:join-thread (sb-thread:make-thread fn) :default :aborted))

(chk "a thread has an ABORT restart"
     (run (lambda () (and (find-restart 'abort) t))) t)
(chk "(ABORT) ends the thread"
     (run (lambda () (handler-case (progn (abort) :fell-through)
                       (control-error () :control-error))))
     :aborted)
(chk "(ABORT condition) from a handler ends the thread"
     (run (lambda ()
            (handler-case
                (handler-bind ((simple-error (lambda (c) (abort c))))
                  (error "x"))
              (control-error () :control-error))))
     :aborted)
(chk "unwind-protect cleanups run on ABORT"
     (let ((cell (list nil)))
       (run (lambda () (unwind-protect (abort) (setf (car cell) :cleaned))))
       (car cell))
     :cleaned)
(chk "a thread's own ABORT restart is found first"
     (run (lambda () (restart-case (abort) (abort () :inner)))) :inner)
(chk "JOIN-THREAD without :DEFAULT signals on an aborted thread"
     (handler-case (sb-thread:join-thread (sb-thread:make-thread (lambda () (abort))))
       (error () :signalled))
     :signalled)
(chk "a normal thread still returns its value"
     (run (lambda () (+ 1 2))) 3)

(format t "~&~D checks, ~D failed~%~A~%" *checks* *fail* (if (zerop *fail*) "PASS" "FAIL"))
