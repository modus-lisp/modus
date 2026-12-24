;;;; thread-exits.lisp — nothing leaves a thread but its function's value.
;;;;
;;;;   ./modus --script test/thread-exits.lisp      Prints THREAD EXITS: PASS or FAIL last.
;;;;
;;;; A RETURN-FROM out of a thread's function to the code that made the thread,
;;;; an error whose report fails, and an exit made BY the report: each ends the
;;;; thread, JOIN-THREAD says it did not finish normally, and main goes on.  The
;;;; last one stopped the process (exit 70): the line about what escaped prints
;;;; the condition's arguments, and an exit out of that had no handler left.

(defvar *fail* 0)
(defvar *checks* 0)

(defun chk (name got want)
  (setq *checks* (+ *checks* 1))
  (if (equal got want)
      (format t "  ok   ~A = ~S~%" name got)
      (progn (setq *fail* (+ *fail* 1))
             (format t "  FAIL ~A: got ~S want ~S~%" name got want)))
  (finish-output))

(defun run (fn) (sb-thread:join-thread (sb-thread:make-thread fn) :default :ended))

(defclass shy () ())
(defvar *leave* nil)
(defmethod print-object ((o shy) s) (declare (ignore s)) (funcall *leave*))
(define-condition report-errs (error) ()
  (:report (lambda (c s) (declare (ignore c s)) (error "in the report"))))
(define-condition report-leaves (error) ()
  (:report (lambda (c s) (declare (ignore c s)) (funcall *leave*))))
(define-condition no-error (condition) ())

(defun raise-shy ()
  ;; not an ERROR: it passes the thread's SERIOUS-CONDITION handler and is
  ;; reported at the bottom of the thread, arguments printed
  (error 'simple-condition :format-control "q"
                           :format-arguments (list (make-instance 'shy))))

(chk "a normal thread returns its value" (run (lambda () (+ 1 2))) 3)
(chk "and one that returns NIL is not taken for one that left" (run (lambda () nil)) nil)
(chk "RETURN-FROM to main's block ends the thread, and main goes on"
     (block out (list :went-on (run (lambda () (return-from out :left)))))
     '(:went-on :ended))
(chk "JOIN-THREAD without :DEFAULT signals for it"
     (block out
       (handler-case (sb-thread:join-thread
                      (sb-thread:make-thread (lambda () (return-from out :left))))
         (sb-thread:join-thread-error () :signalled)))
     :signalled)
(chk "ERROR on a condition that is no error" (run (lambda () (error 'no-error))) :ended)
(chk "an error whose report signals one" (run (lambda () (error 'report-errs))) :ended)
(chk "an error whose report leaves for main's block"
     (block out
       (setq *leave* (lambda () (return-from out :left)))
       (list :went-on (run (lambda () (error 'report-leaves)))))
     '(:went-on :ended))
(chk "a condition argument whose PRINT-OBJECT signals"
     (progn (setq *leave* (lambda () (error "no print"))) (run #'raise-shy))
     :ended)
(chk "a condition argument whose PRINT-OBJECT leaves for main's block"
     (block out
       (setq *leave* (lambda () (return-from out :left)))
       (list :went-on (run #'raise-shy)))
     '(:went-on :ended))
(chk "main's exit state is untouched"
     (list modus-int::*catch-active* modus-int::*catch-tag* modus-int::*catch-value*
           modus-int::*catch-values*)
     '(nil nil nil nil))
(chk "main's handlers and exits still work"
     (list (handler-case (error "mine") (error (e) (princ-to-string e)))
           (catch :m (throw :m :caught))
           (block b (funcall (lambda () (return-from b :left)))))
     '("mine" :caught :left))

(format t "~&~D checks, ~D failed~%THREAD EXITS: ~A~%" *checks* *fail*
        (if (zerop *fail*) "PASS" "FAIL"))
