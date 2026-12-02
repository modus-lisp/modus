;;;; test/setjmp-live-temps.lisp -- a value held across a HANDLER-CASE / CATCH survives its landing.
;;;;   modus --script test/setjmp-live-temps.lisp   => SETJMP-LIVE-TEMPS PASS
;;;;
;;;; (SETF (CAR BOX) (HANDLER-CASE ...)) keeps BOX in a temp register while the HANDLER-CASE runs.  A temp
;;;; survives a call, but a LONGJMP lands with whatever the thrower left there: the store went through
;;;; NIL (a memory fault), and a thread that ended by an error or ABORT-THREAD died instead of reporting
;;;; it to JOIN-THREAD.  The handler-case now keeps its live temps on the stack for its whole extent
;;;; (compiler.lisp %EMIT-SETJMP).  Every expected value is SBCL's.
(defvar *fails* 0)
(defun check (name got want)
  (if (equal got want)
      (format t "ok   ~A~%" name)
      (progn (setq *fails* (+ *fails* 1)) (format t "FAIL ~A: ~S, want ~S~%" name got want))))

(defun car-error () (let ((box (list 1 2))) (setf (car box) (handler-case (error "x") (error () 5))) box))
(defun car-throw () (let ((box (list 1 2))) (setf (car box) (catch 'k (throw 'k 7))) box))
(defun cdr-error () (let ((box (list 1 2))) (setf (cdr box) (handler-case (error "x") (error () 9))) box))
(defun car-normal () (let ((box (list 1 2))) (setf (car box) (handler-case 5 (error () 6))) box))
(defun nested () (let ((a (list 0)) (b (list 0)))
                   (setf (car a) (handler-case (progn (setf (car b) (catch 'q (throw 'q 3))) (error "y"))
                                   (error () (+ 10 (car b)))))
                   (list a b)))
(defun out-of-body () (block out (let ((box (list 1 2)))
                                   (setf (car box) (handler-case (return-from out (list :left box)) (error () 0)))
                                   box)))
(defun run-all ()
  (list (car-error) (car-throw) (cdr-error) (car-normal) (nested) (out-of-body)))
(defvar *want* '((5 2) (7 2) (1 . 9) (5 2) ((13) (3)) (:left (1 2))))

(check "cold" (run-all) *want*)
(dotimes (i 100) (run-all))
(check "warm" (run-all) *want*)

#+(or modus sbcl)
(when (find-package "SB-THREAD")
  (flet ((in-thread (fn) (sb-thread:join-thread (sb-thread:make-thread fn) :default :default)))
    (check "in a thread" (in-thread #'run-all) *want*)
    (check "abort-thread's join" (in-thread (lambda () (sb-thread:abort-thread) 1)) :default)
    ;; modus only: SBCL's --script ends the process on a thread's unhandled error
    #+modus
    (check "an error reaches the joiner"
           (handler-case (sb-thread:join-thread (sb-thread:make-thread (lambda () (error "boom"))))
             (error () :signalled))
           :signalled)))

(format t "~&SETJMP-LIVE-TEMPS ~A~%" (if (zerop *fails*) "PASS" "FAIL"))
