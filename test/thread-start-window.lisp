;;;; A started thread runs on ITS OWN per-thread window from its first instruction.
;;;; AArch64 cloned without CLONE_SETTLS: the child ran %THR-TRAMPOLINE's first calls
;;;; on the spawner's window while the spawner's ack loop was calling too, and the
;;;; argument count lives in the window there -- a child read the spawner's count,
;;;; went to %WRONG-NARGS with no heap of its own, and the process died at a garbage
;;;; PC.  Any thread that lived a few ms while main polled, slept or joined did it.
;;;;   modus --script test/thread-start-window.lisp   => "THREAD-START-WINDOW PASS"
(defvar *fail* 0)
(defun busy (k) (let ((s 0)) (dotimes (i k) (setf s (logxor s i))) s))
(defun check (name got want)
  (unless (equal got want) (incf *fail*) (format t "FAIL ~a: got ~s want ~s~%" name got want)))
(dotimes (round 20)
  ;; a worker that sleeps while main polls with calls of other arities
  (let ((th (sb-thread:make-thread (lambda () (sleep 0.02) (modus-int::%tls-installed-p)))))
    (loop while (sb-thread:thread-alive-p th) do (busy 1000))
    (check "sleeping worker has its own window" (sb-thread:join-thread th) 1))
  ;; a worker that computes while main blocks in JOIN-THREAD
  (let ((th (sb-thread:make-thread (lambda () (busy 300000) (list (modus-int::%tls-installed-p) :done)))))
    (check "busy worker joined" (sb-thread:join-thread th) '(1 :done))))
;; four at once, consing past a region refill
(check "four consing workers"
       (mapcar #'sb-thread:join-thread
               (loop repeat 4 collect (sb-thread:make-thread
                                       (lambda () (let ((l nil)) (dotimes (i 100000) (push i l)) (length l))))))
       '(100000 100000 100000 100000))
(format t "THREAD-START-WINDOW ~a (~d failures)~%" (if (zerop *fail*) "PASS" "FAIL") *fail*)
(modus-int::sys-exit (if (zerop *fail*) 0 1))
