;;;; stw-start-thread.lisp -- THREADS START WHILE ANOTHER THREAD COLLECTS REGION 0.
;;;;
;;;;   ./modus --script test/stw-start-thread.lisp
;;;;
;;;; The one that starts a thread waits in a loop for its answer.  The new thread answered only
;;;; after it had joined stop-the-world, which waits for a collection under way to end; and the
;;;; collection waited for the loop, which allocates nothing and so never parks.  All three stood
;;;; until the loop gave up, a minute later: "no thread could be started (code -5)".
;;;; First main starts them, then three threads at once: one parked for a collection while it held the
;;;; lock around a start, with another spinning on that lock, stood still in the same way.

(defvar *stop* nil)
(defvar *collections* 0)
(defvar *worst* 0)

(defun collector ()
  (loop until *stop* do (modus-int::%gc-collect-region-0) (incf *collections*) (sleep 0.001)) :ok)

(defun both (a b) (list a b))

(defun start-some (n)
  "Start and join N threads, each with a list of its own; how many went wrong."
  (let ((bad 0))
    (dotimes (i n bad)
      (let ((a (get-internal-real-time)) (mine (list i "arg")))
        (unless (equal (ignore-errors
                        (sb-thread:join-thread (sb-thread:make-thread #'both :arguments mine)))
                       mine)
          (incf bad))
        (setq *worst* (max *worst* (- (get-internal-real-time) a)))))))

(let* ((c (sb-thread:make-thread #'collector))
       (main (progn (sleep 0.02) (start-some 150)))
       (three (mapcar #'sb-thread:join-thread
                      (loop repeat 3 collect (sb-thread:make-thread (lambda () (start-some 40)))))))
  (setq *stop* t)
  (let ((ok (and (eql main 0) (equal three '(0 0 0)) (eq (sb-thread:join-thread c) :ok) (> *collections* 10))))
    (format t "wrong from main ~D, from threads ~S; ~D collections; longest start and join ~,2F s~%"
            main three *collections* (/ *worst* internal-time-units-per-second 1.0))
    (format t "stw-start-thread: ~A~%" (if ok "PASS" "FAIL"))
    (sb-ext:exit :code (if ok 0 1))))
