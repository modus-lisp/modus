;;;; values-list-parked.lisp -- A THREAD STOPPED INSIDE VALUES-LIST KEEPS THE VALUES IT HAS STORED.
;;;;
;;;;   ./modus --script test/values-list-parked.lisp
;;;;
;;;; VALUES-LIST stores the elements in the thread's value slots in a loop.  Compiled at run
;;;; time that loop can park at its back-edge for another thread's collection, which scans as
;;;; many slots as the value count says -- and the count was stored after the loop.  The
;;;; elements stored before the stop came back stale.  A worker returns a list's elements as
;;;; values and compares them while main collects.

(defvar *ok* t)
(defvar *stop* nil)
(defun fresh-list (n) (let ((l nil)) (dotimes (i n l) (push (list i) l))))
(defun list-values (v)
  (let ((rounds 0) (bad 0))
    (loop until *stop* do
      (let ((k v) (wrong nil))
        (dolist (e (multiple-value-list (values-list v)))
          (unless (eq e (car k)) (setq wrong t))
          (setq k (cdr k)))
        (incf rounds)
        (when (or wrong k) (incf bad))))
    (list rounds bad)))
(mapc #'compile '(fresh-list list-values))
(dolist (n '(3 10 21))
  (setq *stop* nil)
  (let* ((v (fresh-list n)) (th (sb-thread:make-thread (lambda () (list-values v)))))
    (dotimes (i 300) (sb-ext:gc) (sleep 0.0005))
    (setq *stop* t)
    (destructuring-bind (rounds bad) (sb-thread:join-thread th)
      (unless (eql bad 0) (setq *ok* nil))
      (format t "  ~:[FAIL~;ok  ~] ~d values: ~d of ~d lists wrong~%" (eql bad 0) n bad rounds)
      (finish-output))))
(format t "values-list-parked: ~a~%" (if *ok* "PASS" "FAIL"))
(sb-ext:exit :code (if *ok* 0 1))
