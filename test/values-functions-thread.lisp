;;;; values-functions-thread.lisp -- VALUES AND VALUES-LIST, CALLED, USE THEIR OWN THREAD'S SLOTS.
;;;;
;;;;   ./modus --script test/values-functions-thread.lisp
;;;;
;;;; Each thread has its own slots for the values after the first.  Compiled code stores to
;;;; them, but the image's functions VALUES and VALUES-LIST stored to the main thread's: in any
;;;; other thread (apply #'values '(1 2 3)) returned 1 alone, and main, between a return of
;;;; several values and their use, could get the other thread's instead of its own.  The last
;;;; kind of line is the image's own UNWIND-PROTECT, which HANDLER-BIND calls its body in.

(defvar *ok* t)
(defvar *stop* nil)
(defun note (ok fmt &rest args)
  (unless ok (setq *ok* nil))
  (format t "  ~:[FAIL~;ok  ~] ~?~%" ok fmt args)
  (finish-output))
(defun by-apply (l) (multiple-value-list (apply #'values l)))
(defun by-variable (l) (let ((f (car (list #'values-list)))) (multiple-value-list (funcall f l))))
(defun by-literal (l) (multiple-value-list (values (first l) (second l) (third l))))
(defun by-handler-bind (l)
  (multiple-value-list (handler-bind ((error (lambda (c) c))) (values-list l))))
(defun wrong (fn l)
  "How many of the lists of L's elements, as FN's values, are not L, until *STOP*."
  (let ((bad 0) (n 0))
    (loop (unless (equal (funcall fn l) l) (setq bad (+ bad 1)))
          (setq n (+ n 1))
          (when (and *stop* (> n 1000)) (return bad)))))
(mapc #'compile '(by-apply by-variable by-literal by-handler-bind wrong))

(dolist (c '((by-apply 3) (by-apply 21) (by-variable 3) (by-variable 21)
             (by-handler-bind 5) (by-handler-bind 9)))
  (setq *stop* nil)
  (let* ((fn (first c)) (l (loop for i below (second c) collect i))
         (th (sb-thread:make-thread (lambda () (wrong fn l)))) (main 0))
    (dotimes (i 200000) (unless (equal (by-literal '(a b c)) '(a b c)) (setq main (+ main 1))))
    (setq *stop* t)
    (let ((bad (sb-thread:join-thread th)))
      (note (and (eql bad 0) (eql main 0)) "~(~a~) ~d values: ~d wrong in the thread, ~d in main" fn (second c) bad main))))
(format t "values-functions-thread: ~a~%" (if *ok* "PASS" "FAIL"))
(sb-ext:exit :code (if *ok* 0 1))
