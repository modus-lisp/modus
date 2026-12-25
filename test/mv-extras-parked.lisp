;;;; mv-extras-parked.lisp -- EVERY VALUE OF A STOPPED THREAD IS A ROOT.
;;;;
;;;;   ./modus --script test/mv-extras-parked.lisp
;;;;
;;;; A function's values after the first wait in the thread's own slots until its caller takes
;;;; them.  A collection by another thread scans those slots, but gave up when there were more
;;;; than 16, as if the count were garbage, while MULTIPLE-VALUES-LIMIT is 20: a thread stopped
;;;; between a return of 18 or more values and the caller's use of them lost all but the first.
;;;;
;;;; (a) stops a worker there for certain: it stores the values the way VALUES does and spins,
;;;;     with nothing between that would touch them, while main collects.
;;;; (b) is ordinary code: a worker returns N values and lists them while main collects, for a
;;;;     second or so.

(defconstant +n+ multiple-values-limit)
(defvar *ok* t)
(defun note (ok fmt &rest args)
  (unless ok (setq *ok* nil))
  (format t "  ~:[FAIL~;ok  ~] ~?~%" ok fmt args)
  (finish-output))

(defmacro store-extras (v)
  `(progn (setf (mem-ref #x10000090 :u64) ,+n+)
          ,@(loop for i from 1 below +n+
                  collect `(setf (mem-ref ,(+ #x10000098 (* 8 (1- i))) :u64) (svref ,v ,i)))))
(defmacro lost-extras (v)
  "How many slots no longer hold V's elements."
  `(let ((lost 0))
     ,@(loop for i from 1 below +n+
             collect `(unless (eq (mem-ref ,(+ #x10000098 (* 8 (1- i))) :u64) (svref ,v ,i))
                        (setq lost (+ lost 1))))
     lost))
(defun hold (v box)
  (setf (car box) :ready)
  (store-extras v)
  (loop (when (eq (cdr box) :go) (return nil)))
  (lost-extras v))
(defun fresh-objects (n) (let ((a (make-array n))) (dotimes (i n a) (setf (svref a i) (list i)))))
(mapc #'compile '(hold fresh-objects))

(let* ((v (fresh-objects +n+)) (box (cons nil nil))
       (th (sb-thread:make-thread (lambda () (hold v box)))))
  (loop until (eq (car box) :ready) do (sleep 0.005))
  (sleep 0.05)
  (sb-ext:gc) (sb-ext:gc) (sb-ext:gc)
  (setf (cdr box) :go)
  (let ((lost (sb-thread:join-thread th)))
    (note (eql lost 0) "(a) ~d of a stopped worker's ~d extra values lost" lost (1- +n+))))

(defmacro def-values-fn (name n)
  `(defun ,name (v) (values ,@(loop for i below n collect `(svref v ,i)))))
(def-values-fn values-17 17)
(def-values-fn values-18 18)
(def-values-fn values-20 20)
(defvar *stop* nil)
(defun list-values (fn n v)
  (let ((rounds 0) (bad 0))
    (loop until *stop* do
      (let ((l (multiple-value-list (funcall fn v))) (i 0) (wrong nil))
        (dolist (e l) (unless (eq e (svref v i)) (setq wrong t)) (incf i))
        (incf rounds)
        (when (or wrong (/= i n)) (incf bad))))
    (list rounds bad)))
(mapc #'compile '(values-17 values-18 values-20 list-values))
(dolist (c '((values-17 17) (values-18 18) (values-20 20)))
  (setq *stop* nil)
  (let* ((fn (first c)) (n (second c)) (v (fresh-objects n))
         (th (sb-thread:make-thread (lambda () (list-values fn n v)))))
    (dotimes (i 150) (sb-ext:gc) (sleep 0.0005))
    (setq *stop* t)
    (destructuring-bind (rounds bad) (sb-thread:join-thread th)
      (note (eql bad 0) "(b) ~d values: ~d of ~d lists wrong" n bad rounds))))
(format t "mv-extras-parked: ~a~%" (if *ok* "PASS" "FAIL"))
(sb-ext:exit :code (if *ok* 0 1))
