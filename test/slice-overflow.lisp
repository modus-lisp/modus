;;;; test/slice-overflow.lisp -- a section under the runtime lock may allocate more than its slice
;;;; of the lock arena has left.  The collector used to COLLECT the slice, which cleared the
;;;; object-start and cons bits of live conses in the shared tables; the next region-0 collection
;;;; left those tables pointing into an arena it had just zeroed ("The value 0 is not of type
;;;; LIST" from a read of a global: TI Explorer's boot under cortez, one time in eight).
;;;; Run: ./modus --load test/slice-overflow.lisp        ALL PASS or N FAILED last.
(defvar *fails* 0)
(defun check (name ok) (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name) (unless ok (incf *fails*)) (finish-output))

(sb-thread:join-thread (sb-thread:make-thread (lambda () 1)))      ; arm the threads

(defun name-of (tag i) (intern (format nil "*SLICE-~a-~d*" tag i)))
(defun make-globals (tag n) (dotimes (i n) (setf (symbol-value (name-of tag i)) (list tag i))))
(defun globals-ok (tag n) (dotimes (i n t) (unless (equal (symbol-value (name-of tag i)) (list tag i)) (return nil))))
(defun churn (n) (let ((x nil)) (dotimes (i n) (setq x (list i i i i))) x))
(defun keep (n) (let ((x nil)) (dotimes (i n) (push (list i) x)) x))
(defun kept-ok (x n) (and (= (length x) n) (let ((i n)) (dolist (e x t) (decf i) (unless (equal e (list i)) (return nil))))))
(defmacro locked (&body body)
  `(progn (modus-int::%rt-enter) (unwind-protect (progn ,@body) (modus-int::%rt-leave))))
(defvar *kept* nil)
(defvar *big* nil)

(defun rounds (where)
  (dolist (n '(1000 20000 60000))                                  ; 64 KB, 1.3 MB, 3.8 MB of garbage
    (let ((tag (format nil "~a~d" where n)))
      (make-globals tag 200)
      (locked (churn n))
      (check (format nil "~a: ~d lists under the lock, the globals read back" where n) (globals-ok tag 200))
      (sb-ext:gc)
      (check (format nil "~a: ~d, and after a collection" where n) (globals-ok tag 200))))
  (locked (setq *kept* (keep 40000)))                              ; 1.3 MB, all live
  (check (format nil "~a: 1.3 MB of live conses made under the lock" where) (kept-ok *kept* 40000))
  (sb-ext:gc)
  (check (format nil "~a: and after a collection" where) (kept-ok *kept* 40000))
  (locked (churn 10) (setq *big* (make-array 400000 :initial-element 7)) (churn 10)) ; one 3.2 MB request
  (check (format nil "~a: one 3.2 MB vector under the lock" where)
         (and (= (length *big*) 400000) (every (lambda (x) (eql x 7)) *big*)))
  (sb-ext:gc)
  (check (format nil "~a: and after a collection" where)
         (and (= (length *big*) 400000) (every (lambda (x) (eql x 7)) *big*))))

(rounds "main")
(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
(finish-output)
(sb-ext:exit :code (if (zerop *fails*) 0 1) :abort t)
