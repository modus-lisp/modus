;;;; mv-extras-gc.lisp -- A FUNCTION'S VALUES SURVIVE A COLLECTION WHILE THEY ARE LISTED.
;;;;
;;;;   ./modus --script test/mv-extras-gc.lisp        (any image; no threads)
;;;;
;;;; The values after the first wait in fixed slots until the caller takes them, and
;;;; MULTIPLE-VALUE-LIST conses as it does.  i386's collector did not scan those slots, and
;;;; aarch64's skipped them when there were more than 16: the collection a cons of that list
;;;; started left them stale, one wrong list at nearly every collection.  mv-extras-parked.lisp
;;;; is the same for a stopped thread.

(defvar *ok* t)
(defmacro def-values-fn (name n)
  `(defun ,name (v) (values ,@(loop for i below n collect `(svref v ,i)))))
(def-values-fn values-20 20)
(defun fresh-objects (n)                ; on a page each: x64 pins a page the stack points into
  (let ((a (make-array n)))
    (dotimes (i n a) (setf (svref a i) (list i)) (make-array 2048))))
(defun wrong-lists (fn n v rounds)
  (let ((bad 0))
    (dotimes (r rounds bad)
      (let ((l (multiple-value-list (funcall fn v))) (i 0) (wrong nil))
        (dolist (e l) (unless (eq e (svref v i)) (setq wrong t)) (setq i (+ i 1)))
        (when (or wrong (/= i n)) (setq bad (+ bad 1)))))))
(mapc #'compile '(values-20 fresh-objects wrong-lists))

(defun fill-heap (n) (dotimes (i n) (make-array 1048576 :element-type '(unsigned-byte 8))))
(defvar *room*                          ; how many of those a collected heap takes
  (progn (sb-ext:gc)
         (let ((e (modus-int::%gc-epoch)) (n 0))
           (loop until (> (modus-int::%gc-epoch) e) do (fill-heap 1) (setq n (+ n 1)))
           n)))

(let ((rounds 0) (bad 0) (hits 0))
  (dotimes (k 4)                        ; four collections inside WRONG-LISTS
    (sb-ext:gc)
    (fill-heap (- *room* 3))          ; so that few lists reach the next one
    (let ((e (modus-int::%gc-epoch)) (v (fresh-objects 20)))       ; young: they will move
      (make-list (* 7 k))               ; and at another value of the list each time
      (loop until (or (> (modus-int::%gc-epoch) e) (> rounds 10000000))
            do (setq bad (+ bad (wrong-lists #'values-20 20 v 500)) rounds (+ rounds 500)))
      (when (> (modus-int::%gc-epoch) e) (setq hits (+ hits 1)))))
  (unless (and (eql bad 0) (eql hits 4)) (setq *ok* nil))
  (format t "  ~:[FAIL~;ok  ~] 20 values: ~d of ~d lists wrong, ~d collections~%" *ok* bad rounds hits))
(format t "mv-extras-gc: ~a~%" (if *ok* "PASS" "FAIL"))
(sb-ext:exit :code (if *ok* 0 1))
