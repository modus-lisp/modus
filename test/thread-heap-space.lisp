;;;; thread-heap-space.lisp -- THREADS WORK WHATEVER THE HEAP'S SIZE.
;;;;
;;;;   ./modus --dynamic-space-size 256MB --script test/thread-heap-space.lisp
;;;;   MODUS_THREAD_HEAP=16 ./modus --dynamic-space-size 4100MB --script test/thread-heap-space.lisp
;;;;
;;;; A thread slot's collector bits are cleared before a thread is given it, and the offset of
;;;; the second of the two bitmaps was written into that code as the default heap's
;;;; (net/hosted-sync.lisp, %THR-CLEAR-REGION-BITS-X64).  The real one follows the heap's size.
;;;; In a heap of 1500 MB or less the first MAKE-THREAD was a MEMORY-FAULT-ERROR.  In a bigger
;;;; one than the default it cleared the FIRST bitmap, 2034 MB further up the heap: at 4100 MB
;;;; with 16 MB thread heaps, exactly the other half of the slot before -- a running thread's
;;;; live objects, which its next collection then left behind.  So here: a worker with a live
;;;; list, collecting, while threads start and end in the slots after it.

(defvar *stop* nil)
(defvar *collected* 0)
(defun numbers (n) (loop for i below n collect (list i (* i 3))))
(defun intact-p (l n)
  (let ((i 0))
    (dolist (e l (= i n))
      (unless (and (consp e) (eql (car e) i) (consp (cdr e)) (eql (cadr e) (* i 3))) (return nil))
      (incf i))))
(defun keeper ()
  (let ((l (numbers 20000)) (ok t) (rounds 0))
    (loop until (and *stop* (> rounds 5))
          do (dotimes (i 100000) (list i i i))
             (setq rounds (+ rounds 1) *collected* rounds)
             (unless (intact-p l 20000) (setq ok nil)))
    ok))
(mapc #'compile '(numbers intact-p keeper))

(defvar *ok* t)
(defun note (ok what)
  (unless ok (setq *ok* nil))
  (format t "  ~:[FAIL~;ok  ~] ~a~%" ok what)
  (finish-output))
(let ((keeper (sb-thread:make-thread #'keeper)))
  (loop until (> *collected* 0) do (sleep 0.002))
  (if (< modus-int::*ha-nregions* 3)
      ;; the smallest heap has room for one thread's: a second is refused, with
      ;; an error (it ran, allocating from main's heap)
      (note (handler-case (progn (sb-thread:make-thread (lambda () 1)) nil) (error () t))
            "a second thread, with no heap for it, is an error")
      (dotimes (round 12)
        (let ((r (sb-thread:join-thread
                  (sb-thread:make-thread
                   (lambda () (let ((l (numbers 5000))) (sb-ext:gc) (if (intact-p l 5000) :ok :broken)))))))
          (unless (eq r :ok) (note nil (list "a short thread's own list" r))))
        (let ((seen *collected*)) (loop repeat 200 until (> *collected* seen) do (sleep 0.002)))))
  (setq *stop* t)
  (note (sb-thread:join-thread keeper) "a worker's live list, while other threads came and went"))
;; and one after it, in its slot
(note (eql 7 (sb-thread:join-thread (sb-thread:make-thread (lambda () (length (numbers 7)))))) "a thread in a used slot")
(note (intact-p (numbers 100000) 100000) "main")
(format t "thread-heap-space, ~d MB semispaces: ~a~%"
        (floor (modus-int::%core-space-size) 1000000) (if *ok* "PASS" "FAIL"))
(sb-ext:exit :code (if *ok* 0 1))
