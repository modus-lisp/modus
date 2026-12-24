;;;; test/fp-parked-threads.lisp -- float locals in registers survive a thread being parked.
;;;;
;;;;   IMAGE --non-interactive --load test/fp-parked-threads.lisp         (an image with threads)
;;;;
;;;; A loop's back edge is a SAFEPOINT: when another thread collects, the loop parks there -- a futex wait,
;;;; on Windows a call into its libraries -- with its float locals in FP registers, which no spill protects
;;;; since a SAFEPOINT is not a call.  Workers run a loop with nine such locals and no call in it while the
;;;; main thread collects every few milliseconds; each result must be the one a lone thread gets.

(in-package :modus-int)
(defun fp-work (n)
  (declare (fixnum n))
  (let ((a 1d0) (b 2d0) (c 3d0) (d 4d0) (e 5d0) (f 6d0) (g 7d0) (h 8d0) (x 0d0))
    (declare (double-float a b c d e f g h x))
    (dotimes (i n)
      (setq a (+ (* a 0.5d0) 1d0) b (+ (* b 0.25d0) a) c (+ (* c 0.5d0) b) d (+ (* d 0.125d0) c)
            e (+ (* e 0.5d0) d) f (+ (* f 0.25d0) e) g (+ (* g 0.5d0) f) h (+ (* h 0.125d0) g) x (+ x h)))
    (list a b c d e f g h x)))

(let* ((n 3000000) (bad 0) (gcs 0) (want (progn (fp-work 10) (fp-work n))) (done (make-array 4 :initial-element nil)))
  (let ((ths (loop for k below 4 collect
                   (let ((k k)) (sb-thread:make-thread (lambda () (dotimes (r 3) (unless (equal (fp-work n) want) (setf (aref done k) :bad))) (unless (aref done k) (setf (aref done k) :ok))))))))
    (loop until (every #'identity done) do (sleep 0.002) (sb-ext:gc) (setq gcs (+ gcs 1)))
    (dolist (th ths) (sb-thread:join-thread th)))
  (setq bad (count :bad done))
  (format t "~&~a fp-parked-threads: ~d of 4 workers wrong, ~d collections~%" (if (= bad 0) "PASS" "FAIL") bad gcs)
  (sb-ext:exit :code (if (= bad 0) 0 1) :abort t))
