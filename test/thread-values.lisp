;;;; thread-values.lisp -- multiple values survive a thread switch.
;;;;
;;;; The multiple-value buffer is one per machine where threads share a CPU, and
;;;; a time slice can end between a VALUES and the loop that collects it.  On the
;;;; bare Mac the scheduler's own FLOOR then replaced the second value: a DTLS
;;;; identity's signing function became the integer 27, and the call to it jumped
;;;; to low memory.  Two threads collect values for a few seconds; every list
;;;; must be the one that was returned.  Prints one line; SBCL prints the same.

(defun three (i) (values i (list :second i) (- i)))
(defun nine (i) (values i 1 2 3 4 5 6 7 (list i)))

(defun collect (seconds)
  "How many value lists came back wrong in SECONDS, and whether any were looked at."
  (let ((end (+ (get-internal-real-time) (* seconds internal-time-units-per-second)))
        (bad 0) (seen 0) (i 0))
    (loop
      (when (>= (get-internal-real-time) end) (return (list bad (> seen 100))))
      (dotimes (k 50)
        (setq i (+ i 1) seen (+ seen 1))
        (unless (equal (multiple-value-list (three i)) (list i (list :second i) (- i)))
          (setq bad (+ bad 1)))
        (unless (equal (multiple-value-list (nine i)) (list i 1 2 3 4 5 6 7 (list i)))
          (setq bad (+ bad 1)))))))

(let ((a (sb-thread:make-thread (lambda () (collect 8))))
      (b (sb-thread:make-thread (lambda () (collect 8)))))
  (format t "~&wrong value lists, enough looked at: ~s ~s~%"
          (sb-thread:join-thread a) (sb-thread:join-thread b)))
