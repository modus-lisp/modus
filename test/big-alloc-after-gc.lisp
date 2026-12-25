;;;; test/big-alloc-after-gc.lisp -- a big vector costs its own size, not the free heap's.
;;;;
;;;;   MODUS --load test/big-alloc-after-gc.lisp     (last line: big-alloc-after-gc: PASS)
;;;;
;;;; PowerPC's in-place collector takes a request over 512 bytes from the top of a free run, and
;;;; found the run's end by walking all of it: after a collection that left most of the heap free,
;;;; each 4 KB vector cost a walk to the heap's end -- 6 s for 1000 of them, against 5 ms
;;;; (translate-ppc.lisp +PPC-IGC-RUN-END+).  So: rounds of 1000, over several collections, and
;;;; none may take a hundred times the middle one and a second besides.

(defun burn (n k) (let ((x nil)) (dotimes (i n) (setq x (make-array k))) (length x)))
(defun ms-of (n k)
  (let ((t0 (get-internal-real-time)))
    (burn n k)
    (/ (- (get-internal-real-time) t0) (/ internal-time-units-per-second 1000.0))))
(burn 1 10)
(let ((times nil) (e (modus-int::%gc-epoch)) (bad nil))
  (dotimes (r 150)
    (unless bad
      (let ((ms (ms-of 1000 1000)))
        (push ms times)
        (when (> ms 1000.0) (setq bad ms)))))
  (let ((mid (nth (floor (length times) 2) (sort (copy-list times) #'<))))
    (format t "~&rounds ~d, middle ~,1f ms, worst ~,1f ms, collections ~d~%"
            (length times) mid (reduce #'max times) (- (modus-int::%gc-epoch) e))
    (format t "~&big-alloc-after-gc: ~a~%"
            (if (and bad (> bad (* 100 mid))) "FAIL" "PASS"))))
