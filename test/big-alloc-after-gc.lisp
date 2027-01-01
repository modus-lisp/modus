;;;; test/big-alloc-after-gc.lisp -- a big vector costs its own size, not the free heap's.
;;;;
;;;;   MODUS --load test/big-alloc-after-gc.lisp     (last line: big-alloc-after-gc: PASS)
;;;;
;;;; PowerPC's in-place collector takes a request over 512 bytes from the top of a free run, and
;;;; found the run's end by walking all of it: after a collection that left most of the heap free,
;;;; each 4 KB vector cost a walk to the heap's end -- 6 s for 1000 of them, against 5 ms
;;;; (translate-ppc.lisp +PPC-IGC-RUN-END+).  So: 4 MB in vectors of 4 KB against 4 MB in vectors
;;;; of 400 bytes, which never took that path, round by round over several collections.

(defun burn (n k) (let ((x nil)) (dotimes (i n) (setq x (make-array k))) (length x)))
(defun ms-of (n k)
  (let ((t0 (get-internal-real-time)))
    (burn n k)
    (/ (- (get-internal-real-time) t0) (/ internal-time-units-per-second 1000.0))))
(burn 1 10)
(defun middle (l) (nth (floor (length l) 2) (sort (copy-list l) #'<)))
(let ((big nil) (small nil) (e (modus-int::%gc-epoch)) (spent 0))
  (dotimes (r 100)
    (when (< spent 20000)                    ; ms: a slow collector need not finish
      (push (ms-of 1000 1000) big)
      (push (ms-of 10000 100) small)
      (incf spent (+ (car big) (car small)))))
  (let ((b (middle big)) (s (middle small)))
    (format t "~&rounds ~d, 4 KB vectors ~,1f ms (worst ~,1f), 400 bytes ~,1f ms, collections ~d~%"
            (length big) b (reduce #'max big) s (- (modus-int::%gc-epoch) e))
    (when (> b (* 10 (max s 1.0))) (error "big-alloc-after-gc: FAIL"))
    (format t "~&big-alloc-after-gc: PASS~%")))
