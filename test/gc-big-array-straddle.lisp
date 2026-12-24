;;;; gc-big-array-straddle.lisp -- an array bigger than the collector's margin, allocated with
;;;; the allocation pointer close to the limit, must not be laid over live conses.
;;;; Run: ./modus --script test/gc-big-array-straddle.lisp      (prints BIG-STRADDLE ... :BAD 0)
;;;;
;;;; A collector that copies conses DOWN from the top of to-space leaves the limit a margin
;;;; (1 MB on riscv, ppc, arm32) below them; a :GC-CHECK blind to the size let a 3 MB vector run
;;;; through it.  riscv32 lost lists reading a 2.5 MB file: TYPE-ERROR DATUM=0 EXPECTED=LIST.
(defvar *keep* nil)
(defun list-ok (l n)
  (let ((k n))
    (dolist (x l (= k 0)) (setq k (- k 1)) (unless (eql x k) (return nil)))))
(defun fresh-list (n) (let ((l nil)) (dotimes (i n l) (setq l (cons i l)))))
(defun big (bytes) (make-array bytes :element-type '(unsigned-byte 8)))
(defun run (rounds)
  (let ((bad 0) (gc0 (modus-int::%gc-count)))
    (dotimes (r rounds)
      ;; an odd stride, so the limit is met at a different distance each time
      (big (+ 300000 (* 70001 (mod r 13))))
      (let ((v (big 3000000)))
        (unless (and (eql (aref v 0) 0) (eql (aref v 2999999) 0)) (setq bad (+ bad 1)))
        (setf (aref v 2999999) 7))
      (unless (list-ok *keep* 1500) (setq bad (+ bad 1)) (setq *keep* (fresh-list 1500))))
    (list :rounds rounds :bad bad :gcs (- (modus-int::%gc-count) gc0))))
(setq *keep* (fresh-list 1500))
(let ((r (run 250)))
  (format t "~&BIG-STRADDLE ~S~%" r)
  (when (> (getf r :bad) 0) (error "gc-big-array-straddle: ~D bad" (getf r :bad))))
