;;;; test/heap-exhausted-a64.lisp -- AArch64: an allocation that does not fit after a
;;;; collection stops the process, "GC: HEAP EXHAUSTED", exit 137 (run-heap-exhausted-a64.sh).
;;;; The collector's return went on to the allocation without looking, and it ran past the
;;;; limit: a memory fault, or an object over the next collection's to-space.  Semispaces of
;;;; 896 MB, 672 MB live, then 272 MB at once.
(defvar *keep* nil)
(defun big (n) (make-array (* n 1048576)))
(dotimes (k 7) (push (big 12) *keep*))
(format t "~&live~%") (finish-output)
(let ((a (big 34)))
  (format t "~&got ~d~%" (length a)) (finish-output))
