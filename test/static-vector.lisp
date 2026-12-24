;;;; test/static-vector.lisp -- MAKE-STATIC-VECTOR's vectors stay where they are.
;;;;
;;;;   IMAGE --non-interactive --load test/static-vector.lisp
;;;;
;;;; A vector asked for outside the moving heap falls back to the heap when the kernel call fails, so a
;;;; wrong call number was silent (riscv64 until 2026-12-24).  Each must be mapped, start zeroed, hold its
;;;; data and its address across collections, and be given back by FREE-STATIC-VECTOR once.
;;;; Hosted 64-bit images only: a 32-bit one cannot name an address the kernel picks above 2^30, and takes
;;;; the fallback.

(in-package :modus-int)
(defvar *bad* 0)
(defun check (name got want)
  (unless (equal got want) (setq *bad* (+ *bad* 1)) (format t "~&FAIL ~a: ~s, want ~s~%" name got want)))
(defvar *junk* nil)
(defun at (v) (%val->word v))

(when (< (ct-fixnum-bits) 32) (format t "~&SKIP static-vector: a 32-bit image~%") (sb-ext:exit :code 0 :abort t))

(let* ((b (make-static-vector 1000)) (f (make-static-vector 100 :element-type 'single-float))
       (e (make-static-vector 0)) (big (make-static-vector 300000))
       (all (list b f e big))
       (where (mapcar #'at all)))
  (check "mapped" (mapcar (lambda (v) (if (assoc (%val->word v) *static-vector-maps*) t nil)) all) '(t t t t))
  (check "zeroed" (list (count 0 b) (count 0.0 f) (count 0 big)) '(1000 100 300000))
  (dotimes (i 1000) (setf (aref b i) (logand i 255)))
  (dotimes (i 100) (setf (aref f i) (float i 1.0)))
  (setf (aref big 299999) 77)
  (dotimes (k 40) (setq *junk* nil) (dotimes (i 100) (push (make-array 5000) *junk*)))
  (sb-ext:gc)
  (check "not moved" (mapcar #'at all) where)
  (check "bytes" (let ((ok t)) (dotimes (i 1000 ok) (unless (eql (aref b i) (logand i 255)) (setq ok nil)))) t)
  (check "floats" (let ((ok t)) (dotimes (i 100 ok) (unless (= (aref f i) i) (setq ok nil)))) t)
  (check "last byte" (aref big 299999) 77)
  (check "lengths" (mapcar #'length all) '(1000 100 0 300000))
  (check "freed" (mapcar #'free-static-vector all) '(t t t t))
  (check "freed once" (free-static-vector (make-array 4 :element-type '(unsigned-byte 8))) nil))

(format t "~&~a static-vector: ~d bad~%" (if (= *bad* 0) "PASS" "FAIL") *bad*)
(sb-ext:exit :code (if (= *bad* 0) 0 1) :abort t)
