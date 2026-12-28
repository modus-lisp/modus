;;;; test/room-census.lisp -- ROOM's census counts what is live, on the bitmaps of the copying
;;;; collectors and on the kind bytes of the in-place ones (ppc32, arm32, riscv32, i386, 68k).
;;;; Vectors of a length nothing else has are kept, dropped, and counted.  Other byte vectors come
;;;; and go meanwhile (the compiler's, the compile cache's), so only the samples are exact.
(defvar *rc-keep* nil)
(defvar *rc-fails* 0)
(defun rc-check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~] ~a~%" ok name) (unless ok (incf *rc-fails*)))
(defun rc-live (subtag)
  (modus-int::%gc-collect-here)
  (let ((c (modus-int::%heap-census)))
    (if c (list (svref (first c) subtag) (svref (second c) subtag) (third c) (fourth c)) nil)))
(defun rc-mine ()
  (modus-int::%gc-collect-here)
  (count-if (lambda (v) (and (= (length v) 5000) (= (aref v 4999) 7)))
            (modus-int::%heap-sample #x11 1000 (modus-int::%gc-region-0) 5000)))
(defun rc-fill (n) (dotimes (i n) (push (make-array 5000 :element-type '(unsigned-byte 8) :initial-element 7) *rc-keep*)))
;; Each step a form of its own: a word left on the stack can hold what the step before dropped.
(defvar *rc-census* (rc-live #x11))
(when *rc-census* (rc-fill 200))
(when *rc-census*
  (let ((full (rc-live #x11)))
    (rc-check "200 vectors at least" (<= 200 (first full)))
    (rc-check "their bytes" (<= 1000000 (second full)))
    (rc-check "the walk reached the end" (eql 0 (fourth full)))
    (rc-check "all bytes are some subtag's"
              (let ((c (modus-int::%heap-census))) (= (third c) (reduce #'+ (second c)))))))
(when *rc-census* (rc-check "a sample finds them" (= 200 (rc-mine))))
(setq *rc-keep* nil)
;; The stack is scanned conservatively: a stale word may rightly hold one or two.
(when *rc-census* (rc-check "and none when they are dropped" (>= 2 (rc-mine))))
(when *rc-census*
  (rc-check "ROOM prints it" (search "in use of" (with-output-to-string (*standard-output*) (room t)))))
(format t "~&room-census~:[ (no census on this image)~;~]: ~:[FAILED (~d)~;PASS~]~%"
        *rc-census* (= 0 *rc-fails*) *rc-fails*)
(unless (= 0 *rc-fails*) (sb-ext:exit :code 1))
