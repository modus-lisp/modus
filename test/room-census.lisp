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
;; What holds them, on a 32-bit image: a word below the heap or on the stack, which the
;; collector takes for a pointer when it names a live object.
(defun rc-word (address) (declare (optimize speed)) (mem-ref address :u32))
(defun rc-holders ()
  (let* ((rcb (modus-int::%gc-region-0)) (span (modus-int::%census-span rcb)) (h (make-hash-table)) (n 0))
    (when (and span (< (cdr span) #x20000000) (= 1 (modus-int::%gc-meta-scale)))
      (compile 'rc-word)
      (dolist (v (modus-int::%heap-sample #x11 1000 rcb 5000)) (setf (gethash (modus-int::%val->word v) h) "vector"))
      (dolist (c (modus-int::%heap-sample 256 400000 rcb 0))
        (when (gethash (modus-int::%val->word (car c)) h) (setf (gethash (modus-int::%val->word c) h) "cons")))
      (format t "~&        heap #x~x, stack base #x~x, ~d words sought~%" (car span) (rc-word (+ rcb #x18)) (hash-table-count h))
      (flet ((look (what from to)
               (loop for a from from below to by 4
                     do (let* ((w (rc-word a)) (k (gethash w h)))
                          (when (and k (< (incf n) 30)) (format t "~&        ~a #x~x: ~a #x~x~%" what a k w))))))
        (look "low block" #x10000000 (car span))
        ;; a page at a time from the base: one that is not there ends it
        (let ((page (* 4096 (floor (rc-word (+ rcb #x18)) 4096))))
          (handler-case (dotimes (i 32) (look "stack" (- page (* i 4096)) (+ (- page (* i 4096)) 4096)))
            (error () (format t "~&        (the stack's end)~%"))))))))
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
;; The stack is scanned conservatively: a stale word may rightly hold one or two.  Taken apart, then,
;; not dropped whole: a stale word that names a cons of the list would hold all that follow it.
(loop while *rc-keep* do (let ((c *rc-keep*)) (setq *rc-keep* (cdr c)) (setf (cdr c) nil)))
(when *rc-census*
  (let ((n (rc-mine)))
    (rc-check (format nil "and none when they are dropped (~d left)" n) (>= 2 n))
    ;; more: is it a word the last step left, gone when others have run over it?
    (when (< 2 n)
      (dotimes (i 3) (format t "~&        collected again: ~d left~%" (rc-mine)))
      (rc-holders))))
(when *rc-census*
  (rc-check "ROOM prints it" (search "in use of" (with-output-to-string (*standard-output*) (room t)))))
(format t "~&room-census~:[ (no census on this image)~;~]: ~:[FAILED (~d)~;PASS~]~%"
        *rc-census* (= 0 *rc-fails*) *rc-fails*)
(unless (= 0 *rc-fails*) (sb-ext:exit :code 1))
