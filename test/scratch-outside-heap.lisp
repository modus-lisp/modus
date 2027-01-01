;;;; scratch-outside-heap.lisp -- the fixed scratch pages the file code hands to the kernel are
;;;; outside the collected heap.  cl-fileio's defaults (#x1DD00000 and up) are inside it on the
;;;; 32-bit layouts, so each CLI build must move them; riscv32's did not move the directory page,
;;;; and every directory listing wrote file names over live objects.
(defvar *bad* 0)
(defvar *64* (> most-positive-fixnum #xFFFFFFFF))
;; in 32-bit halves: MEM-REF :U64 is the raw word, which reads as a tagged value
(defun word (addr)
  (+ (modus-int::mem-ref addr :u32)
     (if *64* (ash (modus-int::mem-ref (+ addr 4) :u32) 32) 0)))
;; region 0: from-space, to-space (0 when the collector works in place), the size of each
(let ((from (word #x10000040)) (to (word #x10000048)) (size (word #x10000050))
      (here (logandc2 (modus-int::%val->word (make-array 3)) 15)))
  (flet ((in-heap-p (lo hi)
           (or (and (< lo (+ from size)) (> hi from))
               (and (/= to 0) (< lo (+ to size)) (> hi to)))))
    ;; the words above are the heap's, or the rest of this proves nothing
    ;; (interpreted on a 64-bit image, %VAL->WORD is half the word)
    (unless (and (> size 0)
                 (or (in-heap-p here (+ here 16))
                     (and *64* (in-heap-p (* 2 here) (+ (* 2 here) 16)))))
      (incf *bad*)
      (format t "~&FAIL a new object at ~x is not in the heap read from region 0 (~x, ~x, ~x)~%"
              here from to size))
    (dolist (b (list (list "*CSTR-SCRATCH*" modus-int::*cstr-scratch* 4096)
                     (list "*IO-BUF-ADDR*" modus-int::*io-buf-addr* 4096)
                     (list "*%DIRENT-BUF-ADDR*" modus-int::*%dirent-buf-addr*
                           modus-int::*%dirent-buf-size*)
                     (list "*BLOCK-SCRATCH*" modus-int::*block-scratch*
                           modus-int::*block-scratch-max*)))
      (destructuring-bind (name lo size-of) b
        (when (in-heap-p lo (+ lo size-of))
          (incf *bad*)
          (format t "~&FAIL ~a (~x, ~d bytes) is inside the heap~%" name lo size-of))))))
(format t "~&~a scratch-outside-heap~%" (if (= *bad* 0) "PASS" "FAILED"))
(unless (= *bad* 0) (sb-ext:exit :code 1 :abort t))
