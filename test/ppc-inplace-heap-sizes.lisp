;;;; test/ppc-inplace-heap-sizes.lisp -- the in-place collector compacts a heap of any size: its
;;;; table is a 128th of the heap, and one rounded down was too short above the last 8 MB.
;;;;   for s in 10 12 20 30; do qemu-ppc-static CLI --dynamic-space-size $s --non-interactive \
;;;;     --load test/ppc-inplace-heap-sizes.lisp; done
;;;; (and qemu-arm-static, qemu-riscv32-static, qemu-m68k-static and hosted i386 with those CLIs, whose collectors are the same one).
;;;; Fills what is left of the heap but 2 MB with vectors, drops every second one, asks for a
;;;; compaction and reads the rest back.
(defun ihs-mb () (truncate (parse-integer (modus-int::%cli-getenv "HEAP_MB"))))
(defun ihs-vector (i) (let ((v (make-array 20000 :element-type '(unsigned-byte 8)))) (fill v (logand i 255)) v))
(defun ihs-run (n)
  (let ((keep (make-array n)))
    (dotimes (i n) (setf (aref keep i) (ihs-vector i)))
    (dotimes (i n) (when (evenp i) (setf (aref keep i) nil)))
    (dotimes (k 3)
      (setf (modus-int::mem-ref (+ #x10000E50 44) :u32) 1)   ; +PPC-IGC-REQUEST+: compact
      (modus-int::%gc-collect-here))
    (dotimes (i n t)
      (when (oddp i)
        (let ((v (aref keep i)))
          (unless (and (= (length v) 20000) (every (lambda (b) (= b (logand i 255))) (subseq v 0 50))
                       (= (aref v 19999) (logand i 255)))
            (return nil)))))))
(let ((n (truncate (* (- (ihs-mb) 4) 1048576) 20016)))
  (format t "~&ppc-inplace-heap-sizes ~d MB, ~d vectors: ~:[FAILED~;PASS~]~%" (ihs-mb) n (ihs-run n)))
