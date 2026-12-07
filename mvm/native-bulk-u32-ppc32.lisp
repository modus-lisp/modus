;;;; native-bulk-u32-ppc32.lisp -- REPLACE and FILL on packed (unsigned-byte 32) vectors as
;;;; BULK-MOVEs of bytes, for ppc32 (the hosted CLI and the bare PowerPC Mac).  Kind 1
;;;; addresses bytes as %U8-REF does, and on ppc32 a packed u32 vector's payload starts
;;;; where a byte vector's does.  Only the u32 pair of native-bulk-u32.lisp: that file's
;;;; double- and single-float lanes assume the 64-bit layouts, and ppc32 keeps
;;;; prelude.lisp's loops for them.  (A PowerBook G4's window drag spent ~90 ns a lane
;;;; in %BULK-COPY-U32's loop: 22 ms a step.)

(defun %bulk-copy-u32 (dst dstart src sstart n)
  ;; packed lanes are 4 bytes at data + 4I: a byte move of the scaled range
  (when (> n 0) (%bulk-move dst (* 4 dstart) src (* 4 sstart) (* 4 n) 1))
  dst)

(defun %fill-u32 (seq start end item)
  ;; BULK-FILL repeats a byte or a word, not a lane: store the first lane, then double the
  ;; filled span with forward moves of what is already there (log2 N moves, each a memcpy)
  (when (< start end)
    (%c32-set seq start item)
    (let ((done 1) (n (- end start)))
      (loop (when (>= done n) (return nil))
        (let ((k (min done (- n done))))
          (%bulk-move seq (* 4 (+ start done)) seq (* 4 start) (* 4 k) 1)
          (setq done (+ done k))))))
  seq)
