;;;; mvm/sha256-64.lisp -- SHA-256's compression with whole 32-bit words, for an image whose fixnums
;;;; hold 62 bits (build-cli-common.lisp puts it in those alone).
;;;;
;;;; mvm/sha256.lisp, in halves of 16 bits, was the largest single cost of loading a library from a
;;;; pea: 15% of cl-ppcre's.  Same arguments and answer.
;;;;
;;;; A rotation: Y is X with its low 29 bits written again above it, below 2^61, so (ash Y -N) has
;;;; X rotated right by N in its low 32 bits for every N used here (25 at most).  What is above
;;;; those bits stays until the sum it goes into is cut to 32; no sum reaches 2^61.

(defvar *%sha256-k64* nil)

(defun %sha256-k64 ()
  "The 64 round constants."
  (or *%sha256-k64*
      (let ((k (%sha256-k)) (v (make-array 64)))
        (dotimes (i 64) (setf (svref v i) (+ (* 65536 (svref k i)) (svref k (+ i 64)))))
        (setq *%sha256-k64* v))))

(defun %sha256-blocks-64 (hv buf off nblocks)
  "Compress NBLOCKS 64-octet blocks of BUF, a simple (unsigned-byte 8) vector, from OFF into HV: 16
   halves, H0 high, H0 low, H1 high ...  Returns T."
  (declare (type simple-vector hv) (type (simple-array (unsigned-byte 8) (*)) buf) (type fixnum off nblocks))
  (let ((k (%sha256-k64)) (w (make-array 64)))
    (declare (type simple-vector k w))
    (macrolet (;; by 16 twice: the image build calls BIGNUM-ASH for a constant shift past 30
               (twice (x) `(logior ,x (ash (ash (logand ,x #x1FFFFFFF) 16) 16)))
               (word (i) `(+ (ash (the fixnum (svref hv ,(* 2 i))) 16) (the fixnum (svref hv ,(+ 1 (* 2 i))))))
               (add (i x) `(let ((s (+ ,x (the fixnum (word ,i)))))
                             (declare (type fixnum s))
                             (setf (svref hv ,(* 2 i)) (logand (ash s -16) 65535)
                                   (svref hv ,(+ 1 (* 2 i))) (logand s 65535)))))
      (dotimes (block nblocks t)
        (let ((p off))
          (declare (type fixnum p))
          (dotimes (i 16)
            (setf (svref w i) (logior (ash (aref buf p) 24) (ash (aref buf (+ p 1)) 16)
                                      (ash (aref buf (+ p 2)) 8) (aref buf (+ p 3))))
            (setq p (+ p 4))))
        (setq off (+ off 64))
        (do ((i 16 (+ i 1))) ((>= i 64))
          (declare (type fixnum i))
          (let* ((x (svref w (- i 15))) (y (svref w (- i 2))))
            (declare (type fixnum x y))
            (let ((xx (twice x)) (yy (twice y)))
              (declare (type fixnum xx yy))
              (setf (svref w i)
                    (logand (+ (the fixnum (svref w (- i 16))) (the fixnum (svref w (- i 7)))
                               (logxor (ash xx -7) (ash xx -18) (ash x -3))
                               (logxor (ash yy -17) (ash yy -19) (ash y -10)))
                            #xFFFFFFFF)))))
        (let ((a (word 0)) (b (word 1)) (c (word 2)) (d (word 3))
              (e (word 4)) (f (word 5)) (g (word 6)) (h (word 7)))
          (declare (type fixnum a b c d e f g h))
          (dotimes (i 64)
            (let* ((ee (twice e)) (aa (twice a))
                   (t1 (+ h (logxor (ash ee -6) (ash ee -11) (ash ee -25))
                          (logxor g (logand e (logxor f g)))
                          (the fixnum (svref k i)) (the fixnum (svref w i))))
                   (t2 (+ (logxor (ash aa -2) (ash aa -13) (ash aa -22))
                          (logxor (logand a b) (logand c (logxor a b))))))
              (declare (type fixnum ee aa t1 t2))
              (setq h g g f f e
                    e (logand (+ d t1) #xFFFFFFFF)
                    d c c b b a
                    a (logand (+ t1 t2) #xFFFFFFFF))))
          (add 0 a) (add 1 b) (add 2 c) (add 3 d) (add 4 e) (add 5 f) (add 6 g) (add 7 h))))))
