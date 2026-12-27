;;;; mvm/sha256.lisp -- SHA-256's compression, compiled into every image.
;;;;
;;;; lib/pea.lisp checks each pea it reads against its hashes, on images that install libraries
;;;; that way because they have nothing yet -- and in Lisp loaded at run time, which an image with no
;;;; native tier interprets: 4 s a KB on arm32 and PowerPC (qemu-user), minutes for a small library.
;;;; Here it is machine code from the build: in raw 32-bit words on a 32-bit target; elsewhere (where
;;;; mvm/sha256-64.lisp comes first) in two 16-bit halves a word, no intermediate past 2^20.
;;;;
;;;; Not a crypto library (that is natrium): one function, and nothing about it is constant-time.

(defvar *%sha256-k* nil)

(defun %sha256-k ()
  "The round constants: 64 high halves, then 64 low."
  (or *%sha256-k*
      (let ((v (make-array 128)) (i 0))
        (dolist (h '(#x428a #x7137 #xb5c0 #xe9b5 #x3956 #x59f1 #x923f #xab1c #xd807 #x1283 #x2431 #x550c #x72be #x80de #x9bdc #xc19b
                     #xe49b #xefbe #x0fc1 #x240c #x2de9 #x4a74 #x5cb0 #x76f9 #x983e #xa831 #xb003 #xbf59 #xc6e0 #xd5a7 #x06ca #x1429
                     #x27b7 #x2e1b #x4d2c #x5338 #x650a #x766a #x81c2 #x9272 #xa2bf #xa81a #xc24b #xc76c #xd192 #xd699 #xf40e #x106a
                     #x19a4 #x1e37 #x2748 #x34b0 #x391c #x4ed8 #x5b9c #x682e #x748f #x78a5 #x84c8 #x8cc7 #x90be #xa450 #xbef9 #xc671
                     #x2f98 #x4491 #xfbcf #xdba5 #xc25b #x11f1 #x82a4 #x5ed5 #xaa98 #x5b01 #x85be #x7dc3 #x5d74 #xb1fe #x06a7 #xf174
                     #x69c1 #x4786 #x9dc6 #xa1cc #x2c6f #x84aa #xa9dc #x88da #x5152 #xc66d #x27c8 #x7fc7 #x0bf3 #x9147 #x6351 #x2967
                     #x0a85 #x2138 #x6dfc #x0d13 #x7354 #x0abb #xc92e #x2c85 #xe8a1 #x664b #x8b70 #x51a3 #xe819 #x0624 #x3585 #xa070
                     #xc116 #x6c08 #x774c #xbcb5 #x0cb3 #xaa4a #xca4f #x6ff3 #x82ee #x636f #x7814 #x0208 #xfffa #x6ceb #xa3f7 #x78f2))
          (setf (svref v i) h) (setq i (+ i 1)))
        (setq *%sha256-k* v))))

;;; The same function in raw 32-bit words, for a target the compiler has them on (docs/w32.md): every
;;; 32-bit one.  In halves each word is two fixnums and each rotation six operations on them.  No raw
;;; word lives across a point where the collector can run: a scope reads its operands as halves first,
;;; computes, and leaves its results as halves; (declare (w32-raw ...)) checks that.
(defmacro %sha256-w32-body ()
  (let ((ws '(wa wb wc wd we wf wg wh8))
        (hs '((ah al) (bh bl) (ch cl) (dh dl) (eh el) (fh fl) (gh gl) (hh hl)))
        ;; the halves of K and of W for each of the eight rounds of a scope
        (ops '((k0 l0 x0 y0) (k1 l1 x1 y1) (k2 l2 x2 y2) (k3 l3 x3 y3)
               (k4 l4 x4 y4) (k5 l5 x5 y5) (k6 l6 x6 y6) (k7 l7 x7 y7))))
    (labels ((ref (v) (list 'w32-ref v))
             (rotr (v n) (list 'w32-rotl (ref v) (- 32 n)))
             (xor3 (a b c) (list 'w32-xor (list 'w32-xor a b) c))
             (plus (a b) (list 'w32-add a b))
             (put (v tree) (list 'setq v (list '%w32 (list 'w32-raw tree))))
             (halves (h l v) (list (list 'setq h (list '%w32 (list 'w32-hi16 (ref v))))
                                   (list 'setq l (list '%w32 (list 'w32-lo16 (ref v))))))
             (join (h l) (list 'w32-join h l))
             (rounds ()
               (let ((s ws) (out nil))
                 (dolist (o ops (nreverse out))
                   (destructuring-bind (a b c d e f g h) s
                     (dolist (form
                              (list
                               (put 't1 (plus (plus (ref h) (join (first o) (second o))) (join (third o) (fourth o))))
                               (put 't1 (plus (ref 't1) (xor3 (rotr e 6) (rotr e 11) (rotr e 25))))
                               (put 't1 (plus (ref 't1) (list 'w32-xor (list 'w32-and (list 'w32-xor (ref f) (ref g)) (ref e))
                                                                       (ref g))))
                               (put d (plus (ref d) (ref 't1)))
                               (put 't1 (plus (ref 't1) (xor3 (rotr a 2) (rotr a 13) (rotr a 22))))
                               (put h (plus (list 'w32-or (list 'w32-and (list 'w32-or (ref a) (ref b)) (ref c))
                                                          (list 'w32-and (ref a) (ref b)))
                                            (ref 't1)))))
                       (push form out))
                     ;; this round's H is the next one's A
                     (setq s (list h a b c d e f g)))))))
      `(let ((k (%sha256-k)) (wh (make-array 64)) (wl (make-array 64)))
         (declare (type simple-vector k wh wl))
         (dotimes (block nblocks t)
           (let ((p off))
             (declare (type fixnum p))
             (dotimes (i 16)
               (setf (svref wh i) (logior (ash (aref buf p) 8) (aref buf (+ p 1)))
                     (svref wl i) (logior (ash (aref buf (+ p 2)) 8) (aref buf (+ p 3))))
               (setq p (+ p 4))))
           (setq off (+ off 64))
           (do ((i 16 (+ i 1))) ((>= i 64))
             (declare (type fixnum i))
             (let ((xh (svref wh (- i 15))) (xl (svref wl (- i 15)))
                   (yh (svref wh (- i 2))) (yl (svref wl (- i 2)))
                   (uh (svref wh (- i 16))) (ul (svref wl (- i 16)))
                   (vh (svref wh (- i 7))) (vl (svref wl (- i 7)))
                   (x 0) (y 0) (sum 0))
               (declare (type fixnum xh xl yh yl uh ul vh vl) (w32-raw x y sum))
               ,(put 'x (join 'xh 'xl))
               ,(put 'y (join 'yh 'yl))
               ,(put 'sum (plus (join 'uh 'ul) (join 'vh 'vl)))
               ,(put 'sum (plus (ref 'sum) (xor3 (rotr 'x 7) (rotr 'x 18) (list 'w32-shr (ref 'x) 3))))
               ,(put 'sum (plus (ref 'sum) (xor3 (rotr 'y 17) (rotr 'y 19) (list 'w32-shr (ref 'y) 10))))
               ,@(halves 'xh 'xl 'sum)
               (setf (svref wh i) xh (svref wl i) xl)))
           (let (,@(let ((i -1)) (mapcan (lambda (p) (mapcar (lambda (v) (list v (list 'svref 'hv (incf i)))) p)) hs)))
             (declare (type fixnum ,@(apply #'append hs)))
             (do ((i 0 (+ i 8))) ((>= i 64))
               (declare (type fixnum i))
               (let (,@(let ((j -1))
                         (mapcan (lambda (o)
                                   (incf j)
                                   (list (list (first o) `(svref k (+ i ,j))) (list (second o) `(svref k (+ i ,(+ j 64))))
                                         (list (third o) `(svref wh (+ i ,j))) (list (fourth o) `(svref wl (+ i ,j)))))
                                 ops))
                     ,@(mapcar (lambda (v) (list v 0)) ws) (t1 0))
                 (declare (type fixnum ,@(apply #'append ops)) (w32-raw ,@ws t1))
                 ,@(mapcar (lambda (v p) (put v (join (first p) (second p)))) ws hs)
                 ,@(rounds)
                 ,@(mapcan (lambda (v p) (halves (first p) (second p) v)) ws hs)
                 nil))
             ,@(let ((i -2))
                 (mapcar (lambda (p)
                           (incf i 2)
                           `(let ((s (+ (the fixnum (svref hv ,(+ i 1))) ,(second p))))
                              (declare (type fixnum s))
                              (setf (svref hv ,(+ i 1)) (logand s 65535)
                                    (svref hv ,i) (logand (+ (ash s -16) (the fixnum (svref hv ,i)) ,(first p)) 65535))))
                         hs))))))))

(defun %sha256-blocks-lisp (hv buf off nblocks)
  "Compress NBLOCKS 64-octet blocks of BUF, a simple (unsigned-byte 8) vector, from OFF into HV: 16
   halves, H0 high, H0 low, H1 high ...  Returns T."
  (declare (type simple-vector hv) (type (simple-array (unsigned-byte 8) (*)) buf) (type fixnum off nblocks))
  (%if-w32
   (%sha256-w32-body)
   (let ((k (%sha256-k)) (wh (make-array 64)) (wl (make-array 64)))
     (declare (type simple-vector k wh wl))
     ;; the high / low half of ROTR(H:L, N); past 16 the halves swap.  Bits that move to the other
     ;; half are masked BEFORE the shift left: shifted first, a half reached 2^30.
     (macrolet ((rh (n h l) (if (>= n 16) `(rh ,(- n 16) ,l ,h)
                                `(logior (ash ,h ,(- n)) (ash (logand ,l ,(1- (ash 1 n))) ,(- 16 n)))))
                (rl (n h l) (if (>= n 16) `(rl ,(- n 16) ,l ,h)
                                `(logior (ash ,l ,(- n)) (ash (logand ,h ,(1- (ash 1 n))) ,(- 16 n)))))
                (sh (n h) `(ash ,h ,(- n)))
                (sl (n h l) `(logior (ash ,l ,(- n)) (ash (logand ,h ,(1- (ash 1 n))) ,(- 16 n))))
                (add (i h l) `(let ((s (+ (the fixnum (svref hv ,(+ i 1))) ,l)))
                                (declare (type fixnum s))
                                (setf (svref hv ,(+ i 1)) (logand s 65535)
                                      (svref hv ,i) (logand (+ (ash s -16) (the fixnum (svref hv ,i)) ,h) 65535)))))
       (dotimes (block nblocks t)
         (let ((p off))
           (declare (type fixnum p))
           (dotimes (i 16)
             (setf (svref wh i) (logior (ash (aref buf p) 8) (aref buf (+ p 1)))
                   (svref wl i) (logior (ash (aref buf (+ p 2)) 8) (aref buf (+ p 3))))
             (setq p (+ p 4))))
         (setq off (+ off 64))
         (do ((i 16 (+ i 1))) ((>= i 64))
           (declare (type fixnum i))
           (let* ((xh (svref wh (- i 15))) (xl (svref wl (- i 15)))
                  (yh (svref wh (- i 2))) (yl (svref wl (- i 2)))
                  (lo (+ (the fixnum (svref wl (- i 16))) (the fixnum (svref wl (- i 7)))
                         (logxor (rl 7 xh xl) (rl 18 xh xl) (sl 3 xh xl))
                         (logxor (rl 17 yh yl) (rl 19 yh yl) (sl 10 yh yl)))))
             (declare (type fixnum xh xl yh yl lo))
             (setf (svref wl i) (logand lo 65535)
                   (svref wh i) (logand (+ (ash lo -16) (the fixnum (svref wh (- i 16))) (the fixnum (svref wh (- i 7)))
                                           (logxor (rh 7 xh xl) (rh 18 xh xl) (sh 3 xh))
                                           (logxor (rh 17 yh yl) (rh 19 yh yl) (sh 10 yh)))
                                        65535))))
         (let ((ah (svref hv 0)) (al (svref hv 1)) (bh (svref hv 2)) (bl (svref hv 3))
               (ch (svref hv 4)) (cl (svref hv 5)) (dh (svref hv 6)) (dl (svref hv 7))
               (eh (svref hv 8)) (el (svref hv 9)) (fh (svref hv 10)) (fl (svref hv 11))
               (gh (svref hv 12)) (gl (svref hv 13)) (hh (svref hv 14)) (hl (svref hv 15)))
           (declare (type fixnum ah al bh bl ch cl dh dl eh el fh fl gh gl hh hl))
           (dotimes (i 64)
             (let* ((x (+ hl (logxor (rl 6 eh el) (rl 11 eh el) (rl 25 eh el))
                          (logxor (logand el fl) (logand (logxor el 65535) gl))
                          (the fixnum (svref k (+ i 64))) (the fixnum (svref wl i))))
                    (t1h (+ (ash x -16) hh (logxor (rh 6 eh el) (rh 11 eh el) (rh 25 eh el))
                            (logxor (logand eh fh) (logand (logxor eh 65535) gh))
                            (the fixnum (svref k i)) (the fixnum (svref wh i))))
                    (t1l (logand x 65535))
                    (y (+ (logxor (rl 2 ah al) (rl 13 ah al) (rl 22 ah al))
                          (logxor (logand al bl) (logand al cl) (logand bl cl))))
                    (t2h (+ (ash y -16) (logxor (rh 2 ah al) (rh 13 ah al) (rh 22 ah al))
                            (logxor (logand ah bh) (logand ah ch) (logand bh ch))))
                    (t2l (logand y 65535)))
               (declare (type fixnum x t1h t1l y t2h t2l))
               (setq hh gh hl gl gh fh gl fl fh eh fl el)
               (let ((s (+ dl t1l)))
                 (declare (type fixnum s))
                 (setq el (logand s 65535) eh (logand (+ (ash s -16) dh t1h) 65535)))
               (setq dh ch dl cl ch bh cl bl bh ah bl al)
               (let ((s (+ t1l t2l)))
                 (declare (type fixnum s))
                 (setq al (logand s 65535) ah (logand (+ (ash s -16) t1h t2h) 65535)))))
           (add 0 ah al) (add 2 bh bl) (add 4 ch cl) (add 6 dh dl)
           (add 8 eh el) (add 10 fh fl) (add 12 gh gl) (add 14 hh hl)))))))
