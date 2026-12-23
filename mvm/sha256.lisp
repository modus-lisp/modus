;;;; mvm/sha256.lisp -- SHA-256's compression, compiled into every image.
;;;;
;;;; lib/pea.lisp checks each pea it reads against its hashes, on images that install libraries
;;;; that way because they have nothing yet -- and in Lisp loaded at run time, which an image with no
;;;; native tier interprets: 4 s a KB on arm32 and PowerPC (qemu-user), minutes for a small library.
;;;; Here it is machine code from the build.  The words are two 16-bit halves, as there: no
;;;; intermediate passes 2^20, a fixnum on every target.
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

(defun %sha256-blocks-lisp (hv buf off nblocks)
  "Compress NBLOCKS 64-octet blocks of BUF, a simple (unsigned-byte 8) vector, from OFF into HV: 16
   halves, H0 high, H0 low, H1 high ...  Returns T."
  (declare (type simple-vector hv) (type (simple-array (unsigned-byte 8) (*)) buf) (type fixnum off nblocks))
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
          (add 8 eh el) (add 10 fh fl) (add 12 gh gl) (add 14 hh hl))))))
