;;;; AES Key Wrap -- RFC 3394 (the index-based form of section 2.2.1 / 2.2.2)
;;;; Needs crypto/aes.lisp.  KEK: 16 octets (AES-128) or 32 (AES-256).
;;;; WPA2's group key and IGTK arrive in EAPOL-Key frames wrapped under the KEK.

(defparameter *aes-keywrap-default-iv*
  (make-array 8 :element-type '(unsigned-byte 8) :initial-element #xA6))

(defun %aes-keywrap-expand (kek)
  "(values expanded-key rounds) for a 16- or 32-octet KEK."
  (case (length kek)
    (16 (values (aes-expand-key-128 kek) 10))
    (32 (values (aes-expand-key-256 kek) 14))
    (t (error "AES key wrap: KEK of ~D octets (16 or 32 supported)" (length kek)))))

(defun %aes-keywrap-xor-t (b tval)
  "B[0..7] ^= the 64-bit big-endian counter TVAL."
  (dotimes (i 8 b)
    (setf (aref b (- 7 i)) (logxor (aref b (- 7 i)) (ldb (byte 8 (* 8 i)) tval)))))

(defun aes-key-wrap (kek plaintext &optional (iv *aes-keywrap-default-iv*))
  "Wrap PLAINTEXT (a multiple of 8 octets, at least 16) under KEK.
   Returns |PLAINTEXT| + 8 octets."
  (let ((len (length plaintext)))
    (unless (and (>= len 16) (zerop (mod len 8)))
      (error "AES key wrap: plaintext of ~D octets (a multiple of 8, >= 16)" len))
    (multiple-value-bind (ek rounds) (%aes-keywrap-expand kek)
      (let* ((n (floor len 8))
             (out (make-array (+ len 8) :element-type '(unsigned-byte 8)))
             (b (make-array 16 :element-type '(unsigned-byte 8))))
        (replace out iv)
        (replace out plaintext :start1 8)
        ;; out[0..7] is A, out[8i..8i+7] is R[i]
        (dotimes (j 6)
          (loop for i from 1 to n
                do (replace b out :end2 8)
                   (replace b out :start1 8 :start2 (* 8 i) :end2 (* 8 (1+ i)))
                   (let ((e (aes-encrypt-block b ek rounds)))
                     (%aes-keywrap-xor-t e (+ (* n j) i))
                     (replace out e :end2 8)
                     (replace out e :start1 (* 8 i) :start2 8))))
        out))))

(defun aes-key-unwrap (kek ciphertext &optional (iv *aes-keywrap-default-iv*))
  "Unwrap CIPHERTEXT (a multiple of 8 octets, at least 24) under KEK.
   Returns the plaintext, or NIL if the integrity check value is not IV."
  (let ((len (length ciphertext)))
    (unless (and (>= len 24) (zerop (mod len 8)))
      (error "AES key unwrap: ciphertext of ~D octets (a multiple of 8, >= 24)" len))
    (multiple-value-bind (ek rounds) (%aes-keywrap-expand kek)
      (let* ((n (1- (floor len 8)))
             (r (make-array len :element-type '(unsigned-byte 8)))
             (b (make-array 16 :element-type '(unsigned-byte 8))))
        (replace r ciphertext)
        (loop for j from 5 downto 0
              do (loop for i from n downto 1
                       do (replace b r :end2 8)
                          (%aes-keywrap-xor-t b (+ (* n j) i))
                          (replace b r :start1 8 :start2 (* 8 i) :end2 (* 8 (1+ i)))
                          (let ((d (aes-decrypt-block b ek rounds)))
                            (replace r d :end2 8)
                            (replace r d :start1 (* 8 i) :start2 8))))
        (let ((diff 0))
          (dotimes (i 8) (setf diff (logior diff (logxor (aref r i) (aref iv i)))))
          (when (zerop diff)
            (subseq r 8)))))))
