;;;; AES-CCM -- RFC 3610 / NIST SP 800-38C, generic M (tag octets) and L (length octets)
;;;; Needs crypto/aes.lisp.  Key: 16 or 32 octets.  The nonce is 15 - L octets
;;;; (7..13), so L comes from the nonce's length; M is 4, 6, ..., 16.
;;;; 802.11 CCMP is M = 8, L = 2 (13-octet nonce) -- see crypto/wpa.lisp.
;;;;
;;;; Like aes-gcm-encrypt / aes-gcm-decrypt: encryption returns (ciphertext . tag),
;;;; decryption takes the tag apart and returns the plaintext, or NIL on a bad tag.

(defun %ccm-expand (key)
  (case (length key)
    (16 (values (aes-expand-key-128 key) 10))
    (32 (values (aes-expand-key-256 key) 14))
    (t (error "AES-CCM: key of ~D octets (16 or 32 supported)" (length key)))))

(defun %ccm-check (nonce tag-length msg-length)
  "L, after checking the parameters."
  (let ((l (- 15 (length nonce))))
    (unless (<= 2 l 8)
      (error "AES-CCM: nonce of ~D octets (7..13)" (length nonce)))
    (unless (and (<= 4 tag-length 16) (evenp tag-length))
      (error "AES-CCM: tag of ~D octets (4, 6, ..., 16)" tag-length))
    (unless (< msg-length (expt 2 (* 8 l)))
      (error "AES-CCM: message of ~D octets is too long for L = ~D" msg-length l))
    l))

(defun %ccm-counter-block (nonce l i out)
  "A_i: flags L-1, the nonce, I in L octets big-endian."
  (setf (aref out 0) (1- l))
  (replace out nonce :start1 1)
  (dotimes (k l out)
    (setf (aref out (- 15 k)) (ldb (byte 8 (* 8 k)) i))))

(defun %ccm-mac (ek rounds nonce l tag-length aad msg)
  "The unencrypted CBC-MAC T (TAG-LENGTH octets) over B_0, the encoded AAD and MSG."
  (let* ((alen (length aad))
         (mlen (length msg))
         (x (make-array 16 :element-type '(unsigned-byte 8) :initial-element 0))
         (pos 0))
    ;; X_1 = E(B_0)
    (setf (aref x 0) (logior (if (> alen 0) #x40 0)
                             (ash (floor (- tag-length 2) 2) 3)
                             (1- l)))
    (replace x nonce :start1 1)
    (dotimes (k l) (setf (aref x (- 15 k)) (ldb (byte 8 (* 8 k)) mlen)))
    (setf x (aes-encrypt-block x ek rounds))
    (flet ((feed (octet)
             (setf (aref x pos) (logxor (aref x pos) octet))
             (incf pos)
             (when (= pos 16)
               (setf x (aes-encrypt-block x ek rounds) pos 0)))
           (flush ()                    ; zero-pad the current block
             (when (> pos 0)
               (setf x (aes-encrypt-block x ek rounds) pos 0))))
      (when (> alen 0)
        (cond ((< alen (- 65536 256))
               (feed (ldb (byte 8 8) alen)) (feed (ldb (byte 8 0) alen)))
              ((< alen (expt 2 32))
               (feed #xFF) (feed #xFE)
               (loop for s from 24 downto 0 by 8 do (feed (ldb (byte 8 s) alen))))
              (t
               (feed #xFF) (feed #xFF)
               (loop for s from 56 downto 0 by 8 do (feed (ldb (byte 8 s) alen)))))
        (dotimes (i alen) (feed (aref aad i)))
        (flush))
      (dotimes (i mlen) (feed (aref msg i)))
      (flush))
    (subseq x 0 tag-length)))

(defun %ccm-ctr (ek rounds nonce l data out)
  "OUT = DATA xor S_1 S_2 ..., the keystream from counter 1."
  (let ((a (make-array 16 :element-type '(unsigned-byte 8)))
        (n (length data)))
    (do ((off 0 (+ off 16)) (i 1 (1+ i))) ((>= off n) out)
      (let ((s (aes-encrypt-block (%ccm-counter-block nonce l i a) ek rounds)))
        (dotimes (k (min 16 (- n off)))
          (setf (aref out (+ off k)) (logxor (aref data (+ off k)) (aref s k))))))))

(defun %ccm-s0-xor (ek rounds nonce l tag)
  "TAG xor the first |TAG| octets of S_0, in place."
  (let ((s0 (aes-encrypt-block
             (%ccm-counter-block nonce l 0 (make-array 16 :element-type '(unsigned-byte 8)))
             ek rounds)))
    (dotimes (k (length tag) tag)
      (setf (aref tag k) (logxor (aref tag k) (aref s0 k))))))

(defun aes-ccm-encrypt (key nonce plaintext aad &optional (tag-length 16))
  "AES-CCM encryption. Returns (ciphertext . tag); the RFC 3610 output is their
   concatenation.  AAD may be empty."
  (let* ((aad (or aad (make-array 0 :element-type '(unsigned-byte 8))))
         (l (%ccm-check nonce tag-length (length plaintext))))
    (multiple-value-bind (ek rounds) (%ccm-expand key)
      (let ((tag (%ccm-mac ek rounds nonce l tag-length aad plaintext))
            (ct (make-array (length plaintext) :element-type '(unsigned-byte 8))))
        (%ccm-ctr ek rounds nonce l plaintext ct)
        (cons ct (%ccm-s0-xor ek rounds nonce l tag))))))

(defun aes-ccm-decrypt (key nonce ciphertext aad tag)
  "AES-CCM decryption and verification. The tag length M is |TAG|.
   Returns the plaintext, or NIL if the tag does not match."
  (let* ((aad (or aad (make-array 0 :element-type '(unsigned-byte 8))))
         (l (%ccm-check nonce (length tag) (length ciphertext))))
    (multiple-value-bind (ek rounds) (%ccm-expand key)
      (let ((pt (make-array (length ciphertext) :element-type '(unsigned-byte 8))))
        (%ccm-ctr ek rounds nonce l ciphertext pt)
        (let ((expect (%ccm-s0-xor ek rounds nonce l
                                   (%ccm-mac ek rounds nonce l (length tag) aad pt)))
              (diff 0))
          (dotimes (k (length tag)) (setf diff (logior diff (logxor (aref expect k) (aref tag k)))))
          (when (zerop diff) pt))))))
