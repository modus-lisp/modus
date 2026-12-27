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

;;; ---- the same, by words ------------------------------------------------------------------------
;;; Every data frame of a WPA2 network goes through here, twice over (the MAC and the keystream), and
;;; octet by octet that was ~10 ms for a full one, 57 us a block.  Where a fixnum holds 32 bits: the
;;; state is four words, a round is table look-ups (the S-box and MixColumns in one, FIPS 197's
;;; equations; tables as crypto/aes.lisp's S-box is), and each key's schedule is kept.  A 30-bit
;;; fixnum would make a bignum of every word: those targets keep the octets.

(defvar *ccm-words-p* (> most-positive-fixnum #xFFFFFFFF))
(defvar *ccm-tables* nil "#(T0 T1 T2 T3 S): simple vectors of 256.")
(defvar *ccm-schedules* nil "The last keys': ((KEY-COPY ROUNDS . WORDS) ...), four at most.")

(defun %ccm-tables ()
  (or *ccm-tables*
      (let ((v (vector (make-array 256) (make-array 256) (make-array 256) (make-array 256) (make-array 256))))
        (dotimes (i 256)
          (let* ((s (aref *aes-sbox* i)) (s2 (logand #xFF (logxor (ash s 1) (if (logbitp 7 s) #x1B 0)))) (s3 (logxor s2 s)))
            (flet ((w (a b c d) (logior (ash a 24) (ash b 16) (ash c 8) d)))
              (setf (svref (svref v 0) i) (w s2 s s s3) (svref (svref v 1) i) (w s3 s2 s s)
                    (svref (svref v 2) i) (w s s3 s2 s) (svref (svref v 3) i) (w s s s3 s2)
                    (svref (svref v 4) i) s))))
        (setf *ccm-tables* v))))

(defun %ccm-schedule (key)
  "(ROUNDS . WORDS) of KEY."
  (or (cdr (find-if (lambda (e) (and (= (length (car e)) (length key))
                                     (dotimes (i (length key) t)
                                       (unless (= (aref (car e) i) (aref key i)) (return nil)))))
                    *ccm-schedules*))
      (multiple-value-bind (ek rounds) (%ccm-expand key)
        (let ((w (make-array (* 4 (1+ rounds)))))
          (dotimes (i (length w))
            (setf (svref w i) (logior (ash (aref ek (* 4 i)) 24) (ash (aref ek (+ 1 (* 4 i))) 16)
                                      (ash (aref ek (+ 2 (* 4 i))) 8) (aref ek (+ 3 (* 4 i))))))
          (let ((e (cons rounds w)))
            (setf *ccm-schedules* (cons (cons (copy-seq key) e)
                                        (subseq *ccm-schedules* 0 (min 3 (length *ccm-schedules*)))))
            e)))))

(defun %ccm-block (x w rounds tables)
  "The block in X (four words, a simple vector) encrypted in place."
  (declare (type simple-vector x w tables) (type fixnum rounds) (optimize (speed 3) (safety 0)))
  (let ((t0 (svref tables 0)) (t1 (svref tables 1)) (t2 (svref tables 2)) (t3 (svref tables 3)) (s (svref tables 4))
        (a (logxor (the fixnum (svref x 0)) (the fixnum (svref w 0))))
        (b (logxor (the fixnum (svref x 1)) (the fixnum (svref w 1))))
        (c (logxor (the fixnum (svref x 2)) (the fixnum (svref w 2))))
        (d (logxor (the fixnum (svref x 3)) (the fixnum (svref w 3))))
        (k 4))
    (declare (type simple-vector t0 t1 t2 t3 s) (type fixnum a b c d k))
    (macrolet ((mix (p q r u i)
                 `(logxor (the fixnum (svref t0 (logand (ash ,p -24) 255))) (the fixnum (svref t1 (logand (ash ,q -16) 255)))
                          (the fixnum (svref t2 (logand (ash ,r -8) 255))) (the fixnum (svref t3 (logand ,u 255)))
                          (the fixnum (svref w (+ k ,i)))))
               (end (p q r u i)
                 `(logxor (ash (the fixnum (svref s (logand (ash ,p -24) 255))) 24)
                          (ash (the fixnum (svref s (logand (ash ,q -16) 255))) 16)
                          (ash (the fixnum (svref s (logand (ash ,r -8) 255))) 8)
                          (the fixnum (svref s (logand ,u 255)))
                          (the fixnum (svref w (+ k ,i))))))
      (dotimes (r (1- rounds))
        (let ((e (mix a b c d 0)) (f (mix b c d a 1)) (g (mix c d a b 2)) (h (mix d a b c 3)))
          (declare (type fixnum e f g h))
          (setq a e b f c g d h k (+ k 4))))
      (setf (svref x 0) (end a b c d 0) (svref x 1) (end b c d a 1)
            (svref x 2) (end c d a b 2) (svref x 3) (end d a b c 3)))
    x))

(defun %ccm-words (v)
  "The four words of the 16 octets V."
  (let ((x (make-array 4)))
    (dotimes (i 4 x)
      (setf (svref x i) (logior (ash (aref v (* 4 i)) 24) (ash (aref v (+ 1 (* 4 i))) 16)
                                (ash (aref v (+ 2 (* 4 i))) 8) (aref v (+ 3 (* 4 i))))))))

(defun %ccm-run (key nonce l tag-length aad in out opening)
  "OUT = IN under KEY's keystream; the tag (TAG-LENGTH octets, S_0 already on it) of whichever of them
   is the plaintext: OUT when OPENING."
  (let* ((e (%ccm-schedule key)) (rounds (car e)) (w (cdr e)) (tables (%ccm-tables)) (n (length in)) (alen (length aad))
         (b (make-array 16 :element-type '(unsigned-byte 8) :initial-element 0))
         (x nil) (ctr (%ccm-words (%ccm-counter-block nonce l 0 b))) (s (make-array 4)) (s0 nil)
         (tag (make-array tag-length :element-type '(unsigned-byte 8))))
    (declare (type fixnum n alen rounds) (type simple-vector ctr s w))
    ;; B_0, then the AAD with its length before it, a block at a time
    (setf (aref b 0) (logior (if (> alen 0) #x40 0) (ash (floor (- tag-length 2) 2) 3) (1- l)))
    (dotimes (k l) (setf (aref b (- 15 k)) (ldb (byte 8 (* 8 k)) n)))
    (setf x (%ccm-block (%ccm-words b) w rounds tables))
    (when (> alen 0)
      (let ((pos 0))
        (flet ((feed (octet)
                 (setf (aref b pos) octet) (incf pos)
                 (when (= pos 16) (%ccm-mix x b) (%ccm-block x w rounds tables) (setf pos 0))))
          (dolist (o (%ccm-aad-length alen)) (feed o))
          (dotimes (i alen) (feed (aref aad i)))
          (loop until (zerop pos) do (feed 0)))))
    (setf s0 (%ccm-block (copy-seq ctr) w rounds tables))
    (%ccm-body in out n x ctr s w rounds tables opening)
    (dotimes (k tag-length tag)
      (setf (aref tag k) (logand 255 (ash (logxor (svref x (ash k -2)) (svref s0 (ash k -2))) (- (* 8 (- 3 (logand k 3))))))))
    tag))

(defun %ccm-mix (x b)
  "The 16 octets B into the MAC's words X."
  (let ((v (%ccm-words b))) (dotimes (i 4 x) (setf (svref x i) (logxor (svref x i) (svref v i))))))

(defun %ccm-aad-length (alen)
  "What goes before an AAD of ALEN octets: a list of octets."
  (flet ((be (n) (loop for s from (* 8 (1- n)) downto 0 by 8 collect (ldb (byte 8 s) alen))))
    (cond ((< alen (- 65536 256)) (be 2)) ((< alen (expt 2 32)) (list* #xFF #xFE (be 4))) (t (list* #xFF #xFF (be 8))))))

(defun %ccm-body (in out n x ctr s w rounds tables opening)
  "The N octets of IN to OUT, the plaintext's into the MAC X."
  (declare (type (simple-array (unsigned-byte 8) (*)) in out) (type fixnum n rounds) (type simple-vector x ctr s w tables)
           (optimize (speed 3) (safety 0)))
  (let ((off 0))
    (declare (type fixnum off))
    (loop
      (when (>= off n) (return))
      ;; the next counter: its low word, a carry past it (never for a frame) into the one above
      (let ((low (logand #xFFFFFFFF (+ (the fixnum (svref ctr 3)) 1))))
        (declare (type fixnum low))
        (setf (svref ctr 3) low)
        (when (= low 0) (setf (svref ctr 2) (logand #xFFFFFFFF (+ (the fixnum (svref ctr 2)) 1)))))
      (setf (svref s 0) (svref ctr 0) (svref s 1) (svref ctr 1) (svref s 2) (svref ctr 2) (svref s 3) (svref ctr 3))
      (%ccm-block s w rounds tables)
      (let ((left (- n off)))
        (declare (type fixnum left))
        (dotimes (i 4)
          (let ((o (+ off (ash i 2))) (k (svref s i)) (v 0) (m #xFFFFFFFF) (have (- left (ash i 2))))
            (declare (type fixnum o k v m have))
            (when (<= have 0) (return))
            (cond ((>= have 4)
                   (setq v (logior (ash (aref in o) 24) (ash (aref in (+ o 1)) 16) (ash (aref in (+ o 2)) 8) (aref in (+ o 3)))))
                  ;; the last word, short: what is not there is zero, in the MAC too
                  (t (dotimes (j have) (setq v (logior v (ash (aref in (+ o j)) (- 24 (ash j 3))))))
                     (setq m (logand #xFFFFFFFF (ash #xFFFFFFFF (- 32 (ash have 3)))))))
            (let ((y (logand m (logxor v k))))
              (declare (type fixnum y))
              (setf (svref x i) (logxor (the fixnum (svref x i)) (if opening y v)))
              (cond ((>= have 4)
                     (setf (aref out o) (logand 255 (ash y -24)) (aref out (+ o 1)) (logand 255 (ash y -16))
                           (aref out (+ o 2)) (logand 255 (ash y -8)) (aref out (+ o 3)) (logand 255 y)))
                    (t (dotimes (j have) (setf (aref out (+ o j)) (logand 255 (ash y (- (- 24 (ash j 3)))))))))))))
      (%ccm-block x w rounds tables)
      (setq off (+ off 16)))
    out))

(defun %ccm-octets (v)
  (if (typep v '(simple-array (unsigned-byte 8) (*))) v (coerce v '(simple-array (unsigned-byte 8) (*)))))

(defun aes-ccm-encrypt (key nonce plaintext aad &optional (tag-length 16))
  "AES-CCM encryption. Returns (ciphertext . tag); the RFC 3610 output is their
   concatenation.  AAD may be empty."
  (let* ((aad (or aad (make-array 0 :element-type '(unsigned-byte 8))))
         (l (%ccm-check nonce tag-length (length plaintext))))
    (when *ccm-words-p*
      (let ((ct (make-array (length plaintext) :element-type '(unsigned-byte 8))))
        (return-from aes-ccm-encrypt
          (cons ct (%ccm-run key nonce l tag-length aad (%ccm-octets plaintext) ct nil)))))
    (multiple-value-bind (ek rounds) (%ccm-expand key)
      (let ((tag (%ccm-mac ek rounds nonce l tag-length aad plaintext))
            (ct (make-array (length plaintext) :element-type '(unsigned-byte 8))))
        (%ccm-ctr ek rounds nonce l plaintext ct)
        (cons ct (%ccm-s0-xor ek rounds nonce l tag))))))

(defun %ccm-same-p (a b)
  (let ((diff 0))
    (dotimes (k (length b) (zerop diff)) (setf diff (logior diff (logxor (aref a k) (aref b k)))))))

(defun aes-ccm-decrypt (key nonce ciphertext aad tag)
  "AES-CCM decryption and verification. The tag length M is |TAG|.
   Returns the plaintext, or NIL if the tag does not match."
  (let* ((aad (or aad (make-array 0 :element-type '(unsigned-byte 8))))
         (l (%ccm-check nonce (length tag) (length ciphertext)))
         (pt (make-array (length ciphertext) :element-type '(unsigned-byte 8))))
    (if *ccm-words-p*
        (let ((expect (%ccm-run key nonce l (length tag) aad (%ccm-octets ciphertext) pt t)))
          (and (%ccm-same-p expect tag) pt))
        (multiple-value-bind (ek rounds) (%ccm-expand key)
          (%ccm-ctr ek rounds nonce l ciphertext pt)
          (and (%ccm-same-p (%ccm-s0-xor ek rounds nonce l (%ccm-mac ek rounds nonce l (length tag) aad pt)) tag)
               pt)))))
