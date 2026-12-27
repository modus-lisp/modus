;;;; SHA-1, HMAC-SHA1 and PBKDF2-HMAC-SHA1 -- portable CL
;;;; FIPS 180-4 / RFC 3174, RFC 2104 / RFC 2202, RFC 8018 / RFC 6070.
;;;;
;;;; WPA2-PSK's pairwise master key is (pbkdf2-hmac-sha1 passphrase ssid 4096 32)
;;;; -- see WPA2-PSK below.  That is 8192 HMACs, 16384 SHA-1 compressions, so the
;;;; PBKDF2 inner loop never touches bytes: each U_j is kept as five 32-bit words,
;;;; the HMAC inner and outer states are compressed once from the key, and every
;;;; iteration reuses one schedule vector and one state vector (no allocation).
;;;;
;;;; Arithmetic is on 32-bit words held in fixnums: allocation-free where fixnums are
;;;; 62 bits (x64, aarch64).  On a 30-bit-fixnum target the words are bignums.
;;;;
;;;; Octets in: any vector of (unsigned-byte 8) (a string is taken as its char
;;;; codes where noted).  Octets out: (simple-array (unsigned-byte 8) (*)).

(defmacro %sha1-rotl (x n)
  "Rotate the 32-bit word X left by the constant N."
  `(logior (logand (ash ,x ,n) #xFFFFFFFF) (ash ,x ,(- n 32))))

(defun %sha1-octets (x)
  "X as an octet vector: a string becomes its char codes (each must be < 256)."
  (if (stringp x)
      (let ((v (make-array (length x) :element-type '(unsigned-byte 8))))
        (dotimes (i (length x) v) (setf (aref v i) (char-code (char x i)))))
      x))

(defun %sha1-new-state ()
  (make-array 5 :element-type '(unsigned-byte 32)))

(defun %sha1-new-schedule ()
  (make-array 80 :element-type '(unsigned-byte 32) :initial-element 0))

(defun %sha1-reset (h)
  (setf (aref h 0) #x67452301 (aref h 1) #xEFCDAB89 (aref h 2) #x98BADCFE
        (aref h 3) #x10325476 (aref h 4) #xC3D2E1F0)
  h)

(defun %sha1-compress (h w)
  "One SHA-1 compression: W's words 0..15 hold the block (big-endian words);
   words 16..79 are overwritten with the schedule.  Updates the state H in place."
  (declare (type (simple-array (unsigned-byte 32) (*)) h w)
           (optimize (speed 3) (safety 0)))
  (loop for i of-type fixnum from 16 below 80
        do (let ((x (logxor (aref w (- i 3)) (aref w (- i 8))
                            (aref w (- i 14)) (aref w (- i 16)))))
             (declare (type (unsigned-byte 32) x))
             (setf (aref w i) (%sha1-rotl x 1))))
  (let ((a (aref h 0)) (b (aref h 1)) (c (aref h 2)) (d (aref h 3)) (e (aref h 4)))
    (declare (type (unsigned-byte 32) a b c d e))
    (macrolet ((rounds (from to f k)
                 `(loop for i of-type fixnum from ,from below ,to
                        do (let ((tmp (logand (+ (%sha1-rotl a 5) ,f e ,k (aref w i))
                                              #xFFFFFFFF)))
                             (declare (type (unsigned-byte 32) tmp))
                             (setf e d d c c (%sha1-rotl b 30) b a a tmp)))))
      (rounds 0 20 (logior (logand b c) (logand (logxor b #xFFFFFFFF) d)) #x5A827999)
      (rounds 20 40 (logxor b c d) #x6ED9EBA1)
      (rounds 40 60 (logior (logand b c) (logand b d) (logand c d)) #x8F1BBCDC)
      (rounds 60 80 (logxor b c d) #xCA62C1D6))
    (setf (aref h 0) (logand (+ (aref h 0) a) #xFFFFFFFF)
          (aref h 1) (logand (+ (aref h 1) b) #xFFFFFFFF)
          (aref h 2) (logand (+ (aref h 2) c) #xFFFFFFFF)
          (aref h 3) (logand (+ (aref h 3) d) #xFFFFFFFF)
          (aref h 4) (logand (+ (aref h 4) e) #xFFFFFFFF)))
  h)

(defun %sha1-load-block (w data start)
  "Words 0..15 of W from the 64 octets of DATA at START."
  (dotimes (i 16 w)
    (let ((o (+ start (* i 4))))
      (setf (aref w i) (logior (ash (aref data o) 24) (ash (aref data (+ o 1)) 16)
                               (ash (aref data (+ o 2)) 8) (aref data (+ o 3)))))))

(defun %sha1-absorb (h w data prefix-octets)
  "Hash DATA into state H (already holding PREFIX-OCTETS, a multiple of 64, of
   earlier input), with the final padding for a total of PREFIX-OCTETS + |DATA|."
  (let* ((n (length data))
         (full (* 64 (floor n 64)))
         (tail (make-array 128 :element-type '(unsigned-byte 8) :initial-element 0))
         (tail-n (- n full))
         (tail-len (if (< tail-n 56) 64 128))
         (bits (* 8 (+ prefix-octets n))))
    (do ((off 0 (+ off 64))) ((>= off full))
      (%sha1-compress h (%sha1-load-block w data off)))
    (dotimes (i tail-n) (setf (aref tail i) (aref data (+ full i))))
    (setf (aref tail tail-n) #x80)
    (dotimes (i 8)
      (setf (aref tail (- tail-len 1 i)) (ldb (byte 8 (* 8 i)) bits)))
    (%sha1-compress h (%sha1-load-block w tail 0))
    (when (= tail-len 128)
      (%sha1-compress h (%sha1-load-block w tail 64)))
    h))

(defun %sha1-state-octets (h &optional (out (make-array 20 :element-type '(unsigned-byte 8)))
                                       (start 0))
  (dotimes (i 5 out)
    (let ((x (aref h i)) (o (+ start (* i 4))))
      (setf (aref out o) (ldb (byte 8 24) x) (aref out (+ o 1)) (ldb (byte 8 16) x)
            (aref out (+ o 2)) (ldb (byte 8 8) x) (aref out (+ o 3)) (ldb (byte 8 0) x)))))

(defun sha1 (data)
  "SHA-1 of the octet vector (or string) DATA. Returns 20 octets."
  (let ((h (%sha1-reset (%sha1-new-state))))
    (%sha1-absorb h (%sha1-new-schedule) (%sha1-octets data) 0)
    (%sha1-state-octets h)))

(defun sha1-hex (digest)
  (with-output-to-string (s)
    (dotimes (i (length digest)) (format s "~(~2,'0x~)" (aref digest i)))))

;;; HMAC-SHA1 (RFC 2104): the key's padded block xor ipad / opad, each compressed
;;; once into a state; a MAC is then the message absorbed after the inner state.

(defun %hmac-sha1-key-states (key)
  "The SHA-1 states after one block of K' xor ipad and K' xor opad: (values inner outer)."
  (let* ((key (%sha1-octets key))
         (k (if (> (length key) 64) (sha1 key) key))
         (pad (make-array 64 :element-type '(unsigned-byte 8) :initial-element 0))
         (w (%sha1-new-schedule))
         (inner (%sha1-reset (%sha1-new-state)))
         (outer (%sha1-reset (%sha1-new-state))))
    (dotimes (i 64) (setf (aref pad i) (logxor (if (< i (length k)) (aref k i) 0) #x36)))
    (%sha1-compress inner (%sha1-load-block w pad 0))
    (dotimes (i 64) (setf (aref pad i) (logxor (if (< i (length k)) (aref k i) 0) #x5c)))
    (%sha1-compress outer (%sha1-load-block w pad 0))
    (values inner outer)))

(defun %hmac-sha1-with-states (inner outer message h w)
  "HMAC of MESSAGE from precomputed key states, into the scratch state H (returned)."
  (replace h inner)
  (%sha1-absorb h w message 64)
  (let ((ih (%sha1-state-octets h)))
    (replace h outer)
    (%sha1-absorb h w ih 64)))

(defun hmac-sha1 (key message)
  "HMAC-SHA1 of MESSAGE under KEY (octet vectors or strings). Returns 20 octets."
  (multiple-value-bind (inner outer) (%hmac-sha1-key-states key)
    (%sha1-state-octets
     (%hmac-sha1-with-states inner outer (%sha1-octets message)
                             (%sha1-new-state) (%sha1-new-schedule)))))

;;; PBKDF2-HMAC-SHA1 (RFC 8018 5.2)

(defun %pbkdf2-sha1-iterate (inner outer u acc w h count)
  "U_2 .. U_COUNT: U (five words, holding U_1) is replaced by each next U and
   xored into ACC.  A 20-octet message after a 64-octet key block is always one
   block with the same padding, so only words 0..4 of W change between calls."
  (declare (type (simple-array (unsigned-byte 32) (*)) inner outer u acc w h)
           (type fixnum count)
           (optimize (speed 3) (safety 0)))
  (loop for j of-type fixnum from 2 to count
        do (dotimes (i 5) (setf (aref w i) (aref u i)))
           (setf (aref w 5) #x80000000)
           (loop for i of-type fixnum from 6 below 15 do (setf (aref w i) 0))
           (setf (aref w 15) (* 8 (+ 64 20)))
           (dotimes (i 5) (setf (aref h i) (aref inner i)))
           (%sha1-compress h w)
           (dotimes (i 5) (setf (aref w i) (aref h i)))
           (setf (aref w 5) #x80000000)
           (loop for i of-type fixnum from 6 below 15 do (setf (aref w i) 0))
           (setf (aref w 15) (* 8 (+ 64 20)))
           (dotimes (i 5) (setf (aref u i) (aref outer i)))
           (%sha1-compress u w)
           (dotimes (i 5) (setf (aref acc i) (logxor (aref acc i) (aref u i)))))
  acc)

(defun pbkdf2-hmac-sha1 (password salt iterations dk-length &optional pause)
  "PBKDF2 with HMAC-SHA1 (RFC 8018). PASSWORD and SALT are octet vectors or strings.
   Returns DK-LENGTH octets.  PAUSE, a function of nothing, is called every 64 iterations: a caller
   with other things to keep running (4096 of them, twice, are a second on a T420) does them there."
  (let* ((salt (%sha1-octets salt))
         (slen (length salt))
         (msg (make-array (+ slen 4) :element-type '(unsigned-byte 8)))
         (out (make-array dk-length :element-type '(unsigned-byte 8)))
         (w (%sha1-new-schedule))
         (h (%sha1-new-state))
         (u (%sha1-new-state))
         (acc (%sha1-new-state))
         (t-block (make-array 20 :element-type '(unsigned-byte 8))))
    (replace msg salt)
    (multiple-value-bind (inner outer) (%hmac-sha1-key-states password)
      (loop for block-index from 1
            for pos from 0 by 20
            while (< pos dk-length)
            do (setf (aref msg slen) (ldb (byte 8 24) block-index)
                     (aref msg (+ slen 1)) (ldb (byte 8 16) block-index)
                     (aref msg (+ slen 2)) (ldb (byte 8 8) block-index)
                     (aref msg (+ slen 3)) (ldb (byte 8 0) block-index))
               (%hmac-sha1-with-states inner outer msg h w)   ; U_1
               (replace u h)
               (replace acc h)
               (if pause
                   (loop with left = (1- iterations)
                         while (plusp left)
                         do (let ((n (min 64 left)))
                              (%pbkdf2-sha1-iterate inner outer u acc w h (1+ n))
                              (decf left n)
                              (funcall pause)))
                   (%pbkdf2-sha1-iterate inner outer u acc w h iterations))
               (%sha1-state-octets acc t-block)
               (replace out t-block :start1 pos)))
    out))

(defun wpa2-psk (passphrase ssid &optional pause)
  "The WPA2-PSK pairwise master key: PBKDF2-HMAC-SHA1(PASSPHRASE, SSID, 4096, 32).
   PASSPHRASE is 8..63 ASCII characters; SSID is a string or up to 32 octets.
   PAUSE: see PBKDF2-HMAC-SHA1."
  (pbkdf2-hmac-sha1 passphrase ssid 4096 32 pause))
