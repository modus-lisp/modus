;;;; WPA2 (RSNA) key derivation and CCMP -- IEEE 802.11-2016 12.7.1.2, 12.7.1.3, 12.5.3
;;;; Needs crypto/aes.lisp, crypto/sha1.lisp, crypto/ccm.lisp.
;;;;   PMK  = (wpa2-psk passphrase ssid)                         crypto/sha1.lisp
;;;;   PTK  = (wpa-pairwise-key-expansion pmk aa spa anonce snonce)  -> KCK | KEK | TK
;;;;   CCMP = AES-CCM, M = 8, L = 2, over the MPDU's AAD and nonce
;;;; Group keys arrive wrapped under the KEK: aes-key-unwrap, crypto/aes-keywrap.lisp.

(defun ieee80211-prf (key label data bits)
  "PRF-BITS(KEY, LABEL, DATA) of IEEE 802.11-2016 12.7.1.2: the HMAC-SHA1 of
   LABEL || 0 || DATA || i for i = 0, 1, ..., concatenated and cut to BITS/8 octets.
   LABEL is a string (no terminating NUL; the 0 octet is the separator)."
  (let* ((label (%sha1-octets label))
         (data (%sha1-octets data))
         (nbytes (ceiling bits 8))
         (llen (length label))
         (msg (make-array (+ llen 1 (length data) 1) :element-type '(unsigned-byte 8)
                          :initial-element 0))
         (out (make-array nbytes :element-type '(unsigned-byte 8)))
         (w (%sha1-new-schedule))
         (h (%sha1-new-state))
         (digest (make-array 20 :element-type '(unsigned-byte 8))))
    (replace msg label)
    (replace msg data :start1 (1+ llen))
    (multiple-value-bind (inner outer) (%hmac-sha1-key-states key)
      (loop for i from 0
            for pos from 0 by 20
            while (< pos nbytes)
            do (setf (aref msg (1- (length msg))) i)
               (%sha1-state-octets (%hmac-sha1-with-states inner outer msg h w) digest)
               (replace out digest :start1 pos)))
    out))

(defun %wpa-octets< (a b)
  "A < B as big-endian unsigned numbers of equal length."
  (dotimes (i (length a) nil)
    (cond ((< (aref a i) (aref b i)) (return t))
          ((> (aref a i) (aref b i)) (return nil)))))

(defun wpa-pairwise-key-expansion (pmk aa spa anonce snonce &optional (bits 384))
  "The PTK (12.7.1.3): PRF-BITS(PMK, \"Pairwise key expansion\",
   Min(AA,SPA) || Max(AA,SPA) || Min(ANonce,SNonce) || Max(ANonce,SNonce)).
   AA and SPA are 6-octet MAC addresses, the nonces 32 octets.  384 bits for CCMP."
  (multiple-value-bind (a1 a2) (if (%wpa-octets< spa aa) (values spa aa) (values aa spa))
    (multiple-value-bind (n1 n2) (if (%wpa-octets< snonce anonce)
                                     (values snonce anonce) (values anonce snonce))
      (ieee80211-prf pmk "Pairwise key expansion"
                     (concatenate '(simple-array (unsigned-byte 8) (*)) a1 a2 n1 n2)
                     bits))))

(defun wpa-ptk-split (ptk)
  "(values kck kek tk) of a CCMP PTK: octets 0-15, 16-31, 32-47."
  (values (subseq ptk 0 16) (subseq ptk 16 32) (subseq ptk 32 48)))

;;; CCMP (12.5.3).  An MPDU here is the 802.11 MAC header followed by the body;
;;; the FCS is not included.  PN is a 48-bit integer.

(defun ieee80211-header-length (frame)
  "Octets of the MAC header of FRAME (a data or management MPDU): 24, +6 for
   Address 4 (ToDS and FromDS), +2 for QoS Control, +4 for HT Control (+HTC)."
  (let* ((fc0 (aref frame 0)) (fc1 (aref frame 1))
         (type (ldb (byte 2 2) fc0))
         (a4 (= (logand fc1 3) 3))
         (qos (and (= type 2) (logbitp 7 fc0)))
         (htc (and (logbitp 7 fc1) (or qos (= type 0)))))
    (+ 24 (if (and (= type 2) a4) 6 0) (if qos 2 0) (if htc 4 0))))

(defun ccmp-aad-and-nonce (frame pn)
  "(values aad nonce) for CCMP over the MPDU FRAME, whose header is first (12.5.3.3.3-4)."
  (let* ((fc0 (aref frame 0)) (fc1 (aref frame 1))
         (type (ldb (byte 2 2) fc0))
         (a4 (and (= type 2) (= (logand fc1 3) 3)))
         (qos (and (= type 2) (logbitp 7 fc0)))
         (qc-off (+ 24 (if a4 6 0)))
         (aad (make-array (+ 22 (if a4 6 0) (if qos 2 0)) :element-type '(unsigned-byte 8)))
         (nonce (make-array 13 :element-type '(unsigned-byte 8)))
         (priority (cond (qos (logand (aref frame qc-off) #x0F))
                         ((= type 0) #x10)          ; management frame bit
                         (t 0))))
    ;; FC: data subtype bits 4-6 masked; Retry, PwrMgt, MoreData masked; Protected set;
    ;; Order masked in a QoS data frame.
    (setf (aref aad 0) (if (= type 2) (logand fc0 #x8F) fc0)
          (aref aad 1) (logior (logand fc1 (if qos #x47 #xC7)) #x40))
    (replace aad frame :start1 2 :start2 4 :end2 22)            ; A1 A2 A3
    (setf (aref aad 20) (logand (aref frame 22) #x0F)           ; SC: fragment number only
          (aref aad 21) 0)
    (when a4 (replace aad frame :start1 22 :start2 24 :end2 30))
    (when qos
      (setf (aref aad (- (length aad) 2)) (logand (aref frame qc-off) #x0F) ; TID only
            (aref aad (- (length aad) 1)) 0))
    (setf (aref nonce 0) priority)
    (replace nonce frame :start1 1 :start2 10 :end2 16)         ; A2
    (dotimes (i 6) (setf (aref nonce (+ 7 i)) (ldb (byte 8 (* 8 (- 5 i))) pn)))
    (values aad nonce)))

(defun ccmp-header (pn &optional (key-id 0))
  "The 8-octet CCMP header: PN0 PN1 0 (ExtIV | KeyID<<6) PN2 PN3 PN4 PN5."
  (let ((h (make-array 8 :element-type '(unsigned-byte 8))))
    (setf (aref h 0) (ldb (byte 8 0) pn) (aref h 1) (ldb (byte 8 8) pn) (aref h 2) 0
          (aref h 3) (logior #x20 (ash (logand key-id 3) 6))
          (aref h 4) (ldb (byte 8 16) pn) (aref h 5) (ldb (byte 8 24) pn)
          (aref h 6) (ldb (byte 8 32) pn) (aref h 7) (ldb (byte 8 40) pn))
    h))

(defun ccmp-encrypt-mpdu (tk frame pn &optional (key-id 0))
  "Protect the plaintext MPDU FRAME (MAC header || body) with the 16-octet temporal
   key TK and packet number PN.  Returns header || CCMP header || ciphertext || MIC,
   with the Protected Frame bit set in the header."
  (let* ((hlen (ieee80211-header-length frame))
         (body (subseq frame hlen))
         (hdr (subseq frame 0 hlen)))
    (setf (aref hdr 1) (logior (aref hdr 1) #x40))
    (multiple-value-bind (aad nonce) (ccmp-aad-and-nonce hdr pn)
      (let ((r (aes-ccm-encrypt tk nonce body aad 8)))
        (concatenate '(simple-array (unsigned-byte 8) (*))
                     hdr (ccmp-header pn key-id) (car r) (cdr r))))))

(defun ccmp-decrypt-mpdu (tk mpdu)
  "Open a CCMP-protected MPDU (header || CCMP header || ciphertext || 8-octet MIC).
   Returns (values plaintext-mpdu pn key-id), the header with the Protected bit
   cleared followed by the body, or NIL if the MIC does not verify."
  (let* ((hlen (ieee80211-header-length mpdu))
         (n (length mpdu)))
    (when (and (>= n (+ hlen 16)) (logbitp 5 (aref mpdu (+ hlen 3))))
      (let* ((c (+ hlen 8))
             (pn (logior (aref mpdu hlen) (ash (aref mpdu (+ hlen 1)) 8)
                         (ash (aref mpdu (+ hlen 4)) 16) (ash (aref mpdu (+ hlen 5)) 24)
                         (ash (aref mpdu (+ hlen 6)) 32) (ash (aref mpdu (+ hlen 7)) 40)))
             (key-id (ldb (byte 2 6) (aref mpdu (+ hlen 3)))))
        (multiple-value-bind (aad nonce) (ccmp-aad-and-nonce mpdu pn)
          (let ((body (aes-ccm-decrypt tk nonce (subseq mpdu c (- n 8)) aad
                                       (subseq mpdu (- n 8)))))
            (when body
              (let ((hdr (subseq mpdu 0 hlen)))
                (setf (aref hdr 1) (logand (aref hdr 1) #xBF))
                (values (concatenate '(simple-array (unsigned-byte 8) (*)) hdr body)
                        pn key-id)))))))))
