;;;; wpa.lisp -- WPA2-PSK for net/wifi.lisp's station: the EAPOL-Key 4-way and group-key
;;;; handshakes (supplicant side) and software CCMP for data frames.
;;;;
;;;; net/wifi.lisp calls, when they are defined:
;;;;   (wpa-start dev bss psk)     after association.  PSK: a passphrase (8..63 characters) or
;;;;                               the 32-octet PMK.  BSS carries :ssid :bssid :rsn-ie and
;;;;                               :assoc-rsn-ie (the RSN element we sent).
;;;;   (wpa-input dev src eapol)   each EAPOL frame from the AP (ethertype #x888E payload)
;;;;   (wpa-encrypt dev frame)     a plaintext data MPDU -> CCMP-protected, once keys are in
;;;;   (wpa-decrypt dev f hdr)     a protected MPDU -> its plaintext body, or NIL
;;;; and we call its (wifi-send-eapol dev dst eapol) and (wifi-wpa-done dev ok).
;;;;
;;;; With a driver whose caps include :hw-crypto the keys also go to its :set-key function and
;;;; wpa-encrypt / -decrypt are not called by the layer.
;;;;
;;;; From IEEE 802.11-2016 12.7 (RSNA key management: 12.7.2 EAPOL-Key frames, 12.7.6 4-way
;;;; handshake, 12.7.7 group key handshake, 12.7.1.2 PRF), 12.5.3 (CCMP); 802.1X-2004 for the
;;;; EAPOL header.  Crypto: crypto/sha1.lisp, crypto/wpa.lisp, crypto/aes-keywrap.lisp,
;;;; crypto/ccm.lisp, crypto/aes.lisp.

(in-package :cl-user)

;;; ---- per-station state ---------------------------------------------------------------------

(defvar *wpa-states* nil "((dev . state) ...): one WPA-STATE per WIFI-DEV in use.")

(defstruct wpa-state
  bss pmk aa spa
  snonce anonce ptk kck kek tk
  (replay nil)            ; the last replay counter accepted from the AP (an integer)
  (tx-pn 1)               ; our next CCMP packet number
  gtk (gtk-id 0)          ; the group key and its index
  (rx-pn nil)             ; ((key-id . last pn) ...): replay protection per key
  (eapol-version 1)
  (installed nil))        ; the pairwise key is in: our traffic is protected

(defun %wpa (dev)
  (or (cdr (assoc dev *wpa-states*))
      (let ((s (make-wpa-state)))
        (push (cons dev s) *wpa-states*)
        s)))

(defun %wpa-octets (&rest parts)
  (let ((n 0))
    (dolist (p parts) (incf n (if (integerp p) 1 (length p))))
    (let ((out (make-array n :element-type '(unsigned-byte 8))) (i 0))
      (dolist (p parts out)
        (if (integerp p)
            (progn (setf (aref out i) (logand p #xFF)) (incf i))
            (progn (replace out p :start1 i) (incf i (length p))))))))

(defun %wpa-be (n v) (let ((out (make-array n :element-type '(unsigned-byte 8))))
                       (dotimes (i n out) (setf (aref out i) (ldb (byte 8 (* 8 (- n 1 i))) v)))))
(defun %wpa-get-be (v start n)
  (let ((x 0)) (dotimes (i n x) (setq x (logior (ash x 8) (aref v (+ start i)))))))

(defvar *wpa-random-octets* nil
  "The platform's own generator, a function of a count answering that many octets, or NIL.")

(defun wpa-random-octets (n)
  "N random octets: *WPA-RANDOM-OCTETS*'s, else the platform's hardware entropy where there is one,
   else RANDOM."
  (when *wpa-random-octets*
    (return-from wpa-random-octets
      (coerce (funcall *wpa-random-octets* n) '(simple-array (unsigned-byte 8) (*)))))
  (let ((src (and (find-package "MODUS-INT") (find-symbol "%MODUS-HARDWARE-ENTROPY" "MODUS-INT"))))
    (or (and src (fboundp src)
             (let ((v (ignore-errors (funcall src n))))
               (and (typep v 'sequence) (= (length v) n) (coerce v '(simple-array (unsigned-byte 8) (*))))))
        (let ((out (make-array n :element-type '(unsigned-byte 8))))
          (dotimes (i n out) (setf (aref out i) (random 256)))))))

;;; ---- EAPOL-Key frames (12.7.2) -------------------------------------------------------------
;;;
;;; EAPOL header: version, type 3 (Key), body length (BE16).  Key body, offsets from its start:
;;;   0 descriptor type (2: RSN)   1 key information (BE16)   3 key length (BE16)
;;;   5 replay counter (8)  13 nonce (32)  45 key IV (16)  61 RSC (8)  69 reserved (8)
;;;  77 MIC (16)  93 key data length (BE16)  95 key data

(defconstant +wpa-ki-ver2+ 2)          ; HMAC-SHA1-128 MIC, AES key wrap
(defconstant +wpa-ki-pairwise+ #x8)
(defconstant +wpa-ki-install+ #x40)
(defconstant +wpa-ki-ack+ #x80)
(defconstant +wpa-ki-mic+ #x100)
(defconstant +wpa-ki-secure+ #x200)
(defconstant +wpa-ki-error+ #x400)
(defconstant +wpa-ki-request+ #x800)
(defconstant +wpa-ki-encrypted+ #x1000)

(defun %wpa-key-frame (version info replay nonce key-data &key (key-length 0))
  "An EAPOL-Key frame with a zero MIC."
  (let ((body (%wpa-octets 2 (%wpa-be 2 info) (%wpa-be 2 key-length) (%wpa-be 8 replay)
                           (or nonce (make-array 32 :element-type '(unsigned-byte 8) :initial-element 0))
                           (make-array 32 :element-type '(unsigned-byte 8) :initial-element 0) ; IV, RSC, reserved
                           (make-array 16 :element-type '(unsigned-byte 8) :initial-element 0) ; MIC
                           (%wpa-be 2 (length key-data)) key-data)))
    (%wpa-octets version 3 (%wpa-be 2 (length body)) body)))

(defun %wpa-mic (kck frame)
  "HMAC-SHA1-128 over FRAME (MIC field zero)."
  (subseq (hmac-sha1 kck frame) 0 16))

(defun %wpa-sign (kck frame)
  (replace frame (%wpa-mic kck frame) :start1 (+ 4 77))
  frame)

(defun %wpa-mic-ok (kck eapol)
  (let ((z (copy-seq eapol)))
    (fill z 0 :start (+ 4 77) :end (+ 4 93))
    (equalp (%wpa-mic kck z) (subseq eapol (+ 4 77) (+ 4 93)))))

(defun %wpa-kdes (data)
  "The key data's elements: ((type-or-oui+type . payload) ...).  A KDE (id 221 with an OUI
   and data type) is keyed by the list (oui0 oui1 oui2 type); an element by its id."
  (let ((out nil) (o 0))
    (loop while (<= (+ o 2) (length data))
          do (let ((id (aref data o)) (n (aref data (1+ o))))
               (when (or (= id 0) (> (+ o 2 n) (length data))) (return))   ; 0xDD 00 = padding
               (if (and (= id 221) (>= n 4))
                   (push (cons (coerce (subseq data (+ o 2) (+ o 6)) 'list) (subseq data (+ o 6) (+ o 2 n))) out)
                   (push (cons id (subseq data (+ o 2) (+ o 2 n))) out))
               (incf o (+ 2 n))))
    (nreverse out)))

(defun %wpa-gtk-kde (kdes)
  "(values gtk key-id) from the GTK KDE (00-0F-AC type 1), or NIL."
  (let ((g (cdr (assoc '(0 #x0F #xAC 1) kdes :test #'equal))))
    (when (and g (> (length g) 2))
      (values (subseq g 2) (logand (aref g 0) 3)))))

;;; ---- the handshakes (12.7.6, 12.7.7) -----------------------------------------------------------

(defun wpa-start (dev bss psk)
  "Get ready for the AP's message 1: the PMK from PSK, the addresses, a fresh SNonce."
  (let ((s (%wpa dev)))
    (setf (wpa-state-bss s) bss
          (wpa-state-pmk s) (if (stringp psk)
                                (wpa2-psk psk (getf bss :ssid))
                                (coerce psk '(simple-array (unsigned-byte 8) (*))))
          (wpa-state-aa s) (coerce (getf bss :bssid) '(simple-array (unsigned-byte 8) (*)))
          (wpa-state-spa s) (coerce (wifi-dev-mac dev) '(simple-array (unsigned-byte 8) (*)))
          (wpa-state-snonce s) (wpa-random-octets 32)
          (wpa-state-anonce s) nil (wpa-state-ptk s) nil (wpa-state-kck s) nil (wpa-state-replay s) nil
          (wpa-state-installed s) nil (wpa-state-tx-pn s) 1 (wpa-state-gtk s) nil
          (wpa-state-rx-pn s) nil)
    (wifi-log dev "WPA: waiting for the 4-way handshake")
    t))

(defun wpa-wrong-key-p (dev)
  "Whether DEV's handshake stopped as a wrong passphrase stops it: message 1 came and was answered,
   and no message 3 that verifies followed (an AP drops a message 2 whose MIC is wrong)."
  (let ((s (%wpa dev))) (and (wpa-state-kck s) (not (wpa-state-installed s)))))

(defun %wpa-send (dev s eapol)
  "EAPOL to the AP: in the clear before the pairwise key is in, CCMP-protected after."
  (if (and (wpa-state-installed s) (not (%cap dev :hw-crypto)))
      (progn (%stat dev :tx)
             (funcall (wifi-dev-tx dev) (wpa-encrypt dev (%data-frame dev (wpa-state-aa s) #x888E eapol))))
      (wifi-send-eapol dev (wpa-state-aa s) eapol)))

(defun wpa-input (dev src eapol)
  "An EAPOL frame from the AP."
  (let ((s (%wpa dev)))
    (when (or (null (wpa-state-pmk s)) (< (length eapol) 99) (/= (aref eapol 1) 3)
              (not (equalp src (wpa-state-aa s))) (/= (aref eapol 4) 2))
      (return-from wpa-input nil))
    (let* ((k 4) (info (%wpa-get-be eapol (+ k 1) 2))
           (replay (%wpa-get-be eapol (+ k 5) 8))
           (dlen (%wpa-get-be eapol (+ k 93) 2))
           (data (subseq eapol (+ k 95) (min (length eapol) (+ k 95 dlen)))))
      ;; message 3 again (the AP did not hear our message 4): message 4 again, keys NOT
      ;; reinstalled -- reinstalling would reset the PN and let a replay through (KRACK)
      (when (and (wpa-state-installed s) (wpa-state-replay s) (= replay (wpa-state-replay s))
                 (logtest info +wpa-ki-pairwise+) (logtest info +wpa-ki-ack+)
                 (logtest info +wpa-ki-mic+) (%wpa-mic-ok (wpa-state-kck s) eapol)
                 (equalp (subseq eapol (+ k 13) (+ k 45)) (wpa-state-anonce s)))
        (wifi-log dev "WPA: message 3/4 again: message 4 again")
        (%wpa-send-msg4 dev s replay)
        (return-from wpa-input nil))
      (when (and (wpa-state-replay s) (<= replay (wpa-state-replay s))
                 (logtest info +wpa-ki-mic+))
        (wifi-log dev "WPA: replayed EAPOL-Key (counter ~D)" replay)
        (return-from wpa-input nil))
      (setf (wpa-state-eapol-version s) (max 1 (min 2 (aref eapol 0))))
      (cond
        ;; message 1: ANonce, no MIC
        ((and (logtest info +wpa-ki-pairwise+) (logtest info +wpa-ki-ack+)
              (not (logtest info +wpa-ki-mic+)))
         (let* ((anonce (subseq eapol (+ k 13) (+ k 45)))
                (ptk (wpa-pairwise-key-expansion (wpa-state-pmk s) (wpa-state-aa s) (wpa-state-spa s)
                                                 anonce (wpa-state-snonce s))))
           (multiple-value-bind (kck kek tk) (wpa-ptk-split ptk)
             (setf (wpa-state-anonce s) anonce (wpa-state-ptk s) ptk (wpa-state-kck s) kck
                   (wpa-state-kek s) kek (wpa-state-tk s) tk))
           (setf (wpa-state-replay s) replay)
           (wifi-log dev "WPA: message 1/4")
           (%wpa-send dev s (%wpa-sign (wpa-state-kck s)
                                       (%wpa-key-frame (wpa-state-eapol-version s)
                                                       (logior +wpa-ki-ver2+ +wpa-ki-pairwise+ +wpa-ki-mic+)
                                                       replay (wpa-state-snonce s)
                                                       (getf (wpa-state-bss s) :assoc-rsn-ie))))))
        ;; message 3: install, ACK, MIC, secure, encrypted GTK
        ((and (logtest info +wpa-ki-pairwise+) (logtest info +wpa-ki-ack+)
              (logtest info +wpa-ki-mic+) (wpa-state-kck s))
         (unless (%wpa-mic-ok (wpa-state-kck s) eapol)
           (wifi-log dev "WPA: message 3/4 MIC does not verify (wrong passphrase?)")
           (return-from wpa-input (wifi-wpa-done dev nil)))
         (unless (equalp (subseq eapol (+ k 13) (+ k 45)) (wpa-state-anonce s))
           (wifi-log dev "WPA: message 3/4 ANonce differs from message 1's")
           (return-from wpa-input nil))
         (setf (wpa-state-replay s) replay)
         (let ((plain (if (logtest info +wpa-ki-encrypted+) (aes-key-unwrap (wpa-state-kek s) data) data)))
           (unless plain
             (wifi-log dev "WPA: message 3/4 key data does not unwrap")
             (return-from wpa-input (wifi-wpa-done dev nil)))
           (let ((kdes (%wpa-kdes plain)))
             (multiple-value-bind (gtk id) (%wpa-gtk-kde kdes)
               (setf (wpa-state-gtk s) gtk (wpa-state-gtk-id s) (or id 0)))))
         (wifi-log dev "WPA: message 3/4~:[ (no GTK)~;~]" (wpa-state-gtk s))
         (%wpa-send-msg4 dev s replay)
         (%wpa-install dev s)
         (wifi-wpa-done dev t))
        ;; group key message 1: a new GTK
        ((and (not (logtest info +wpa-ki-pairwise+)) (logtest info +wpa-ki-ack+)
              (logtest info +wpa-ki-mic+) (wpa-state-kck s))
         (unless (%wpa-mic-ok (wpa-state-kck s) eapol)
           (wifi-log dev "WPA: group key message MIC does not verify")
           (return-from wpa-input nil))
         (setf (wpa-state-replay s) replay)
         (let ((plain (aes-key-unwrap (wpa-state-kek s) data)))
           (when plain
             (multiple-value-bind (gtk id) (%wpa-gtk-kde (%wpa-kdes plain))
               (when gtk
                 (setf (wpa-state-gtk s) gtk (wpa-state-gtk-id s) id)
                 (setf (wpa-state-rx-pn s) (remove id (wpa-state-rx-pn s) :key #'car))
                 (when (and (%cap dev :hw-crypto) (wifi-dev-set-key dev))
                   (funcall (wifi-dev-set-key dev) :group id gtk))))))
         (wifi-log dev "WPA: new group key ~D" (wpa-state-gtk-id s))
         (%wpa-send dev s (%wpa-sign (wpa-state-kck s)
                                     (%wpa-key-frame (wpa-state-eapol-version s)
                                                     (logior +wpa-ki-ver2+ +wpa-ki-mic+ +wpa-ki-secure+)
                                                     replay nil
                                                     (make-array 0 :element-type '(unsigned-byte 8))))))
        (t (wifi-log dev "WPA: EAPOL-Key ignored (info ~4,'0X)" info))))))

(defun %wpa-send-msg4 (dev s replay)
  (%wpa-send dev s (%wpa-sign (wpa-state-kck s)
                              (%wpa-key-frame (wpa-state-eapol-version s)
                                              (logior +wpa-ki-ver2+ +wpa-ki-pairwise+
                                                      +wpa-ki-mic+ +wpa-ki-secure+)
                                              replay nil
                                              (make-array 0 :element-type '(unsigned-byte 8))))))

(defun %wpa-install (dev s)
  (setf (wpa-state-installed s) t)
  (when (and (%cap dev :hw-crypto) (wifi-dev-set-key dev))
    (funcall (wifi-dev-set-key dev) :pairwise 0 (wpa-state-tk s) :addr (wpa-state-aa s))
    (when (wpa-state-gtk s)
      (funcall (wifi-dev-set-key dev) :group (wpa-state-gtk-id s) (wpa-state-gtk s)))))

;;; ---- CCMP for data (12.5.3) --------------------------------------------------------------------

(defun wpa-encrypt (dev frame)
  "FRAME protected with the pairwise key once it is in; else unchanged."
  (let ((s (%wpa dev)))
    (if (wpa-state-installed s)
        (prog1 (ccmp-encrypt-mpdu (wpa-state-tk s) frame (wpa-state-tx-pn s) 0)
          (incf (wpa-state-tx-pn s)))
        frame)))

(defun wpa-decrypt (dev f hdr)
  "The plaintext body of the protected MPDU F (header HDR octets), or NIL: the pairwise key
   for frames to us, the group key for group-addressed ones; a PN not above the last one
   seen with that key is a replay."
  (let* ((s (%wpa dev))
         (group (logtest (aref f 4) 1))
         (key (if group (wpa-state-gtk s) (wpa-state-tk s))))
    (when (and key (wpa-state-installed s))
      (multiple-value-bind (plain pn key-id) (ccmp-decrypt-mpdu key f)
        (when plain
          (let* ((slot (if group key-id :pairwise))
                 (last (cdr (assoc slot (wpa-state-rx-pn s)))))
            (when (and last (<= pn last))
              (return-from wpa-decrypt nil))
            (setf (wpa-state-rx-pn s) (cons (cons slot pn) (remove slot (wpa-state-rx-pn s) :key #'car)))
            (subseq plain hdr)))))))
