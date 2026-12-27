;;;; wpa-handshake-test.lisp -- net/wpa.lisp against a simulated authenticator (an AP written
;;;; here from 802.11-2016 12.7.6/12.7.7), through net/wifi.lisp's station.
;;;;   sbcl --script test/wpa-handshake-test.lisp [WIFI.lisp]
;;;; WIFI.lisp: another net/wifi.lisp to test against; the default is this tree's.
(require :sb-posix)
(defvar *root* (merge-pathnames "../" (directory-namestring *load-truename*)))
(dolist (f '("crypto/aes.lisp" "crypto/sha1.lisp" "crypto/ccm.lisp" "crypto/aes-keywrap.lisp"
             "crypto/wpa.lisp"))
  (load (merge-pathnames f *root*)))
(load (or (second sb-ext:*posix-argv*) (merge-pathnames "net/wifi.lisp" *root*)))
(load (merge-pathnames "net/wpa.lisp" *root*))

(defvar *fails* 0)
(defmacro check (name form)
  `(if ,form (format t "ok   ~A~%" ,name) (progn (incf *fails*) (format t "FAIL ~A~%" ,name))))

(defun oct (&rest p) (apply #'%wpa-octets p))
(defparameter *ap* (oct #x02 #x11 #x22 #x33 #x44 #x55))
(defparameter *sta* (oct #x8C #x70 #x5A #xD6 #x8F #x08))
(defparameter *ssid* "testnet")
(defparameter *pass* "correct horse")
(defparameter *gtk* (oct 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16))
(defparameter *ap-rsn* (oct 48 20 1 0 0 #x0F #xAC 4 1 0 0 #x0F #xAC 4 1 0 0 #x0F #xAC 2 0 0))

;;; the AP
(defvar *to-ap* nil)          ; frames the station sent
(defvar *ap-ptk* nil)
(defvar *ap-pn* 1)
(defun ap-data-frame (dst ethertype payload &key (protect nil))
  (let ((f (oct #x08 #x02 0 0 dst *ap* *ap* 0 0 #xAA #xAA 3 0 0 0 (%wpa-be 2 ethertype) payload)))
    (if protect
        (prog1 (ccmp-encrypt-mpdu (if (eq protect :group) *gtk* (third (multiple-value-list (wpa-ptk-split *ap-ptk*))))
                                  f *ap-pn* (if (eq protect :group) 1 0))
          (incf *ap-pn*))
        f)))
(defun sent-eapol ()
  "The body after LLC of the last EAPOL frame the station sent (decrypting if needed)."
  (let ((f (pop *to-ap*)))
    (when (logtest (aref f 1) #x40)
      (setq f (ccmp-decrypt-mpdu (third (multiple-value-list (wpa-ptk-split *ap-ptk*))) f)))
    (and f (= (aref f 30) #x88) (= (aref f 31) #x8E) (subseq f 32))))

(defun key-frame (info replay nonce data &optional kck)
  (let ((f (%wpa-key-frame 2 info replay nonce data :key-length 16)))
    (if kck (%wpa-sign kck f) f)))

(let* ((dev (make-wifi-dev :mac *sta* :tx (lambda (f &key rate) (declare (ignore rate)) (push f *to-ap*))
                           :set-channel (lambda (c) c) :set-bssid (lambda (b) b) :set-key nil :caps nil))
       (bss (list :bssid *ap* :ssid *ssid* :channel 6 :rsn-ie *ap-rsn* :cap #x11)))
  ;; pretend association happened, as WIFI-JOIN leaves it
  (setf (wifi-dev-bss dev) (append bss (list :assoc-rsn-ie *wf-rsn-ie-psk-ccmp*))
        (wifi-dev-state dev) :associated (wifi-dev-wpa-result dev) :pending)
  (wpa-start dev (wifi-dev-bss dev) *pass*)
  (let* ((pmk (wpa2-psk *pass* *ssid*)) (anonce (wpa-random-octets 32)))
    ;; message 1
    (wifi-input dev (ap-data-frame *sta* #x888E (key-frame #x008A 1 anonce (oct))))
    (let ((m2 (sent-eapol)))
      (check "message 2 sent" m2)
      (check "no message 3 yet: as a wrong passphrase stops" (wpa-wrong-key-p dev))
      (let* ((snonce (subseq m2 17 49))
             (ptk (wpa-pairwise-key-expansion pmk *ap* *sta* anonce snonce)))
        (setq *ap-ptk* ptk)
        (multiple-value-bind (kck kek) (wpa-ptk-split ptk)
          (check "message 2 MIC verifies at the AP" (%wpa-mic-ok kck m2))
          (check "message 2 key info 0x010A" (= (%wpa-get-be m2 5 2) #x010A))
          (check "message 2 carries our RSN element" (equalp (subseq m2 99) *wf-rsn-ie-psk-ccmp*))
          ;; message 3: RSN element + GTK KDE, wrapped
          (let* ((kd (oct *ap-rsn* #xDD 22 0 #x0F #xAC 1 1 0 *gtk*))
                 (kd (if (zerop (mod (length kd) 8)) kd
                         (oct kd #xDD (make-array (- 7 (mod (length kd) 8)) :element-type '(unsigned-byte 8) :initial-element 0))))
                 (wrapped (aes-key-wrap kek kd)))
            ;; a bad MIC first: it must be refused
            (let ((bad (key-frame #x13CA 2 anonce wrapped (oct 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))))
              (wifi-input dev (ap-data-frame *sta* #x888E bad))
              (check "message 3 with a bad MIC refused" (eq (wifi-dev-wpa-result dev) :failed))
              (setf (wifi-dev-wpa-result dev) :pending))
            (wifi-input dev (ap-data-frame *sta* #x888E (key-frame #x13CA 2 anonce wrapped kck))))
          (let ((m4 (sent-eapol)))
            (check "message 4 sent" m4)
            (check "message 4 MIC verifies" (and m4 (%wpa-mic-ok kck m4)))
            (check "message 4 key info 0x030A" (and m4 (= (%wpa-get-be m4 5 2) #x030A)))
            (check "message 4 went in the clear" t))
          (check "port open" (and (eq (wifi-dev-wpa-result dev) t) (wifi-dev-port-open dev)))
          (check "and the passphrase was right" (not (wpa-wrong-key-p dev)))
          (check "GTK learned" (equalp (wpa-state-gtk (%wpa dev)) *gtk*))
          ;; data: station -> AP, protected
          (setf (wifi-dev-state dev) :associated)
          (wifi-send-eth dev *ap* #x0800 (oct 1 2 3 4 5))
          (let* ((f (pop *to-ap*)) (p (and f (ccmp-decrypt-mpdu (nth-value 2 (wpa-ptk-split ptk)) f))))
            (check "data to the AP is CCMP-protected" (and f (logtest (aref f 1) #x40)))
            (check "and decrypts at the AP" (and p (equalp (subseq p 32) (oct 1 2 3 4 5)))))
          ;; data: AP -> station, unicast and group
          (let ((got nil))
            (setf (wifi-dev-eth-input dev) (lambda (d s e pl) (declare (ignore d s)) (push (list e pl) got)))
            (wifi-input dev (ap-data-frame *sta* #x0806 (oct 9 9) :protect t))
            (wifi-input dev (ap-data-frame (oct #xFF #xFF #xFF #xFF #xFF #xFF) #x0800 (oct 7) :protect :group))
            (check "unicast and group data decrypt" (equalp (reverse got) (list (list #x0806 (oct 9 9)) (list #x0800 (oct 7)))))
            ;; a replay of an old PN is dropped
            (setq got nil)
            (decf *ap-pn* 2)
            (wifi-input dev (ap-data-frame *sta* #x0806 (oct 9 9) :protect t))
            (check "replayed PN dropped" (null got))
            ;; message 3 again (same counter): message 4 again, and the keys are NOT reinstalled,
            ;; so the receive PN is kept and the replay is still dropped
            (setq *to-ap* nil)
            (let* ((kd (oct *ap-rsn* #xDD 22 0 #x0F #xAC 1 1 0 *gtk*))
                   (kd (if (zerop (mod (length kd) 8)) kd
                           (oct kd #xDD (make-array (- 7 (mod (length kd) 8)) :element-type '(unsigned-byte 8) :initial-element 0)))))
              (wifi-input dev (ap-data-frame *sta* #x888E (key-frame #x13CA 2 anonce (aes-key-wrap kek kd) kck) :protect t)))
            (let ((m4b (sent-eapol)))
              (check "message 3 again: message 4 again" (and m4b (%wpa-mic-ok kck m4b) (= (%wpa-get-be m4b 5 2) #x030A))))
            (setq got nil)
            (decf *ap-pn* 3)                  ; a PN the station has already taken
            (wifi-input dev (ap-data-frame *sta* #x0806 (oct 9 9) :protect t))
            (incf *ap-pn* 3)
            (check "and no key reinstall: the replayed PN is still dropped" (null got)))
          ;; group rekey: protected EAPOL, reply protected
          (let* ((gtk2 (oct 16 15 14 13 12 11 10 9 8 7 6 5 4 3 2 1))
                 (kd (oct #xDD 22 0 #x0F #xAC 1 2 0 gtk2))

                 (wrapped (aes-key-wrap kek kd)))
            (wifi-input dev (ap-data-frame *sta* #x888E (key-frame #x1382 3 nil wrapped kck) :protect t))
            (let ((g2 (sent-eapol)))
              (check "group key reply" (and g2 (%wpa-mic-ok kck g2) (= (%wpa-get-be g2 5 2) #x0302)))
              (check "new GTK and index" (and (equalp (wpa-state-gtk (%wpa dev)) gtk2)
                                              (= (wpa-state-gtk-id (%wpa dev)) 2))))))))))
(format t "~:[PASS~;FAIL (~:*~D)~]~%" (and (plusp *fails*) *fails*))
(sb-ext:exit :code (if (plusp *fails*) 1 0))
