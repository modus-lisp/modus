;;;; wifi.lisp -- the hardware-independent 802.11 station: frames, scanning, joining, data.
;;;;
;;;; Shared by every Wi-Fi card driver (the PowerBook's BCM4306, scripts/ppcmac/ppcmac-b43.lisp;
;;;; the T420's Intel 6205).  WPA2 is net/wpa.lisp's (the EAPOL handshake, keys, CCMP); this
;;;; file calls its hooks when they are defined.  Plain Common Lisp: it runs under SBCL for
;;;; its tests (test/wifi-test.lisp) as well as in Modus.
;;;;
;;;; A DRIVER is a WIFI-DEV: functions the layer calls, and capability keywords.
;;;;   :tx          (lambda (frame &key rate))  an 802.11 frame, wf-octets, WITHOUT the FCS
;;;;   :set-channel (lambda (ch))
;;;;   :set-bssid   (lambda (bssid-or-nil))     the RX filter's BSSID (NIL: none)
;;;;   :set-key     (lambda (kind index key &key addr tsc))  KIND :pairwise or :group, CCMP
;;;;   :scan        optional (lambda (ssid-or-nil)): the firmware scans.  A list of BSS
;;;;                plists, or NIL meaning "the frames came through WIFI-INPUT: build the
;;;;                list from them".  Without it the layer scans by hand.
;;;;   :assoc       optional (lambda (bss)): the firmware authenticates and associates;
;;;;                the AID, or NIL.  Without it the layer sends the frames itself.
;;;;   :poll        optional (lambda ()): run by every wait of the layer (polled drivers
;;;;                deliver their frames from it).
;;;;   caps         :hw-seq (the device numbers frames), :hw-crypto (CCMP in the device
;;;;                once :set-key ran).
;;;; The driver hands up every frame it receives, any type, without FCS:
;;;;   (wifi-input dev frame &key rssi channel)
;;;;
;;;; A BSS is a plist: :bssid :ssid :channel :cap :rssi :rates :rsn-ie :beacon-int.
;;;; Octet sequences are vectors of (unsigned-byte 8); addresses are 6-octet vectors.
;;;;
;;;; WPA2 hooks (net/wpa.lisp), called when FBOUNDP:
;;;;   (wpa-start dev bss psk)          after association; the BSS has :assoc-rsn-ie too
;;;;   (wpa-input dev src eapol)        each EAPOL frame (ethertype #x888E) from the AP
;;;; and the layer's side of it:
;;;;   (wifi-send-eapol dev dst eapol)  an EAPOL frame to DST, port open or not
;;;;   (wifi-wpa-done dev ok)           the handshake ended: OK opens the data port
;;;;
;;;; Data goes up as Ethernet frames (DST SRC ETHERTYPE PAYLOAD) to the dev's :eth-input
;;;; function, or queues for WIFI-NIC-RECEIVE (the net stack's NIC interface).
;;;;
;;;; From IEEE 802.11-2016: 9.2 (frame formats), 9.3.3 (management frame bodies), 9.4.2
;;;; (elements), 11.3 (authentication and association); LLC/SNAP per RFC 1042 and 802.1H.

(in-package :cl-user)

;;; ---- wf-octets ---------------------------------------------------------------------------

(deftype wf-octets () '(simple-array (unsigned-byte 8) (*)))

(defun wf-octets (&rest parts)
  "One octet vector from PARTS: wf-octets, integers 0..255, lists or vectors of them."
  (let ((out (make-array 0 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0)))
    (labels ((add (p)
               (cond ((integerp p) (vector-push-extend (logand p #xFF) out))
                     ((stringp p) (loop for c across p do (vector-push-extend (char-code c) out)))
                     ((or (listp p) (vectorp p)) (map nil #'add p)))))
      (map nil #'add parts))
    (coerce out 'wf-octets)))

(defun wf-le16 (v) (list (logand v #xFF) (logand (ash v -8) #xFF)))
(defun wf-be16 (v) (list (logand (ash v -8) #xFF) (logand v #xFF)))
(defun wf-get-le16 (v i) (logior (aref v i) (ash (aref v (1+ i)) 8)))
(defun wf-get-be16 (v i) (logior (ash (aref v i) 8) (aref v (1+ i))))

(defun wf-mac-string (m) (format nil "~{~2,'0X~^:~}" (coerce m 'list)))
(defun wf-mac-equal (a b) (and a b (every #'= a b)))
(defun wf-mac-group-p (m) (logtest (aref m 0) 1))
(defparameter *wf-broadcast* (make-array 6 :element-type '(unsigned-byte 8) :initial-element #xFF))

;;; ---- frame layout (802.11-2016 9.2, 9.3) ---------------------------------------------------

(defconstant +wf-type-mgmt+ 0)
(defconstant +wf-type-data+ 2)
;; management subtypes
(defconstant +wf-assoc-req+ 0) (defconstant +wf-assoc-resp+ 1)
(defconstant +wf-reassoc-req+ 2) (defconstant +wf-reassoc-resp+ 3)
(defconstant +wf-probe-req+ 4) (defconstant +wf-probe-resp+ 5)
(defconstant +wf-beacon+ 8) (defconstant +wf-disassoc+ 10)
(defconstant +wf-auth+ 11) (defconstant +wf-deauth+ 12)
;; frame control flags (the second octet)
(defconstant +wf-to-ds+ 1) (defconstant +wf-from-ds+ 2) (defconstant +wf-protected+ #x40)

(defun wf-frame-type (f) (ldb (byte 2 2) (aref f 0)))
(defun wf-frame-subtype (f) (ldb (byte 4 4) (aref f 0)))
(defun wf-frame-flags (f) (aref f 1))
(defun wf-frame-addr (f n) (subseq f (+ 4 (* 6 (1- n))) (+ 10 (* 6 (1- n)))))

(defun wf-mgmt-header (subtype da sa bssid seq)
  (wf-octets (ash subtype 4) 0 0 0 da sa bssid (wf-le16 (ash (logand seq #xFFF) 4))))

(defun wf-ie (id &rest data) (let ((d (apply #'wf-octets data))) (wf-octets id (length d) d)))

(defun wf-parse-ies (f start)
  "The elements of F from START: ((ID . OCTETS) ...), stopping at a truncated one."
  (loop with i = start
        while (<= (+ i 2) (length f))
        for id = (aref f i) for n = (aref f (1+ i))
        while (<= (+ i 2 n) (length f))
        collect (cons id (subseq f (+ i 2) (+ i 2 n)))
        do (incf i (+ 2 n))))

(defun %wf-ie (ies id) (cdr (assoc id ies)))

;;; rates: wf-octets in units of 500 kb/s, the basic ones with bit 7
(defparameter *wf-default-rates* '(#x82 #x84 #x8B #x96 12 18 24 36 48 72 96 108))

(defun wf-rates-ies (rates)
  "The Supported Rates element (eight at most) and, for the rest, Extended Supported Rates."
  (wf-octets (wf-ie 1 (subseq rates 0 (min 8 (length rates))))
          (if (> (length rates) 8) (wf-ie 50 (subseq rates 8)) nil)))

;;; ---- the station's state --------------------------------------------------------------------

(defstruct (wifi-dev (:constructor %make-wifi-dev))
  mac caps tx set-channel set-bssid set-key scan assoc poll
  (state :idle)          ; :idle :authenticating :associating :associated (port closed) :connected
  (bss nil) (aid nil) (seq 0)
  (bss-table nil)        ; ((bssid-string . bss-plist) ...) heard in beacons and probe responses
  (mgmt-queue nil)       ; management frames for our address, waiting for a WIFI-WAIT
  (eth-input nil)        ; (lambda (dst src ethertype payload)), else frames queue on ETH-QUEUE
  (eth-queue nil)
  (port-open nil)        ; data other than EAPOL flows
  (wpa-result nil)       ; :pending, T or NIL once WIFI-WPA-DONE said
  (log nil)
  (stats (list :rx 0 :tx 0 :rx-data 0 :tx-data 0 :dropped 0)))

(defun make-wifi-dev (&rest args &key mac &allow-other-keys)
  (let ((d (apply #'%make-wifi-dev args)))
    (setf (wifi-dev-mac d) (coerce mac 'wf-octets))
    d))

(defun wifi-log (dev fmt &rest args)
  (let ((s (apply #'format nil fmt args)))
    (push s (wifi-dev-log dev))
    (when (> (length (wifi-dev-log dev)) 100) (setf (wifi-dev-log dev) (subseq (wifi-dev-log dev) 0 100)))
    s))

(defun %stat (dev key) (incf (getf (wifi-dev-stats dev) key)))
(defun %cap (dev c) (member c (wifi-dev-caps dev)))

(defun %next-seq (dev) (prog1 (wifi-dev-seq dev) (setf (wifi-dev-seq dev) (logand (1+ (wifi-dev-seq dev)) #xFFF))))

(defun %tx (dev frame)
  (%stat dev :tx)
  (funcall (wifi-dev-tx dev) frame))

;;; ---- time -----------------------------------------------------------------------------------

(defun %wf-now-ms () (floor (* 1000 (get-internal-real-time)) internal-time-units-per-second))

(defun wifi-pump (dev)
  "One turn of the driver: a polled one delivers what it has."
  (when (wifi-dev-poll dev) (funcall (wifi-dev-poll dev))))

(defun wifi-wait (dev pred ms)
  "Pump the driver until a queued management frame satisfies PRED (removed and
   returned) or MS milliseconds pass (NIL)."
  (let ((end (+ (%wf-now-ms) ms)))
    (loop
      (let ((f (find-if pred (wifi-dev-mgmt-queue dev))))
        (when f
          (setf (wifi-dev-mgmt-queue dev) (remove f (wifi-dev-mgmt-queue dev) :count 1))
          (return f)))
      (when (>= (%wf-now-ms) end) (return nil))
      (wifi-pump dev))))

(defun wifi-sleep (dev ms)
  "Pump the driver for MS milliseconds."
  (let ((end (+ (%wf-now-ms) ms)))
    (loop until (>= (%wf-now-ms) end) do (wifi-pump dev))))

;;; ---- input ----------------------------------------------------------------------------------

(defun %bss-from-frame (f &key rssi channel)
  "A BSS plist from a beacon or probe response."
  (when (>= (length f) 36)
    (let* ((ies (wf-parse-ies f 36))
           (ds (%wf-ie ies 3)))
      (list :bssid (wf-frame-addr f 3)
            :ssid (let ((s (%wf-ie ies 0))) (and s (map 'string #'code-char s)))
            :channel (if (and ds (plusp (length ds))) (aref ds 0) channel)
            :cap (wf-get-le16 f 34)
            :beacon-int (wf-get-le16 f 32)
            :rates (append (coerce (or (%wf-ie ies 1) #()) 'list) (coerce (or (%wf-ie ies 50) #()) 'list))
            :wpa1 (and (find-if (lambda (e) (and (= (car e) 221) (>= (length (cdr e)) 4)
                                                 (equalp (subseq (cdr e) 0 4) #(0 #x50 #xF2 1))))
                                ies)
                       t)
            :rsn-ie (let ((r (%wf-ie ies 48))) (and r (wf-octets 48 (length r) r)))
            :rssi rssi))))

(defun wf-hidden-ssid-p (ssid)
  "A network that does not say its name: no SSID, an empty one, or its length in zero octets."
  (or (null ssid) (every (lambda (c) (char= c (code-char 0))) ssid)))

(defun %note-bss (dev bss)
  (let* ((key (wf-mac-string (getf bss :bssid)))
         (cell (assoc key (wifi-dev-bss-table dev) :test #'string=)))
    ;; a hidden network's beacon after its answer to a probe for it: the name is still that one
    (when (and cell (wf-hidden-ssid-p (getf bss :ssid)) (not (wf-hidden-ssid-p (getf (cdr cell) :ssid))))
      (setf (getf bss :ssid) (getf (cdr cell) :ssid)))
    (if cell
        (setf (cdr cell) bss)
        (push (cons key bss) (wifi-dev-bss-table dev)))))

(defun wifi-input (dev frame &key rssi channel)
  "Every frame the driver receives, without FCS."
  (%stat dev :rx)
  (let ((f (coerce frame 'wf-octets)))
    (when (< (length f) 10) (return-from wifi-input nil))
    (case (wf-frame-type f)
      (0
       (when (< (length f) 24) (return-from wifi-input nil))
       (let ((st (wf-frame-subtype f)))
         (cond ((member st (list +wf-beacon+ +wf-probe-resp+))
                (let ((b (%bss-from-frame f :rssi rssi :channel channel)))
                  (when b (%note-bss dev b))))
               ((not (wf-mac-equal (wf-frame-addr f 1) (wifi-dev-mac dev))) nil)
               ((and (member st (list +wf-deauth+ +wf-disassoc+))
                     (wifi-dev-bss dev)
                     (wf-mac-equal (wf-frame-addr f 2) (getf (wifi-dev-bss dev) :bssid)))
                (wifi-log dev "~:[disassociated~;deauthenticated~] by the AP, reason ~D"
                          (= st +wf-deauth+) (if (>= (length f) 26) (wf-get-le16 f 24) -1))
                (%lost dev))
               (t (setf (wifi-dev-mgmt-queue dev)
                        (append (wifi-dev-mgmt-queue dev) (list f)))))))
      (2 (%data-input dev f)))))

(defun %lost (dev)
  (setf (wifi-dev-state dev) :idle (wifi-dev-port-open dev) nil (wifi-dev-aid dev) nil)
  (when (wifi-dev-set-bssid dev) (funcall (wifi-dev-set-bssid dev) nil)))

;;; ---- data (9.2.4.1.4, RFC 1042 / 802.1H) -----------------------------------------------------

(defun %llc-unwrap (body)
  "(ETHERTYPE . PAYLOAD) of an LLC/SNAP body, or NIL."
  (when (and (>= (length body) 8) (= (aref body 0) #xAA) (= (aref body 1) #xAA) (= (aref body 2) 3)
             (= (aref body 3) 0) (= (aref body 4) 0) (member (aref body 5) '(0 #xF8)))
    (cons (wf-get-be16 body 6) (subseq body 8))))

(defun %llc-wrap (ethertype payload)
  ;; 802.1H bridge tunnel for the two ethertypes that need it (AppleTalk AARP, IPX)
  (wf-octets #xAA #xAA 3 0 0 (if (member ethertype '(#x80F3 #x8137)) #xF8 0) (wf-be16 ethertype) payload))

(defvar *wifi-eth-queue-max* 64
  "Received Ethernet frames kept for a reader that has not taken them; older ones are dropped.")

(defun %data-input (dev f)
  (let* ((flags (wf-frame-flags f))
         (qos (logtest (wf-frame-subtype f) 8))
         (hdr (+ 24 (if qos 2 0))))
    (when (or (< (length f) hdr)
              (logtest (wf-frame-subtype f) 4)                ; null function: no body
              (not (= (logand flags 3) +wf-from-ds+))           ; only AP -> station
              (not (eq (wifi-dev-state dev) :associated))
              (not (wf-mac-equal (wf-frame-addr f 2) (getf (wifi-dev-bss dev) :bssid))))
      (%stat dev :dropped)
      (return-from %data-input nil))
    (when (and (logtest flags +wf-protected+) (not (%cap dev :hw-crypto)))
      ;; software CCMP is net/wpa.lisp's: WPA-DECRYPT returns the plaintext body or NIL
      (unless (fboundp 'wpa-decrypt)
        (%stat dev :dropped) (return-from %data-input nil))
      (let ((plain (funcall 'wpa-decrypt dev f hdr)))
        (unless plain (%stat dev :dropped) (return-from %data-input nil))
        (setq f (wf-octets (subseq f 0 hdr) plain))))
    (let* ((dst (wf-frame-addr f 1)) (src (wf-frame-addr f 3))
           (body (subseq f hdr))
           (llc (%llc-unwrap body)))
      (unless (and llc (or (wf-mac-group-p dst) (wf-mac-equal dst (wifi-dev-mac dev))))
        (%stat dev :dropped) (return-from %data-input nil))
      (let ((ethertype (car llc)) (payload (cdr llc)))
        (cond ((= ethertype #x888E)
               (when (fboundp 'wpa-input) (funcall 'wpa-input dev src payload)))
              ((not (wifi-dev-port-open dev)) (%stat dev :dropped))
              (t (%stat dev :rx-data)
                 (if (wifi-dev-eth-input dev)
                     (funcall (wifi-dev-eth-input dev) dst src ethertype payload)
                     (let ((q (append (wifi-dev-eth-queue dev) (list (list dst src ethertype payload)))))
                       ;; bounded: with nobody reading, a busy LAN queued 800 frames in
                       ;; minutes (seen on a T420); past *WIFI-ETH-QUEUE-MAX* the oldest go
                       (when (> (length q) *wifi-eth-queue-max*)
                         (%stat dev :dropped)
                         (setq q (nthcdr (- (length q) *wifi-eth-queue-max*) q)))
                       (setf (wifi-dev-eth-queue dev) q)))))))))

(defun %data-frame (dev dst ethertype payload)
  (let ((bssid (getf (wifi-dev-bss dev) :bssid)))
    (wf-octets #x08 +wf-to-ds+ 0 0 bssid (wifi-dev-mac dev) dst (wf-le16 (ash (%next-seq dev) 4))
            (%llc-wrap ethertype payload))))

(defun wifi-send-eth (dev dst ethertype payload)
  "An Ethernet payload to DST through the AP.  NIL when the port is not open."
  (when (and (eq (wifi-dev-state dev) :associated) (wifi-dev-port-open dev))
    (%stat dev :tx-data)
    (%tx dev (%encrypt-if-needed dev (%data-frame dev dst ethertype payload)))
    t))

(defun %encrypt-if-needed (dev frame)
  (if (and (getf (wifi-dev-bss dev) :rsn-ie) (not (%cap dev :hw-crypto)) (fboundp 'wpa-encrypt))
      (funcall 'wpa-encrypt dev frame)
      frame))

(defun wifi-send-eapol (dev dst eapol)
  "An EAPOL frame to DST: allowed with the port still closed (and sent in the clear
   unless the pairwise key is in, which is WPA's to decide through WPA-ENCRYPT)."
  (when (eq (wifi-dev-state dev) :associated)
    (%tx dev (%data-frame dev dst #x888E eapol))
    t))

(defun wifi-wpa-done (dev ok)
  (setf (wifi-dev-wpa-result dev) (if ok t :failed)
        (wifi-dev-port-open dev) (and ok t))
  (wifi-log dev "WPA ~:[failed~;done: the port is open~]" ok)
  ok)

;;; ---- scanning ------------------------------------------------------------------------------

(defun wf-probe-request (dev ssid)
  (wf-octets (wf-mgmt-header +wf-probe-req+ *wf-broadcast* (wifi-dev-mac dev) *wf-broadcast* (%next-seq dev))
          (wf-ie 0 (or ssid ""))
          (wf-rates-ies *wf-default-rates*)))

(defun wifi-scan (dev &key ssid (channels '(1 2 3 4 5 6 7 8 9 10 11)) (dwell 120))
  "The BSSs in range, strongest first (as far as the driver reports RSSI).  With
   SSID, a directed probe for it."
  (setf (wifi-dev-bss-table dev) nil)
  (let ((r (and (wifi-dev-scan dev) (funcall (wifi-dev-scan dev) ssid))))
    (when r (dolist (b r) (%note-bss dev b))))
  (unless (wifi-dev-scan dev)
    (dolist (ch channels)
      (funcall (wifi-dev-set-channel dev) ch)
      (%tx dev (wf-probe-request dev ssid))
      (wifi-sleep dev dwell)))
  (let ((all (mapcar #'cdr (wifi-dev-bss-table dev))))
    (when ssid (setq all (remove-if-not (lambda (b) (equal (getf b :ssid) ssid)) all)))
    (sort all #'> :key (lambda (b) (or (getf b :rssi) 0)))))

;;; ---- what a network asks for (9.4.2.25, the RSN element) -----------------------------------

(defun wifi-bss-security (bss)
  "What joining BSS takes: :OPEN, or :WPA2 (a passphrase, CCMP) -- the two WIFI-JOIN does -- or why it
   cannot: :WPA3 (SAE only, or management frame protection required), :ENTERPRISE (802.1X), :TKIP
   (WPA, or a group key of the old cipher), :WEP."
  (let ((ie (getf bss :rsn-ie)))
    (flet ((suite (o) (and ie (<= (+ o 4) (length ie)) (= (aref ie o) 0) (= (aref ie (+ o 1)) #x0F)
                           (= (aref ie (+ o 2)) #xAC) (aref ie (+ o 3))))
           (n16 (o) (if (and ie (<= (+ o 2) (length ie))) (wf-get-le16 ie o) 0)))
      (cond ((null ie) (cond ((getf bss :wpa1) :tkip) ((logtest (or (getf bss :cap) 0) #x10) :wep) (t :open)))
            (t (let* ((np (n16 8)) (pair (loop for i below np collect (suite (+ 10 (* 4 i)))))
                      (a (+ 10 (* 4 np))) (na (n16 a))
                      (akm (loop for i below na collect (suite (+ a 2 (* 4 i)))))
                      (caps (n16 (+ a 2 (* 4 na)))))
                 (cond ((member 2 akm)
                        (cond ((logtest caps #x40) :wpa3)
                              ((and (eql (suite 4) 4) (member 4 pair)) :wpa2)
                              (t :tkip)))
                       ((or (member 1 akm) (member 5 akm)) :enterprise)
                       (t :wpa3))))))))

;;; ---- joining (11.3) --------------------------------------------------------------------------

(defun wf-auth-frame (dev bssid)
  "Open System authentication, transaction 1."
  (wf-octets (wf-mgmt-header +wf-auth+ bssid (wifi-dev-mac dev) bssid (%next-seq dev))
          (wf-le16 0) (wf-le16 1) (wf-le16 0)))

(defparameter *wf-rsn-ie-psk-ccmp*
  (wf-octets 48 20 1 0                     ; RSN version 1
          0 #x0F #xAC 4                 ; group cipher CCMP
          1 0 0 #x0F #xAC 4             ; one pairwise cipher: CCMP
          1 0 0 #x0F #xAC 2             ; one AKM: PSK
          0 0)                          ; RSN capabilities
  "Our RSN element for WPA2-PSK with CCMP.")

(defun wf-assoc-request (dev bss)
  (let ((rates (or (getf bss :rates) *wf-default-rates*)))
    (wf-octets (wf-mgmt-header +wf-assoc-req+ (getf bss :bssid) (wifi-dev-mac dev) (getf bss :bssid) (%next-seq dev))
            (wf-le16 (logior 1 (if (getf bss :rsn-ie) #x10 0)))   ; ESS, privacy with RSN
            (wf-le16 10)                                         ; listen interval
            (wf-ie 0 (getf bss :ssid))
            (wf-rates-ies rates)
            (if (getf bss :rsn-ie) *wf-rsn-ie-psk-ccmp* nil))))

(defun wf-deauth-frame (dev bssid reason)
  (wf-octets (wf-mgmt-header +wf-deauth+ bssid (wifi-dev-mac dev) bssid (%next-seq dev)) (wf-le16 reason)))

(defun %from-bss-p (f bss subtype)
  (and (= (wf-frame-type f) +wf-type-mgmt+) (= (wf-frame-subtype f) subtype)
       (wf-mac-equal (wf-frame-addr f 2) (getf bss :bssid))))

(defun %authenticate (dev bss &key (tries 3) (timeout 300))
  (setf (wifi-dev-state dev) :authenticating)
  (dotimes (i tries (progn (wifi-log dev "no answer to authentication") nil))
    (%tx dev (wf-auth-frame dev (getf bss :bssid)))
    (let ((r (wifi-wait dev (lambda (f) (and (%from-bss-p f bss +wf-auth+) (>= (length f) 30)
                                             (= (wf-get-le16 f 26) 2)))
                        timeout)))
      (when r
        (let ((status (wf-get-le16 r 28)))
          (if (zerop status)
              (return t)
              (progn (wifi-log dev "authentication refused, status ~D" status) (return nil))))))))

(defun %associate (dev bss &key (tries 3) (timeout 300))
  (setf (wifi-dev-state dev) :associating)
  (dotimes (i tries (progn (wifi-log dev "no answer to association") nil))
    (%tx dev (wf-assoc-request dev bss))
    (let ((r (wifi-wait dev (lambda (f) (and (%from-bss-p f bss +wf-assoc-resp+) (>= (length f) 30))) timeout)))
      (when r
        (let ((status (wf-get-le16 r 26)) (aid (logand (wf-get-le16 r 28) #x3FFF)))
          (if (zerop status)
              (return aid)
              (progn (wifi-log dev "association refused, status ~D" status) (return nil))))))))

(defun wifi-join (dev ssid &key psk bss (wpa-timeout 8000))
  "Join SSID (scanning for it unless BSS is given).  :CONNECTED when data can flow,
   else the step that failed: :NOT-FOUND, :NEEDS-PSK, :NO-WPA, :NO-ASSOCIATION, :WRONG-KEY (the AP
   heard our half of the handshake and never confirmed it: almost always the passphrase) or
   :WPA-FAILED."
  (let ((b (or bss (first (wifi-scan dev :ssid ssid)))))
    (unless b (return-from wifi-join (progn (wifi-log dev "~S not found" ssid) :not-found)))
    (when (and (getf b :rsn-ie) (null psk))
      (return-from wifi-join :needs-psk))
    (when (and (getf b :rsn-ie) (not (fboundp 'wpa-start)))
      (return-from wifi-join :no-wpa))
    (setf (wifi-dev-bss dev) b (wifi-dev-port-open dev) nil (wifi-dev-mgmt-queue dev) nil)
    (funcall (wifi-dev-set-channel dev) (getf b :channel))
    (funcall (wifi-dev-set-bssid dev) (getf b :bssid))
    (let ((aid (if (wifi-dev-assoc dev)
                   (funcall (wifi-dev-assoc dev) b)
                   (and (%authenticate dev b) (%associate dev b)))))
      (unless aid
        (%lost dev)
        (return-from wifi-join :no-association))
      (setf (wifi-dev-aid dev) aid (wifi-dev-state dev) :associated)
      (wifi-log dev "associated with ~A (~A, channel ~D), AID ~D"
                (getf b :ssid) (wf-mac-string (getf b :bssid)) (getf b :channel) aid)
      (if (getf b :rsn-ie)
          (progn
            (setf (wifi-dev-wpa-result dev) :pending
                  (getf (wifi-dev-bss dev) :assoc-rsn-ie) *wf-rsn-ie-psk-ccmp*)
            (funcall 'wpa-start dev (wifi-dev-bss dev) psk)
            (let ((end (+ (%wf-now-ms) wpa-timeout)))
              ;; (an AP that gives up deauthenticates: the state is :IDLE then, and no more comes)
              (loop while (and (eq (wifi-dev-wpa-result dev) :pending) (< (%wf-now-ms) end)
                               (eq (wifi-dev-state dev) :associated))
                    do (wifi-pump dev)))
            (if (eq (wifi-dev-wpa-result dev) t)
                :connected
                (let ((key (and (fboundp 'wpa-wrong-key-p) (funcall 'wpa-wrong-key-p dev))))
                  (wifi-leave dev 15)                           ; reason 15: 4-way timeout
                  (if key :wrong-key :wpa-failed))))
          (progn (setf (wifi-dev-port-open dev) t) :connected)))))

(defun wifi-leave (dev &optional (reason 3))
  "Deauthenticate (reason 3: leaving)."
  (when (and (wifi-dev-bss dev) (member (wifi-dev-state dev) '(:associated :associating :authenticating)))
    (%tx dev (wf-deauth-frame dev (getf (wifi-dev-bss dev) :bssid) reason)))
  (%lost dev)
  t)

(defun wifi-status (dev)
  (list :state (wifi-dev-state dev) :port (wifi-dev-port-open dev)
        :bss (and (wifi-dev-bss dev) (list (getf (wifi-dev-bss dev) :ssid)
                                           (wf-mac-string (getf (wifi-dev-bss dev) :bssid))
                                           (getf (wifi-dev-bss dev) :channel)))
        :aid (wifi-dev-aid dev) :stats (wifi-dev-stats dev)))

;;; ---- the net stack's NIC interface -------------------------------------------------------------
;;;
;;; net/ip.lisp sends and receives Ethernet frames through MODUS.NET:NIC-SEND (pkt len),
;;; NIC-RECEIVE () -> length (0: none) and NIC-RX-BUF () -> the frame's address.  These
;;; present a joined WIFI-DEV that way; WIFI-NIC-ATTACH binds them (the board gives
;;; the RX buffer's address and its MAC-setting function).

(defvar *wifi-nic* nil "The WIFI-DEV the net stack's NIC functions use.")
(defvar *wifi-nic-rx-buf* 0)

(defun wifi-nic-send (pkt len)
  (let ((dev *wifi-nic*))
    (when (and dev (>= len 14))
      (let ((p (coerce (subseq pkt 0 len) 'wf-octets)))
        (wifi-send-eth dev (subseq p 0 6) (wf-get-be16 p 12) (subseq p 14))))
    len))

(defun wifi-nic-receive ()
  (let ((dev *wifi-nic*))
    (if (null dev)
        0
        (progn
          (unless (wifi-dev-eth-queue dev) (wifi-pump dev))
          (let ((e (pop (wifi-dev-eth-queue dev))))
            (if (null e)
                0
                (destructuring-bind (dst src ethertype payload) e
                  (let ((f (wf-octets dst src (wf-be16 ethertype) payload)))
                    (dotimes (i (length f)) (setf (mem-ref (+ *wifi-nic-rx-buf* i) :u8) (aref f i)))
                    (length f)))))))))

(defun wifi-nic-rx-buf () *wifi-nic-rx-buf*)

(defun wifi-nic-attach (dev rx-buf &key set-mac)
  "Make DEV the net stack's NIC: its frames to and from MODUS.NET's NIC functions.
   RX-BUF: an address with room for 1600 bytes.  SET-MAC: the board's function that
   tells the stack our address."
  (setq *wifi-nic* dev *wifi-nic-rx-buf* rx-buf)
  (setf (wifi-dev-eth-input dev) nil)
  (let ((pkg (find-package "MODUS.NET")))
    (when pkg
      (setf (fdefinition (find-symbol "NIC-SEND" pkg)) #'wifi-nic-send
            (fdefinition (find-symbol "NIC-RECEIVE" pkg)) #'wifi-nic-receive
            (fdefinition (find-symbol "NIC-RX-BUF" pkg)) #'wifi-nic-rx-buf)))
  (when set-mac (funcall set-mac (wifi-dev-mac dev)))
  dev)
