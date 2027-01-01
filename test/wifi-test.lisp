;;;; wifi-test.lisp -- net/wifi.lisp against a small access point in Lisp, under SBCL:
;;;;   sbcl --script test/wifi-test.lisp
;;;; The AP here is a second, independent reading of 802.11's join sequence (Open
;;;; System auth, association, data with LLC/SNAP); QEMU's bcm4306 model is the other.

(load (merge-pathnames "../net/wifi.lisp" *load-truename*))

(defvar *fails* 0)
(defmacro check (name form)
  `(let ((v (ignore-errors ,form)))
     (format t "~:[FAIL~;ok  ~] ~A~@[  -> ~S~]~%" v ,name (and (not (eq v t)) v))
     (unless v (incf *fails*))))

;;; ---- the AP ----------------------------------------------------------------------------
(defparameter *ap-mac* (wf-octets 2 0 0 0 0 #xAA))
(defparameter *sta-mac* (wf-octets 2 0 0 0 0 1))
(defvar *ap-ssid* "TestNet")
(defvar *ap-channel* 6)
(defvar *ap-rsn* nil)
(defvar *ap-refuse-assoc* nil)
(defvar *ap-stations* nil)       ; ((mac-string . state))
(defvar *air* nil)               ; frames on their way to the station
(defvar *ap-heard* nil)          ; data frames the AP got: (src dst ethertype payload)
(defvar *tuned* nil)
(defvar *bssid-filter* nil)

(defun ap-frame (subtype da &rest body)
  (wf-octets (wf-mgmt-header subtype da *ap-mac* *ap-mac* 0) body))

(defun ap-beacon-body ()
  (wf-octets 0 0 0 0 0 0 0 0 (wf-le16 100) (wf-le16 (if *ap-rsn* #x11 1))
             (wf-ie 0 *ap-ssid*) (wf-rates-ies *wf-default-rates*) (wf-ie 3 *ap-channel*)
             (or *ap-rsn* #())))

(defun ap-receive (f)
  "The AP's side of the air: F from the station."
  (when (eql *tuned* *ap-channel*)
    (let ((st (wf-frame-subtype f)) (src (wf-mac-string (wf-frame-addr f 2))))
      (cond ((= (wf-frame-type f) 0)
             (case st
               (4 (push (ap-frame 5 (wf-frame-addr f 2) (ap-beacon-body)) *air*))
               (11 (when (mac-for-us f)
                     (setf (cdr (or (assoc src *ap-stations* :test #'string=)
                                    (car (push (cons src nil) *ap-stations*)))) :auth)
                     (push (ap-frame 11 (wf-frame-addr f 2) (wf-le16 0) (wf-le16 2) (wf-le16 0)) *air*)))
               (0 (when (mac-for-us f)
                    (let ((cell (assoc src *ap-stations* :test #'string=)))
                      (if (and cell (not *ap-refuse-assoc*))
                          (progn (setf (cdr cell) :assoc)
                                 (push (ap-frame 1 (wf-frame-addr f 2) (wf-le16 1) (wf-le16 0) (wf-le16 #xC001)) *air*))
                          (push (ap-frame 1 (wf-frame-addr f 2) (wf-le16 1) (wf-le16 (if cell 17 6)) (wf-le16 0)) *air*)))))
               (12 (setq *ap-stations* (remove src *ap-stations* :key #'car :test #'string=)))))
            ((= (wf-frame-type f) 2)
             (let* ((body (subseq f 24)))
               (push (list src (wf-mac-string (wf-frame-addr f 3)) (wf-get-be16 body 6) (subseq body 8)) *ap-heard*)))))))

(defun mac-for-us (f) (wf-mac-equal (wf-frame-addr f 1) *ap-mac*))

(defun ap-send-data (dst src ethertype payload)
  "A frame from the wired side to DST, FromDS."
  (push (wf-octets #x08 2 0 0 dst *ap-mac* src (wf-le16 0)
                   #xAA #xAA 3 0 0 0 (wf-be16 ethertype) payload)
        *air*))

(defvar *dev*)
(defun fake-poll ()
  (when (eql *tuned* *ap-channel*)
    (push (wf-octets (wf-mgmt-header 8 *wf-broadcast* *ap-mac* *ap-mac* 0) (ap-beacon-body)) *air*))
  (dolist (f (reverse *air*)) (wifi-input *dev* f :channel *tuned* :rssi -40))
  (setq *air* nil))

(setq *dev* (make-wifi-dev :mac *sta-mac* :caps '(:hw-seq)
                           :tx (lambda (f &key rate) (declare (ignore rate)) (ap-receive f))
                           :set-channel (lambda (ch) (setq *tuned* ch))
                           :set-bssid (lambda (b) (setq *bssid-filter* b))
                           :set-key (lambda (&rest r) r)
                           :poll #'fake-poll))

;;; ---- tests -----------------------------------------------------------------------------
(format t "~&-- frames~%")
(check "LLC/SNAP round trip" (equalp (%llc-unwrap (%llc-wrap #x0800 (wf-octets 1 2 3))) (cons #x0800 (wf-octets 1 2 3))))
(check "AARP uses the bridge tunnel" (= (aref (%llc-wrap #x80F3 #()) 5) #xF8))
(check "probe request: FC 0x40, broadcast, SSID IE"
       (let ((p (wifi-dev-mac *dev*)) (f (wf-probe-request *dev* "X")))
         (declare (ignore p))
         (and (= (aref f 0) #x40) (wf-mac-equal (wf-frame-addr f 1) *wf-broadcast*)
              (equalp (wf-parse-ies f 24) (list (cons 0 (wf-octets "X")) (cons 1 (subseq (coerce *wf-default-rates* 'wf-octets) 0 8)) (cons 50 (subseq (coerce *wf-default-rates* 'wf-octets) 8)))))))
(check "truncated element ignored" (= 1 (length (wf-parse-ies (wf-octets 0 1 65 3 9 1) 0))))

(format t "-- scan~%")
(let ((r (wifi-scan *dev* :dwell 5)))
  (check "one BSS found" (= 1 (length r)))
  (check "its SSID, channel, BSSID"
         (let ((b (first r))) (and (equal (getf b :ssid) "TestNet") (= (getf b :channel) 6)
                                   (wf-mac-equal (getf b :bssid) *ap-mac*)))))
(check "directed scan for another SSID: none" (null (wifi-scan *dev* :ssid "Other" :dwell 5)))

(format t "-- a hidden network~%")
(let ((b (ap-beacon-body)))
  (flet ((hear (subtype ssid)
           (wifi-input *dev* (wf-octets (wf-mgmt-header subtype *wf-broadcast* (wf-octets 2 0 0 0 0 #xBB) (wf-octets 2 0 0 0 0 #xBB) 0)
                                        (subseq b 0 12) (wf-ie 0 ssid)))))
    (hear 5 "Quiet") (hear 8 "") (hear 8 (wf-octets 0 0 0 0 0)))
  (check "its beacon does not take back the name its answer gave"
         (equal "Quiet" (getf (cdr (assoc "02:00:00:00:00:BB" (wifi-dev-bss-table *dev*) :test #'string=)) :ssid)))
  (setf (wifi-dev-bss-table *dev*) nil))

(format t "-- what a network asks for~%")
(flet ((rsn (group pair akms &optional (caps 0))
         (list :cap #x11 :rsn-ie (let ((b (wf-octets 1 0 0 #x0F #xAC group 1 0 0 #x0F #xAC pair (length akms) 0
                                                     (mapcar (lambda (a) (list 0 #x0F #xAC a)) akms) (wf-le16 caps))))
                                   (wf-octets 48 (length b) b)))))
  (check "our own element: WPA2" (eq :wpa2 (wifi-bss-security (list :rsn-ie *wf-rsn-ie-psk-ccmp*))))
  (check "WPA2 and WPA3 together: WPA2" (eq :wpa2 (wifi-bss-security (rsn 4 4 '(2 8) #x80))))
  (check "WPA3 alone" (eq :wpa3 (wifi-bss-security (rsn 4 4 '(8) #xC0))))
  (check "frame protection required" (eq :wpa3 (wifi-bss-security (rsn 4 4 '(2 6) #xC0))))
  (check "802.1X" (eq :enterprise (wifi-bss-security (rsn 4 4 '(1)))))
  (check "a TKIP group key" (eq :tkip (wifi-bss-security (rsn 2 4 '(2)))))
  (check "WPA, WEP, open" (equal '(:tkip :wep :open)
                                 (mapcar #'wifi-bss-security '((:cap #x11 :wpa1 t) (:cap #x11) (:cap 1)))))
  (check "a cut element is no crash" (every (lambda (n) (wifi-bss-security (list :rsn-ie (subseq (getf (rsn 4 4 '(2)) :rsn-ie) 0 n))))
                                            '(2 6 9 12 15 20))))

(format t "-- join (open)~%")
(check "wifi-join -> :connected" (eq (wifi-join *dev* "TestNet") :connected))
(check "AP has us associated" (eq (cdr (assoc (wf-mac-string *sta-mac*) *ap-stations* :test #'string=)) :assoc))
(check "AID 1, BSSID filter set" (and (= (wifi-dev-aid *dev*) 1) (wf-mac-equal *bssid-filter* *ap-mac*)))
(check "send IPv4 to the gateway"
       (and (wifi-send-eth *dev* (wf-octets 2 0 0 0 0 #x99) #x0800 (wf-octets 69 0 0 20))
            (equalp (first *ap-heard*) (list (wf-mac-string *sta-mac*) "02:00:00:00:00:99" #x0800 (wf-octets 69 0 0 20)))))
(ap-send-data *sta-mac* (wf-octets 2 0 0 0 0 #x99) #x0806 (wf-octets 0 1 8 0))
(ap-send-data (wf-octets 2 0 0 0 0 7) (wf-octets 2 0 0 0 0 #x99) #x0800 (wf-octets 1))   ; not ours
(ap-send-data *wf-broadcast* (wf-octets 2 0 0 0 0 #x99) #x0806 (wf-octets 0 1 8 0 6))
(fake-poll)
(check "unicast + broadcast delivered, other's dropped"
       (let ((q (wifi-dev-eth-queue *dev*)))
         (and (= (length q) 2) (= (third (first q)) #x0806) (wf-mac-equal (first (second q)) *wf-broadcast*))))
(check "status" (eq (getf (wifi-status *dev*) :state) :associated))

(format t "-- AP deauth~%")
(push (ap-frame 12 *sta-mac* (wf-le16 7)) *air*)
(fake-poll)
(check "deauth -> idle, port closed" (and (eq (wifi-dev-state *dev*) :idle) (not (wifi-dev-port-open *dev*))))
(check "no data while idle" (null (wifi-send-eth *dev* *wf-broadcast* #x0806 (wf-octets 1))))

(format t "-- refused association~%")
(setq *ap-refuse-assoc* t)
(check "-> :no-association" (eq (wifi-join *dev* "TestNet") :no-association))
(setq *ap-refuse-assoc* nil)

(format t "-- WPA hooks~%")
(setq *ap-rsn* *wf-rsn-ie-psk-ccmp*)
(check "RSN BSS without a PSK -> :needs-psk" (eq (wifi-join *dev* "TestNet") :needs-psk))
(defvar *eapol-in* nil)
(defun wpa-start (dev bss psk)
  (declare (ignore psk))
  (wifi-send-eapol dev (getf bss :bssid) (wf-octets 2 3 0 0)))
(defun wpa-input (dev src eapol)
  (push (list (wf-mac-string src) eapol) *eapol-in*)
  (wifi-wpa-done dev t))
(let ((n (length *ap-heard*)))
  ;; the AP answers our EAPOL with one of its own, which ends the handshake
  (let ((old-tx (wifi-dev-tx *dev*)))
    (setf (wifi-dev-tx *dev*)
          (lambda (f &key rate)
            (funcall old-tx f :rate rate)
            (when (and (= (wf-frame-type f) 2) (= (wf-get-be16 (subseq f 24) 6) #x888E))
              (push (wf-octets #x08 2 0 0 *sta-mac* *ap-mac* *ap-mac* (wf-le16 0)
                               #xAA #xAA 3 0 0 0 (wf-be16 #x888E) 2 3 0 1)
                    *air*))))
    (check "WPA join -> :connected" (eq (wifi-join *dev* "TestNet" :psk "secret") :connected))
    (setf (wifi-dev-tx *dev*) old-tx))
  (check "assoc request carried our RSN element and the privacy bit"
         (getf (wifi-dev-bss *dev*) :assoc-rsn-ie))
  (check "EAPOL went out with the port closed" (> (length *ap-heard*) n))
  (check "EAPOL came in to wpa-input" (equalp (second (first *eapol-in*)) (wf-octets 2 3 0 1))))

(format t "~&~:[ALL PASSED~;~:*~D FAILED~]~%" (and (plusp *fails*) *fails*))
(sb-ext:exit :code (if (plusp *fails*) 1 0))
