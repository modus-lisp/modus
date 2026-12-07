;;;; ppcmac-bt.lisp -- Bluetooth on a PowerPC Mac: a small HCI host over USB, and HID keyboards.
;;;;
;;;; A PowerBook6,x's Bluetooth module sits on its internal USB bus as an HCI
;;;; device (class #xE0/#x01/#x01, Linux's btusb): HCI commands go out as class
;;;; control requests (bmRequestType #x20, bRequest 0), HCI events come in on an
;;;; interrupt IN endpoint, ACL data on a pair of bulk endpoints.  ppcmac-usb
;;;; finds it (USB-ENUMERATE hands it to BT-ATTACH); this file is the rest:
;;;;
;;;;   - events and incoming ACL are polled like a HID's reports (ppcmac-usb's
;;;;     interrupt-TD rings; the bulk IN endpoint polled every frame too), and
;;;;     reassembled here -- a transfer ends at the TD's 128 bytes, an HCI
;;;;     event or an ACL packet can be longer;
;;;;   - outgoing ACL takes the bulk list: one ED, a TD and its dummy;
;;;;   - over it, L2CAP signalling (connect, configure, disconnect) and the
;;;;     HID profile's two channels, control (PSM #x11) and interrupt (#x13):
;;;;     a keyboard in boot protocol sends A1 01 <boot report>, which goes to
;;;;     ppcmac-usb's HID-KEYBOARD, so it types into the desk like a USB one.
;;;;
;;;; Not yet: pairing (PIN / link keys: a real keyboard asks for them), a
;;;; mouse, SDP, Apple's "HID proxy" mode (a module that starts as a USB
;;;; keyboard until the host switches it to HCI, Linux's hid2hci).  QEMU's model
;;;; is usb-bt-hci (-device usb-bt-hci): a controller with one keyboard in
;;;; range that types what QEMU's keyboard input sends.

(in-package :cl-user)

(defstruct bt ohci addr maxp iface out-ep ev-hid acl-hid
  (ev-buf nil) (acl-buf nil) (events nil) (acl nil) (handle nil) (sig-ident 0)
  (chans nil) (keyboard nil) (bulk-ed 0) (bulk-tail 0) (toggle 0))

(defvar *bt* nil "The Bluetooth controller USB-ENUMERATE found, or NIL.")
(defvar *bt-log* nil)

(defun bt-log (fmt &rest args)
  (push (apply #'format nil fmt args) *bt-log*)
  (when (> (length *bt-log*) 60) (setq *bt-log* (subseq *bt-log* 0 60))))

;;; ---- attach: called by USB-ENUMERATE --------------------------------------------

(defun bt-attach (o addr maxp cd)
  "The HCI device at ADDR on O, with configuration descriptor CD: its interface
   #xE0's interrupt IN (events), bulk IN and bulk OUT (ACL) endpoints."
  (let ((i 0) (in-hci nil) (ev nil) (bin nil) (bout nil) (iface 0))
    (loop while (< (+ i 1) (length cd))
          do (let ((len (aref cd i)) (type (aref cd (1+ i))))
               (when (zerop len) (return))
               (cond ((and (= type 4) (>= len 9))
                      (setq in-hci (and (= (aref cd (+ i 5)) #xE0) (zerop (aref cd (+ i 3)))))  ; alt 0
                      (when in-hci (setq iface (aref cd (+ i 2)))))
                     ((and (= type 5) (>= len 7) in-hci)
                      (let ((ea (aref cd (+ i 2))) (attr (logand (aref cd (+ i 3)) 3))
                            (mp (+ (aref cd (+ i 4)) (* 256 (logand (aref cd (+ i 5)) 7)))))
                        (cond ((and (= attr 3) (logtest ea #x80)) (setq ev (cons (logand ea 15) mp)))
                              ((and (= attr 2) (logtest ea #x80)) (setq bin (cons (logand ea 15) mp)))
                              ((= attr 2) (setq bout (cons (logand ea 15) mp)))))))
               (incf i len)))
    (unless (and ev bin bout)
      (return-from bt-attach (usb-log "  Bluetooth: endpoints missing")))
    (let ((b (make-bt :ohci o :addr addr :maxp maxp :iface iface :out-ep bout)))
      (setf (bt-ev-hid b) (hid-add o addr iface :bt-event (car ev) (cdr ev) (ohci-low o) b)
            (bt-acl-hid b) (hid-add o addr iface :bt-acl (car bin) (cdr bin) (ohci-low o) b))
      (bt-bulk-setup b)
      (usb-log "  interface ~D: Bluetooth HCI, events ~D, ACL ~D/~D" iface (car ev) (car bin) (car bout))
      (setq *bt* b))))

;;; ---- incoming: events and ACL, reassembled ---------------------------------------

(defun u16 (v i) (+ (aref v i) (* 256 (aref v (1+ i)))))

(defun bt-rx (h r)
  "A transfer from the event or ACL endpoint (ppcmac-usb's HID-REPORT)."
  (let ((b (hid-info h)))
    (if (eq (hid-kind h) :bt-event)
        (progn
          (setf (bt-ev-buf b) (concatenate 'vector (bt-ev-buf b) r))
          (loop for v = (bt-ev-buf b)
                while (and (>= (length v) 2) (>= (length v) (+ 2 (aref v 1))))
                do (let ((e (subseq v 0 (+ 2 (aref v 1)))))
                     (setf (bt-ev-buf b) (subseq v (+ 2 (aref v 1))))
                     (bt-event b e))))
        (progn
          (setf (bt-acl-buf b) (concatenate 'vector (bt-acl-buf b) r))
          (loop for v = (bt-acl-buf b)
                while (and (>= (length v) 4) (>= (length v) (+ 4 (u16 v 2))))
                do (let ((p (subseq v 0 (+ 4 (u16 v 2)))))
                     (setf (bt-acl-buf b) (subseq v (+ 4 (u16 v 2))))
                     (bt-acl-in b p)))))))


(defun bt-event (b e)
  "An HCI event: Number of Completed Packets is bookkeeping; the rest queue
   for whoever waits (BT-WAIT)."
  (unless (= (aref e 0) #x13)
    (setf (bt-events b) (append (bt-events b) (list e)))))

;;; ---- outgoing: commands, ACL ------------------------------------------------------

(defun bt-cmd (ogf ocf &rest params)
  "Send an HCI command; T when the controller took it."
  (let* ((b *bt*) (o (bt-ohci b)) (op (logior (ash ogf 10) ocf))
         (pkt (append (list (logand op 255) (ash op -8) (length params)) params))
         (buf (+ (%buf o 0) 16)))
    (when (> (length pkt) 240) (error "HCI command too long"))
    (loop for x in pkt for i from 0 do (setf (mem-ref (+ buf i) :u8) x))
    (and (ohci-control o (bt-addr b) (bt-maxp b) (%setup #x20 0 0 (bt-iface b) (length pkt))
                       (length pkt) nil)
         t)))

(defun bt-poll ()
  (when *bt*
    (hid-poll (bt-ev-hid *bt*))
    (hid-poll (bt-acl-hid *bt*))))

(defun bt-wait (pred &optional (ms 3000))
  "Poll until an event satisfying PRED arrives (removed and returned), or NIL."
  (let ((end (+ (get-internal-real-time) (* ms (floor internal-time-units-per-second 1000)))))
    (loop
      (bt-poll)
      (let ((e (find-if pred (bt-events *bt*))))
        (when e
          (setf (bt-events *bt*) (remove e (bt-events *bt*) :count 1))
          (return e)))
      (when (> (get-internal-real-time) end) (return nil)))))

(defun bt-command (ogf ocf &rest params)
  "Send a command and wait for its Command Complete (its return parameters,
   status first) or Command Status (a list (:status S)).  NIL on a timeout."
  (let ((op (logior (ash ogf 10) ocf)))
    (apply #'bt-cmd ogf ocf params)
    (let ((e (bt-wait (lambda (e) (or (and (= (aref e 0) #x0E) (= (u16 e 3) op))
                                      (and (= (aref e 0) #x0F) (= (u16 e 4) op)))))))
      (cond ((null e) nil)
            ((= (aref e 0) #x0E) (subseq e 5))
            (t (list :status (aref e 2)))))))

(defun bt-bulk-setup (b)
  "The bulk list: one ED for the OUT endpoint, idle (head = tail = a dummy TD).
   Its memory is past what ppcmac-usb uses of the controller's 64 KB."
  (let* ((o (bt-ohci b)) (ed (+ (ohci-dma o) #x7000)) (td (+ (ohci-dma o) #x7100)))
    (%td td 0 0 0 0)
    (le! ed (logior (bt-addr b) (ash (car (bt-out-ep b)) 7) (ash 1 11)          ; OUT
                    (if (ohci-low o) (ash 1 13) 0) (ash (logand (cdr (bt-out-ep b)) #x7FF) 16)))
    (le! (+ ed 4) td) (le! (+ ed 8) td) (le! (+ ed 12) 0)
    (le! (%oreg o #x28) ed)                                   ; HcBulkHeadED
    (le! (%oreg o #x04) (logior (le (%oreg o #x04)) #x20))    ; BLE
    (setf (bt-bulk-ed b) ed (bt-bulk-tail b) td)))

(defun bt-acl-send (bytes)
  "One ACL packet (a list of bytes: header and data) out the bulk endpoint; T
   when the controller finished it."
  (let* ((b *bt*) (o (bt-ohci b)) (ed (bt-bulk-ed b))
         (td (bt-bulk-tail b))
         (dummy (if (= td (+ (ohci-dma o) #x7100)) (+ (ohci-dma o) #x7120) (+ (ohci-dma o) #x7100)))
         (buf (+ (ohci-dma o) #x8000)) (n (length bytes)))
    (loop for x in bytes for i from 0 do (setf (mem-ref (+ buf i) :u8) x))
    (%td td (logior (ash 1 18) (ash 1 19) (ash 7 21)) buf dummy (+ buf n -1))   ; OUT, ED's toggle
    (%td dummy 0 0 0 0)
    (modus-int::ppcmac-sync)
    (le! (+ ed 4) dummy)
    (le! (%oreg o #x08) 4)                                    ; BLF
    (setf (bt-bulk-tail b) dummy)
    (dotimes (i 500 (progn (le! (+ ed 8) dummy) nil))
      (let ((head (le (+ ed 8))))
        (when (logtest head 1) (le! (+ ed 8) dummy) (return nil))         ; halted
        (when (= (logand head (lognot 15)) dummy) (return t)))
      (usb-ms 1))))

;;; ---- L2CAP ----------------------------------------------------------------------

(defstruct l2 psm local remote (open nil) (configured nil))

(defun le16 (v) (list (logand v 255) (ash v -8)))

(defun l2-send (cid payload)
  "PAYLOAD (a list of bytes) on channel CID of the connection."
  (let ((n (length payload)))
    (bt-acl-send (append (le16 (logior (bt-handle *bt*) (ash 2 12))) (le16 (+ n 4))
                         (le16 n) (le16 cid) payload))))

(defun l2-sig (code data)
  "A signalling command; its identifier."
  (let ((id (setf (bt-sig-ident *bt*) (1+ (mod (bt-sig-ident *bt*) 254)))))
    (l2-send 1 (append (list code id) (le16 (length data)) data))
    id))

(defun bt-acl-in (b p)
  "An ACL packet from the controller: signalling, or a channel's data."
  (when (>= (length p) 8)
    (let* ((cid (u16 p 6)) (len (min (u16 p 4) (- (length p) 8))) (d (subseq p 8 (+ 8 len))))
      (if (= cid 1)
          (bt-signal b d)
          (let ((c (find cid (bt-chans b) :key #'l2-local)))
            (when c (bt-channel-data b c d)))))))

(defun bt-signal (b d)
  (loop while (>= (length d) 4)
        do (let* ((code (aref d 0)) (id (aref d 1)) (n (u16 d 2)) (x (subseq d 4 (min (length d) (+ 4 n)))))
             (case code
               (#x03                                          ; Connection Response
                (let ((c (find (u16 x 2) (bt-chans b) :key #'l2-local)))
                  (when (and c (zerop (u16 x 4)))
                    (setf (l2-remote c) (u16 x 0) (l2-open c) :connected))))
               (#x04                                          ; Configure Request: accept
                (let ((c (find (u16 x 0) (bt-chans b) :key #'l2-local)))
                  (when c
                    (l2-send 1 (append (list #x05 id) (le16 6) (le16 (l2-remote c)) (le16 0) (le16 0)))
                    (setf (l2-configured c) t))))
               (#x05                                          ; Configure Response
                (let ((c (find (u16 x 0) (bt-chans b) :key #'l2-local)))
                  (when (and c (zerop (u16 x 4))) (setf (l2-open c) t))))
               (#x06                                          ; Disconnection Request
                (l2-send 1 (append (list #x07 id) (le16 4) (coerce (subseq x 0 4) 'list)))
                (setf (bt-chans b) (remove (u16 x 0) (bt-chans b) :key #'l2-local))))
             (setq d (subseq d (min (length d) (+ 4 n)))))))

(defun l2-connect (psm local)
  "Open a channel to PSM with our channel id LOCAL; the channel once both
   directions are configured, else NIL."
  (let ((c (make-l2 :psm psm :local local)))
    (push c (bt-chans *bt*))
    (l2-sig #x02 (append (le16 psm) (le16 local)))
    (let ((end (+ (get-internal-real-time) (* 3 internal-time-units-per-second))))
      (loop until (or (> (get-internal-real-time) end) (eq (l2-open c) :connected) (eq (l2-open c) t))
            do (bt-poll))
      (when (eq (l2-open c) :connected)
        (l2-sig #x04 (append (le16 (l2-remote c)) (le16 0))))   ; our Configure Request: no options
      (loop until (or (> (get-internal-real-time) end) (and (eq (l2-open c) t) (l2-configured c)))
            do (bt-poll))
      (and (eq (l2-open c) t) (l2-configured c) c))))

;;; ---- HID ------------------------------------------------------------------------

(defun bt-channel-data (b c d)
  "Data on an open channel: the HID interrupt channel's input reports go to the
   keyboard (A1 01 <8-byte boot report>)."
  (when (and (= (l2-psm c) #x13) (>= (length d) 10) (= (aref d 0) #xA1) (= (aref d 1) 1))
    (hid-keyboard (bt-keyboard b) (subseq d 2 10))))

;;; ---- what a user calls -----------------------------------------------------------

(defun bdaddr-string (v &optional (start 0))
  (format nil "~{~2,'0X~^:~}" (loop for i from 5 downto 0 collect (aref v (+ start i)))))

(defun bt-init ()
  "Reset the controller; its address, or NIL when there is none."
  (when *bt*
    (setf (bt-events *bt*) nil (bt-ev-buf *bt*) nil (bt-acl-buf *bt*) nil)
    (when (bt-command 3 3)                                    ; Reset
      (bt-command 3 1 #xFF #xFF #xFF #xFF #xFF #xFF #xFF #x3F) ; Set Event Mask
      (bt-command 3 #x1A 3)                                   ; Write Scan Enable: inquiry + page
      (let ((r (bt-command 4 9)))                              ; Read BD_ADDR
        (and r (zerop (aref r 0)) (bdaddr-string r 1))))))

(defun bt-inquiry (&optional (units 4))
  "Look for devices for UNITS x 1.28 s: a list (ADDRESS-STRING NAME CLASS
   ADDRESS-BYTES) each."
  (bt-command 1 1 #x33 #x8B #x9E units 0)                     ; Inquiry, GIAC
  (let ((found nil) (end (+ (get-internal-real-time) (* (+ 2 (* 2 units)) internal-time-units-per-second))))
    (loop
      (let ((e (bt-wait (lambda (e) (member (aref e 0) '(#x01 #x02))) 500)))
        (cond ((and e (= (aref e 0) #x02))
               ;; arrays of fields: N addresses, N scan modes, N x 2 reserved, N classes, N clocks
               (dotimes (k (aref e 2))
                 (let* ((n (aref e 2)) (o (+ 3 (* 6 k))) (a (subseq e o (+ o 6)))
                        (c (+ 3 (* 9 n) (* 3 k)))
                        (class (+ (aref e c) (* 256 (aref e (+ c 1))) (* 65536 (aref e (+ c 2))))))
                   (unless (find a found :key #'fourth :test #'equalp)
                     (push (list (bdaddr-string a) nil class a) found)))))
              ((and e (= (aref e 0) #x01)) (return))
              ((> (get-internal-real-time) end) (return)))))
    (dolist (f found)
      (apply #'bt-command 1 #x19 (append (coerce (fourth f) 'list) (list 1 0 0 0)))
      (let ((e (bt-wait (lambda (e) (= (aref e 0) #x07)) 5000)))
        (when (and e (zerop (aref e 2)))
          (setf (second f)
                (map 'string #'code-char (subseq e 9 (or (position 0 e :start 9) (length e))))))))
    (nreverse found)))

(defun bt-connect-keyboard (addr-bytes)
  "Connect to the keyboard at ADDR-BYTES (from BT-INQUIRY), open its HID
   channels and ask for boot protocol.  T when it is typing into the desk."
  (apply #'bt-cmd 1 5 (append (coerce addr-bytes 'list) (list #x18 #xCC 1 0 0 0 1)))   ; Create Connection
  (let ((e (bt-wait (lambda (e) (= (aref e 0) #x03)) 10000)))
    (unless (and e (zerop (aref e 2)))
      (return-from bt-connect-keyboard (progn (bt-log "connect failed: ~A" e) nil)))
    (setf (bt-handle *bt*) (logand (u16 e 3) #xFFF) (bt-chans *bt*) nil
          (bt-keyboard *bt*) (make-hid :kind :keyboard)))
  (let ((ctrl (l2-connect #x11 #x0040)))
    (when ctrl
      (let ((intr (l2-connect #x13 #x0041)))
        (when intr
          (l2-send (l2-remote ctrl) (list #x70))              ; SET_PROTOCOL boot
          t)))))
