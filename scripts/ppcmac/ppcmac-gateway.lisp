;;;; ppcmac-gateway.lisp -- the nostr/WebRTC gateway IN the PowerPC Mac's desk, as the T420 runs
;;;; it (vessel src/t420-gateway.lisp): no socket between the gateway and the desk.  A phone's
;;;; viewer reaches the desk through glass-webrtc's lean gateway (signalling over nostr relays,
;;;; ICE with STUN/TURN, DTLS, SCTP), and is attached in this process (*GLASS-IN-PROCESS* ->
;;;; zero-rfbs RFBS-ATTACH) to the same RFB server ppcmac-net.lisp serves on port 5900.
;;;;
;;;; What differs from the T420:
;;;;   - NO DATA VOLUME.  A netbooted Mac has no disk of its own, so glass's stores (enrolments,
;;;;     seat keys, the client payload, the CA bundle seal reads) are on a cabinet filesystem over
;;;;     an in-heap RAM device: they last as long as the power does.
;;;;   - NOTHING THAT NAMES A PERSON IS IN THE IMAGE.  The owner, the relays, TURN and STUN are
;;;;     START's arguments, sent over SSH once the Mac is up; the box's nostr key is made at the
;;;;     first START of a boot (a new identity each boot until there is somewhere to keep one).
;;;;   - A THREAD OF ITS OWN.  START returns at once; a co-thread runs the start (TLS to the relays,
;;;;     NIP-05 over HTTPS -- seconds on a G4) and then the gateway's passes: the step, the DM bot's
;;;;     owner hooks, the login link, and each attached viewer's update (RFBS-TICK).
;;;;
;;;;   (ppcmac-gateway:start :owner "name@example.com" :turn "turn:host:port user pass" :stun "host:port")
;;;;   (ppcmac-gateway:status)

(defpackage #:ppcmac-gateway
  (:use #:cl)
  (:export #:start #:status #:*state*))
(in-package #:ppcmac-gateway)

(defvar *state* :off
  ":OFF (not started), :STARTING, :RUNNING, or (:FAILED why).")
(defvar *step* nil "The gateway's one pass (START-NOSTR-GATEWAY :STEP).")
(defvar *passes* 0)
(defvar *last-error* nil "The last error a pass swallowed, as a string, for STATUS.")
(defvar *thread* nil)

(defparameter *slow-every-ms* 50
  "The signalling work -- the gateway's step, the owner hooks, the login link -- at most this
   often; the viewers' updates every pass (~20 ms).")

(defun %call (pkg name &rest args) (apply #'zero-gateway::%call pkg name args))
(defun %set (pkg name v) (zero-gateway::%set-by-name pkg name v))

(defun %log (fmt &rest args)
  (let ((m (apply #'format nil fmt args)))
    (ignore-errors (modus-int::write-string-serial m) (modus-int::write-char-serial 10))
    m))

(defun %hex (bytes)
  (with-output-to-string (s) (loop for b across bytes do (format s "~(~2,'0x~)" b))))

(defun %ms () (modus-int::%mac-ms))

;;; ---- the stores -------------------------------------------------------------------------------

(defparameter *disk-base* #x0D000000
  "The gateway's RAM disk: [*DISK-BASE*, +*DISK-BYTES*) of the low window, RAM below the heap
   (boot-ppcmac.lisp +PPCMAC-LOW-WINDOW+, #x0C000000..#x10000000; its first 16 MB are the static
   region), outside the heap, so the collector never copies the files.")
(defparameter *disk-bytes* #x02000000)

(defun %low-window ()
  "The low window's base as the boot stub mapped it (the boot info's +72), or 0: none."
  (cl-user::mem-ref #x07F80048 :u32))

(defun %mount ()
  "A fresh cabinet on a RAM disk outside the heap, with the directories glass and seal write to."
  (let ((cab (find-symbol "*CABFS*" "MODUS-INT")))
    (unless cab (error "ppcmac-gateway: no cabinet filesystem in this image"))
    (unless (= (%low-window) #x0C000000)
      (error "ppcmac-gateway: no low window for the RAM disk (it comes with the 224 MB heap ~
              on a G4e with 640 MB or more)"))
    (unless (symbol-value cab)
      (%call "MODUS-INT" "CABINET-MOUNT-DEVICE"
             (%call "MODUS-INT" "CABINET-RAW-DISK" *disk-base* *disk-bytes*) :format t)
      (dolist (d '("/glass" "/tmp" "/etc/ssl/certs"))
        (%call "CABINET" "MAKE-DIRECTORIES" (symbol-value cab) d)))
    t))

(defun %box-secret ()
  "A fresh 64-hex secp256k1 secret from natrium (the Mac's jitter source seeds it), drawn again
   in the vanishing case that it is not a scalar.  Eight draws, then the last failure is the
   answer: a keypair that cannot be made at all (no fixed memory for the key, a broken entropy
   source) is an error to report, not a loop."
  (let ((why nil))
    (dotimes (i 8 (error "ppcmac-gateway: no box key: ~A" why))
      (let* ((b (make-array 32 :element-type '(unsigned-byte 8)))
             (h (progn (%call "NATRIUM" "RANDOM-BYTES-INTO" b) (%hex b))))
        (fill b 0)
        (handler-case (progn (%call "CL-NOSTR.KEYS" "KEYPAIR-WIPE"
                                    (%call "CL-NOSTR.KEYS" "KEYPAIR-FROM-SECRET" h))
                             (return h))
          (error (e) (setq why (princ-to-string e))))))))

;;; THE CA BUNDLE AND THE CLIENT, AS PAYLOAD FILES.  kiln's boards carry them as Lisp source --
;;; a string literal of the PEM text, the client as base64 (zero-gateway *CA-BUNDLE*,
;;; *PAYLOAD-JS-B64*) -- and reading those (900 K characters for the client) exhausted the Mac's
;;; 64 MB semispace.  Here they are the payload's own entries (ca-bundle.pem, payload.js,
;;; payload.js.gz: octets, as the fonts are), written to the cabinet as they are.
(defun %write-octets (path bytes)
  (with-open-file (s path :direction :output :element-type '(unsigned-byte 8)
                          :if-exists :supersede :if-does-not-exist :create)
    (write-sequence bytes s)))

(defun %install-files ()
  (let ((ca (modus-int::ppcmac-file "ca-bundle.pem"))
        (js (modus-int::ppcmac-file "payload.js"))
        (gz (modus-int::ppcmac-file "payload.js.gz")))
    (when ca
      (%write-octets (first (symbol-value (find-symbol "*SYSTEM-CA-BUNDLES*" "SEAL"))) ca))
    (when js
      (%write-octets "/glass/payload.js" js)
      (when gz (%write-octets "/glass/payload.js.gz" gz))
      (setf zero-gateway::*payload-installed* t))))

;;; ---- what the T420's start does, with the settings as arguments --------------------------------

(defun %pin-trust-store ()
  "Parse the CA bundle once, here, and make it what :SYSTEM means (seal *SYSTEM-TRUST-STORE*):
   the relays' handshakes run on their own threads."
  (let ((v (find-symbol "*SYSTEM-TRUST-STORE*" "SEAL")))
    (unless v (error "ppcmac-gateway: this seal has no *SYSTEM-TRUST-STORE*"))
    (setf (symbol-value v) (%call "SEAL" "LOAD-SYSTEM-TRUST-STORE"))))

(defun %dhcp-dns-first ()
  "The resolver DHCP named (the IP state block's +#x58), ahead of any other."
  (let ((v (find-symbol "*BARE-DNS-SERVERS*" "MODUS-INT"))
        (dns (ignore-errors (cl-user::mem-ref (+ (modus-int::e1000-state-base) #x58) :u32))))
    (when (and v (integerp dns) (plusp dns))
      (setf (symbol-value v) (cons dns (remove dns (and (boundp v) (symbol-value v))))))))

(defun %in-process (send ready)
  "glass-webrtc *GLASS-IN-PROCESS*: a viewer of this desk, attached with no socket."
  (let ((c (kiln-zero-rfbs:rfbs-attach send :ready ready)))
    (values (lambda (bytes) (kiln-zero-rfbs:rfbs-input c bytes))
            (lambda () (kiln-zero-rfbs:rfbs-detach c)))))

(defun %turn (turn)
  "\"turn:host:port user pass\", as zero-gateway takes it."
  (let* ((p1 (position #\Space turn)) (p2 (and p1 (position #\Space turn :start (1+ p1)))))
    (unless p2 (error "ppcmac-gateway: :TURN is \"turn:host:port user pass\""))
    (let ((setenv #'zero-gateway:setenv) (srv (subseq turn 0 p1)))
      (funcall setenv "TURN_ICE" turn)
      (funcall setenv "TURN_SERVER" (if (and (> (length srv) 5) (string-equal "turn:" srv :end2 5))
                                        (subseq srv 5) srv))
      (funcall setenv "TURN_USER" (subseq turn (1+ p1) p2))
      (funcall setenv "TURN_PASS" (subseq turn (1+ p2)))
      (%set "GLASS" "*TURN-ICE*" (list srv (subseq turn (1+ p1) p2) (subseq turn (1+ p2)))))))

(defvar *link-due* nil "T while the owner's login link is still to be sent.")
(defvar *link-owner* nil)
(defvar *link-tries* 0)
(defvar *link-at* 0 "%MS of the last try.")
(defvar *link-result* nil ":SENT, :GAVE-UP, or NIL while pending / never started.")
(defparameter *link-every-ms* 15000)
(defparameter *link-max-tries* 40)

(defun %start (owner relays turn stun login-ttl login-url-base)
  (%mount)
  (let ((secret (%box-secret)) (setenv #'zero-gateway:setenv))
    (funcall setenv "NOSTR_SEC" secret)
    (funcall setenv "GLASS_NOSTR_SEC" secret)
    (funcall setenv "GLASS_NOSTR_ALLOW" owner)
    (when relays (funcall setenv "NOSTR_RELAYS" (format nil "~{~a~^,~}" relays)))
    (when stun (funcall setenv "STUN_SERVER" stun))
    (when turn (%turn turn))
    (%install-files)
    (unless (zero-gateway::%install-ca-bundle)
      (error "ppcmac-gateway: no CA bundle, so no relay's TLS certificate can be checked"))
    (%log "gateway: CA bundle installed")
    (%pin-trust-store)
    (%log "gateway: trust store parsed")
    (%dhcp-dns-first)
    (zero-gateway::%install-payload)
    (%set "GLASS" "*BOX-SECRET*" secret)
    (%set "GLASS" "*ENROLMENT-FILE*" "/glass/devices")
    (%set "GLASS" "*SEAT-KEY-FILE*" "/glass/seats")
    (%set "GLASS" "*LOGIN-CODE-FILE*" nil)
    (%set "GLASS" "*LOGIN-TTL*" login-ttl)
    (%set "GLASS" "*LOGIN-URL-BASE*" login-url-base)
    (%set "WEBRTC-DATA" "*BOX-SECRET*" secret)
    (%set "WEBRTC-DATA" "*STATS-FILE*" "/glass/stats.sexp")
    (%set "WEBRTC-DATA" "*OFFER-BACKLOG*" 3)
    (%set "WEBRTC-DATA" "*GLASS-IN-PROCESS*" #'%in-process)
    (when relays
      (%set "GLASS" "*NOSTR-RELAYS*" relays)
      (%set "WEBRTC-DATA" "*RELAYS*" relays))
    ;; the desk's framebuffer, as ppcmac-net's VNC server reads it
    (setf kiln-zero-rfbs:*screen* (modus-int::mac-rfb-screen)
          kiln-zero-rfbs:*encodings* '(15 16 0))
    ;; glass's identity and admission here, with no socket (t420-gateway %ADMISSION-HERE)
    (%call "GLASS" "REFRESH-NOSTR-ALLOW")
    ;; an owner that did not resolve (a NIP-05 lookup that failed) leaves the list empty, and
    ;; then nobody is admitted: say which it was
    (let ((allow (symbol-value (find-symbol "*NOSTR-ALLOW*" "GLASS"))))
      (if allow
          (%log "gateway: owner resolved")
          (%log "gateway: OWNER NOT RESOLVED: nobody is admitted until it is")))
    (%call "GLASS" "LOAD-ENROLMENTS")
    (%set "GLASS" "*SESSION-ADMISSION-SERVICE*"
          (funcall (find-symbol "%MAKE-ADMISSION-SERVICE" "GLASS") :port 0 :running t))
    (%log "gateway: enrolments and admission")
    (%call "GLASS" "START-NOSTR-BOT" :service :hook)
    (%log "gateway: nostr bot started")
    ;; the owner as hex, resolved once: SEND-LOGIN-LINK resolves a NIP-05 name at every try,
    ;; an HTTPS fetch each time, and one that failed cost that try
    (setf *link-owner* (or (ignore-errors (%call "GLASS" "NORMALIZE-PUBKEY" owner)) owner)
          *link-tries* 0 *link-at* 0)
    (%set "WEBRTC-DATA" "*ON-READY*" (lambda () (setf *link-due* t)))
    (setf *step* (%call "WEBRTC-DATA" "START-NOSTR-GATEWAY" :step t))))

(defun %link-tick ()
  (when (and *link-due* (>= (- (%ms) *link-at*) *link-every-ms*))
    (setf *link-at* (%ms))
    (incf *link-tries*)
    (cond ((ignore-errors (%call "GLASS" "SEND-LOGIN-LINK" *link-owner*))
           (setf *link-due* nil *link-result* :sent) (%log "gateway: login link sent (try ~D)" *link-tries*))
          ((>= *link-tries* *link-max-tries*)
           (setf *link-due* nil *link-result* :gave-up)
           (%log "gateway: login link NOT sent after ~D tries: no relay took it" *link-tries*)))))

(defmacro %guard (&body body)
  `(handler-case (progn ,@body)
     (error (e) (setf *last-error* (ignore-errors (princ-to-string e))))))

(defvar *trace-start* nil
  "T: a failed start leaves *START-TRACE* = (message thread stack-low stack-high ((addr . word) ...)),
   the words of the starting thread's stack, top down, that point into that stack or at code --
   the back chain and return addresses, for the image's symmap (a debugging aid).")
(defvar *start-trace* nil)

(defun %stack-trace-words ()
  (let* ((pk (find-if (lambda (p) (find-symbol "%CO-STACK-LOW" p)) '("MODUS-INT" "CL-USER")))
         (i (and pk (symbol-value (find-symbol "*CO-CURRENT*" pk)))))
    (when (and i (plusp i))
      (let ((lo (funcall (find-symbol "%CO-STACK-LOW" pk) i))
            (hi (funcall (find-symbol "%CO-STACK-TOP-OF" pk) i))
            (out nil) (n 0))
        (do ((a (- hi 4) (- a 4))) ((or (< a lo) (> n 9000)))
          (let ((w (cl-user::mem-ref a :u32)))
            (when (or (and (>= w lo) (< w hi)) (< #x11000 w #x02000000) (<= #x02C00000 w #x03FFFFFF))
              (incf n) (push (cons a w) out))))
        (list i lo hi (nreverse out))))))

(defun %run (args)
  (handler-case (progn (setf *state* :starting)
                       (handler-bind ((error (lambda (e)
                                               (when (and *trace-start* (null *start-trace*))
                                                 (setf *start-trace*
                                                       (cons (ignore-errors (princ-to-string e))
                                                             (ignore-errors (%stack-trace-words))))))))
                         (apply #'%start args))
                       (setf *state* :running)
                       (%log "gateway: running"))
    (error (e)
      (setf *state* (list :failed (ignore-errors (princ-to-string e))))
      (%log "gateway: not started: ~A" (second *state*))
      (return-from %run nil)))
  (let ((slow-at 0) (hooks (find-symbol "RUN-OWNER-HOOKS" "GLASS")))
    (loop
      (incf *passes*)
      (%guard (modus-int::%mac-vnc-events))   ; a viewer's clicks and keys, onto the desk's queue
      (%guard (kiln-zero-rfbs:rfbs-tick))
      (when (>= (- (%ms) slow-at) *slow-every-ms*)
        (setf slow-at (%ms))
        (%guard (funcall *step*))
        (%guard (funcall hooks))
        (%guard (%link-tick)))
      (modus-int::%sleep-ms 20))))

(defun start (&key owner relays turn stun (login-ttl 3600)
                   (login-url-base (format nil "https://~a.~a/" zero-gateway::*client-npub*
                                           zero-gateway::*client-nsite*)))
  "Start the gateway for OWNER (npub, hex or NIP-05) on a thread of its own; :STARTING at once.
   OWNER is DMed the login link once a relay takes it."
  (unless owner (error "ppcmac-gateway: no :owner"))
  (unless (member *state* '(:off))
    (error "ppcmac-gateway: already ~S" *state*))
  (unless (and (boundp 'modus-int::*mac-net-up*) modus-int::*mac-net-up*)
    (error "ppcmac-gateway: the network is not up"))
  (let ((args (list owner relays turn stun login-ttl login-url-base)))
    (setf *state* :starting
          *thread* (funcall (intern "CO-SPAWN" "MODUS-INT")
                            ;; A thread begins with its starter's streams, and the gateway's
                            ;; threads pass theirs on.  Started from an SSH command, that is the
                            ;; string the command's output was collected in, which nobody reads
                            ;; again: every "@@ signal error" went there.  The console instead.
                            (lambda () (let ((*standard-output* *terminal-io*)) (%run args))))))
  *state*)

(defun status ()
  (list :state *state* :passes *passes* :last-error *last-error*
        :link (if *link-due* (list :due :tries *link-tries*) *link-result*)
        :viewers (ignore-errors (kiln-zero-rfbs:rfbs-status))))
