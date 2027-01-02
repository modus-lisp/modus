;;;; ppcmac-gateway.lisp -- the nostr/WebRTC gateway IN the PowerPC Mac's desk, on a thread.
;;;;
;;;; The gateway is the T420's (vessel src/t420-gateway.lisp, its settings t420-remote.lisp): a
;;;; phone's viewer reaches the desk through glass-webrtc (signalling over nostr relays, ICE with
;;;; STUN/TURN, DTLS, SCTP) and is attached in this process to the RFB server ppcmac-net.lisp
;;;; serves on port 5900.  The T420's desk calls T420-GATEWAY:TICK once a frame; here a co-thread
;;;; does, about every 20 ms, so the seconds a start takes on a G4 (TLS to each relay, NIP-05 over
;;;; HTTPS) are not the desk's.  The same thread mounts the data volume (ppcmac-volume.lisp) and
;;;; writes out what is buffered for it.
;;;;
;;;; NOTHING THAT NAMES A PERSON IS IN THE IMAGE.  With the owner, relays and page in CONFIG.TXT or
;;;; /settings.lisp on the MODUS partition, and "remote-access = yes", it starts by itself once the
;;;; network is up; the box's nostr identity is kept there too (/glass/box.sec), so the browsers
;;;; it let in stay let in.  With nothing there, over SSH, until the restart:
;;;;   (ppcmac-gateway:start :owner "name@example.com" :relays '("wss://...") :page "https://..."
;;;;                         :turn "turn:host:port user pass")
;;;;   (ppcmac-gateway:status)
;;;; or, kept on the volume, (t4-remote-set :owner "...") and so on, then (t4-remote-switch t).

(defpackage #:ppcmac-gateway
  (:use #:cl)
  (:export #:start #:status))
(in-package #:ppcmac-gateway)

(defvar *passes* 0)
(defvar *last-error* nil "The last error a pass swallowed, as a string, for STATUS.")
(defvar *thread* nil)
(defparameter *retry-seconds* 60 "After a start that failed, this long until the next.")
(defvar *failed-at* nil)

(defmacro %guard (&body body)
  `(handler-case (progn ,@body)
     (error (e) (setf *last-error* (ignore-errors (princ-to-string e))))))

(defun %seconds () (floor (get-internal-real-time) internal-time-units-per-second))

;;; THE CA BUNDLE AND THE CLIENT, AS PAYLOAD FILES.  kiln's boards carry them as Lisp source --
;;; a string literal of the PEM text, the client as base64 (zero-gateway *CA-BUNDLE*,
;;; *PAYLOAD-JS-B64*) -- and reading those (900 K characters for the client) exhausted the Mac's
;;; 64 MB semispace.  Here they are the payload's own entries (octets, as the fonts are).
;;;
;;; The roots are parsed as this file loads, while the core is made: 11 s on the PowerBook.
(let ((ca (modus-int::ppcmac-file "ca-bundle.pem")))
  (when ca
    (setf zero-gateway::*ca-bundle* (map 'string #'code-char ca))
    (t420-gateway::%trust-bundled-roots)))

(defun %install-files ()
  (let ((js (modus-int::ppcmac-file "payload.js"))
        (gz (modus-int::ppcmac-file "payload.js.gz")))
    (when js
      (zero-gateway::%put-if-changed "/glass/payload.js" js)
      (when gz (zero-gateway::%put-if-changed "/glass/payload.js.gz" gz))
      (setf zero-gateway::*payload-installed* t))))

(defun %our-ip ()
  (let ((s (+ (modus-int::e1000-state-base) #x18)))
    (loop for i below 4 collect (cl-user::mem-ref (+ s i) :u8))))

(defun %tick ()
  "The gateway's pass, and another go at a start that failed (no DNS yet, a relay down)."
  (when cl-user::*t4-remote-on*
    (t420-gateway:tick)
    (cond ((not (and (consp t420-gateway:*state*) (eq (first t420-gateway:*state*) :failed)))
           (setf *failed-at* nil))
          ((null *failed-at*) (setf *failed-at* (%seconds)))
          ((>= (- (%seconds) *failed-at*) *retry-seconds*)
           (setf *failed-at* nil)
           (cl-user::%t4r-restart)))))

(defun %serve ()
  (%guard (cl-user::mac-data-boot))                ; (the desk's start has: this is for one that could not)
  ;; the desk's thread installs /PEAS after its next frame
  (setf cl-user::*kiln-frame-queue*
        (append cl-user::*kiln-frame-queue* (list (lambda () (%guard (cl-user::mac-peas-boot))))))
  (%guard (%install-files))
  (loop until (and (boundp 'modus-int::*mac-net-up*) modus-int::*mac-net-up*)
        do (%guard (cl-user::mac-aside-run)) (modus-int::%sleep-ms 250))
  (when (fboundp 'cl-user::t4-ssh-tick) (pushnew 'cl-user::t4-ssh-tick cl-user::*t4-idle-hooks*))      ; as the T420's desk does
  (setf cl-user::*t4-ip* (%our-ip)
        kiln-zero-rfbs:*encodings* '(15 16 0))     ; TRLE first: deflate costs a G4 more than the link does
  (%guard (cl-user::t4-clock-settings))         ; the desk reads them too, maybe later than this
  (when cl-user::*t4-ntp-server*
    (%guard (cl-user::t4-set-clock t))
    (pushnew 'cl-user::%t4-clock-retry cl-user::*t4-idle-hooks*))
  (%guard (cl-user::t4-remote-boot))
  (let ((idle-at 0) (half (floor internal-time-units-per-second 2)))
    (loop
      (incf *passes*)
      (%guard (modus-int::%mac-vnc-events))        ; a viewer's clicks and keys, onto the desk's queue
      (%guard (%tick))
      (%guard (cl-user::mac-aside-run))            ; what Settings asked for that is slow
      (let ((now (get-internal-real-time)))
        (when (>= (- now idle-at) half)
          (setf idle-at now)
          (dolist (f cl-user::*t4-idle-hooks*) (%guard (funcall f)))))
      (modus-int::%net-wait-ms 20))))              ; a viewer's frame is seen to at once

(defun boot ()
  "The gateway's thread, once.  Called by the desk's start (ppcmac-desk.lisp DESK-NET-START)."
  (unless *thread*
    (setf *thread* (funcall (intern "CO-SPAWN" "MODUS-INT")
                            ;; A thread begins with its starter's streams, and the gateway's threads
                            ;; pass theirs on: the console, not an SSH command's collected output.
                            (lambda () (let ((*standard-output* *terminal-io*)) (%serve))))))
  t)

(defun start (&key owner relays page turn)
  "Turn remote access on with these settings, until the restart; one left out is as it was."
  (loop for (k v) in (list (list :owner owner) (list :relays relays) (list :page page)
                           (list :turn turn) (list :remote :yes))
        do (when v (setf (getf cl-user::*t4r-told* k) v)))
  (cl-user::%t4r-restart)
  (or (cl-user::t4-remote-needs) t420-gateway:*state*))

(defun status ()
  (list* :volume (cl-user::t4-data-status) :passes *passes* :pass-error *last-error*
         (t420-gateway:status)))
