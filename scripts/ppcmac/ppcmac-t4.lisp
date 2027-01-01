;;;; ppcmac-t4.lisp -- what vessel's T420 files ask of their desk, answered for a PowerPC Mac.
;;;;
;;;; The settings, the data volume, remote access and the nostr gateway are the T420's own files
;;;; (vessel src/t420-data.lisp, t420-remote.lisp, pc-files.lisp, t420-gateway.lisp), loaded here
;;;; unchanged after this one.  Their disk, log, clock and randomness are a ThinkPad's; these are
;;;; the few names of those they use.

(in-package :cl-user)

;;; vessel's app.lisp names the media player's symbols; without the player the packages still have to
;;; exist for the file to read (as t420.lisp does).
(unless (find-package "WARP-MEDIA")
  (make-package "WARP-MEDIA" :use nil)
  (dolist (n '("FOLDER-TRACKS" "LIBRARY-PLAYER" "MAKE-LIBRARY" "PLAY-PATH"))
    (export (intern n "WARP-MEDIA") "WARP-MEDIA")))
(unless (find-package "WARP-MEDIA-GLASS")
  (make-package "WARP-MEDIA-GLASS" :use nil)
  (export (intern "MAKE-MEDIA-WINDOW" "WARP-MEDIA-GLASS") "WARP-MEDIA-GLASS"))

(defvar *t4-idle-hooks* nil "Functions called twice a second (ppcmac-gateway.lisp's thread).")
(defvar *t4-ip* nil "Our address, four octets, once the network is up.")
(defvar *t4-wired* t "Whether there is a wired port with a driver.")
(defvar *t4-remote-on* nil)
(defvar *t4-key-filter* nil "pc-screenshot.lisp's: a function of (KEYSYM TYPE) asked about every key before the desk, TYPE 8 pressed, 9 let go; true when it takes it.")
(defvar *t4-pointer-off* nil "True while something draws a pointer of its own on the desk.")
(defvar *t4-remote-default* nil "NIL: remote access is off until CONFIG.TXT or a setting turns it on.")
(defvar *t4-yuv* nil)
(defvar *t4-ntp-server* nil)
(defvar *kiln-time-zone* 0)
(defvar *t4d* nil)
(defvar *t4-disk-own* nil)

(defvar *mac-log* nil "The last lines T4-LOG was given, newest first.")
(defun t4-log (fmt &rest args)
  (let ((m (apply #'format nil fmt args)))
    (setq *mac-log* (cons m (loop for l in *mac-log* repeat 199 collect l)))
    (ignore-errors (modus-int::write-string-serial m) (modus-int::write-char-serial 10))
    m))

;;; natrium's jitter source seeds itself on this machine
(defun t4-entropy-ready () 100)
(defun t4-entropy-renew () t)

;;; no media player: Files opens what something else takes (*T4-OPENERS*)
(defun %t4-media-p () nil)

;;; vessel's is in pc-update.lisp, with a ThinkPad's SSH
(defun %t4h-setting (key name)
  (or (t4-setting key) (and (fboundp 'pc-config) (funcall 'pc-config name))))

(defun t4-rfb-screen () (modus-int::mac-rfb-screen))
