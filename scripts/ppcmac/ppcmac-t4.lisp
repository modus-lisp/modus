;;;; ppcmac-t4.lisp -- what the files every desk has ask of their machine (vessel src/desk-base.lisp names them),
;;;; answered for a PowerPC Mac.

(in-package :cl-user)

(setq *t4-wired* t)
(defvar *t4-yuv* nil)

(defvar *mac-log* nil "The last lines T4-LOG was given, newest first.")
(defun t4-log (fmt &rest args)
  (let ((m (apply #'format nil fmt args)))
    (setq *mac-log* (cons m (loop for l in *mac-log* repeat 199 collect l)))
    (ignore-errors (modus-int::write-string-serial m) (modus-int::write-char-serial 10))
    m))

;;; natrium's jitter source seeds itself on this machine
(defun t4-entropy-ready () 100)
(defun t4-entropy-renew () t)

;;; the PMU's or CUDA's clock (ppcmac-input.lisp); one from before 2014 was never set
(defun t4-rtc-time ()
  (let ((ut (mac-rtc))) (and ut (> ut 3600000000) ut)))

(defun %t4h-log-text () (format nil "~{~A~%~}" (reverse *mac-log*)))      ; desk-sshd.lisp's, for "log"

(defun t4-rfb-screen () (modus-int::mac-rfb-screen))
