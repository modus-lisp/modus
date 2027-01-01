;;;; ppcmac-shot.lisp -- what a picture of the screen (vessel src/pc-screenshot.lisp) asks of a PowerPC Mac.
;;;; Everything on this screen is in the desk's framebuffer, but the pointer.

(in-package :cl-user)

(defun %shot-size () (values *screen-w* *screen-h*))
(defun %shot-desk-fb () *fb*)
(defun %shot-over (px w h) (declare (ignore px w h)) nil)
(defun %shot-only-there (x y w h) (declare (ignore x y w h)) nil)
(defun %shot-whole-p () nil)
(defun %shot-pointer () (values *mac-mouse-x* *mac-mouse-y* *arrow* 1))
(defun %shot-volumes () nil)
(defun %shot-hands (ours)
  "While something is chosen (OURS) the pointer drawn is the choice's.  (Every key is told pressed and let go always.)"
  (pointer-hide)
  (setq *t4-pointer-off* ours *desk-moved* t))
