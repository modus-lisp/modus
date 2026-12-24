;;;; fasl-hosted.lisp -- hosted images: which leave a pea's DEFUNs packed until they are
;;;; called (PACKED DEFUNS, mvm/fasl.lisp).

(defvar *packed-off* nil "T: unpack every DEFUN as it is loaded.")

(defun %packed-defuns-p ()
  "Overrides the seam in mvm/fasl.lisp: every 32-bit image, whose heap is the small one and
   whose native tier translates at the first call."
  (and (< most-positive-fixnum 4611686018427387)
       (not (and (boundp (quote *packed-off*)) *packed-off*))))
