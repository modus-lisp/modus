;;;; sha256-blocks.lisp -- the block functions a pea's SHA-256 can come from (%PEA-SHA-NATIVE,
;;;; lib/pea.lisp) agree: 32-bit words whole on a 64-bit image (mvm/sha256-64.lisp), in halves
;;;; elsewhere, or this image's own.  The hash of "abc" is FIPS 180-2's.
(defvar *bad* 0)
(defun iv () (coerce '(#x6a09 #xe667 #xbb67 #xae85 #x3c6e #xf372 #xa54f #xf53a
                       #x510e #x527f #x9b05 #x688c #x1f83 #xd9ab #x5be0 #xcd19) 'simple-vector))
(defvar *fns*
  (loop for n in '("%SHA256-BLOCKS" "%SHA256-BLOCKS-64" "%SHA256-BLOCKS-LISP")
        for s = (find-symbol n "MODUS-INT")
        when (and s (fboundp s)) collect (cons n (symbol-function s))))
(defun check (name got want)
  (unless (equalp got want)
    (setq *bad* (+ *bad* 1))
    (format t "~&FAIL ~a: ~s, not ~s~%" name got want)))
(defvar *abc* (let ((b (make-array 64 :element-type '(unsigned-byte 8) :initial-element 0)))
                (replace b '(97 98 99 128)) (setf (aref b 63) 24) b))
(defvar *buf* (let ((b (make-array 19200 :element-type '(unsigned-byte 8))) (s 1))
                ;; runs of 255 too: every addition carries
                (dotimes (i 19200 b)
                  (setq s (mod (+ (* s 1103) 12345) 1048576))
                  (setf (aref b i) (if (< (mod i 6400) 640) 255 (logand (ash s -8) 255))))))
(defvar *want* nil)
(dolist (f *fns*)
  (let ((hv (iv)))
    (funcall (cdr f) hv *abc* 0 1)
    (check (list (car f) :abc) hv
           #(#xba78 #x16bf #x8f01 #xcfea #x4141 #x40de #x5dae #x2223
             #xb003 #x61a3 #x9617 #x7a9c #xb410 #xff61 #xf200 #x15ad)))
  (let ((hv (iv)))
    (funcall (cdr f) hv *buf* 0 300)
    (if *want* (check (list (car f) :long) hv *want*) (setq *want* hv))))
(format t "~&~d block functions~%SHA256-BLOCKS ~a~%" (length *fns*)
        (if (zerop *bad*) "ALL PASS" (format nil "~d FAILED" *bad*)))
(when (> *bad* 0) (sb-ext:exit :code 1 :abort t))
