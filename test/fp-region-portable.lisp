;;;; test/fp-region-portable.lisp -- float loops compiled in the shape of a pea's layer.
;;;;   modus --non-interactive --load test/fp-region-portable.lisp   => FP-REGION PASS, exit 0
;;;; That shape has no FP-register locals at 32 bits.  The rewrite that copies a loop's float locals
;;;; into FP registers (compiler.lisp %FP-REGION-REWRITE) was made there all the same, the copies were
;;;; frame slots, the loop inside them was rewritten again, and so on until the frame was full: the
;;;; function was an error, and a pea kept its source, for each load to compile.
(defvar *bad* 0)
(defvar *forms*
  '((defun f32sum (v) (declare (type (simple-array single-float (*)) v) (optimize speed (safety 0)))
      (let ((s 0f0)) (declare (single-float s))
        (dotimes (i (length v)) (setq s (+ s (* 1.5f0 (aref v i))))) s))
    (defun f64sum (v) (declare (type (simple-array double-float (*)) v) (optimize speed (safety 0)))
      (let ((s 0d0)) (declare (double-float s))
        (dotimes (i (length v)) (setq s (+ s (* 1.5d0 (aref v i))))) s))
    (defun f32two (n) (declare (fixnum n) (optimize speed (safety 0)))
      (let ((a 0f0) (b 1f0)) (declare (single-float a b))
        (dotimes (i 4) (setq a (+ a b)) (dotimes (j 3) (setq b (* b 0.5f0)))) (list n a b)))))
(let ((shape (find-symbol "*MVM-PORTABLE-SHAPE*" "MODUS-INT")))
  (dolist (portable '(nil t))
    (dolist (f *forms*)
      (handler-case (progv (list shape) (list portable) (eval f))
        (error (e) (incf *bad*) (format t "~&FAIL ~a, portable ~a: ~a~%" (second f) portable (type-of e)))))
    (let ((got (handler-case
                   (list (f32sum (make-array 5 :element-type 'single-float :initial-element 2f0))
                         (f64sum (make-array 5 :element-type 'double-float :initial-element 2d0))
                         (f32two 7))
                 (error (e) (type-of e))))
          (want (list 15f0 15d0 (list 7 (float 585/512 1f0) (float 1/4096 1f0)))))    ; 1 + 1/8 + 1/64 + 1/512
      (unless (equal got want)
        (incf *bad*) (format t "~&FAIL portable ~a: ~s~%  want ~s~%" portable got want)))
    (dolist (f *forms*) (fmakunbound (second f)))))
(format t "~&FP-REGION ~a~%" (if (zerop *bad*) "PASS" "FAIL"))
#-sbcl (unless (zerop *bad*) (error "fp-region-portable: ~d failed" *bad*))
