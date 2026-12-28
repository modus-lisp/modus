;;;; test/coerce-simple-array.lisp -- COERCE to a SIMPLE-ARRAY type copies a vector that is not simple (CLHS 4.7).
;;;;
;;;;   ./modus --script test/coerce-simple-array.lisp
;;;;
;;;; A vector with a fill pointer came back as it was, so code that declared the result (SIMPLE-ARRAY FIXNUM (*)) read
;;;; the slots of its header.

(defvar *pass* 0)
(defvar *fail* 0)
(defun check (name got want)
  (if (equalp got want) (incf *pass*) (progn (incf *fail*) (format t "~&FAIL ~A: got ~S want ~S~%" name got want))))
(defun sum (v) (declare (type (simple-array fixnum (*)) v) (optimize (speed 3) (safety 0)))
  (let ((s 0)) (declare (type fixnum s)) (dotimes (i (length v) s) (incf s (aref v i)))))

(dolist (v (list (make-array 5 :fill-pointer 3 :initial-contents '(1 2 3 4 5))
                 (make-array 3 :adjustable t :initial-contents '(1 2 3))
                 (make-array 3 :displaced-to (vector 0 1 2 3 4) :displaced-index-offset 1)))
  (dolist (type '((simple-array fixnum (*)) (simple-array t (*)) (simple-array * (*)) (simple-array fixnum (3))))
    (let ((w (coerce v type)))
      (check (list "another object" type) (eq v w) nil)
      (check (list "simple" type) (typep w 'simple-array) t)
      (check (list "no fill pointer" type) (array-has-fill-pointer-p w) nil)
      (check (list "the same elements" type) w #(1 2 3))
      (check (list "read as declared" type) (sum w) 6)))
  (check "a VECTOR is one already" (eq v (coerce v 'vector)) t))
(let ((f (make-array 0 :fill-pointer 0 :adjustable t)))
  (dolist (x '(1.5 2.5)) (vector-push-extend x f))
  (check "floats" (coerce f '(simple-array single-float (*))) #(1.5 2.5)))
(let ((s (vector 1 2 3))) (check "a simple one is itself" (eq s (coerce s '(simple-array t (*)))) t))
(let ((m (make-array '(2 2) :initial-element 1))) (check "more dimensions stay" (eq m (coerce m '(simple-array t (* *)))) t))
(format t "~&coerce-simple-array: ~D pass, ~D fail~%" *pass* *fail*)
(sb-ext:exit :code (if (zerop *fail*) 0 1))
