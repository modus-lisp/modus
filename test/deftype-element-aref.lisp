;;;; deftype-element-aref.lisp -- AREF / (SETF AREF) of an array declared with a
;;;; DEFTYPE'd element type.
;;;;
;;;; Run: ./modus --script test/deftype-element-aref.lisp
;;;;
;;;; (declare (type (simple-array octet (*)) v)) with (deftype octet ()
;;;; '(unsigned-byte 8)) -- micros' (Lem's swank) spelling -- took the packed
;;;; u32 lane path: %U32-SIMPLE-ARRAY-DECL-P asked %U32-ELEMENT-TYPE-P of the
;;;; unexpanded OCTET, which then passed its "not a byte type" test.  AREF read
;;;; four bytes at a time, so micros' UTF-8 decoder saw garbage and every swank
;;;; request was a reader error.  Expected results are SBCL's.

(deftype octet () '(unsigned-byte 8))
(deftype octets () '(simple-array octet (*)))
(deftype octets2 () '(simple-array (unsigned-byte 8) (*)))
(deftype u16 () '(unsigned-byte 16))

(defun dea-r1 (v i) (declare (type octets v) (fixnum i)) (aref v i))
(defun dea-r2 (v i) (declare (type octets2 v) (fixnum i)) (aref v i))
(defun dea-r3 (v i) (declare (type (simple-array octet (*)) v) (fixnum i)) (aref v i))
(defun dea-r4 (v i) (declare (type (simple-array (mod 256) (*)) v) (fixnum i)) (aref v i))
(defun dea-w1 (v i x) (declare (type octets v) (fixnum i)) (setf (aref v i) x))
(defun dea-r16 (v i) (declare (type (simple-array u16 (*)) v) (fixnum i)) (aref v i))

(defvar *dea-fail* 0)
(defun dea-check (name got want)
  (if (equal got want)
      (format t "~&ok   ~a~%" name)
      (progn (incf *dea-fail*) (format t "~&FAIL ~a: ~s, want ~s~%" name got want))))

(let ((o (make-array 4 :element-type '(unsigned-byte 8) :initial-contents '(40 58 104 7))))
  (dolist (f (list 'dea-r1 'dea-r2 'dea-r3 'dea-r4))
    (dea-check f (loop for i below 4 collect (funcall f o i)) '(40 58 104 7)))
  (dea-w1 o 2 200)
  (dea-check 'dea-w1 (coerce o 'list) '(40 58 200 7)))
(let ((o (make-array 3 :element-type 'u16 :initial-contents '(1 60000 3))))
  (dea-check 'dea-r16 (loop for i below 3 collect (dea-r16 o i)) '(1 60000 3)))

(format t "~&deftype-element-aref: ~d failure~:p~%" *dea-fail*)
(when (> *dea-fail* 0) (error "deftype-element-aref: ~D failure(s)" *dea-fail*))
