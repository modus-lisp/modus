;;;; test/vector-locals.lisp -- vector locals and lane loads on every image, soft-float ones included.
;;;;   modus --non-interactive --load test/vector-locals.lisp   => VECTOR-LOCALS PASS, exit 0
;;;  1. An integer vector has no boxed form, so a LET of one must keep it in an FP register even where
;;;     float locals are boxed (a pea's 32-bit layer, 68k): reel's loop filter did not compile there.
;;;  2. A deep boxed chain of float vectors whose index may be a bignum (mill's CONV-FUSED, eight taps)
;;;     ran out of temporary registers.
(defvar *bad* 0)
(defun check (name got want)
  (unless (equalp got want) (setq *bad* (+ *bad* 1)) (format t "FAIL ~a: ~s, not ~s~%" name got want)))

(defmacro vl-chain (n)
  (let ((v '(modus-int::%f32v-ref dr (+ dst i))) (x '(aref dr (+ dst j))))
    (dotimes (k n)
      (setq v `(modus-int::%f32v+ ,v (modus-int::%f32v* ,(intern (format nil "V~d" k))
                                                        (modus-int::%f32v-ref dx (+ ,(intern (format nil "S~d" k)) i)))))
      (setq x `(+ ,x (* ,(intern (format nil "W~d" k)) (aref dx (+ ,(intern (format nil "S~d" k)) j))))))
    `(let (,@(loop for k below n collect `(,(intern (format nil "W~d" k)) (aref dw ,k)))
           ,@(loop for k below n collect `(,(intern (format nil "S~d" k)) (+ src (* ,k 2)))))
       (declare (type single-float ,@(loop for k below n collect (intern (format nil "W~d" k))))
                (type (unsigned-byte 30) ,@(loop for k below n collect (intern (format nil "S~d" k)))))
       (let (,@(loop for k below n collect `(,(intern (format nil "V~d" k))
                                             (modus-int::%f32v-broadcast ,(intern (format nil "W~d" k))))))
         (do ((i 0 (+ i 4))) ((>= i 8))
           (declare (type (unsigned-byte 30) i))
           (modus-int::%f32v-set dr (+ dst i) ,v))
         (loop for j of-type (unsigned-byte 30) from 8 below 11 do (setf (aref dr (+ dst j)) ,x))))))

(defmacro vl-def (name n)
  `(defun ,name (dr dx dw dst src)
     (declare (type (simple-array single-float (*)) dr dx dw) (type (unsigned-byte 30) dst src)
              (optimize (speed 3) (safety 0)))
     (vl-chain ,n) nil))

(defun vl-floats (n f)
  (let ((a (make-array n :element-type 'single-float)))
    (dotimes (i n a) (setf (aref a i) (float (funcall f i) 1f0)))))

(defvar *defs*
  '((defun vl-int (d o x)
      (declare (type (simple-array (unsigned-byte 8) (*)) d) (type fixnum o x) (optimize (speed 3) (safety 0)))
      (let* ((a (modus-int::%vi-uxtl (modus-int::%vi-ld8 d o)))
             (b (modus-int::%vi-add16 a (modus-int::%vi-dup16 x))))
        (declare (type vi-pack a b))
        (modus-int::%vi-st8 d o (modus-int::%vi-sqxtun (modus-int::%vi-add16 a b))))
      nil)
    (vl-def vl-4 4) (vl-def vl-8 8) (vl-def vl-12 12)))

;; each shape: this image's own code, then a pea layer's
(dolist (shape '(nil t))
  (dolist (f *defs*)
    (handler-case (let ((modus-int::*mvm-portable-shape* shape)) (eval f))
      (error (e) (check (list :defines (cadr f) :portable shape) (princ-to-string e) :defined))))
  (progn
    (let ((d (make-array 24 :element-type '(unsigned-byte 8))))
      (dotimes (i 24) (setf (aref d i) (* i 9)))
      (vl-int d 8 5)
      (check "integer lanes" (coerce d 'list)
             '(0 9 18 27 36 45 54 63 149 167 185 203 221 239 255 255 144 153 162 171 180 189 198 207)))
    
    ;; small whole numbers: every sum is exact
    (dolist (c (list (cons 4 'vl-4) (cons 8 'vl-8) (cons 12 'vl-12)))
      (let* ((n (car c)) (dr (vl-floats 14 (lambda (i) i))) (dx (vl-floats 60 (lambda (i) (- (mod (* i 7) 11) 5))))
             (dw (vl-floats 12 (lambda (k) (- k 3)))) (want (vl-floats 14 (lambda (i) i))))
        (dotimes (i 11)
          (dotimes (k n) (setf (aref want (+ 2 i)) (+ (aref want (+ 2 i)) (* (aref dw k) (aref dx (+ 3 (* k 2) i)))))))
        (funcall (cdr c) dr dx dw 2 3)
        (check (list "taps" n) (coerce dr 'list) (coerce want 'list))))))

(format t "~&VECTOR-LOCALS ~a~%" (if (zerop *bad*) "PASS" "FAIL"))
(unless (zerop *bad*) (error "vector-locals: ~d failed" *bad*))
