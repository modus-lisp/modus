;;;; test/cold-call-temps.lisp -- a value the compiler keeps in V5-V8 survives the
;;;; out-of-line call in an inline operation's cold arm.
;;;;
;;;;   ./modus --script test/cold-call-temps.lisp      (or sbcl --script: same results)
;;;;
;;;; A constant-count ASH shifts a fixnum inline and calls BIGNUM-ASH for a bignum,
;;;; or for a left shift that leaves the fixnum range.  V5-V8 are caller-saved, and
;;;; those calls saved none of them: in (setf (aref v (+ i 1)) (logand (ash x -8) 255))
;;;; the index is held in V5 while the shift compiles, and a bignum X stored the byte
;;;; at the wrong index.  Each function below holds temps across such a call; each is
;;;; run with operands that take the inline arm and with operands that take the call.

(defvar *checks* 0)
(defvar *fails* 0)
(defun chk (name got want)
  (setq *checks* (+ *checks* 1))
  (unless (equalp got want)
    (setq *fails* (+ *fails* 1))
    (format t "~&FAIL ~a~%   got  ~s~%   want ~s~%" name got want)))

(defmacro try (form)
  `(handler-case ,form (error (e) (list :error (princ-to-string e)))))

(defvar *big* (+ (expt 2 70) 4660))     ; bignum on every target
(defvar *edge* (expt 2 60))             ; a 62-bit fixnum whose (ash x 20) is not one

(defun u8 () (make-array 8 :element-type '(unsigned-byte 8) :initial-element 0))
(defun fresh () (make-array 6 :initial-element 0))

;;; The index held: one store, right and left.
(defun put-right (v i x)
  (declare (type (simple-array (unsigned-byte 8) (*)) v))
  (setf (aref v (+ i 1)) (logand (ash x -8) 255)) v)
(defun put-left (v i x)
  (declare (type simple-vector v))
  (setf (aref v (+ i 1)) (ash x 20)) v)

;;; An operand held: the cons (cdr l) while the shift compiles, I under it.
(defun cons-right (l w i x) (svref w (+ i (progn (setf (car (cdr l)) (ash x -8)) 1))))
(defun cons-left (l w i x) (svref w (+ i (progn (setf (car (cdr l)) (ash x 20)) 1))))

;;; Vectors and indices of three stores held, more than V5-V8 hold.
(defmacro deep (form)
  `(progn (setf (aref u (+ i 3)) (setf (aref u (+ i 2)) (setf (aref u (+ i 1)) ,form))) u))
(defun deep-right (u i x) (declare (type simple-vector u)) (deep (ash x -8)))
(defun deep-left (u i x) (declare (type simple-vector u)) (deep (ash x 20)))
(defun deep-let (u i x) (declare (type simple-vector u)) (deep (let ((z (ash x 20))) (ash z -24))))

(dolist (f '(put-right put-left cons-right cons-left deep-right deep-left deep-let)) (compile f))

(defun run-ash ()
  (dolist (x (list 4660 -4660 *edge* (- *edge*) *big* (- *big*)))
    (let ((r (floor x 256)) (l (* x 1048576)))
      (chk (list 'put-right x) (try (put-right (u8) 2 x)) (vector 0 0 0 (mod r 256) 0 0 0 0))
      (chk (list 'put-left x) (try (put-left (fresh) 2 x)) (vector 0 0 0 l 0 0))
      (chk (list 'cons-right x)
           (try (let ((c (list 1 2))) (list (cons-right c (vector 0 10 20 30 40) 2 x) c)))
           (list 30 (list 1 r)))
      (chk (list 'cons-left x)
           (try (let ((c (list 1 2))) (list (cons-left c (vector 0 10 20 30 40) 2 x) c)))
           (list 30 (list 1 l)))
      (chk (list 'deep-right x) (try (deep-right (fresh) 1 x)) (vector 0 0 r r r 0))
      (chk (list 'deep-left x) (try (deep-left (fresh) 1 x)) (vector 0 0 l l l 0))
      (let ((d (floor x 16)))
        (chk (list 'deep-let x) (try (deep-let (fresh) 1 x)) (vector 0 0 d d d 0))))))

(defun main ()
  (run-ash)
  (format t "~&cold-call-temps: ~d checks, ~d failed~%" *checks* *fails*)
  (sb-ext:exit :code (if (zerop *fails*) 0 1)))

(main)
