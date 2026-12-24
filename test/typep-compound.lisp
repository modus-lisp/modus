;;;; typep-compound.lisp -- COMPOUND TYPES ANSWER FOR EVERY KIND OF OBJECT.
;;;;
;;;;   ./modus --script test/typep-compound.lisp     (sbcl --script answers the same)
;;;;
;;;; A structure, an instance, a condition, a class and a pathname were each a (VECTOR T) and an
;;;; (ARRAY * (*)); a hash table and a stream a (CONS * *); a single-float in range a (DOUBLE-FLOAT
;;;; 0D0 3D0); a general vector with a fill pointer a (VECTOR (UNSIGNED-BYTE 8)).
;;;; Each line: a type, then exactly the objects of *OBJS* that are of it.  Asked of TYPEP with the
;;;; type as data, and again in compiled code with the type a constant.

(defstruct pt x)
(defclass k2 () ())
(define-condition cnd (error) ())
(defvar *objs*
  (list :fix 5 :str "abc" :sym 'foo :nil nil :struct (make-pt :x 1) :inst (make-instance 'k2)
        :dbl 2.5d0 :sgl 2.5 :list '(1 2) :ratio 1/3 :big (expt 10 30) :cplx #c(1 2)
        :ht (make-hash-table) :pkg *package* :lam (let ((n 1)) (lambda () (incf n)))
        :cond (make-condition 'cnd) :class (find-class 'k2) :chr #\a :path #p"a"
        :stream *standard-output* :vec (vector 1 2)
        :u8 (make-array 3 :element-type '(unsigned-byte 8)) :bits (make-array 3 :element-type 'bit)
        :dv (make-array 3 :element-type 'double-float) :2d (make-array '(2 2))
        :fill (make-array 3 :fill-pointer 1)
        :fu8 (make-array 3 :element-type '(unsigned-byte 8) :fill-pointer 1)
        :fstr (make-array 3 :element-type 'character :fill-pointer 1)))

(defvar *bad* 0)
(defun names (pred)
  (loop for (k v) on *objs* by #'cddr when (funcall pred v) collect k))
(defun check (how type got want)
  (unless (equal got want)
    (incf *bad*)
    (format t "  FAIL ~A ~S: also ~S, missing ~S~%" how type (set-difference got want) (set-difference want got))))

(dolist (line
         '(((vector t) :vec :fill)
           ((vector *) :str :vec :u8 :bits :dv :fill :fu8 :fstr)
           ((vector * 3) :str :u8 :bits :dv :fill :fu8 :fstr)
           ((vector t 2) :vec)
           ((array * (*)) :str :vec :u8 :bits :dv :fill :fu8 :fstr)
           ((array t (*)) :vec :fill)
           ((array * 1) :str :vec :u8 :bits :dv :fill :fu8 :fstr)
           ((array * 2) :2d)
           ((array * (2 2)) :2d)
           ((array t) :vec :2d :fill)
           ((simple-array * (*)) :str :vec :u8 :bits :dv)
           ((simple-array t (*)) :vec)
           ((simple-vector 2) :vec)
           ((vector (unsigned-byte 8)) :u8 :fu8)
           ((simple-array (unsigned-byte 8) (3)) :u8)
           ((vector double-float) :dv)
           ((vector character) :str :fstr)
           ((string 3) :str :fstr)
           ((simple-string 3) :str)
           ((cons * *) :list)
           ((cons integer) :list)
           ((cons integer cons) :list)
           ((cons nil))
           ((cons * nil))
           ((float 0 3) :dbl :sgl)
           ((double-float 0d0 3d0) :dbl)
           ((single-float * 3.0) :sgl)
           ((real 0 10) :fix :dbl :sgl :ratio)
           ((and array (not vector)) :2d)
           ((or (vector t) (cons * *)) :list :vec :fill)
           ((and (vector *) (not string)) :vec :u8 :bits :dv :fill :fu8)))
  (let ((type (first line)))
    (check "typep" type (names (lambda (x) (typep x type))) (rest line))
    (check "compiled" type (names (compile nil `(lambda (x) (typep x ',type)))) (rest line))))

(format t "typep-compound: ~A~%" (if (zerop *bad*) "PASS" "FAIL"))
(sb-ext:exit :code (if (zerop *bad*) 0 1))
