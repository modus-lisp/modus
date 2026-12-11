;;;; test/u64-vector.lisp -- packed (unsigned-byte 64) vectors (subtag #x14).
;;;;
;;;;   ./modus --script test/u64-vector.lisp        (prints U64-VECTOR PASS n / FAIL n)
;;;;   test/run-u64-vector.sh [MODUS]               (also runs it under SBCL and diffs)
;;;;
;;;; (simple-array (unsigned-byte 64) (*)) is a vector of raw 8-byte words with no pointers
;;;; in it: AREF yields a fixnum below 2^62 and a bignum above, (SETF AREF) takes any
;;;; integer in [0, 2^64) and refuses anything else, and every collector copies the payload
;;;; as leaf data.  Every "=> " line is a question CL answers the same way in SBCL; the
;;;; runner diffs them.  Lines starting "#M" are modus's own checks.  (SBCL also has
;;;; (UNSIGNED-BYTE 62) and (SIGNED-BYTE 64) arrays, which modus does not, so upgrading is
;;;; asked only of types both answer alike.)

(setq *print-pretty* nil)
(defvar *pass* 0)
(defvar *fail* 0)

(defun err-kind (e)
  (cond ((typep e 'type-error) :type-error) (t :error)))

(defmacro show (name form)
  `(format t "~a => ~s~%" ,name
           (handler-case ,form (error (e) (list :error (err-kind e))))))

(defmacro check (name form expected)
  "A modus-only check: the line carries #M so the SBCL diff ignores it."
  `(let ((got (handler-case ,form (error (e) (list :error (err-kind e))))))
     (if (equalp got ,expected)
         (incf *pass*)
         (progn (incf *fail*)
                (format t "#M FAIL ~a~%#M   expected ~s~%#M   got      ~s~%" ,name ,expected got)))))

(defconstant +max+ 18446744073709551615)
(defun mk (n &rest args) (apply #'make-array n :element-type '(unsigned-byte 64) args))
(defvar *edges* (list 0 1 (1- (expt 2 31)) (expt 2 32) (1- (expt 2 61)) (expt 2 61)
                      (1- (expt 2 62)) (expt 2 62) (1- (expt 2 63)) (expt 2 63) +max+))

;;; ---- types and upgrading ----------------------------------------------------------
(show "uaet ub64" (upgraded-array-element-type '(unsigned-byte 64)))
(show "uaet (mod 2^64)" (upgraded-array-element-type '(mod 18446744073709551616)))
(show "uaet (integer 2^63 max)" (upgraded-array-element-type '(integer 9223372036854775808 18446744073709551615)))
(show "uaet (integer 0 2^64)" (upgraded-array-element-type '(integer 0 18446744073709551616)))
(show "uaet ub65" (upgraded-array-element-type '(unsigned-byte 65)))
(show "uaet ub8" (upgraded-array-element-type '(unsigned-byte 8)))
(show "uaet ub32" (upgraded-array-element-type '(unsigned-byte 32)))
(let ((v (mk 4)))
  (show "array-element-type" (array-element-type v))
  (show "type-of" (type-of v))
  (show "typep simple-array ub64" (typep v '(simple-array (unsigned-byte 64) (*))))
  (show "typep vector ub64" (typep v '(vector (unsigned-byte 64))))
  (show "typep (array (mod 2^64))" (typep v '(array (mod 18446744073709551616))))
  (show "typep simple-vector" (typep v 'simple-vector))
  (show "typep (vector t)" (typep v '(vector t)))
  (show "typep (vector (ub 8))" (typep v '(vector (unsigned-byte 8))))
  (show "simple-vector-p" (simple-vector-p v))
  (show "vectorp" (vectorp v))
  (show "arrayp" (arrayp v))
  (show "svref refused" (svref v 0))
  (show "zero-initialised" v)
  (show "subtypep ub64 vec / vec t"
        (multiple-value-list (subtypep '(simple-array (unsigned-byte 64) (*)) '(simple-array t (*)))))
  (show "subtypep ub64 vec / mod vec"
        (multiple-value-list (subtypep '(simple-array (unsigned-byte 64) (*))
                                       '(simple-array (mod 18446744073709551616) (*))))))

;;; ---- values: every edge round-trips, through both the generic and declared paths ------
(let ((v (mk (length *edges*))))
  (loop for x in *edges* for i from 0 do (setf (aref v i) x))
  (show "edges stored" v)
  (show "edges read back" (loop for x in *edges* for i from 0 always (= x (aref v i))))
  (show "fixnum below 2^62" (loop for i below (length *edges*) collect (typep (aref v i) 'fixnum)))
  (show "elt" (elt v 9))
  (show "row-major-aref" (row-major-aref v 10))
  (show "store -1" (setf (aref v 0) -1))
  (show "store 2^64" (setf (aref v 0) (expt 2 64)))
  (show "store 1.0" (setf (aref v 0) 1.0))
  (show "store :x" (setf (aref v 0) :x))
  (show "store -2^70" (setf (aref v 0) (- (expt 2 70))))
  (show "untouched after refusals" (aref v 0))
  (show "out of bounds read" (aref v 11))
  (show "out of bounds write" (setf (aref v 11) 1)))

(defun dref (v i) (declare (type (simple-array (unsigned-byte 64) (*)) v)) (aref v i))
(defun dset (v i x) (declare (type (simple-array (unsigned-byte 64) (*)) v)) (setf (aref v i) x))
(defun dxor (v)
  (declare (type (simple-array (unsigned-byte 64) (*)) v))
  (let ((s 0)) (dotimes (i (length v) s) (setf s (logxor s (aref v i))))))
(defun dmix (v)
  "A RandomX-ish mix: add, xor, rotate, all mod 2^64, in place."
  (declare (type (simple-array (unsigned-byte 64) (*)) v))
  (dotimes (r 50 v)
    (dotimes (i (length v))
      (let* ((a (aref v i)) (b (aref v (mod (+ i 1) (length v))))
             (s (ldb (byte 64 0) (+ a (* b 31))))
             (rot (logior (ldb (byte 64 0) (ash s 13)) (ash s -51))))
        (setf (aref v i) (logxor rot (ldb (byte 64 0) (* a 6364136223846793005))))))))
(let ((v (mk (length *edges*))))
  (loop for x in *edges* for i from 0 do (dset v i x))
  (show "declared stored" (loop for i below (length *edges*) collect (dref v i)))
  (show "declared xor" (dxor v))
  (show "declared mix" (dxor (dmix (copy-seq v))))
  (show "declared store -1" (dset v 0 -1))
  (show "declared store 2^64" (dset v 0 (expt 2 64)))
  (show "declared out of bounds" (dref v 11)))
(defun dset0 (v i x)
  (declare (type (simple-array (unsigned-byte 64) (*)) v) (optimize (safety 0)))
  (setf (aref v i) x))
(let ((v (mk 2))) (dset0 v 1 +max+) (show "declared (safety 0)" v))

;;; ---- construction and sequence functions --------------------------------------------
(show ":initial-element 2^63" (mk 3 :initial-element (expt 2 63)))
(show ":initial-element 0" (mk 3 :initial-element 0))
(show ":initial-element -1" (mk 3 :initial-element -1))
(show ":initial-contents" (mk 4 :initial-contents (list 1 (expt 2 62) (expt 2 63) +max+)))
(show ":initial-contents bad" (mk 2 :initial-contents (list 1 -1)))
(show "make-sequence" (make-sequence '(vector (unsigned-byte 64)) 3 :initial-element +max+))
(show "make-sequence type" (type-of (make-sequence '(vector (unsigned-byte 64)) 3)))
(let ((v (mk 5 :initial-contents (list 1 2 (expt 2 63) 4 +max+))))
  (show "copy-seq" (copy-seq v))
  (show "copy-seq type" (type-of (copy-seq v)))
  (show "subseq" (subseq v 1 4))
  (show "subseq type" (type-of (subseq v 1 4)))
  (show "reverse" (reverse v))
  (show "reverse type" (type-of (reverse v)))
  (show "nreverse" (nreverse (copy-seq v)))
  (show "remove" (remove 2 v))
  (show "remove type" (type-of (remove 2 v)))
  (show "position" (position (expt 2 63) v))
  (show "find" (find +max+ v))
  (show "count" (count-if #'evenp v))
  (show "reduce" (reduce #'+ v))
  (show "sort" (sort (copy-seq v) #'>))
  (show "fill" (fill (mk 5) #xFEDCBA9876543210))
  (show "fill range" (fill (mk 5) +max+ :start 1 :end 3))
  (show "fill bad" (fill (mk 2) -3))
  (show "replace" (replace (mk 7 :initial-element 7) v :start1 1))
  (show "replace overlap fwd" (let ((w (copy-seq v))) (replace w w :start1 1)))
  (show "replace overlap back" (let ((w (copy-seq v))) (replace w w :start2 1)))
  (show "replace from list" (replace (mk 3) (list +max+ 5)))
  (show "replace into t vector" (replace (make-array 3) v))
  (show "coerce list" (coerce (list 1 2 +max+) '(vector (unsigned-byte 64))))
  (show "coerce same" (eq v (coerce v '(simple-array (unsigned-byte 64) (*)))))
  (show "coerce bad" (coerce (list 1 -2) '(vector (unsigned-byte 64))))
  (show "coerce to list" (coerce v 'list))
  (show "concatenate" (concatenate '(vector (unsigned-byte 64)) v (list 9)))
  (show "concatenate type" (type-of (concatenate '(vector (unsigned-byte 64)) v (list 9))))
  (show "map" (map '(vector (unsigned-byte 64)) (lambda (x) (ldb (byte 64 0) (* x 3))) v))
  (show "map type" (type-of (map '(vector (unsigned-byte 64)) #'identity v)))
  (show "map-into" (map-into (mk 5) #'1- v))
  (show "equalp" (equalp v (copy-seq v)))
  (show "equalp t vector" (equalp v (coerce v 'simple-vector)))
  (show "equal" (equal v (copy-seq v)))
  (show "length" (length v))
  (show "every" (every #'integerp v))
  (show "search" (search (subseq v 2 4) v))
  (show "mismatch" (mismatch v (mk 5 :initial-contents (list 1 2 0 4 +max+)))))

;;; ---- printing and reading ------------------------------------------------------------
(show "prin1-to-string" (prin1-to-string (mk 2 :initial-contents (list 3 +max+))))
(show "read back as T vector" (type-of (read-from-string "#(1 18446744073709551615)")))

;;; ---- shapes: adjustable, fill pointer, displaced, 2-D --------------------------------
(let ((a (mk 2 :adjustable t :fill-pointer 0)))
  (vector-push-extend (expt 2 63) a)
  (vector-push-extend 1 a)
  (vector-push-extend +max+ a)
  (show "vector-push-extend" a)
  (show "adjustable element type" (array-element-type a))
  (show "adjustable typep" (typep a '(vector (unsigned-byte 64))))
  (show "adjust-array" (adjust-array a 5 :fill-pointer 5 :initial-element 7))
  (show "vector-push-extend bad" (vector-push-extend -1 a)))
(let* ((base (mk 6 :initial-contents (list 0 1 2 (expt 2 63) 4 +max+)))
       (d (make-array 3 :element-type '(unsigned-byte 64) :displaced-to base :displaced-index-offset 2)))
  (show "displaced" d)
  (setf (aref d 2) 99)
  (show "displaced write through" base))
(let ((m (make-array '(3 2) :element-type '(unsigned-byte 64))))
  (setf (aref m 2 1) +max+ (aref m 0 0) (expt 2 62))
  (show "2-D" m)
  (show "2-D element type" (array-element-type m))
  (show "2-D row-major" (row-major-aref m 5))
  (show "2-D bad store" (setf (aref m 1 1) -1)))
(defun d2 (m) (declare (type (simple-array (unsigned-byte 64) (3 2)) m)) (aref m 2 1))
(let ((m (make-array '(3 2) :element-type '(unsigned-byte 64) :initial-element (expt 2 63))))
  (show "declared 2-D" (d2 m)))

;;; ---- modus: representation, the collector, threads -----------------------------------
#+modus
(progn
  (defun packed-p (v) (eql (modus-int::obj-subtag v) #x14))
  (check "packed" (packed-p (mk 3)) t)
  (check "(unsigned-byte 40) packs too" (packed-p (make-array 3 :element-type '(unsigned-byte 40))) t)
  (check "(unsigned-byte 32) does not" (packed-p (make-array 3 :element-type '(unsigned-byte 32))) nil)
  (check "(signed-byte 64) does not" (packed-p (make-array 3 :element-type '(signed-byte 64))) nil)
  (check "fixnum does not" (packed-p (make-array 3 :element-type 'fixnum)) nil)
  (check "subseq is packed" (packed-p (subseq (mk 5) 1 3)) t)
  (check "copy-seq is packed" (packed-p (copy-seq (mk 5))) t)
  (check "reverse is packed" (packed-p (reverse (mk 5))) t)
  (check "make-sequence is packed" (packed-p (make-sequence '(vector (unsigned-byte 64)) 3)) t)
  (check "coerce is packed" (packed-p (coerce '(1 2) '(vector (unsigned-byte 64)))) t)
  (check "map is packed" (packed-p (map '(vector (unsigned-byte 64)) #'identity '(1))) t)
  (check "a 2-D store is packed" (packed-p (modus-int::%mda-data (make-array '(2 2) :element-type '(unsigned-byte 64)))) t)
  (check "an adjustable store is packed" (packed-p (modus-int::%mda-data (mk 4 :adjustable t))) t)
  (check "8 bytes a lane" (modus-int::%prim-array-length (mk 1000)) 1000)
  (check "make-static-vector (unsigned-byte 64)"
         (let ((v (modus:make-static-vector 4 :element-type '(unsigned-byte 64))))
           (setf (aref v 3) +max+)
           (prog1 (list (packed-p v) (aref v 3) (aref v 0)) (modus:free-static-vector v)))
         (list t +max+ 0)))

#+modus
(progn
  (defun gc-count () (modus-int::%gc-epoch))
  (defun pointerish-pattern (n k)
    "Lanes that look like tagged pointers into the live heap -- a collector that scanned
     them would move or corrupt them."
    (let ((v (mk n))
          (base (logand (modus-int::%val->word (cons k k)) -16)))
      (dotimes (i n v)
        (setf (aref v i) (+ base (* 16 (mod (* i 7) 4096)) (if (evenp i) 1 9))))))
  (let* ((vs (loop for k below 40 collect (pointerish-pattern (+ 50 k) k)))
         (want (mapcar (lambda (v) (coerce v 'list)) vs))
         (c0 (gc-count)))
    (dotimes (round 6)
      (dotimes (j 20000) (make-list 8))
      (modus-int::%gc-collect-here)
      (dotimes (j 1000) (mk 16)))
    (check "collections happened" (> (gc-count) c0) t)
    (check "40 packed vectors intact across collections"
           (equal (mapcar (lambda (v) (coerce v 'list)) vs) want) t)
    (check "still packed after moving" (every #'packed-p vs) t)))

;;; A worker stores words it computed (bignums among them) into a main-made vector: the
;;; element is raw bits, not a pointer to the worker's own bignum.
#+modus
(let* ((n 1000)
       (v (mk n))
       (th (sb-thread:make-thread
            (lambda ()
              (dotimes (i n) (setf (aref v i) (ldb (byte 64 0) (* (1+ i) 11400714819323198485))))
              :done))))
  (check "worker finished" (sb-thread:join-thread th) :done)
  (check "worker's words read back exact"
         (let ((ok t))
           (dotimes (i n ok)
             (unless (= (aref v i) (ldb (byte 64 0) (* (1+ i) 11400714819323198485))) (setq ok nil))))
         t))

;;; Result types spelled through a DEFTYPE come back packed from every sequence
;;; constructor, as from COERCE (they were SIMPLE-VECTORs, read as bytes under safety 0).
(deftype dt-octets () '(simple-array (unsigned-byte 8) (*)))
(deftype dt-words () '(simple-array (unsigned-byte 64) (*)))
(deftype dt-doubles () '(simple-array double-float (*)))
(dolist (r (list (concatenate 'dt-octets #(1) #(2)) (map 'dt-octets #'identity #(1 2))
                 (merge 'dt-octets (list 1) (list 2) #'<) (make-sequence 'dt-octets 2)
                 (merge '(simple-array (unsigned-byte 8) (*)) (list 1) (list 2) #'<)
                 (concatenate 'dt-doubles #(1d0)) (map 'dt-words #'identity #(1))
                 (make-sequence 'dt-words 1) (merge 'dt-words (list 5) (list 4) #'<)))
  (format t "=> deftype result ~s ~s~%" (type-of r) (coerce r 'list)))

;;; a worker's static vector: the mapping list is shared, so its entry is consed
;;; in the shared heap (the guard refused the push), and freeing works there too
#+modus
(check "worker static vector made and freed"
       (sb-thread:join-thread
        (sb-thread:make-thread
         (lambda ()
           (let ((v (modus:make-static-vector 4 :element-type '(unsigned-byte 64))))
             (setf (aref v 3) (ldb (byte 64 0) -1))
             (list (aref v 3) (modus:free-static-vector v))))))
       (list (ldb (byte 64 0) -1) t))

#+modus (format t "#M U64-VECTOR ~a ~d / FAIL ~d~%" (if (zerop *fail*) "PASS" "FAIL") *pass* *fail*)
#+modus (modus-int::sys-exit (if (zerop *fail*) 0 1))
