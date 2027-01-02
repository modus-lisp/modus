;;;; test/pea-mvm.lisp -- a pea's MVM bytecode layer, end to end.
;;;; Run through test/pea-mvm.sh, which runs this file twice in fresh images:
;;;;   *PEA-MODE* :WRITE  makes a small library, loads it while capturing each
;;;;                      file's record, and packs source + bytecode layer;
;;;;   *PEA-MODE* :READ   loads that pea and checks the files came from the
;;;;                      layer (or, for a file the reader would see
;;;;                      differently, from source) and that the code works.
;;;; *PEA-DIR* is the scratch directory both runs share.
;;;; Prints one line per check and ALL PASS or N FAILED last.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(defvar *here* (make-pathname :name nil :type nil :defaults *load-truename*))
(load (merge-pathnames "../lib/pea.lisp" *here*))
(setq *pea-trust* :any)   ; its peas are its own (test/pea-sign.lisp: trust)
(require "asdf")

(defun tmp (rel) (concatenate 'string *pea-dir* rel))

(defvar *files*
  '(("mvmtest.asd" .
     "(defsystem \"mvmtest\" :pathname \"src/\" :serial t :components ((:file \"package\") (:file \"core\") (:file \"uses\") (:file \"cond\") (:file \"num\") (:file \"cond2\")))
")
    ("src/package.lisp" .
     "(defpackage :mvmtest (:use :cl) (:export #:run #:*depth* #:where))
")
    ;; a special, a macro, a struct, &optional, multiple values, a closure
    ("src/core.lisp" .
     "(in-package :mvmtest)
(defvar *depth* 0)
(defmacro with-depth ((n) &body body) `(let ((*depth* (+ *depth* ,n))) ,@body))
(defstruct pt x (y 0))
(defun split (x &optional (y 3)) (floor x y))
(defun counter () (let ((n 0)) (lambda () (incf n))))
;; one list in two constants, which a record cannot say: source; ETYPECASE's own is not such a pair
(defun shares () (list '(0 #1=(1 2)) '#1#))
(defun kind (x) (etypecase x ((or null string) 1) (integer 2)))
;; a closure over a vector of a known type: the type is the compiler's to know, not a constant twice
(defun filled (f) (let ((b (make-array 4 :element-type '(unsigned-byte 8)))) (funcall f (lambda () b))))
")
    ("src/uses.lisp" .
     "(in-package :mvmtest)
(defun run (k)
  (let ((c (counter)) (p (make-pt :x k)))
    (multiple-value-bind (q r) (split k)
      (with-depth (2)
        (list q r *depth* (pt-x p) (pt-y p) (funcall c) (funcall c)
              (reduce #'+ (loop for i below k collect (* i i))))))))
")
    ;; reader conditionals: a record keeps what its read decided, and loads
    ;; where the same tests decide the same -- #+modus does on every modus;
    ;; cond2's feature is pushed by the writer only, so its reader declines it
    ("src/cond2.lisp" .
     "(in-package :mvmtest)
(defun who () #+pea-test-writer :writer #-pea-test-writer :reader)
(defun big () #.(expt 2 40))
")
    ("src/cond.lisp" .
     "(in-package :mvmtest)
(defun where () #+modus :modus #-modus :elsewhere)
")
    ;; the portable shape: float arithmetic (soft or hard), and :u32 halves
    ;; (byte order) -- the same bytecode on every 32-bit image
    ("src/num.lisp" .
     "(in-package :mvmtest)
(defun floats (x)
  (let ((y (* x 1.5d0)) (s (* x 0.5f0)))
    (list (+ y 0.25d0) (/ y 3) (- y 1) (floor y) (sqrt (* y y)) (+ s 0.25f0) (float x 1.0f0))))
(defun word-at (a) (mem-ref a :u32))
(defun bytes-at (a)
  (let ((b0 (mem-ref a :u8)) (b1 (mem-ref (+ a 1) :u8))
        (b2 (mem-ref (+ a 2) :u8)) (b3 (mem-ref (+ a 3) :u8)))
    (if (modus-int::%target-big-endian-p)
        (+ (ash b0 24) (ash b1 16) (ash b2 8) b3)
        (+ (ash b3 24) (ash b2 16) (ash b1 8) b0))))
(defun put-word (a v) (setf (mem-ref a :u32) v))
")))

(defvar *pea* (tmp "mvmtest.pea"))
(defvar *reads* nil "(POSITION . LENGTH) of each read of a pea left in place.")
(defun in-place-p () (and (boundp '*pea-in-place*) (symbol-value '*pea-in-place*)))
(defun body-reads (pea)
  "Those of *READS* inside an entry of packed functions."
  (remove-if-not (lambda (r)
                   (some (lambda (e)
                           (and (search "/.packed/" (car e))
                                (destructuring-bind (read method p len raw) (cdr e)
                                  (declare (ignore read method raw))
                                  (<= p (car r) (+ p len -1)))))
                         (pea-places pea)))
                 *reads*))

(ecase *pea-mode*
  (:write
   (dolist (f *files*)
     (%pea-write-file (tmp (concatenate 'string "lib/" (car f))) (%pea-octets-of-string (cdr f))))
   (push :pea-test-writer *features*)
   (let* ((layer nil)
          (said (with-output-to-string (*standard-output*)
                  (setq layer (pea-mvm-layer (tmp "lib/") '("mvmtest"))))))
     (check "the writer names the function kept as source, and why, and no other"
            (and (search "pea: 1 function kept as source" said)
                 (search "SHARES: shared or circular constant" said)))
     (check "the layer has a record per component file"
            (= 6 (count-if-not (lambda (f) (%pea-prefix-p ".packed/" (car f))) (cdr layer))))
     (check "and its functions packed, by file"
            (assoc ".packed/src/uses.lisp" (cdr layer) :test #'equal))
     (check "the layer is tagged with this image's portable class"
            (equal (getf (car layer) :class) (pea-image-class t)))
     (check "the portable class names neither byte order nor FPU"
            (let ((c (getf (car layer) :class)))
              (and (eq (getf c :shape) :portable)
                   (not (member :big-endian c)) (not (member :soft-float c)))))
     (let ((log (fifth (%pea-int-call "%FASL-DECODE" (cdr (assoc "src/cond2.lisp" (cdr layer) :test #'equal))))))
       (check (format nil "cond2.lisp's record logs its reads (~s)" log)
              (and (= 2 (count '(:feature :pea-test-writer t) log :test #'equal)) ; #+ and #-
                   (member '(:eval (expt 2 40) 1099511627776) log :test #'equal))))
     (check "the layer does not need the writer's *FEATURES*" (not (getf (car layer) :features)))
     ;; FLOOR's helper: called by its package-qualified name, which :NEEDS once left out
     (check "the layer's needs name the runtime functions it calls"
            (member "%FLOOR2" (getf (getf (car layer) :needs) :functions) :test #'equal))
     (pea-pack *pea* (tmp "lib/") :systems '("mvmtest") :layers (list layer))
     (format t "~&  wrote ~a, layer ~a~%" *pea* (getf (car layer) :root))))
  (:read
   ;; *PEA-IN-PLACE*: the pea stays in its file, read through *READS*' reader
   (let ((pea (if (in-place-p)
                  (let ((read (%pea-file-reader
                               (setq *pea* (pea-for-place *pea* (tmp "placed.pea"))))))
                    (pea-open (lambda (p n) (push (cons p n) *reads*) (funcall read p n))
                              :length (length (%pea-read-file *pea*))))
                  (pea-read *pea*))))
     (when (in-place-p)
       (check "laid out to be read in place it is the same pea"
              (equal (pea-id pea) (pea-id (pea-read (tmp "mvmtest.pea"))))))
     (setq *reads* nil)
     (let ((other-class (and (boundp '*expect-layer*) (eql (symbol-value '*expect-layer*) 0))))
       (check (if other-class "another class: no usable layer" "the bytecode layer is usable here")
              (= (if other-class 0 1) (length (pea-usable-layers pea)))))
     (setq *pea-stats* nil)
     (pea-load pea :cache (tmp "cache/"))
    (check "a loaded pea is not kept whole: its files left *PEA-FILES*"
           (zerop (if *pea-files* (hash-table-count *pea-files*) 0)))
     (when (and (in-place-p) (eql (symbol-value '*expect-layer*) 5))
       (let ((lazy (modus-int::%packed-defuns-p)) (loading (body-reads pea)))
         (check (format nil "loading read ~d packed functions" (length loading))
                (if lazy (null loading) loading))
         (setq *reads* nil)
         (funcall (find-symbol "SPLIT" "MVMTEST") 7)
         (funcall (find-symbol "SPLIT" "MVMTEST") 7)
         (check "a function is read at its first call, once"
                (= (if lazy 1 0) (length (body-reads pea))))))
     (let ((run (find-symbol "RUN" "MVMTEST")) (where (find-symbol "WHERE" "MVMTEST")))
       (check "(run 10) => (3 1 2 10 0 1 2 285)"
              (equal (funcall run 10) '(3 1 2 10 0 1 2 285)))
       (check "(where) => :modus" (eq (funcall where) :modus))
       (check "(who) => :reader: a #+ the writer read differently is read here"
              (eq (funcall (find-symbol "WHO" "MVMTEST")) :reader))
       (check "(big) => 2^40" (eql (funcall (find-symbol "BIG" "MVMTEST")) (expt 2 40)))
       (check "*depth* is back to 0" (eql (symbol-value (find-symbol "*DEPTH*" "MVMTEST")) 0))
       (let ((r (funcall (find-symbol "FLOATS" "MVMTEST") 2)))
         (check (format nil "(floats 2) => ~s" r)
                (equal r '(3.25d0 1.0d0 2.0d0 3 3.0d0 1.25f0 2.0f0))))
       ;; a runtime-data word with both halves nonzero, so swapped halves would show
       (let* ((bytes (find-symbol "BYTES-AT" "MVMTEST"))
              (a (loop for a from #x10000000 by 4 repeat 32768
                       for b = (funcall bytes a)
                       when (and (> (ldb (byte 16 16) b) 0) (> (ldb (byte 16 0) b) 0)
                                 (/= (ldb (byte 16 16) b) (ldb (byte 16 0) b)))
                         return a))
              (w (and a (funcall (find-symbol "WORD-AT" "MVMTEST") a))))
         (check (format nil "a :u32 read is its four bytes in this byte order (#x~@[~x~])" w)
                (and a (eql w (funcall bytes a)))))
       (when (boundp '*expect-layer*)
         (check (format nil "~d files from the layer (~s)" (symbol-value '*expect-layer*) *pea-stats*)
                (eql (or (getf *pea-stats* :layer) 0) (symbol-value '*expect-layer*))))))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
