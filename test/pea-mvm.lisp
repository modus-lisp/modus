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
(require "asdf")

(defun tmp (rel) (concatenate 'string *pea-dir* rel))

(defvar *files*
  '(("mvmtest.asd" .
     "(defsystem \"mvmtest\" :pathname \"src/\" :serial t :components ((:file \"package\") (:file \"core\") (:file \"uses\") (:file \"cond\")))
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
    ;; read-time dependent: loads from its record only where *FEATURES* match
    ("src/cond.lisp" .
     "(in-package :mvmtest)
(defun where () #+modus :modus #-modus :elsewhere)
")))

(defvar *pea* (tmp "mvmtest.pea"))

(ecase *pea-mode*
  (:write
   (dolist (f *files*)
     (%pea-write-file (tmp (concatenate 'string "lib/" (car f))) (%pea-octets-of-string (cdr f))))
   (let ((layer (pea-mvm-layer (tmp "lib/") '("mvmtest"))))
     (check "the layer has a record per component file" (= 4 (length (cdr layer))))
     (check "the layer is tagged with this image's class"
            (equal (getf (car layer) :class) (pea-image-class)))
     (check "cond.lisp marks the layer read-time dependent" (getf (car layer) :features))
     (pea-pack *pea* (tmp "lib/") :systems '("mvmtest") :layers (list layer))
     (format t "~&  wrote ~a, layer ~a~%" *pea* (getf (car layer) :root))))
  (:read
   (let ((pea (pea-read *pea*)))
     (let ((other-class (and (boundp '*expect-layer*) (eql (symbol-value '*expect-layer*) 0))))
       (check (if other-class "another class: no usable layer" "the bytecode layer is usable here")
              (= (if other-class 0 1) (length (pea-usable-layers pea)))))
     (setq *pea-stats* nil)
     (pea-load pea :cache (tmp "cache/"))
     (let ((run (find-symbol "RUN" "MVMTEST")) (where (find-symbol "WHERE" "MVMTEST")))
       (check "(run 10) => (3 1 2 10 0 1 2 285)"
              (equal (funcall run 10) '(3 1 2 10 0 1 2 285)))
       (check "(where) => :modus" (eq (funcall where) :modus))
       (check "*depth* is back to 0" (eql (symbol-value (find-symbol "*DEPTH*" "MVMTEST")) 0))
       (when (boundp '*expect-layer*)
         (check (format nil "~d files from the layer (~s)" (symbol-value '*expect-layer*) *pea-stats*)
                (eql (or (getf *pea-stats* :layer) 0) (symbol-value '*expect-layer*))))))))

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
