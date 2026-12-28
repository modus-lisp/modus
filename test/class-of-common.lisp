;;;; test/class-of-common.lisp -- CLASS-OF and TYPE-OF of the commonest objects.
;;;; CLASS-OF answers them without TYPE-OF; TYPE-OF of a symbol or a character does not search the
;;;; registered generic functions.  What each answers is held against CLHS (SBCL runs this too), and
;;;; on modus against the general path.
;;;;   modus --non-interactive --load test/class-of-common.lisp   => CLASS-OF-COMMON PASS
(defvar *bad* 0) (defvar *n* 0)
(defmacro check (what form) `(progn (incf *n*) (unless (ignore-errors ,form) (incf *bad*) (format t "FAIL ~a~%" ,what))))
(defclass pt () ((x :initform 1))) (defstruct st a) (define-condition cnd (error) ())
(defgeneric gg (x)) (defmethod gg ((x pt)) :pt) (defmethod gg ((x symbol)) :symbol) (defmethod gg ((x integer)) :integer)
(defmethod gg ((x cons)) :cons) (defmethod gg ((x character)) :character) (defmethod gg ((x null)) :null) (defmethod gg ((x t)) :other)
(defvar *closure* (let ((z 1)) (lambda () z)))
(defvar *all*
  (list nil t 'foo :key (make-symbol "U") (intern "") 0 1 -1 12 most-positive-fixnum most-negative-fixnum (1+ most-positive-fixnum) (expt 3 90) (- (expt 3 90)) 1/3 1.5f0 1.5d0 0.0 #c(1 2)
        #\a #\Space #\Newline (code-char 233) (list 1) (cons 1 2) '(quote x) (list 7770007 nil nil) "abc" "" (make-string 3) (make-array 3 :element-type 'character :fill-pointer 1) (vector 1 2) (vector) (make-array '(2 2)) #*101
        (make-array 4 :element-type '(unsigned-byte 8)) (make-hash-table) *package* *readtable* *random-state* #p"/tmp/x" *standard-output* (make-string-output-stream) #'car #'gg *closure*
        (make-instance 'pt) (make-st) (make-condition 'cnd) (find-class 'pt) (find-class 'integer)  (find-class 'st)
        (first (compute-applicable-methods #'gg (list 1)))))
;; what CLHS 4.3.7 calls them
(loop for (x c) in `((nil null) (t symbol) (foo symbol) (:key symbol) (,(make-symbol "V") symbol) (#\a character) ((1) cons) ((1 . 2) cons))
      do (check (list 'class-of x) (eq (class-of x) (find-class c))))
(loop for (x c) in `(("s" string) (,(make-array 2 :element-type 'character :fill-pointer 1) string) (1d0 double-float) (1f0 single-float) (,(make-hash-table) hash-table))
      do (check (list 'class-of x) (subtypep (class-of x) c)))
(dolist (x (list 0 1 -7 12 (expt 3 90) (- (expt 3 90)))) (check (list 'class-of x) (subtypep (class-of x) 'integer)))
;; an object is of its class and of its type; no symbol or character is a generic function
(dolist (x *all*)
  (check (list 'typep-class x) (typep x (class-of x)))
  (check (list 'typep-type x) (typep x (type-of x)))
  (check (list 'same-class x) (eq (class-of x) (class-of x)))
  (check (list 'generic x) (eq (typep x 'generic-function) (equal (princ-to-string x) (princ-to-string #'gg)))))
#+modus
(dolist (x *all*)
  (let ((c (modus-int::%class-of-common-name x)))
    (check (list 'as-the-general-path x c)
           (or (null c) (and (eq c (modus-int::%class-of-builtin-name x)) (eq (class-of x) (find-class c)))))))
#+modus (check 'method-record (not (eq (class-of (first (compute-applicable-methods #'gg (list 1)))) (find-class 'cons))))
;; dispatch still agrees with the classes
(check 'dispatch (equal (mapcar #'gg (list (make-instance 'pt) 'a 3 (list 1) #\a nil "s" 1.5)) '(:pt :symbol :integer :cons :character :null :other :other)))
(check 'arity (handler-case (progn (funcall 'class-of 1 2) nil) (program-error () t)))
(format t "~d checks, ~d failed~%" *n* *bad*)
(if (zerop *bad*) (format t "CLASS-OF-COMMON PASS~%") (error "CLASS-OF-COMMON: ~d failed" *bad*))
