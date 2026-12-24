;;;; type-memo.lisp -- TYPEP AND SUBTYPEP REMEMBER NAMES, AND FORGET WHEN THEY SHOULD.
;;;;
;;;;   ./modus --script test/type-memo.lisp
;;;;
;;;; %FIND-STRUCT-TYPE and SUBTYPEP of two COMMON-LISP names go through a memo.  So: a name asked
;;;; about before it is a structure, then defined, redefined, extended by :INCLUDE; every pair of
;;;; standard type names against the answer worked out afresh; and no growth with the structures.

(defvar *bad* 0)
(defun check (what got want)
  (unless (equal got want) (incf *bad*) (format t "  FAIL ~A: ~S, not ~S~%" what got want)))
(defun ty (x y) (locally (declare (notinline typep)) (and (typep x y) t)))
(defun sub (a b) (multiple-value-list (funcall 'subtypep a b)))

;; asked first, defined after
(check "no such type yet" (handler-case (ty 5 'later) (error () nil)) nil)
(sub 'later 'structure-object)
(eval '(defstruct later a))
(check "defined since" (ty (eval '(make-later)) 'later) t)
(check "a structure now" (sub 'later 'structure-object) '(t t))
(check "5 is none" (ty 5 'later) nil)
(eval '(defstruct (later-child (:include later)) b))
(check "a child" (ty (eval '(make-later-child)) 'later) t)
(check "a child's type" (sub 'later-child 'later) '(t t))
(check "not its parent's" (sub 'later 'later-child) '(nil t))
;; the name turned class, turned deftype
(eval '(deftype thing () 'integer))
(check "a deftype" (list (ty 5 'thing) (ty "a" 'thing) (sub 'thing 'integer)) '(t nil (t t)))
(eval '(deftype thing () 'string))
(check "another deftype" (list (ty 5 'thing) (ty "a" 'thing) (sub 'thing 'integer)) '(nil t (nil t)))

;; every pair of standard names, twice, against the answer without the memo
(let ((names '(array atom base-char base-string bignum bit bit-vector boolean character class compiled-function
               complex condition cons double-float error extended-char file-stream fixnum float function
               generic-function hash-table integer keyword list long-float method number package pathname random-state
               ratio rational readtable real sequence short-float signed-byte simple-array simple-base-string
               simple-bit-vector simple-string simple-vector simple-error single-float standard-char standard-class
               standard-object stream string structure-object symbol t type-error unsigned-byte vector warning))
      (n 0))
  (dolist (a names)
    (dolist (b names)
      (let ((r (modus.runtime::%subtypep-result a b)) (one (sub a b)) (two (sub a b)))
        (incf n)
        (check (list a b) one (list (car r) (cdr r)))
        (check (list a b :again) two one))))
  (check "pairs asked" (> n 3000) t))

;; a worker asks what main has not
(check "a worker" (sb-thread:join-thread (sb-thread:make-thread
                    (lambda () (handler-case (list (sub 'cell-error 'error) (ty 5 'later) (ty 5 'never-heard-of)) (error (c) (princ-to-string c))))))
       '((t t) nil nil))

;; the cost of a no does not grow with the structures
(defclass k1 () ())
(defun cost ()
  (let ((best nil))
    (dotimes (k 5 best)
      (let ((s (get-internal-real-time)))
        (dotimes (i 20000) (ty 5 'k1))
        (let ((d (- (get-internal-real-time) s))) (when (or (null best) (< d best)) (setq best d)))))))
(let ((before (cost)))
  (dotimes (i 400) (eval `(defstruct ,(intern (format nil "ZS~D" i)) a)))
  (let ((after (cost)))
    (check (list "cost with 400 structures more" before after) (< after (* 3 before)) t)))

(format t "type-memo: ~A~%" (if (zerop *bad*) "PASS" "FAIL"))
(sb-ext:exit :code (if (zerop *bad*) 0 1))
