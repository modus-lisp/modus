;;;; test/setf-accessor-hot.lisp -- (SETF (ACCESSOR obj) v) on a runtime DEFCLASS, before and after it is hot.
;;;;
;;;;   ./modus --script test/setf-accessor-hot.lisp
;;;;
;;;; A runtime DEFCLASS :ACCESSOR's legacy SET-NAME (what a compiled SETF calls) was a closure for good: every write
;;;; went through the JIT bridge's &REST + APPLY and %GF-DISPATCH, which found the GF by name.  At its 64th call it is
;;;; now promoted to a native stub (%GF-PROMOTE-SETTER), and %GF-DISPATCH-2G writes the slot for a :SLOT-WRITE plan.
;;;; These are the behaviours that must not change across the promotion: the value returned, subclasses, methods
;;;; added after it, an instance made obsolete by a redefinition, and the argument-count check.  Runs on SBCL too.

(defvar *fails* 0)
(defun check (name got want)
  (if (equal got want)
      (format t "ok    ~a~%" name)
      (progn (incf *fails*) (format t "FAIL  ~a: got ~s want ~s~%" name got want))))

(defclass sah-a () ((m :initform 0 :accessor sah-m) (n :initform nil :accessor sah-n)))
(defclass sah-b (sah-a) ((extra :initform 1)))
(defun sah-set (x v) (setf (sah-m x) v))
(defun sah-bump (x) (incf (sah-m x)))
(defun sah-set-n (x v) (setf (sah-n x) v))
(defvar *sah-log* nil)

(let ((a (make-instance 'sah-a)) (b (make-instance 'sah-b)) (rets nil))
  (dotimes (i 200)
    (push (sah-set a i) rets)
    (sah-set b (- i))
    (sah-bump a))
  (check "SETF returns the new value, cold and hot" (subseq rets 0 3) '(199 198 197))
  (check "the slot holds the last write" (sah-m a) 200)
  (check "a subclass instance, same writer" (sah-m b) -199)
  (check "another slot of the class" (progn (dotimes (i 100) (sah-set-n a i)) (sah-n a)) 99)
  (check "the other instance's slot untouched" (sah-n b) nil)
  ;; a method added once the writer is hot
  (defmethod (setf sah-m) :after (v (x sah-b)) (push v *sah-log*))
  (sah-set b 7)
  (sah-set a 8)
  (check "an :AFTER method added after the promotion runs" *sah-log* '(7))
  (check "and the writes still land" (list (sah-m a) (sah-m b)) '(8 7))
  ;; the class redefined with a slot added: A is obsolete, and the write updates it first
  (defclass sah-a () ((z :initform :z :accessor sah-z) (m :initform 0 :accessor sah-m) (n :initform nil :accessor sah-n)))
  (sah-set a 9)
  (check "a write to an obsolete instance" (list (sah-m a) (sah-z a)) '(9 :z))
  (dotimes (i 100) (sah-set a i))
  (check "hot again after the redefinition" (sah-m a) 99))

(check "too many arguments to the writer is an error"
       (handler-case (progn (funcall #'(setf sah-m) 1 (make-instance 'sah-a) 3) :no-error)
         (error () :error))
       :error)

(format t "~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
