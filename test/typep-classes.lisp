;;;; test/typep-classes.lisp -- TYPEP of a class's name, yes and no, for every kind of object, as classes come,
;;;; change and go.  What is remembered of a name (*%PROGRAM-CLASS-MEMO*) must follow.
(defvar *bad* 0) (defvar *n* 0)
(defun is (what want got) (incf *n*) (unless (equal got want) (incf *bad*) (format t "FAIL ~a => ~s, not ~s~%" what got want)))
(defun ty (o type) (and (typep o type) t)) (defun ev (x) (eval x))
(defun tys (os type) (mapcar (lambda (o) (ty o type)) os))
(eval-when (:compile-toplevel :load-toplevel :execute) (defparameter *mop* (or (find-package "SB-MOP") (error "no SB-MOP"))))
(defclass tc-a () ()) (defclass tc-b (tc-a) ()) (defclass tc-c () ()) (defstruct tc-st x) (defstruct (tc-st2 (:include tc-st)) y) (define-condition tc-cn (error) ())
(defmacro deffin () `(defclass tc-fin (,(intern "FUNCALLABLE-STANDARD-OBJECT" *mop*)) () (:metaclass ,(intern "FUNCALLABLE-STANDARD-CLASS" *mop*)))) (deffin)
(defgeneric tc-gf (x)) (defmethod tc-gf (x) x)
(defun things () (list (make-instance 'tc-a) (make-instance 'tc-b) (make-instance 'tc-c) (make-instance 'tc-fin) (make-tc-st) (make-tc-st2) (make-condition 'tc-cn) (lambda () 1) #'tc-gf #'car
   (vector 1 2) (make-array '(2 2)) (list 1) "s" 'sym :key nil t 5 (expt 10 40) 1/2 1.5 #c(1 2) #\a (make-hash-table) *standard-output* *package* #p"x" *readtable* (find-class 'tc-a)))
(defvar *t* (things)) (defun yes (type) (let ((k -1)) (loop for y in (tys *t* type) do (incf k) when y collect k)))
(dotimes (i 2)          ; again, remembered
  (is "a" '(0 1) (yes 'tc-a)) (is "b" '(1) (yes 'tc-b)) (is "c" '(2) (yes 'tc-c)) (is "fin" '(3) (yes 'tc-fin)) (is "struct" '(4 5) (yes 'tc-st)) (is "included" '(5) (yes 'tc-st2)) (is "condition" '(6) (yes 'tc-cn))
  (is "standard-object" t (let ((y (yes 'standard-object))) (and (subsetp '(0 1 2 3) y) (null (intersection '(4 5 6 7 10 11 12 13 14 18 23) y))))) (is "function" '(3 7 8 9) (yes 'function)) (is "structure-object" '(4 5) (remove-if (lambda (i) (> i 23)) (yes 'structure-object))) (is "t" (length *t*) (length (yes 't))) (is "nil" nil (yes 'nil))
  (is "funcallable-standard-object" t (and (member 3 (yes (intern "FUNCALLABLE-STANDARD-OBJECT" *mop*))) (not (member 0 (yes (intern "FUNCALLABLE-STANDARD-OBJECT" *mop*)))) t)) (is "class object" '(0 1) (yes (find-class 'tc-a))) (is "or" '(0 1 18) (yes '(or tc-a (integer 0 9)))) (is "not" (- (length *t*) 2) (length (yes '(not tc-a)))))
;; changes: superclasses, an instance's class, a name that becomes a class, or another's, or none
(ev '(defclass tc-c (tc-a) ())) (is "a superclass gained" t (ty (make-instance 'tc-c) 'tc-a)) (is "and by the old instance" t (ty (nth 2 *t*) 'tc-a)) (ev '(defclass tc-c () ())) (is "lost" nil (ty (make-instance 'tc-c) 'tc-a))
(let ((x (make-instance 'tc-c))) (is "before" nil (ty x 'tc-a)) (change-class x 'tc-b) (is "change-class" '(t t nil) (list (ty x 'tc-a) (ty x 'tc-b) (ty x 'tc-c))))
(ev '(defclass tc-late () ())) (is "a class now" '(nil t) (list (ty 5 'tc-late) (ty (make-instance 'tc-late) 'tc-late)))
(ev '(deftype tc-dt () 'integer)) (is "a deftype" '(t nil) (tys '(5 a) 'tc-dt))
(ev '(defclass tc-gone () ())) (let ((x (make-instance 'tc-gone))) (is "there" '(t nil) (list (ty x 'tc-gone) (ty 5 'tc-gone))) (setf (find-class 'tc-gone) nil)
  (ev '(defstruct tc-gone z)) (is "a structure of its name" '(t nil nil) (list (ty (ev '(make-tc-gone)) 'tc-gone) (ty 5 'tc-gone) (ty x 'tc-gone))))
(ev '(defclass tc-gone2 () ())) (is "there" nil (ty 5 'tc-gone2)) (setf (find-class 'tc-gone2) nil) (ev '(deftype tc-gone2 () 'integer)) (is "a deftype of its name" '(t nil) (tys '(5 a) 'tc-gone2))
;; APPLY and FUNCTIONP, which came with this
(defun ls (&rest r) r) (is "apply" '(nil (1) (1 2) (1 2 3) (1 2 3 4) (1 2 3 4 5) (1 2 3 4 5 6 7 8 9 10) nil (1) (1 2)) (list (apply 'ls nil) (apply #'ls '(1)) (apply 'ls 1 '(2)) (apply #'ls 1 2 '(3)) (apply #'ls 1 2 3 '(4)) (apply #'ls 1 2 3 4 '(5)) (apply #'ls 1 2 3 4 5 6 7 '(8 9 10)) (apply #'ls '()) (apply #'ls 1 nil) (apply #'ls 1 2 nil)))
(is "apply through itself" '(1 2 3) (apply #'apply #'ls 1 '(2 (3)))) (is "values" '(1 2) (multiple-value-list (apply #'values 1 '(2)))) (is "the list is not changed" '(3 4) (let ((l (list 3 4))) (apply #'ls 1 2 l) l))
(is "functionp" '(3 7 8 9) (let ((k -1)) (loop for o in *t* do (incf k) when (functionp o) collect k)))
(format t "~d checks, ~d failed~%" *n* *bad*)
(when (/= *n* 48) (error "expected 48 checks, not ~d" *n*))
(if (= 0 *bad*) (format t "TYPEP-CLASSES PASS~%") (error "TYPEP-CLASSES FAIL"))
