;;;; test/generic-function-identity.lisp -- a generic function is ONE object: #'NAME, SYMBOL-FUNCTION,
;;;; FDEFINITION, ENSURE-GENERIC-FUNCTION, DEFGENERIC's value and METHOD-GENERIC-FUNCTION give the
;;;; same one, before and after it is defined again.
(defvar *checks* 0) (defvar *fail* 0)
(defmacro chk (name form want)
  `(let ((got (handler-case ,form (error (e) (list :error (princ-to-string e))))))
     (incf *checks*)
     (unless (equal got ,want) (incf *fail*) (format t "FAIL ~s: got ~s want ~s~%" ,name got ,want))))
(defun ev (form) (funcall (compile nil (list 'lambda nil form))))
(defun same (name)
  (let ((f (symbol-function name)))
    (list (eq f (fdefinition name)) (eq f (ev `(function ,name))) (eq f (ensure-generic-function name))
          (typep f 'generic-function) (functionp f))))
(defparameter *yes* '(t t t t t))

(defparameter *value* (eval '(defgeneric ga (x))))
(defparameter *a* (symbol-function 'ga)) (defparameter *af* (fdefinition 'ga))
(chk :defgeneric-value (eq *value* *a*) t)
(chk :same (same 'ga) *yes*)
(eval '(defmethod ga ((x integer)) :int))
(eval '(defmethod ga ((x symbol)) :sym))
(chk :after-methods (list (eq *a* (symbol-function 'ga)) (eq *af* (fdefinition 'ga))) '(t t))
(chk :again-value (eq *a* (eval '(defgeneric ga (x)))) t)
(chk :again (list (eq *a* (symbol-function 'ga)) (eq *af* (fdefinition 'ga)) (eq *a* (ev '(function ga)))) '(t t t))
(chk :again-calls (list (funcall *a* 1) (funcall *af* 'a) (ga 1) (ev '(ga 'a))) '(:int :sym :int :sym))
(chk :hash (let ((h (make-hash-table))) (setf (gethash (symbol-function 'ga) h) 1) (gethash (fdefinition 'ga) h)) 1)
(chk :operators
     (mapcar (lambda (g) (list (typep (find-method g nil (list (find-class 'integer))) 'method)
                               (length (compute-applicable-methods g '(1))) (funcall g 1) (apply g '(a))))
             (list (symbol-function 'ga) (fdefinition 'ga) (ensure-generic-function 'ga)))
     '((t 1 :int :sym) (t 1 :int :sym) (t 1 :int :sym)))
(chk :remove-and-add
     (let* ((g (fdefinition 'ga)) (m (find-method g nil (list (find-class 'symbol)))))
       (list (eq (remove-method g m) g) (length (compute-applicable-methods g '(a)))
             (eq (add-method g m) g) (funcall g 'a)))
     '(t 0 t :sym))

;; made by DEFMETHOD
(eval '(defmethod gb ((x integer) y) (list :int y)))
(let ((f (symbol-function 'gb)))
  (eval '(defmethod gb ((x symbol) y) (list :sym y)))
  (chk :implicit (list (eq f (symbol-function 'gb)) (same 'gb) (funcall f 'a 2)) (list t *yes* '(:sym 2))))

;; no methods yet, other lambda list: the names agree, and the new list is what is called
(eval '(defgeneric gc1 (x)))
(eval '(defgeneric gc1 (x y)))
(eval '(defmethod gc1 (x y) (list x y)))
(chk :other-list (list (same 'gc1) (funcall (fdefinition 'gc1) 1 2) (ev '(gc1 3 4))) (list *yes* '(1 2) '(3 4)))

;; accessors: a second class, then calls enough for modus to compile the dispatcher
(eval '(defclass p1 () ((x :accessor p-x :reader r-x :initform 1))))
(let ((f (symbol-function 'p-x)) (w (fdefinition '(setf p-x))))
  (chk :accessor (list (same 'p-x) (same 'r-x)) (list *yes* *yes*))
  (eval '(defclass p2 () ((x :accessor p-x :initform 2))))
  (chk :second-class (list (eq f (symbol-function 'p-x)) (eq w (fdefinition '(setf p-x)))) '(t t))
  (let ((a (make-instance 'p1)) (b (make-instance 'p2)) (n 0))
    (dotimes (i 200) (incf n (+ (funcall f a) (funcall f b))))
    (chk :calls n 600)
    (chk :after-calls (list (eq f (symbol-function 'p-x)) (same 'p-x)) (list t *yes*))
    (dotimes (i 200) (funcall w i a) (setf (slot-value b 'x) (funcall 'p-x a)))
    (chk :writes (list (funcall f a) (funcall f b)) '(199 199))
    (chk :too-many (handler-case (progn (funcall f a b) :none) (error () :error)) :error)
    (chk :too-few (handler-case (progn (funcall f) :none) (error () :error)) :error)))

;; a name given another function is that function, and one unbound is unbound
(eval '(defgeneric gd (x) (:method (x) (list :old x))))
(let ((f (fdefinition 'gd)))
  (fmakunbound 'gd)
  (chk :unbound (list (fboundp 'gd) (funcall f 1)) '(nil (:old 1))))
(setf (fdefinition 'ge) (fdefinition 'ga))
(chk :copied (list (eq (fdefinition 'ge) (fdefinition 'ga)) (eq (symbol-function 'ge) (symbol-function 'ga)) (funcall 'ge 1)) '(t t :int))
(format t "~d checks, ~d failed~%" *checks* *fail*)
(if (eql *fail* 0) (format t "GENERIC-FUNCTION-IDENTITY PASS~%") (error "generic-function-identity: ~d failed" *fail*))
