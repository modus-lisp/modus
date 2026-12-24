;;;; lazy-lambdas.lisp -- a native tier translates a top-level form's capture-free lambdas at
;;;; their first call (*LAZY-FORMS*, mvm/mvm-eval.lisp): a method is then native itself, the
;;;; same object as before, with its values, arguments and conditions right.  Holds on any
;;;; Modus image; what a tier translated is checked where there is one.
(defvar *bad* 0)
(defmacro check (name form expect)
  `(let ((v (handler-case (multiple-value-list ,form) (error (c) (list :error (type-of c))))))
     (unless (equal v ',expect)
       (setq *bad* (+ *bad* 1))
       (format t "~&FAIL ~a: ~s, not ~s~%" ,name v ',expect))))

(defgeneric area (x &key scale))
(defclass sq () ((s :initarg :s :accessor s)))
(defmethod area ((x sq) &key (scale 1)) (values (* scale (s x) (s x)) :sq))
(defmethod area ((x integer) &key (scale 1)) (* scale x))
(defmethod area :around ((x sq) &key (scale 1)) (declare (ignore scale)) (call-next-method))
(check "method" (area (make-instance 'sq :s 3) :scale 2) (18 :sq))
(check "method again" (area (make-instance 'sq :s 4)) (16 :sq))
(check "second method" (area 7) (7))

;; one form, several lambdas: one called, then the other
(defvar *fs* (list (lambda (x) (* x 2)) (lambda (x &optional (y 5)) (values x y))
                   (lambda () (values)) (lambda (n) (loop for i from 1 to n sum i))))
(defvar *first* (first *fs*))
(check "first" (funcall (first *fs*) 21) (42))
(check "optional" (funcall (second *fs*) 1) (1 5))
(check "no values" (funcall (third *fs*)) ())
(check "loop" (funcall (fourth *fs*) 1000) (500500))
(check "identity" (eq *first* (first *fs*)) (t))
(check "identity kept" (progn (funcall *first* 1) (eq *first* (first *fs*))) (t))
(check "mapcar" (mapcar *first* '(1 2 3)) ((2 4 6)))

;; a lambda that makes closures, over its own variables
(defvar *maker* (list (lambda (n) (let ((k n)) (list (lambda () (incf k)) (lambda () k))))))
(defvar *pair* (funcall (car *maker*) 10))
(check "made closures" (progn (funcall (first *pair*)) (funcall (first *pair*))
                              (funcall (second *pair*))) (12))
;; capturing closures of the form itself, one kept in the other's variable
(defvar *cap* (let* ((n 0) (add (lambda (d) (incf n d)))) (list add (lambda () (funcall add 5) n))))
(check "captured closure" (progn (funcall (first *cap*) 1) (funcall (second *cap*))) (6))

;; recursion through itself, conditions, non-local exit, too many arguments
(defvar *fact* (list nil))
(setf (car *fact*) (lambda (n) (if (< n 2) 1 (* n (funcall (car *fact*) (- n 1))))))
(check "recursion" (funcall (car *fact*) 20) (2432902008176640000))
(defvar *sig* (list (lambda (x) (if x (error "no") :fine))))
(check "signals" (handler-case (funcall (car *sig*) t) (error () :caught)) (:caught))
(check "after" (funcall (car *sig*) nil) (:fine))
(check "throw" (catch 'out (mapc (lambda (x) (when (eql x 2) (throw 'out x))) '(1 2 3))) (2))
(check "arguments" (handler-case (funcall *first* 1 2) (program-error () :program-error))
       (:program-error))
;; called under a collection, many times
(defvar *cons* (list (lambda (n) (let ((l nil)) (dotimes (i n (length l)) (push (list i) l))))))
(check "collection" (let ((s 0)) (dotimes (i 20 s) (incf s (funcall (car *cons*) 20000)))) (400000))

(let ((lazy (find-symbol "*LAZY-FORMS*" "MODUS-INT")))
  (when (and lazy (boundp lazy) (symbol-value lazy))
    (let ((native 0) (none 0) (waiting 0))
      (maphash (lambda (k v) k
                 (when (consp (svref v 3))
                   (cond ((consp (svref v 1)) (incf native))
                         ((svref v 1) (incf none))
                         (t (incf waiting)))))
               (symbol-value lazy))
      (format t "~&forms with lambdas: ~d native, ~d never called, ~d refused~%" native waiting none)
      (unless (and (> native 0) (= none 0)) (incf *bad*)))))
(format t "~&LAZY-LAMBDAS ~a~%" (if (zerop *bad*) "ALL PASS" (format nil "~d FAILED" *bad*)))
(when (> *bad* 0) (sb-ext:exit :code 1 :abort t))
