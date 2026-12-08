;;;; A special parameter before an &OPTIONAL one: the optional still gets what was passed.
;;;; Binding the special used to run before the function read how many arguments it had,
;;;; and when the special had no global value yet that binding overwrote the count.

(defvar *fails* 0)
(defun check (name ok)
  (format t "~&  ~:[FAIL~;ok  ~]  ~a~%" ok name)
  (unless ok (incf *fails*))
  (finish-output))

(declaim (special spo-unbound))
(defvar spo-bound 0)

(defmacro same (name want lambda &rest args)
  `(let ((got (handler-case (funcall (compile nil ',lambda) ,@args)
                (error (c) (list :error (princ-to-string c))))))
     (check ,name (equal got ',want))
     (unless (equal got ',want) (format t "~&        want ~s~%        got  ~s~%" ',want got))))

(same "proclaimed special, unbound, first; optional passed"
      (:a :b 2) (lambda (spo-unbound b &optional (c 1)) (list spo-unbound b c)) :a :b 2)
(same "proclaimed special, unbound, first; optional not passed"
      (:a :b 1) (lambda (spo-unbound b &optional (c 1)) (list spo-unbound b c)) :a :b)
(same "proclaimed special, bound"
      (:a :b 2) (lambda (spo-bound b &optional (c 1)) (list spo-bound b c)) :a :b 2)
(same "declared special"
      (:a :b 2) (lambda (q b &optional (c 1)) (declare (special q)) (list q b c)) :a :b 2)
(same "special optional itself"
      (:a :b 2) (lambda (a b &optional (spo-unbound 1)) (list a b spo-unbound)) :a :b 2)
(same "the default sees the special's new binding"
      (:a :a) (lambda (spo-unbound &optional (c (symbol-value 'spo-unbound))) (list spo-unbound c)) :a)
(same "supplied-p"
      (:a :b 2 t) (lambda (spo-unbound b &optional (c 1 cp)) (list spo-unbound b c cp)) :a :b 2)
(same "&optional and &key"
      (:a 2 3) (lambda (spo-unbound &optional (c 1) &key (k 0)) (list spo-unbound c k)) :a 2 :k 3)
(same "&optional and &rest"
      (:a 2 (3 4)) (lambda (spo-unbound &optional (c 1) &rest r) (list spo-unbound c r)) :a 2 3 4)
(check "the special is bound dynamically for the body"
       (eq (funcall (compile nil '(lambda (spo-unbound b &optional (c 1))
                                   (declare (ignore b c))
                                   (funcall (compile nil '(lambda () (symbol-value 'spo-unbound))))))
                    :dyn :b 2)
           :dyn))
(same "a parameter a closure assigns, before an optional"
      (2 2 7) (lambda (a b &optional (c 1))
                (let ((f (lambda () (setq a (1+ a)))))
                  (funcall f)
                  (list a b c)))
      1 2 7)

(format t "~&~:[~d FAILED~;ALL PASS~]~%" (zerop *fails*) *fails*)
