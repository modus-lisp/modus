;;;; A form of many functions: each call, and each #'(LAMBDA ...), is of the function it names.  What names one in
;;;; the bytecode is its offset; less than the number of functions in the form it was taken for an index, so in a
;;;; form of 42 lambdas and more another ran in place of the outer one, in silence where it takes as many arguments.
(defvar *bad* nil)
(defvar *checks* 0)
(defun check (what got want)
  (incf *checks*)
  (unless (equal got want) (push (list what got want) *bad*)))
(defvar *fs* nil)
(defvar *log* nil)
(defparameter *sizes* '(5 38 39 40 41 42 43 44 45 60 130))
(defun numbered (fs &rest args)            ; how many of FS, last made first, are not the one of their number
  (loop for f in (reverse fs) for i from 0 count (not (equal (apply f args) (cons i args)))))
(defun each-size (make) (loop for n in *sizes* collect (funcall make n)))
(check "of no argument"
       (each-size (lambda (n) (setq *fs* nil)
                    (list (funcall (compile nil `(lambda () ,@(loop for i below n collect `(push (lambda () (list ,i)) *fs*)) :done))) (length *fs*) (numbered *fs*))))
       (loop for n in *sizes* collect (list :done n 0)))
(check "of two"
       (each-size (lambda (n) (setq *fs* nil)
                    (list (funcall (compile nil `(lambda (x) ,@(loop for i below n collect `(push (lambda (a b) (list ,i a b)) *fs*)) x)) 9) (length *fs*) (numbered *fs* 1 2))))
       (loop for n in *sizes* collect (list 9 n 0)))
(check "a toplevel form's"
       (each-size (lambda (n) (setq *fs* nil)
                    (list (eval `(progn ,@(loop for i below n collect `(push (lambda () (list ,i)) *fs*)) :done)) (length *fs*) (numbered *fs*))))
       (loop for n in *sizes* collect (list :done n 0)))
(check "closures"
       (each-size (lambda (n) (setq *fs* nil)
                    (list (funcall (compile nil `(lambda (z) ,@(loop for i below n collect `(push (lambda () (list (- (+ z ,i) z))) *fs*)) z)) 3) (numbered *fs*))))
       (loop for nil in *sizes* collect (list 3 0)))
;; functions that call each other, by name and as values
(check "local functions"
       (each-size (lambda (n)
                    (funcall (compile nil `(lambda ()
                                             (labels ((f0 (x) (+ x 1)) ,@(loop for i from 1 below n collect `(,(intern (format nil "F~d" i)) (x) (,(intern (format nil "F~d" (- i 1))) (+ x 1)))))
                                               (list (,(intern (format nil "F~d" (- n 1))) 0) (funcall #',(intern (format nil "F~d" (floor n 2))) 0))))))))
       (loop for n in *sizes* collect (list n (+ 1 (floor n 2)))))
(check "defuns of one form"
       (loop for n in '(5 42 60)
             collect (flet ((nm (i) (intern (format nil "MANY-~d-~d" n i))))
                       (eval `(progn ,@(loop for i below n collect (if (= i 0) `(defun ,(nm 0) (x) (list x 0)) `(defun ,(nm i) (x) (if (= x 77) ,i (,(nm (- i 1)) (+ x 1))))))))
                       (list (funcall (nm (- n 1)) 100) (loop for i from 1 below n count (/= i (funcall (nm i) 77))))))
       '(((104 0) 0) ((141 0) 0) ((159 0) 0)))
(defgeneric many (a b))
(check "methods"
       (loop for n in '(20 60)
             collect (list (funcall (compile nil `(lambda () ,@(loop for i below n collect `(defmethod many ((a (eql ,i)) b) (list ,i a b)))
                                                    ,@(loop for i below n collect `(defmethod many :after ((a (eql ,i)) b) (push (list ,i a b) *log*))) :done)))
                           (loop for i below n count (not (equal (many i 7) (list i i 7))))
                           (loop for (i a b) in *log* count (not (and (eql i a) (eql b 7)))) (prog1 (length *log*) (setq *log* nil))))
       '((:done 0 0 20) (:done 0 0 60)))

(dolist (b (reverse *bad*)) (format t "~&  WRONG ~s~%     got ~s~%    want ~s~%" (first b) (second b) (third b)))
(let ((expected 7))
  (format t "~&many-functions: ~d of ~d checks right, ~d expected~%" (- *checks* (length *bad*)) *checks* expected)
  (when (or *bad* (/= *checks* expected)) (error "many-functions failed")))
