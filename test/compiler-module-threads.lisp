;;;; compiler-module-threads.lisp -- run by compiler-module.sh: definitions kept as source, first used
;;;; by threads.  (A hosted thread may not define anything for the others.)
(defun on-a (x) (* x 2))
(defun on-b (x) (if (zerop x) :end (on-b (- x 1))))
(defmacro on-m (x) `(+ ,x 1))
(defun on-c (x) (list (on-m x)))
(defun each (f) (mapcar #'sb-thread:join-thread
                        (mapcar (lambda (i) (sb-thread:make-thread
                                             (lambda () (handler-case (funcall f i) (error (e) (princ-to-string e))))))
                                '(1 2 3 4))))
(cmlib:note "four threads use one definition first" (each (lambda (i) (on-a i))) '(2 4 6 8))
(cmlib:note "one that calls itself" (each (lambda (i) (on-b i))) '(:end :end :end :end))
(cmlib:note "one that uses a macro first" (each (lambda (i) (on-c i))) '((2) (3) (4) (5)))
(cmlib:note "and then the main thread" (list (on-a 5) (on-b 5) (on-c 5)) '(10 :end (6)))
(cmlib:done)
