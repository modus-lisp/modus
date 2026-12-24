;;;; test/worker-condition-type.lisp -- a worker may be the first to ask for a condition type.
;;;;
;;;;   ./modus --script test/worker-condition-type.lisp      (and sbcl --script)
;;;;
;;;; The table that finds a condition type by name is made when first asked for after a
;;;; DEFINE-CONDITION.  A worker made it out of its own objects and stored it in a
;;;; global, which is refused: the first HANDLER-CASE with a type of its own, on a
;;;; worker, ended the thread.  Each case defines a type first, so each worker is first.
(defvar *fail* 0)
(defvar *checks* 0)
(defun chk (name got want)
  (incf *checks*)
  (if (equal got want) (format t "  ok   ~A~%" name)
      (progn (incf *fail*) (format t "  FAIL ~A: got ~S want ~S~%" name got want))))
(defun th (f)
  (handler-case (sb-thread:join-thread (sb-thread:make-thread f)) (error () :thread-died)))
(define-condition c1 (error) ())
(chk "HANDLER-CASE of its own type" (th (lambda () (handler-case (error 'c1) (c1 () :c1)))) :c1)
(define-condition c2 (error) ())
(chk "TYPEP" (th (lambda () (typep 1 'c2))) nil)
(define-condition c3 (c2) ((x :initarg :x :reader c3-x)))
(chk "MAKE-CONDITION" (th (lambda () (c3-x (make-condition 'c3 :x 5)))) 5)
(define-condition c4 (error) ())
(chk "FIND-CLASS" (th (lambda () (and (find-class 'c4 nil) t))) t)
(define-condition c5 (c3) ())
(chk "a system type" (th (lambda () (handler-case (error 'unbound-variable :name 'foo) (cell-error () :e)))) :e)
(define-condition c6 (c5) ())
(chk "eight at once"
     (let ((ts (loop repeat 8 collect
                 (sb-thread:make-thread
                  (lambda () (let ((n 0)) (dotimes (i 200 n) (handler-case (error 'c6) (c2 () (incf n))))))))))
       (handler-case (mapcar #'sb-thread:join-thread ts) (error () :thread-died)))
     '(200 200 200 200 200 200 200 200))
(chk "main afterwards" (handler-case (error 'c6) (c5 () :c5)) :c5)
(format t "~D checks, ~D failed~%WORKER-CONDITION-TYPE: ~A~%" *checks* *fail* (if (zerop *fail*) "PASS" "FAIL"))
