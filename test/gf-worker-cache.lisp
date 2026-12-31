;;;; test/gf-worker-cache.lisp -- a worker thread keeps generic functions' answers in a cache of its own: it
;;;; must see the methods main defines, redefines and removes while the worker lives.
(defvar *bad* 0) (defvar *n* 0) (defvar *threads* #+modus (fboundp 'modus-int::%ha-carve) #-modus t)
(defun is (what want got) (incf *n*) (unless (equal got want) (incf *bad*) (format t "FAIL ~a => ~s, not ~s~%" what got want)))
(defclass a () ((x :initform 1 :accessor x-of))) (defclass b (a) ()) (defvar *a* (make-instance 'a)) (defvar *b* (make-instance 'b))
(defgeneric say (o)) (defmethod say ((o a)) :a) (defgeneric two (o p)) (defmethod two ((o a) (p integer)) :int) (defmethod two ((o a) p) :any)
(defgeneric eq1 (o)) (defmethod eq1 ((o (eql 1))) :one) (defmethod eq1 ((o integer)) :many) (defgeneric nxt (o)) (defmethod nxt ((o a)) '(a)) (defmethod nxt ((o b)) (cons 'b (call-next-method)))
(defgeneric kw (o &key k)) (defmethod kw ((o a) &key (k 5)) k) (defgeneric (setf put) (v o)) (defmethod (setf put) (v (o a)) (list v :put))
(defgeneric cmb (o) (:method-combination list)) (defmethod cmb list ((o a)) 1) (defmethod cmb list ((o b)) 2)
(defun ask () (let (r) (dotimes (i 4) (setq r (list (say *a*) (say *b*) (x-of *a*) (two *a* 1) (two *b* 'q) (eq1 1) (eq1 2) (nxt *b*) (kw *a*) (kw *b* :k 6) (setf (put *a*) 3) (cmb *b*)
  (handler-case (say 5) (error () :none)) (handler-case (kw *a* :z 1) (error () :bad-key))))) r))
(defvar *step* 0) (defvar *done* 0) (defvar *seen* nil)
(defparameter *changes* '(nil (defmethod say ((o b)) (list :b (call-next-method))) (defmethod say ((o a)) :new-a) (remove-method #'say (find-method #'say nil (list (find-class 'b))))
  (defmethod two ((o b) (p symbol)) :b-sym) (defmethod eq1 ((o (eql 2))) :two) (defclass b (a) ((y :initform 7))) (defmethod nxt ((o a)) '(new-a)) (defmethod kw ((o b) &key (k 8) z) (list k z)) (defmethod say :around ((o a)) (list :around (call-next-method)))))
(defun await-it (f) (loop until (funcall f) do (sleep 0.002)))
;; one worker for all the changes; it answers after each, and main asks the same itself
(if *threads*
    (let ((th (sb-thread:make-thread (lambda () (let ((all nil)) (loop for i from 1 to (length *changes*) do (await-it (lambda () (>= *step* i))) (push (prin1-to-string (ask)) all) (setq *done* i)) (nreverse all))))) (mine nil))
      (loop for c in *changes* for i from 1 do (eval c) (setq *step* i) (await-it (lambda () (>= *done* i))) (push (prin1-to-string (ask)) mine))
      (loop for w in (sb-thread:join-thread th) for m in (nreverse mine) for i from 0 do (is (list "change" i) m w)))
    (dolist (c *changes*) (eval c) (is c (ask) (ask))))
(is "at the end" '((:around :new-a) (:around :new-a) 1 :int :b-sym :one :two (b new-a) 5 (6 nil) (3 :put) (2 1) :none :bad-key) (ask))
(when *threads*
  (is "eight at once" t (let ((want (prin1-to-string (ask)))) (every (lambda (th) (equal want (sb-thread:join-thread th))) (loop repeat 8 collect (sb-thread:make-thread (lambda () (let (r) (dotimes (i 200) (setq r (ask)) (make-list 500)) (prin1-to-string r)))))))))
(format t "~d checks, ~d failed~%" *n* *bad*)
(let ((want (if *threads* 12 11))) (when (/= *n* want) (error "expected ~d checks, not ~d" want *n*)))
(if (= 0 *bad*) (format t "GF-WORKER-CACHE PASS~%") (error "GF-WORKER-CACHE FAIL"))
