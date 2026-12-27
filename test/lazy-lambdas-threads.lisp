;;;; lazy-lambdas-threads.lisp -- lambdas nobody has called yet when a thread starts
;;;; (*JIT-LAZY-PENDING*, mvm/mvm-eval.lisp).  The x86-64 / AArch64 JIT builds code on the main
;;;; thread only, so what still waits is built before the first other thread runs: a method first
;;;; called by a worker is native, not interpreted.  Values hold on any Modus image.
(defvar *bad* 0)
(defun check (name got want)
  (unless (equal got want)
    (setq *bad* (+ *bad* 1))
    (format t "~&FAIL ~a: ~s, not ~s~%" name got want)))
(defun sym (name) (find-symbol name "MODUS-INT"))
(defun code (f) (modus-int::%prim-aref f 0))
(defun pending () (let ((s (sym "*JIT-LAZY-PENDING*"))) (if (and s (boundp s)) (symbol-value s) nil)))

(defgeneric spin (x n))
(defmethod spin ((x integer) n) (let ((s x)) (dotimes (i n s) (setq s (logand (+ s i) 65535)))))
(defmethod spin ((x symbol) n) (list x n))
(defvar *hooks* (list (lambda (x) (* x 3)) (lambda (x &key (y 2)) (list x y))))
(defvar *never* (list (lambda (x) (list x :never))))

;; redefined before its first call
(defmethod spin ((x string) n) (list :old n))
(defmethod spin ((x string) n) (list :new n))
(check "redefined" (spin "a" 1) '(:new 1))

;; an image without threads (hosted i386) calls it here: the values still hold
(defvar *threads* (let ((s (sym "%HA-CARVE"))) (and s (fboundp s))))
(defun in-thread (fn) (if *threads* (sb-thread:join-thread (sb-thread:make-thread fn)) (funcall fn)))
(check "method in a worker" (in-thread (lambda () (spin 5 100000))) (spin 5 100000))
(check "lambda in a worker" (in-thread (lambda () (funcall (first *hooks*) 7))) 21)
(check "keywords in a worker" (in-thread (lambda () (funcall (second *hooks*) 1 :y 4))) '(1 4))
(when *threads* (check "nothing waits once a thread has run" (length (pending)) 0))
;; made after threads: still right, on either side
(defvar *late* (list (lambda (x) (cons x :late))))
(defmethod spin ((x list) n) (list :list n))
(check "made later, called by a worker" (in-thread (lambda () (funcall (car *late*) 1))) '(1 . :late))
(check "method made later" (in-thread (lambda () (spin '(1) 2))) '(:list 2))
(check "and here" (list (funcall (car *late*) 2) (spin '(1) 3)) '((2 . :late) (:list 3)))

;; where this JIT kept them waiting, the worker's calls were of native code
(when (and *threads* (sym "%JIT-BUILD-LAZIES") (fboundp (sym "%JIT-BUILD-LAZIES"))
           (funcall (sym "%JIT-ACTIVE-P")))
  (check "native in the worker" (eq (code (first *hooks*)) (code (second *hooks*))) nil))
(format t "~&LAZY-LAMBDAS-THREADS ~a~%" (if (zerop *bad*) "ALL PASS" (format nil "~d FAILED" *bad*)))
(when (> *bad* 0) (sb-ext:exit :code 1 :abort t))
