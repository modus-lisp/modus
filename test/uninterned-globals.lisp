;;;; test/uninterned-globals.lisp -- a global variable named by an uninterned symbol is that symbol's
;;;; alone.  Two of one name were one variable, and the interned variable so named with them, so two
;;;; expansions of a macro that makes its own cell counted in one.
;;;;   modus --non-interactive --load test/uninterned-globals.lisp   => UNINTERNED-GLOBALS PASS
(defvar *bad* 0) (defvar *checks* 0)
(defun check (name got want)
  (setq *checks* (1+ *checks*))
  (unless (equal got want) (setq *bad* (1+ *bad*)) (format t "FAIL ~s: ~s, want ~s~%" name got want)))
(defvar *sink* nil)
(defun unbound-p (s) (handler-case (progn (setq *sink* (symbol-value s)) nil) (unbound-variable () t)))
(defvar *named* :interned)

(let ((a (make-symbol "*NAMED*")) (b (make-symbol "*NAMED*")))
  (check :fresh (list (boundp a) (unbound-p a) *named*) '(nil t :interned))
  (set a 1) (set b 2)
  (check :apart (list (symbol-value a) (symbol-value b) *named*) '(1 2 :interned))
  (check :progv (list (progv (list a b) '(3 4) (list (symbol-value a) (symbol-value b) *named*)) (symbol-value a)) '((3 4 :interned) 1))
  (makunbound a) (check :makunbound (list (boundp a) (boundp b) (boundp '*named*)) '(nil t t))
  (setf (symbol-value a) 5) (check :setf (list (symbol-value a) (symbol-value b)) '(5 2)))

;; macros that make a variable of their own, at top level: compiled, and replayed from the cache
(defmacro def-counter (name peek) (let ((c (make-symbol "COUNT"))) `(progn (defvar ,c 0) (defun ,name () (incf ,c)) (defun ,peek () (list ,c (symbol-value ',c))))))
(def-counter count-a peek-a) (def-counter count-b peek-b)
(count-a) (count-a) (count-b)
(check :counters (list (peek-a) (peek-b)) '((2 2) (1 1)))
(defmacro def-dynamic (name value) (let ((c (gensym "DYN"))) `(progn (defvar ,c :outer) (defun ,(intern (format nil "READ-~a" name)) () ,c) (defun ,name (f) (let ((,c ,value)) (funcall f))))))
(def-dynamic with-x :x) (def-dynamic with-y :y)
(check :let (list (with-x (lambda () (list (read-with-x) (read-with-y)))) (read-with-x)) '((:x :outer) :outer))
(let ((p (make-symbol "P"))) (eval `(defparameter ,p 7)) (check :eval (list (eval p) (eval `(let ((,p 8)) (list ,p (symbol-value ',p)))) (eval `(progn (setq ,p 9) ,p)) (symbol-value p)) '(7 (8 8) 9 9)))
(let ((s (copy-symbol '*named* t))) (check :copy-symbol (progn (set s :copy) (list (symbol-value s) *named*)) '(:copy :interned)))
(let ((s (make-symbol "LOCAL"))) (check :declared (eval `(flet ((r () (declare (special ,s)) ,s)) (let ((,s 1)) (declare (special ,s)) (list (r) (boundp ',s))))) '(1 t)) (check :declared-after (boundp s) nil))
(check :many (let ((l (loop repeat 200 collect (make-symbol "M")))) (loop for s in l for i from 0 do (set s i)) (equal (mapcar #'symbol-value l) (loop for i below 200 collect i))) t)

;; a symbol that loses its package, or gets one, keeps its variable
(defvar *leaves* 1) (defun leaves () *leaves*) (defvar *held* '*leaves*)
(unintern *held*)
(check :unintern (list (symbol-package *held*) (boundp *held*) (symbol-value *held*) (leaves)) '(nil t 1 1))
(set *held* 2) (check :unintern-set (list (symbol-value *held*) (leaves)) '(2 2))
;; KNOWN LIMIT, not checked: a NEW symbol interned as *LEAVES* now is, in modus, the same variable as
;; the one that left (a variable is keyed by package and name); in SBCL it is unbound.
(unless (find-package "UG-HOME") (make-package "UG-HOME" :use nil))
(let ((s (make-symbol "ARRIVES"))) (set s 4) (import s "UG-HOME") (check :import (list (package-name (symbol-package s)) (boundp s) (symbol-value s)) '("UG-HOME" t 4)))
(let ((s (make-symbol "ARRIVES-UNBOUND"))) (import s "UG-HOME") (check :import-unbound (list (boundp s) (progn (set s 5) (symbol-value s))) '(nil 5)))

(when #+modus (fboundp 'modus-int::%ha-carve) #-modus t
  (let ((a (make-symbol "T")) (b (make-symbol "T")))
    (set a 1) (set b 2)
    (check :thread (sb-thread:join-thread (sb-thread:make-thread (lambda () (list (symbol-value a) (progv (list a) '(3) (list (symbol-value a) (symbol-value b))) (symbol-value a))))) '(1 (3 2) 1))
    (check :after-thread (list (symbol-value a) (progv (list a) '(4) (list (symbol-value a) (symbol-value b))) (peek-a) (with-x #'read-with-x)) '(1 (4 2) (2 2) :x))))
(format t "~d checks, ~d failed~%" *checks* *bad*)
(if (zerop *bad*) (format t "UNINTERNED-GLOBALS PASS~%") (error "UNINTERNED-GLOBALS: ~d failed" *bad*))
