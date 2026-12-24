;;;; test/interp-raw-compare.lisp -- the interpreter compares registers as words.
;;;;
;;;;   ./modus --script test/interp-raw-compare.lisp      (and sbcl --script)
;;;;
;;;; On a main thread with a binding stack, compiled code reads a special after loading
;;;; a byte that counts main's bindings of it, and compares the byte with 0.  The
;;;; interpreter asked INTEGERP of it first: 9 has an object pointer's low bits, so it
;;;; read a header at address 0.  The count is 9 (or 25, 41, ...) with nine open
;;;; bindings of one variable.  Forms are interpreted here by turning the JIT off.
(defvar *fail* 0)
(defvar *checks* 0)
(defvar *a* :ga)
(defun chk (name got want)
  (incf *checks*)
  (if (equal got want) (format t "  ok   ~A~%" name)
      (progn (incf *fail*) (format t "  FAIL ~A: got ~S want ~S~%" name got want))))
#+modus (setq modus-int::*use-jit* nil)
(defun ev (f) (handler-case (eval f) (error (c) (list :error (princ-to-string c)))))
(ev '(defun deep (n)
       (if (zerop n)
           *a*
           (let ((*a* n))
             (let ((x (deep (- n 1)))) (if (eql *a* n) x (list :lost n *a*)))))))
(chk "300 deep, no thread" (ev '(list (deep 300) *a*)) '(1 :ga))
(sb-thread:join-thread (sb-thread:make-thread (lambda () t)))
(dolist (n '(1 8 9 10 25 60 300))
  (chk (format nil "~D deep, after a thread" n) (ev `(list (deep ,n) *a*)) '(1 :ga)))
(chk "comparisons"
     (ev '(let ((l (list 0 1 -1 9 most-positive-fixnum most-negative-fixnum (1+ most-positive-fixnum)
                         #\a #\Tab nil t 'a :a "a" 1.5 2/3 (list 1))))
           (mapcar (lambda (x) (list (eql x 0) (eql x 9) (eq x #\a) (eq x nil) (eq x t) (eq x 'a)
                                     (if (realp x) (list (< x 0) (<= x 9) (> x 1)) :no)))
                   l)))
     '((t nil nil nil nil nil (nil t nil)) (nil nil nil nil nil nil (nil t nil))
       (nil nil nil nil nil nil (t t nil)) (nil t nil nil nil nil (nil t t))
       (nil nil nil nil nil nil (nil nil t)) (nil nil nil nil nil nil (t t nil))
       (nil nil nil nil nil nil (nil nil t)) (nil nil t nil nil nil :no) (nil nil nil nil nil nil :no)
       (nil nil nil t nil nil :no) (nil nil nil nil t nil :no) (nil nil nil nil nil t :no)
       (nil nil nil nil nil nil :no) (nil nil nil nil nil nil :no) (nil nil nil nil nil nil (nil t t))
       (nil nil nil nil nil nil (nil t nil)) (nil nil nil nil nil nil :no)))
(format t "~D checks, ~D failed~%INTERP-RAW-COMPARE: ~A~%" *checks* *fail* (if (zerop *fail*) "PASS" "FAIL"))
