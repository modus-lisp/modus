;;;; test/loop-pattern-local-names.lisp -- a LOOP's destructuring pattern beside a local function of one of its names.
;;;;
;;;;   ./modus --script test/loop-pattern-local-names.lisp
;;;;
;;;; A local function that captures a variable has its calls rewritten before macros are expanded, and a LOOP's clauses
;;;; were walked as forms: the pattern (WHEN BITS) was expanded as a call of WHEN, and WHEN was unbound; the pattern
;;;; (BITS X) became a call of BITS.

(defvar *pass* 0)
(defvar *fail* 0)
(defmacro check (name want &body forms)
  `(let ((got (handler-case (progn ,@forms) (error (e) (princ-to-string e)))))
     (if (equal got ,want) (incf *pass*) (progn (incf *fail*) (format t "~&FAIL ~A: got ~S want ~S~%" ,name got ,want)))))

(defun a (x) (labels ((f (n) (+ n x)) (bits (&rest p) (loop for (when bits) on p by #'cddr sum (if when bits 0)))) (list (f 1) (bits t 3 nil 4 t 5))))
(check "a macro's name first" '(2 8) (a 1))
(defun b (x) (labels ((bits (n) (+ n x))) (loop for (bits y) in '((1 2) (3 4)) collect (list bits y (bits y)))))
(check "a local function's name first" '((1 2 12) (3 4 14)) (b 10))
(defun c (x) (flet ((f (n) (* n x))) (loop for (a . f) in '((1 . 2) (3 . 4)) for g = (f a) when (oddp a) collect (list a f g (f f)))))
(check "a dotted pattern, calls in the clauses" '((1 2 10 20) (3 4 30 40)) (c 10))
(defun d (x) (flet ((f (n) (+ n x))) (loop named outer for f from 0 do (loop for i below 3 when (> (f i) 11) do (return-from outer (list f i))))))
(check "a loop in a loop" '(0 2) (d 10))
(defun e (x) (flet ((collect (n) (+ n x))) (loop for i in '(1 2) collect (collect i))))
(check "a function named as a clause" '(11 12) (e 10))
(defun f (x) (labels ((up (n) (if (> n 3) n (up (+ n x))))) (loop with (up v) = '(1 2) repeat 2 collect (up v) collect up)))
(check "WITH, and one that calls itself" '(4 1 4 1) (f 1))
(format t "~&loop-pattern-local-names: ~D pass, ~D fail~%" *pass* *fail*)
(sb-ext:exit :code (if (zerop *fail*) 0 1))
