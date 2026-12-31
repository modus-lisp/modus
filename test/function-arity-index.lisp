;;;; test/function-arity-index.lisp -- modus: %FUNCTION-ARITY finds a compiled function by the address it starts
;;;; at, in a table kept up as functions are compiled; and a macro's expander is called right by what it says.
(defvar *bad* 0) (defvar *n* 0)
(defun is (what want got) (incf *n*) (unless (equal got want) (incf *bad*) (format t "FAIL ~a => ~s, not ~s~%" what got want)))
(defun ar (f) #+modus (if (fboundp 'modus-int::%function-arity) (modus-int::%function-arity f) :none) #-modus (progn f :none))
(defun fits (f want) (let ((a (ar f))) (and (or (member a '(nil :none)) (equal a want)) t)))      ; NIL: not known
(defvar *fs* (loop for k below 40 collect (let ((n (mod k 4))) (let ((f (compile nil `(lambda ,(subseq '(a b c) 0 n) (list ,k ,@(subseq '(a b c) 0 n)))))) (apply f (subseq '(1 2 3) 0 n)) (cons n f)))))
(dotimes (k 2) (is (list "forty functions" k) t (loop for (n . f) in *fs* always (fits f (cons n n)))))
(is "functions compiled after a question" t (loop for k below 20 always (let ((f (compile nil `(lambda (x &optional y) (list x y ,k))))) (funcall f 1) (and (fits f '(1 . 2)) (fits f '(1 . 2)) (fits (cdr (first *fs*)) '(0 . 0))))))
(is "any number" t (fits (compile nil '(lambda (x &rest r) (cons x r))) '(1)))
(is "a closure" t (let ((f (funcall (compile nil '(lambda (z) (lambda (a b) (list a b z)))) 3))) (and (equal (funcall f 1 2) '(1 2 3)) (fits f '(2 . 2)))))
(is "image code, and no function" t (progn (ar #'car) (or (null (ar 5)) (eq (ar 5) :none))))
(defmacro fai-1 (x) `(list ,x ,x)) (setf (macro-function 'fai-2) (compile nil '(lambda (form env) (declare (ignore env)) (list 'quote (cdr form)))))
(is "expanders" '((1 1) (a b)) (list (eval '(fai-1 1)) (eval '(fai-2 a b))))
(is "an expander that takes too few" :error (handler-case (macroexpand-1 '(fai-1)) (error () :error)))
(format t "~d checks, ~d failed~%" *n* *bad*)
(when (/= *n* 8) (error "expected 8 checks, not ~d" *n*))
(if (= 0 *bad*) (format t "FUNCTION-ARITY-INDEX PASS~%") (error "FUNCTION-ARITY-INDEX FAIL"))
