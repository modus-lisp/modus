;;;; test/flet-param-names-local.lisp -- a variable named as a capturing local function does not shadow it.
;;;;
;;;;   ./modus --script test/flet-param-names-local.lisp
;;;;
;;;; A FLET/LABELS whose functions capture a variable is compiled as closures in heap cells, every call to a local
;;;; name rewritten to (FUNCALL (CAR cell) ...) (%FLET-REWRITE-CALLS).  That walk took a LAMBDA's parameters, and a
;;;; nested local function's, as shadowing the local functions of the same names -- but they are variables, and a
;;;; variable shadows no function -- so (F F) under (LAMBDA (F) ...) was left a call to a global F: "The function F
;;;; is undefined", or NIL where it ran under IGNORE-ERRORS.  The same walk gave a nested FLET's function bodies the
;;;; nested names as shadowing too, so (FLET ((F (V) (F V))) ...) inside, whose F means the outer one, called no
;;;; function.  vessel's Android storybook test hit the first (ECHOED's parameter TEXT, its local function TEXT).
;;;; Fails before the fix, passes after (as SBCL does).

(defvar *fails* 0)
(defun check (name thunk want)
  (let ((got (handler-case (funcall thunk) (error (e) (list :error (princ-to-string e))))))
    (if (equal got want)
        (format t "ok    ~a~%" name)
        (progn (incf *fails*) (format t "FAIL  ~a: got ~s want ~s~%" name got want)))))

(defun flet-param (x) (flet ((f (v) (list :f v x))) (flet ((g (f) (f f))) (g 1))))
(defun labels-param (x) (flet ((f (v) (list :f v x))) (labels ((g (f) (f f))) (g 1))))
(defun lambda-param (x) (flet ((f (v) (list :f v x))) (funcall (lambda (f) (f f)) 1)))
(defun function-lambda-param (x) (flet ((f (v) (list :f v x))) (funcall #'(lambda (f) (funcall #'f f)) 2)))
(defun param-value (x) (flet ((f (v) (list :f v x))) (funcall (lambda (f) f) 5)))
(defun inner-shadows (x) (flet ((f (v) (list :f v x))) (flet ((f (v) (list :inner v))) (f 1))))
(defun inner-body-outer (x) (flet ((f (v) (list :f v x))) (flet ((f (v) (list :inner (f v)))) (f 1))))
(defun inner-labels-self (x) (flet ((f (v) (list :f v x))) (labels ((f (v) (if (> v 0) (f (1- v)) :bottom))) (f 2))))
(defun in-a-closure (events)
  (flet ((saw (test) (find-if (lambda (e) (ignore-errors (funcall test e))) events))
         (text (v) (map 'string #'code-char v)))
    (flet ((echoed (link text) (saw (lambda (e) (and (eql (first e) link) (string= (text (second e)) text))))))
      (and (echoed 2 "hi") t))))

(check "a local function's parameter named as the outer function" (lambda () (flet-param 7)) '(:f 1 7))
(check "labels, the same" (lambda () (labels-param 7)) '(:f 1 7))
(check "a lambda's parameter" (lambda () (lambda-param 7)) '(:f 1 7))
(check "#'(lambda ...)'s parameter, and #'F beside it" (lambda () (function-lambda-param 7)) '(:f 2 7))
(check "the parameter is still the variable" (lambda () (param-value 7)) 5)
(check "an inner FLET's own F still shadows" (lambda () (inner-shadows 7)) '(:inner 1))
(check "an inner FLET's F calls the outer F in its body" (lambda () (inner-body-outer 7)) '(:inner (:f 1 7)))
(check "an inner LABELS's F calls itself" (lambda () (inner-labels-self 7)) :bottom)
(check "inside a closure passed to another local" (lambda () (in-a-closure (list (list 2 #(104 105))))) t)

(format t "~&flet-param-names-local: ~a~%" (if (zerop *fails*) "PASS" "FAIL"))
(sb-ext:exit :code (if (zerop *fails*) 0 1))
