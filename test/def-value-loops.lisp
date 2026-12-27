;;;; def-value-loops.lisp -- A LOOP IN A DEFPARAMETER'S VALUE RUNS NATIVE, AS IT DOES BARE.
;;;;
;;;;   ./modus --script test/def-value-loops.lisp     (sbcl --script passes too)
;;;;
;;;; A top-level form is interpreted the first time, unless it loops; forms named DEF... were
;;;; passed over as only installing code.  DEFPARAMETER, DEFVAR and DEFCONSTANT run their value:
;;;; the loop below took 75 times as long in one as bare.  Values, and time against the bare form.

(defvar *bad* 0)
(defun check (what ok) (unless ok (incf *bad*) (format t "  FAIL ~A~%" what)))
(defun best (makes)
  (let ((b nil))
    (dolist (f makes b)
      (let ((s (get-internal-real-time)))
        (eval f)
        (let ((d (- (get-internal-real-time) s))) (when (or (null b) (< d b)) (setq b d)))))))
(defun fresh (n) (loop repeat 5 collect (funcall n (gensym "V"))))

(defparameter *code* '(let ((v 0)) (dotimes (i 200000) (setq v (logxor v i))) v))
(let* ((bare (max 1000 (best (loop repeat 5 collect (copy-tree *code*))))))
  (dolist (op '(defparameter defvar defconstant))
    (let ((d (best (fresh (lambda (s) (list op s (copy-tree *code*)))))))
      (check (list op "took" d "bare" bare) (< d (* 15 bare))))))

;; the values, and what is defined
(defparameter *p* (let ((v 0)) (dotimes (i 10) (incf v i)) v))
(defvar *v* (loop for i below 5 collect i) "a table")
(defvar *v* (loop for i below 9 collect i))
(defconstant +c+ (let ((v 1)) (loop repeat 5 do (setq v (* v 2))) v))
(defparameter *f* (flet ((g (x) (* x x))) (loop for i below 4 collect (g i))))
(defparameter *l* (loop for i below 3 collect (let ((i i)) (lambda (x) (+ x i)))))
(defvar *unbound*)
(check "defparameter" (eql *p* 45))
(check "defvar, once" (equal *v* '(0 1 2 3 4)))
(check "its documentation" (equal (documentation '*v* 'variable) "a table"))
(check "defconstant" (and (eql +c+ 32) (constantp '+c+)))
(check "a local function" (equal *f* '(0 1 4 9)))
(check "closures" (equal (mapcar (lambda (f) (funcall f 10)) *l*) '(10 11 12)))
(check "no value" (not (boundp '*unbound*)))
(check "special" (eql 7 (let ((*p* 7)) (symbol-value '*p*))))
;; an error in the value reaches the caller, once, and nothing is defined
(defvar *runs* 0)
(check "an error" (eq :caught (handler-case (eval '(defparameter *e* (dotimes (i 3) (incf *runs*) (when (= i 1) (error "x")))))
                                (error () :caught))))
(check (list "ran once" *runs*) (eql *runs* 2))
(check "not defined" (not (boundp '*e*)))

(format t "def-value-loops: ~A~%" (if (zerop *bad*) "PASS" "FAIL"))
(sb-ext:exit :code (if (zerop *bad*) 0 1))
