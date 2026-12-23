;;;; test/first-call-stub.lisp -- a function object taken before a function's first call.
;;;;
;;;;   ./modus --script test/first-call-stub.lisp     -> FIRST-CALL-STUB PASS / FAIL
;;;;
;;;; The 32-bit native tiers translate a DEFUN at its first call: until then its name
;;;; holds a stub.  Code that kept the stub (#'F in a table) and first called it after F
;;;; had been translated some other way -- by a call through the name of a function in
;;;; the same module, by COMPILE, by a desk's idle turn -- ran the interpreter for good.
;;;; And the stub is F's OLD definition once F is redefined.

(defvar *fcs-fail* 0)
(defun fcs-check (what ok &optional note)
  (format t "~&  ~a ~a~@[ ~s~]~%" (if ok "ok  " "FAIL") what note)
  (unless ok (incf *fcs-fail*)))

(defun fcs-ms (fn n)
  "The least of three runs of (FN N), in clock units."
  (let ((best nil))
    (dotimes (k 3 best)
      (let ((t0 (get-internal-real-time)))
        (funcall fn n)
        (let ((d (- (get-internal-real-time) t0)))
          (when (or (null best) (< d best)) (setq best d)))))))

;; 1. taken, then translated by COMPILE, then called: as fast as through the name
(defun fcs-spin (n) (let ((x 0)) (dotimes (i n x) (setq x (logand (+ x i) 1023)))))
(defvar *fcs-kept* #'fcs-spin)
(compile 'fcs-spin)
(let* ((by-name (fcs-ms (lambda (n) (fcs-spin n)) 100000)) (kept (fcs-ms *fcs-kept* 100000)))
  (fcs-check "kept before the first call, native after COMPILE" (<= kept (+ 2000 (* 6 by-name)))
             (list :name by-name :kept kept)))
(fcs-check "and the same answer" (eql (funcall *fcs-kept* 50) (fcs-spin 50)))

;; 2. taken, then redefined before any call: the old definition, not the new one
(defun fcs-old (x) (list :old x))
(defvar *fcs-old* #'fcs-old)
(defun fcs-old (x) (list :new x))
(fcs-check "redefined before its first call" (equal (funcall *fcs-old* 1) '(:old 1)))
(fcs-check "the new one by name" (equal (fcs-old 1) '(:new 1)))
(fcs-check "the old one again" (equal (funcall *fcs-old* 2) '(:old 2)))

;; 3. (SETF FDEFINITION) before any call, then COMPILE of the module's other name
(defun fcs-set (x) (list :first x))
(defvar *fcs-set* #'fcs-set)
(setf (fdefinition 'fcs-set) (lambda (x) (list :set x)))
(fcs-check "(setf fdefinition) by name" (equal (fcs-set 1) '(:set 1)))
(fcs-check "the kept one" (equal (funcall *fcs-set* 1) '(:first 1)))
(fcs-check "by name after the kept one ran" (equal (fcs-set 1) '(:set 1)))

;; 4. modus: DEFMETHOD on an ordinary function adopts it as the default method.  Native
;;    code made later is that method's, not the generic function's.
#+modus (defun fcs-gen (x) (list :default x))
#+modus (defmethod fcs-gen ((x string)) (list :string x))
#+modus (ignore-errors (jit-eager))
#+modus (fcs-check "the adopted default method" (equal (fcs-gen 1) '(:default 1)))
#+modus (fcs-check "the new method, after the default ran" (equal (fcs-gen "a") '(:string "a")))
#+modus (fcs-check "the default again" (equal (fcs-gen 2) '(:default 2)))

(format t "~&FIRST-CALL-STUB ~a~%" (if (zerop *fcs-fail*) "PASS" "FAIL"))
