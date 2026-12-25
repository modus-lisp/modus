;;;; test/interp-marker-arg.lisp -- a runtime marker symbol is an ordinary argument.
;;;;
;;;;   MODUS --load test/interp-marker-arg.lisp     (last line: interp-marker-arg: PASS)
;;;;
;;;; A vector whose slot 0 is %STRUCT-INSTANCE is a structure to the runtime, and the
;;;; interpreter's register file is a vector whose slot 0 is the first argument: calling a
;;;; local function on that symbol signalled "#S(NIL) is not of type SEQUENCE" where code is
;;;; interpreted (mvm/interp.lisp %REGS-SAVE-CALLEE).  Every marker, in either saved half, and
;;;; across a non-local exit.

(defvar *bad* 0)
(defmacro check (name form expect)
  `(let ((got (handler-case ,form (error (c) (list :error (princ-to-string c))))))
     (unless (equal got ,expect)
       (setq *bad* (+ *bad* 1))
       (format t "~&FAIL ~a: got ~s want ~s~%" ,name got ,expect))))

(defun local-call (x v) (labels ((g (y) (list y v))) (g x)))
(defun local-table (x v) (labels ((g (y) (setf (gethash (symbol-name y) v) t))) (g x)) (hash-table-count v))
(defun by-funcall (x) (let ((f (lambda (y z) (list y z x)))) (funcall f x 1)))
(defun many-live (x)
  (labels ((g (y) y))
    (let ((a (g x)) (b (g x)) (c (g x)) (d (g x)) (e (g 5)))
      (list a (g b) (g c) (g d) (g e)))))
(defun across-exit (x)
  (labels ((g (y) (if (eq y x) (throw 'out (list y)) nil)))
    (list x (catch 'out (g x)) x)))
(defun across-error (x)
  (labels ((g (y) (error "~a" (symbol-name y))))
    (list x (handler-case (g x) (error () :caught)) x)))

(dolist (s '(modus-int::%struct-instance modus-int::%clos-instance modus-int::%complex-marker
             modus-int::%clos-class modus-int::%generic-function modus-int::%condition-marker plain))
  (check (list s 'local-call) (local-call s 1) (list s 1))
  (check (list s 'local-table) (local-table s (make-hash-table :test 'equal)) 1)
  (check (list s 'by-funcall) (by-funcall s) (list s 1 s))
  (check (list s 'many-live) (many-live s) (list s s s s 5))
  (check (list s 'across-exit) (across-exit s) (list s (list s) s))
  (check (list s 'across-error) (across-error s) (list s :caught s)))
(unless (zerop *bad*) (error "interp-marker-arg: ~a FAILED" *bad*))
(format t "~&interp-marker-arg: PASS~%")
