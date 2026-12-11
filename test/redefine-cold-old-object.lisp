;;; A DEFUN's function object that was never called keeps its own definition
;;; after NAME is redefined -- by DEFUN, or by a DEFMETHOD that makes NAME
;;; generic and adopts the old function as its default method.  The i386 native
;;; tier's first-call stub used to translate NAME's NEW module and forward to
;;; NAME's new definition: the cold old object ran the new code, and an adopted
;;; one called the generic function that called it, until the stack ran out.
(defun rcoo-f (x) (list :old x))
(defparameter *rcoo-old* (symbol-function 'rcoo-f))
(defun rcoo-f (x) (list :new x))
(defun rcoo-g (x) (list :plain x))
(defmethod rcoo-g ((x string)) (list :string x))
(defclass rcoo-s (fundamental-character-input-stream) ())
(defmethod close ((s rcoo-s) &key abort) (declare (ignore abort)) :rcoo)
(defparameter *ok*
  (and (equal (funcall *rcoo-old* 1) '(:old 1))
       (equal (rcoo-f 1) '(:new 1))
       (equal (rcoo-g 1) '(:plain 1))
       (equal (rcoo-g "s") '(:string "s"))
       (eq (close (make-instance 'rcoo-s)) :rcoo)
       (eq (close nil) t)))
(format t "~&redefine-cold-old-object: ~a~%" (if *ok* "PASS" "FAIL"))
(sys-exit (if *ok* 0 1))
