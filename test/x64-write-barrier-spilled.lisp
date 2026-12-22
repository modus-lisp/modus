;;;; test/x64-write-barrier-spilled.lisp -- a SET-CAR / SET-CDR whose cell temp
;;;; spills leaves its value in VR.
;;;;   modus --script test/x64-write-barrier-spilled.lisp      (or sbcl --script)
;;;;     => X64-WRITE-BARRIER-SPILLED PASS
;;;;
;;;; (setf (car c) v) compiles to :SETCAR cell dest, then :WRITE-BARRIER cell,
;;;; with the cell in a fresh temp held while V compiles.  Nested eight deep, the
;;;; inner cells are V9-V11, which x86-64 keeps in frame slots.  Its
;;;; write-barrier arm is a NOP stub, but it loaded a spilled cell into RAX first,
;;;; and RAX is VR: the inner SETF's value became its cell, which the next one
;;;; out then stored: F, G and H's cars held the next cell in, not 42, and the
;;;; call returned a cell.

(defvar *fails* 0)
(defun check (name got want)
  (if (equal got want)
      (format t "ok   ~A~%" name)
      (progn (setq *fails* (+ *fails* 1)) (format t "FAIL ~A: ~S, want ~S~%" name got want))))

(defmacro nest (op cells v)
  "(OP c1 (OP c2 ... (OP cN V)))"
  (if cells `(,op ,(car cells) (nest ,op ,(cdr cells) ,v)) v))
(defmacro setf-car (c v) `(setf (car ,c) ,v))
(defmacro setf-cdr (c v) `(setf (cdr ,c) ,v))

(defun cars8 (a b c d e f g h v) (nest setf-car (a b c d e f g h) v))
(defun cdrs8 (a b c d e f g h v) (nest setf-cdr (a b c d e f g h) v))

(dolist (f '(cars8 cdrs8)) (compile f))

(defun cells () (loop repeat 8 collect (cons 0 0)))

(let ((cs (cells)))
  (check "nested (setf car)'s value" (apply #'cars8 (append cs (list 42))) 42)
  (check "and every car" (mapcar #'car cs) (make-list 8 :initial-element 42)))
(let ((cs (cells)))
  (check "nested (setf cdr)'s value" (apply #'cdrs8 (append cs (list 42))) 42)
  (check "and every cdr" (mapcar #'cdr cs) (make-list 8 :initial-element 42)))

(format t "~A~%" (if (zerop *fails*) "X64-WRITE-BARRIER-SPILLED PASS" "X64-WRITE-BARRIER-SPILLED FAIL"))
(sb-ext:exit :code (if (zerop *fails*) 0 1))
