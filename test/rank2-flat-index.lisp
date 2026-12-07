;;; One-subscript access to a RANK-2 array whose type the compiler knows: ROW-MAJOR-AREF, (SETF (APPLY #'AREF
;;; ...)), and the one-index ASET they expand to.  Since %MAKE-ARRAY-DTYPE types (make-array '(2 2)) as
;;; (simple-array t (* *)), the vector fast paths (which asked only the element type) took such a LET
;;; variable for a word vector and read and wrote the MDA header: (setf (row-major-aref a 3) x) stored nowhere
;;; and upstream PSETF.38 and SETF-APPLY.2 failed.  A rank-2 array DECLARED with a packed element type
;;; ((unsigned-byte 8), double-float, single-float) signalled or faulted the same way.  Values checked on SBCL
;;; too.  Run: ./modus --script THIS
(defpackage :rank2-flat-test (:use :cl))
(in-package :rank2-flat-test)
(defvar *fails* 0)
(defvar *checks* 0)
(defmacro check (name form expect)
  `(let ((got (handler-case ,form (error () :error))))
     (incf *checks*)
     (unless (equalp got ,expect)
       (incf *fails*)
       (format t "FAIL ~a: got ~s want ~s~%" ,name got ,expect))))

(check "setf row-major-aref, quoted dims"
       (let ((a (make-array '(2 2) :initial-element 0))) (setf (row-major-aref a 3) 'y) (list (aref a 1 1) (row-major-aref a 3)))
       '(y y))
(check "setf row-major-aref, (list n m) dims"
       (let ((a (make-array (list 2 3) :initial-element 0))) (setf (row-major-aref a 4) 'y) (list (aref a 1 1) (row-major-aref a 4)))
       '(y y))
(check "row-major-aref read"
       (let ((a (make-array '(2 3) :initial-contents '((1 2 3) (4 5 6))))) (list (row-major-aref a 0) (row-major-aref a 5)))
       '(1 6))
(check "upstream SETF-APPLY.2"
       (let ((a (make-array '(2 2) :initial-contents '((0 0) (0 0))))) (setf (apply #'aref a 1 1 nil) 'a) (aref a 1 1))
       'a)
(check "upstream PSETF.38"
       (let* ((a1 (make-array '(2 3) :initial-contents '((a b c) (d e f))))
              (a2 (make-array '(3 4) :initial-contents '((1 2 3 4) (5 6 7 8) (9 10 11 12))))
              (i1 2) (i2 5) (v1 'u) (v2 'v))
         (psetf (row-major-aref a1 i1) v1 (row-major-aref a2 i2) v2)
         (list (aref a1 0 2) (aref a2 1 1)))
       '(u v))
(check "declared (simple-array t (2 2))"
       (let ((a (make-array '(2 2) :initial-element 0))) (declare (type (simple-array t (2 2)) a))
         (setf (row-major-aref a 3) 'q) (list (aref a 1 1) (row-major-aref a 3)))
       '(q q))
(check "declared (simple-array (unsigned-byte 8) (2 2))"
       (let ((a (make-array '(2 2) :element-type '(unsigned-byte 8) :initial-element 0)))
         (declare (type (simple-array (unsigned-byte 8) (2 2)) a))
         (setf (row-major-aref a 3) 7) (list (aref a 1 1) (row-major-aref a 3)))
       '(7 7))
(check "declared (simple-array double-float (2 2))"
       (let ((a (make-array '(2 2) :element-type 'double-float :initial-element 0d0)))
         (declare (type (simple-array double-float (2 2)) a))
         (setf (row-major-aref a 3) 7d0) (list (aref a 1 1) (row-major-aref a 3)))
       '(7d0 7d0))
(check "declared (simple-array single-float (2 2))"
       (let ((a (make-array '(2 2) :element-type 'single-float :initial-element 0f0)))
         (declare (type (simple-array single-float (2 2)) a))
         (setf (row-major-aref a 3) 7f0) (list (aref a 1 1) (row-major-aref a 3)))
       '(7f0 7f0))
(check "two subscripts still in place and checked"
       (let ((a (make-array '(2 3) :initial-element 0))) (setf (aref a 1 2) 'z) (list (aref a 1 2) (aref a 0 0)))
       '(z 0))
(check "an out-of-range second subscript signals"
       (let ((a (make-array '(2 3) :initial-element 0))) (aref a 0 (+ 3 (length (list)))))
       :error)
(check "a vector is still a vector"
       (let ((v (make-array 4 :initial-element 0))) (setf (aref v 3) 'k) (list (aref v 3) (length v)))
       '(k 4))
(defun in-defun (a) (setf (row-major-aref a 3) 'd) (row-major-aref a 3))
(check "undeclared parameter" (in-defun (make-array '(2 2) :initial-element 0)) 'd)

(format t "rank2-flat-index: ~d checks, ~d failed~%" *checks* *fails*)
(if (zerop *fails*) (format t "PASS~%") (progn (format t "FAIL~%") (sb-ext:exit :code 1)))
