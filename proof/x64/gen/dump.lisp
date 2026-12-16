;;;; dump.lisp -- everything the x64 translator does in a real build, for `imgcheck`.
;;;; Loaded INTO a modus build by bin/dump-image, after the translator exists.
;;;;
;;;; For the Nth call of TRANSLATE-MVM-TO-X64 writes OUT.N.txt and OUT.N.bin.  The .bin is the
;;;; native code after label fixups (constant-pool words still 0: LI-CONST's are patched later).
;;;; The .txt:
;;;;   i OP OPERANDS ... > NEXT @ A B     one instruction: opcode (decimal), operands, the bytecode
;;;;                                      position after it, its native bytes' start and end
;;;;   f OFF LEN SLOTS ENT OBJ NAME       one function: bytecode offset and length, frame slots,
;;;;                                      where calls land, where its object points
;;;;   l NAME POS                         a shared routine (cons-kind, shared-store guard, ...)
(in-package :modus.mvm)

(defvar *dump-n* 0)
(defvar *dump-o* nil)
(defvar *dump-state* nil)
(defvar *dump-out* (sb-ext:posix-getenv "MVMPROOF_CENSUS_OUT"))

(sb-int:encapsulate 'modus.mvm.x64::translate-instruction 'mvmproof-dump
  (lambda (f state op operands next)
    (if *dump-o*
        (let* ((buf (modus.mvm.x64::translate-state-buf state))
               (a (modus.mvm.x64::code-buffer-position buf)))
          (setf *dump-state* state)
          (multiple-value-prog1 (funcall f state op operands next)
            (format *dump-o* "i ~D~{ ~D~} > ~D @ ~D ~D~%" op operands next a
                    (modus.mvm.x64::code-buffer-position buf))))
        (funcall f state op operands next))))

(defun dump-tables (o bytecode function-table)
  (let* ((st *dump-state*)
         (ft (modus.mvm.x64::translate-state-function-table st))
         (et (modus.mvm.x64::translate-state-entry-table st)))
    (dolist (e function-table)
      (destructuring-bind (name off len &rest r) e
        (declare (ignore r))
        (let* ((l (gethash off ft)) (p (modus.mvm.x64::label-position l))
               (en (and et (gethash off et))))
          (format o "f ~D ~D ~D ~D ~D ~A~%" off len
                  (if (zerop len) modus.mvm.x64::+frame-legacy-slots+
                      (modus.mvm.x64::function-frame-slots bytecode off))
                  p (if en (modus.mvm.x64::label-position en) p)
                  (substitute #\_ #\Space (string name))))))
    (loop for (n l) in `(("consbit" ,modus.mvm.x64::*mcgc-cons-bit-label*)
                         ("ssg" ,(modus.mvm.x64::translate-state-ssg-label st)))
          when l do (format o "l ~A ~D~%" n (modus.mvm.x64::label-position l)))))

(sb-int:encapsulate 'modus.mvm.x64::translate-mvm-to-x64 'mvmproof-dump
  (lambda (f bytecode function-table &rest r)
    (let ((base (format nil "~A.~D" *dump-out* (incf *dump-n*))))
      (with-open-file (o (format nil "~A.txt" base) :direction :output :if-exists :supersede)
        (let* ((*dump-o* o) (*dump-state* nil)
               (vals (multiple-value-list (apply f bytecode function-table r)))
               (buf (first vals)))
          (when *dump-state* (dump-tables o bytecode function-table))
          (with-open-file (b (format nil "~A.bin" base) :direction :output :if-exists :supersede
                                                       :element-type '(unsigned-byte 8))
            (let ((bytes (modus.mvm.x64::code-buffer-bytes buf)))
              (dotimes (i (modus.mvm.x64::code-buffer-position buf)) (write-byte (aref bytes i) b))))
          (values-list vals))))))
