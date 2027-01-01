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
;;;; and, once the image is laid out, OUT.N.pat: one line per LI-CONST of translation N,
;;;;   p POS IDX WORD                     the immediate's native position, the pool index, and
;;;;                                      the word APPLY-LI-CONST-PATCHES wrote there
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

(defun dump-patches (raw-bytes image boot-descriptor)
  (when (and *dump-out* (plusp *dump-n*)
             (member (getf boot-descriptor :arch) '(:x86-64 :linux-x64)))
    (with-open-file (o (format nil "~A.~D.pat" *dump-out* *dump-n*) :direction :output
                                                                   :if-exists :supersede)
      (let ((nio (or (kernel-image-native-image-offset image) 0)))
        (dolist (p modus.mvm.x64::*x64-li-const-patches*)
          (when (>= (car p) 0)
            (let ((fp (native-raw-pos nio (car p))) (v 0))
              (dotimes (i 8) (setf v (logior v (ash (aref raw-bytes (+ fp i)) (* 8 i)))))
              (format o "p ~D ~D ~D~%" (car p) (cdr p) v))))))))

;; cross.lisp may come after this file: the patch hook goes in at the first translation.
(defun hook-patches ()
  (when (and (fboundp 'apply-li-const-patches)
             (not (sb-int:encapsulated-p 'apply-li-const-patches 'mvmproof-dump)))
    (sb-int:encapsulate 'apply-li-const-patches 'mvmproof-dump
      (lambda (f raw-bytes image module boot-descriptor &rest r)
        (multiple-value-prog1 (apply f raw-bytes image module boot-descriptor r)
          (dump-patches raw-bytes image boot-descriptor))))))

(sb-int:encapsulate 'modus.mvm.x64::translate-mvm-to-x64 'mvmproof-dump
  (lambda (f bytecode function-table &rest r)
    (hook-patches)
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
