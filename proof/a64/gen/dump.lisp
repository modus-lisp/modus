;;;; dump.lisp -- everything the AArch64 translator does in a real build, for `imgcheck`.
;;;; Loaded INTO a modus build by bin/dump-image, after the translator exists.
;;;;
;;;; For the Nth call of TRANSLATE-MVM-TO-AARCH64 writes OUT.N.txt, and OUT.N.bin once the build has
;;;; resolved the branches (LI-CONST's and FN-ADDR's words are still 0: they are patched later).
;;;; Native positions are word numbers in the whole buffer, boot code included.  The .txt:
;;;;   i OP OPERANDS ... > NEXT @ A B     one instruction: opcode (decimal), operands, the bytecode
;;;;                                      position after it, its native words' start and end.
;;;;                                      A B are "- -" when the translator merged it with others
;;;;   c OFF COUNT A B LABEL              a shared cold call: the COUNT instructions from OFF on are
;;;;                                      the words A to B, which go to the stub at LABEL
;;;;   s LABEL-POS                        a stub begins; its instructions follow as
;;;;   t OP OPERANDS ... @ A B
;;;;   f OFF LEN SLOTS ENT OBJ            one function: bytecode offset and length, frame slots,
;;;;                                      where calls land, where its object points
;;;;   l NAME POS                         a shared routine
(in-package :modus.mvm)

(defvar *dump-n* 0)
(defvar *dump-out* (sb-ext:posix-getenv "A64PROOF_DUMP_OUT"))
(defvar *dump-pos* nil "bytecode offset -> (A . B)")
(defvar *dump-sites* nil)
(defvar *dump-stub* nil "the stub being emitted: its lines, newest first")
(defvar *dump-cold* nil)
(defvar *dump-labels* nil)
(defvar *dump-done* nil "(BUF . BASE) of the last translation, its .bin not yet written")

(sb-int:encapsulate 'translate-mvm-insn 'a64proof-dump
  (lambda (f insn buf labels)
    (let ((a (a64-buffer-position buf)))
      (multiple-value-prog1 (funcall f insn buf labels)
        (let ((b (a64-buffer-position buf)))
          (cond (*dump-cold* (push (list insn a b) *dump-cold*))
                (*dump-pos* (setf (svref *dump-pos* (decoded-mvm-insn-offset insn)) (cons a b)))))))))

(sb-int:encapsulate 'a64-emit-cold-call-site 'a64proof-dump
  (lambda (f buf tail count target key labels)
    (let ((a (a64-buffer-position buf)))
      (multiple-value-prog1 (funcall f buf tail count target key labels)
        (when *dump-pos*
          (push (list (decoded-mvm-insn-offset (car tail)) count a (a64-buffer-position buf)
                      (cadr (assoc key *a64-cold-stubs* :test #'equal)))
                *dump-sites*))))))

(sb-int:encapsulate 'a64-emit-cold-stubs 'a64proof-dump
  (lambda (f buf)
    (setf *dump-stub* (reverse *a64-cold-stubs*))
    (let ((*dump-cold* (list :stubs)))
      (multiple-value-prog1 (funcall f buf)
        (setf *dump-cold* (cdr (reverse *dump-cold*)))
        (setf *dump-stub* (list (mapcar (lambda (e) (cons (cadr e) (length (caddr e)))) *dump-stub*) *dump-cold*))))))

(sb-int:encapsulate 'a64-emit-mark-subs 'a64proof-dump
  (lambda (f buf)
    (push (cons "markstart" *a64-mark-start-label*) *dump-labels*)
    (push (cons "markcons" *a64-mark-cons-label*) *dump-labels*)
    (funcall f buf)))
(sb-int:encapsulate 'a64-emit-shared-store-guard-sub 'a64proof-dump
  (lambda (f buf label) (push (cons "ssg" label) *dump-labels*) (funcall f buf label)))
(sb-int:encapsulate 'a64-emit-card-mark-sub 'a64proof-dump
  (lambda (f buf labels)
    (loop for l in (if (listp labels) labels (list labels)) for i from 0
          do (push (cons (format nil "card~D" i) l) *dump-labels*))
    (funcall f buf labels)))

(defun dump-tables (o buf bytecode function-table entries)
  (flet ((pos (l) (gethash l (a64-buffer-labels buf))))
    (let ((p 0) (n (length bytecode)))
      (loop while (< p n)
            do (let* ((i (%a64-decode-one bytecode p)) (r (svref *dump-pos* p))
                      (next (+ p (decoded-mvm-insn-size i))))
                 (format o "i ~D~{ ~D~} > ~D @ ~A ~A~%" (decoded-mvm-insn-opcode i) (decoded-mvm-insn-operands i)
                         next (if r (car r) "-") (if r (cdr r) "-"))
                 (setf p next))))
    (dolist (s (reverse *dump-sites*))
      (destructuring-bind (off count a b label) s (format o "c ~D ~D ~D ~D ~D~%" off count a b (pos label))))
    (when *dump-stub*
      (let ((l (second *dump-stub*)))
        (loop for (label . n) in (first *dump-stub*)
              do (format o "s ~D~%" (pos label))
                 (dotimes (k n)
                   (destructuring-bind (i a b) (pop l)
                     (format o "t ~D~{ ~D~} @ ~D ~D~%" (decoded-mvm-insn-opcode i) (decoded-mvm-insn-operands i) a b))))))
    (let ((offs nil))
      (maphash (lambda (k v) (declare (ignore k)) (pushnew v offs)) function-table)
      (setf offs (sort (remove-duplicates offs) #'<))
      (loop for (off next) on offs
            do (let* ((i (and (< off (length bytecode)) (%a64-decode-one bytecode off)))
                      (code (and i (= (decoded-mvm-insn-opcode i) +op-trap+) (first (decoded-mvm-insn-operands i))))
                      (obj (gethash off entries)))
                 (when obj
                   (setf obj (+ *aarch64-translated-start-idx* (ash obj -2)))
                   (format o "f ~D ~D ~D ~D ~D~%" off (- (or next (length bytecode)) off)
                           (if (and code (frame-enter-code-p code)) (frame-enter-slots code) -1)
                           (if *aarch64-no-call-pad* obj (- obj 4)) obj)))))
    (loop for (n . l) in *dump-labels*
          when l do (format o "l ~A ~A~%" n (pos l)))))

(sb-int:encapsulate 'translate-mvm-to-aarch64 'a64proof-dump
  (lambda (f bytecode function-table)
    (let ((base (format nil "~A.~D" *dump-out* (incf *dump-n*))))
      (setf *dump-pos* (make-array (+ 1 (length bytecode)) :initial-element nil)
            *dump-sites* nil *dump-stub* nil *dump-labels* nil)
      (let ((vals (multiple-value-list (funcall f bytecode function-table))))
        (when function-table
          (with-open-file (o (format nil "~A.txt" base) :direction :output :if-exists :supersede)
            (dump-tables o (first vals) bytecode function-table (second vals)))
          (setf *dump-done* (cons (first vals) base)))
        (setf *dump-pos* nil)
        (values-list vals)))))

(sb-int:encapsulate 'a64-resolve-fixups 'a64proof-dump
  (lambda (f buf &rest r)
    (multiple-value-prog1 (apply f buf r)
      (when (and *dump-done* (eq buf (car *dump-done*)))
        (with-open-file (b (format nil "~A.bin" (cdr *dump-done*)) :direction :output :if-exists :supersede
                                                                   :element-type '(unsigned-byte 8))
          (let ((code (a64-buffer-code buf)))
            (dotimes (i (a64-buffer-position buf))
              (let ((w (aref code i)))
                (dotimes (k 4) (write-byte (ldb (byte 8 (* 8 k)) w) b))))))
        (setf *dump-done* nil)))))
