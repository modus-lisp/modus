;;;; census.lisp -- which slice templates a real build translates, and where the known-bad
;;;; register patterns occur.  Loaded INTO a modus build, after the x64 translator exists:
;;;;
;;;;   bin/census MODUS-DIR OUT        (copies build-generic-cli.lisp, adds a load of this file)
;;;;
;;;; Wraps MODUS.MVM.X64::TRANSLATE-INSTRUCTION; at exit writes OUT (env MVMPROOF_CENSUS_OUT):
;;;; per-opcode counts, then one line per site of a pattern a theorem excludes:
;;;;   alias  OP d a b fn      ALU (add sub adds subs and or xor): phys b = dest d, a /= b
;;;;   mulb   d a b fn         mul: phys b = dest d
;;;;   divvr  OP d a b fn      div/mod: b = VR, a /= VR
;;;;   cmpvr  OP a b fn        cmp/test: VR against a spilled vreg
;;;;   tstal  a imm fn         test-imm through RAX with imm 128..255
;;;;   shl64  d s n fn         shl by 64 or more
;;;;   arefvr d o i fn         aref with the object in VR (the index goes through RAX first)
;;;;   typvn  OP d s fn        consp/atom writing VN
;;;;   setvr  OP d [idx] s fn  setcar/setcdr/obj-set: one of object, value in VR and the other spilled
;;;;   consvr d a b fn         cons: the car spilled (loaded through RAX first) and the cdr in VR
;;;;   asetvr o i s fn         aset with the object or the value in VR
;;;; and, for every conditional branch on flags, the opcodes between it and the last compare
;;;; (flag-setting op) before it in the function, as counts: "flags SETTER BRANCH [OP ...] n"
;;;; -- with the collector on, the tagged stores and the allocations lose the flags.
(in-package :modus.mvm)

(defvar *census-counts* (make-hash-table))
(defvar *census-sites* nil)

;; the setter since which nothing but *FLAG-BETWEEN* (newest first) was translated, or NIL
(defvar *flag-setter* nil)
(defvar *flag-between* nil)
(defvar *flag-fn* nil)
(defvar *flag-seqs* (make-hash-table :test 'equal))
(defun census-flags (op)
  (let ((fn modus.mvm.x64::*x64-cur-fn-name*))
    (unless (eq fn *flag-fn*) (setf *flag-fn* fn *flag-setter* nil *flag-between* nil))
    (cond
      ((member op (list +op-cmp+ +op-test+ +op-cmp-imm+ +op-test-imm+ +op-adds+ +op-subs+))
       (setf *flag-setter* op *flag-between* nil))
      ((member op (list +op-beq+ +op-bne+ +op-blt+ +op-bge+ +op-ble+ +op-bgt+ +op-bvs+))
       (incf (gethash (list* *flag-setter* op (reverse *flag-between*)) *flag-seqs* 0)))
      (t (push op *flag-between*)))))

(defun census-phys (v)
  (case v (0 6) (1 7) (2 8) (3 9) (4 3) (5 1) (6 2) (7 10) (8 11) (16 0) (17 12) (18 14) (19 15)))
(defun census-dest (v) (or (census-phys v) 0))
(defun census-spilled (v) (<= 9 v 15))

(defun census-note (op operands)
  (incf (gethash op *census-counts* 0))
  (census-flags op)
  (let ((fn modus.mvm.x64::*x64-cur-fn-name*))
    (flet ((site (&rest l) (push (format nil "~{~(~A~)~^ ~} fn=~S" l fn) *census-sites*)))
      (cond
        ((member op (list +op-add+ +op-sub+ +op-adds+ +op-subs+ +op-and+ +op-or+ +op-xor+))
         (destructuring-bind (d a b) operands
           (when (and (census-phys b) (= (census-phys b) (census-dest d)) (/= a b))
             (site "alias" (format nil "~2,'0X" op) d a b))))
        ((= op +op-mul+)
         (destructuring-bind (d a b) operands
           (when (and (census-phys b) (= (census-phys b) (census-dest d)))
             (site "mulb" d a b))))
        ((member op (list +op-div+ +op-mod+))
         (destructuring-bind (d a b) operands
           (when (and (= b 16) (/= a 16))
             (site "divvr" (format nil "~2,'0X" op) d a b))))
        ((member op (list +op-cmp+ +op-test+))
         (destructuring-bind (a b) operands
           (when (or (and (= a 16) (census-spilled b)) (and (= b 16) (census-spilled a)))
             (site "cmpvr" (format nil "~2,'0X" op) a b))))
        ((= op +op-test-imm+)
         (destructuring-bind (a imm) operands
           (when (and (= (census-dest a) 0) (<= 128 (logand imm #xFFFFFFFF) 255))
             (site "tstal" a imm))))
        ((= op +op-shl+)
         (destructuring-bind (d s n) operands
           (when (>= n 64) (site "shl64" d s n))))
        ((= op +op-aref+)
         (destructuring-bind (d o i) operands
           (when (= o 16) (site "arefvr" d o i))))
        ((member op (list +op-setcar+ +op-setcdr+ +op-obj-set+))
         (let ((d (first operands)) (v (car (last operands))))
           (when (or (and (= d 16) (census-spilled v)) (and (= v 16) (census-spilled d)))
             (apply #'site "setvr" (format nil "~2,'0X" op) operands))))
        ((= op +op-cons+)
         (destructuring-bind (d a b) operands
           (when (and (census-spilled a) (= b 16)) (site "consvr" d a b))))
        ((= op +op-aset+)
         (destructuring-bind (ob i v) operands
           (when (or (= ob 16) (= v 16)) (site "asetvr" ob i v))))
        ((member op (list +op-consp+ +op-atom+))
         (destructuring-bind (d s) operands
           (when (= d 19) (site "typvn" (format nil "~2,'0X" op) d s))))))))

(sb-int:encapsulate 'modus.mvm.x64::translate-instruction 'mvmproof-census
  (lambda (f state op operands next)
    (ignore-errors (census-note op operands))
    (funcall f state op operands next)))

(push (lambda ()
        (with-open-file (o (sb-ext:posix-getenv "MVMPROOF_CENSUS_OUT") :direction :output
                           :if-exists :supersede)
          (format o "# opcode(hex) count~%")
          (let ((l nil))
            (maphash (lambda (k v) (push (cons k v) l)) *census-counts*)
            (dolist (p (sort l #'< :key #'car)) (format o "~2,'0X ~D~%" (car p) (cdr p))))
          (maphash (lambda (k v) (format o "flags ~:[none~;~:*~2,'0X~] ~2,'0X [~{~2,'0X~^ ~}] ~D~%"
                                         (first k) (second k) (cddr k) v))
                   *flag-seqs*)
          (format o "# sites of patterns a theorem excludes~%")
          (dolist (s (reverse *census-sites*)) (format o "~A~%" s))))
      sb-ext:*exit-hooks*)
