;;;; native-bignum-x64.lisp -- the bignum kernel's inner loops as KERNEL kinds 7-10 (hosted
;;;; x86-64 only; mvm/x64-kernels/limbs-*.s).  These replace cl-eval's definitions of the same
;;;; names (MODUS.RUNTIME's: qualified, this is read in MODUS-INT), last-defun-wins; what each does is said there.  Every value stored is a fixnum, so no
;;;; store needs a barrier: in the Lisp loops that, and locals kept in the frame, was 11 ns a limb
;;;; of a step that is 1.5.

(declaim (optimize (safety 0)))

(defun %limb-run-p (off len k)
  "True when a run's offsets and count fit its one packed operand, 20 bits each: the Lisp loops
   take the numbers past 2^20 limbs."
  (declare (fixnum off len k))
  (< (logior off (logior len k)) 1048576))

(defun %limbs-mul-run (v off len d out k)
  "OUT[K ..] := (V OFF LEN) * D; the carry limb."
  (declare (fixnum off len d k))
  (%kernel v (%fixnum-+ off (%fixnum-+ (ash k 20) (ash len 40))) d out 7))

(defun %limbs-add-run (v off len d out k)
  "OUT[K ..] += (V OFF LEN) * D; the carry limb."
  (declare (fixnum off len d k))
  (%kernel v (%fixnum-+ off (%fixnum-+ (ash k 20) (ash len 40))) d out 8))

(defun %limbs-sub-run (v off len d out k)
  "OUT[K ..] -= (V OFF LEN) * D; the limb still to subtract at K + LEN."
  (declare (fixnum off len d k))
  (%kernel v (%fixnum-+ off (%fixnum-+ (ash k 20) (ash len 40))) d out 9))

(defun %limbs-div-run (v off len d out k)
  "OUT[K ..] := (V OFF LEN) / D; the remainder."
  (declare (fixnum off len d k))
  (%kernel v (%fixnum-+ off (%fixnum-+ (ash k 20) (ash len 40))) d out 10))

(defun modus.runtime::%limbs-mul-1 (v off len d out k)
  (declare (type simple-vector out) (fixnum off len d k))
  (if (%limb-run-p off len k)
      (setf (svref out (%fixnum-+ k len)) (the fixnum (%limbs-mul-run v off len d out k)))
      (modus.runtime::%limbs-mul-1-loop v off len d out k)))

(defun modus.runtime::%limbs-mul-add-1 (v off len d out k)
  (declare (type simple-vector out) (fixnum off len d k))
  (if (%limb-run-p off len k)
      (setf (svref out (%fixnum-+ k len)) (the fixnum (%limbs-add-run v off len d out k)))
      (modus.runtime::%limbs-mul-add-1-loop v off len d out k)))

(defun modus.runtime::%mag-add (sign av ao al bv bo bl)
  (declare (fixnum ao al bo bl))
  (cond
    ((< al bl) (modus.runtime::%mag-add sign bv bo bl av ao al))
    ((not (%limb-run-p ao (%fixnum-+ al 2) bo)) (modus.runtime::%mag-add-loop sign av ao al bv bo bl))
    (t (let ((out (make-array (%fixnum-+ al 3))) (c 0) (k (%fixnum-+ bl 2)))
         (declare (type simple-vector out) (fixnum c k))
         (%limbs-mul-run av ao al 1 out 2)
         (setq c (%limbs-add-run bv bo bl 1 out 2))
         (loop (when (eq c 0) (return nil))       ; OUT's top limb is 0: it stops there
           (let ((s (%fixnum-+ (svref out k) 1)))
             (declare (fixnum s))
             (setf (svref out k) (logand s +fixnum-max+))
             (when (>= s 0) (return nil)))
           (setq k (%fixnum-+ k 1)))
         (modus.runtime::%mag-result sign out (%fixnum-+ al 1))))))

(defun modus.runtime::%mag-sub (sign av ao al bv bo bl)
  (declare (fixnum ao al bo bl))
  (if (not (%limb-run-p ao (%fixnum-+ al 2) bo))
      (modus.runtime::%mag-sub-loop sign av ao al bv bo bl)
      (let ((out (make-array (%fixnum-+ al 2))) (c 0) (k (%fixnum-+ bl 2)))
        (declare (type simple-vector out) (fixnum c k))
        (%limbs-mul-run av ao al 1 out 2)
        (setq c (%limbs-sub-run bv bo bl 1 out 2))
        (loop (when (eq c 0) (return nil))        ; A >= B: a limb above takes it
          (let ((d (%fixnum-- (svref out k) 1)))
            (declare (fixnum d))
            (setf (svref out k) (logand d +fixnum-max+))
            (when (>= d 0) (return nil)))
          (setq k (%fixnum-+ k 1)))
        (modus.runtime::%mag-result sign out al))))

(defun modus.runtime::%one-pass-divisor-max (len)
  (declare (fixnum len))
  (if (< len 1000000) +fixnum-max+ +half-limb-mask+))

(defun modus.runtime::%mag-divmod-small (v off len d)
  (declare (fixnum off len d))
  (if (not (%limb-run-p off len 0))
      (modus.runtime::%mag-divmod-small-loop v off len d)
      (let* ((out (make-array (%fixnum-+ len 1))) (r (%limbs-div-run v off len d out 0)))
        (values out (modus.runtime::%mag-trim out 0 len) r))))

(defun modus.runtime::%mag-divmod (av ao al bv bo bl)
  "Knuth's Algorithm D (TAOCP 2, 4.3.1) on whole limbs.  A divisor of one limb comes here only
   when A is past a run."
  (declare (fixnum ao al bo bl) (type simple-vector bv))
  (if (or (not (%limb-run-p ao (%fixnum-+ al 4) bo)) (< bl 2))
      (modus.runtime::%mag-divmod-loop av ao al bv bo bl)
      ;; D1: both times 2^BITS, which sets the divisor's top bit
      (let* ((bits (%fixnum-- 62 (modus.runtime::%fixnum-integer-length (svref bv (%fixnum-+ bo (%fixnum-- bl 1))))))
             (p (modus.runtime::%pow2-limb bits)) (m (%fixnum-- al bl))
             (u (make-array (%fixnum-+ al 3))) (v (make-array (%fixnum-+ bl 1)))
             (q (make-array (%fixnum-+ m 3))) (two (make-array 2)) (j m))
        (declare (type simple-vector u v q two) (fixnum bits p m j))
        (setf (svref u (%fixnum-+ al 2)) (the fixnum (%limbs-mul-run av ao al p u 2)))
        (%limbs-mul-run bv bo bl p v 0)
        (let ((vtop (svref v (%fixnum-- bl 1))) (vnext (svref v (%fixnum-- bl 2))))
          (declare (fixnum vtop vnext))
          (loop (when (< j 0) (return nil))
            (let* ((k (%fixnum-+ j (%fixnum-+ bl 2)))     ; U's limb above the divisor's top one
                   (uh (svref u k)) (ul (svref u (%fixnum-- k 2)))
                   (qhat +fixnum-max+) (rhat 0))
              (declare (fixnum k uh ul qhat rhat))
              ;; D3: the quotient of the top two limbs by VTOP, corrected by the third
              (if (>= uh vtop)
                  (setq rhat (%fixnum-+ (svref u (%fixnum-- k 1)) vtop))  ; UH = VTOP, QHAT = B - 1
                  (progn (setq rhat (%limbs-div-run u (%fixnum-- k 1) 2 vtop two 0))
                         (setq qhat (svref two 0))))
              (loop
                (when (< rhat 0) (return nil))            ; RHAT >= B: nothing left to correct
                (let ((hi (%mul-split-hi qhat vnext 62)))
                  (declare (fixnum hi))
                  (when (or (< hi rhat)
                            (and (eq hi rhat) (<= (the fixnum (%mul-split-lo qhat vnext 62)) ul)))
                    (return nil)))
                (setq qhat (%fixnum-- qhat 1))
                (setq rhat (%fixnum-+ rhat vtop)))
              ;; D4
              (let ((top (%fixnum-- uh (the fixnum (%limbs-sub-run v 0 bl qhat u (%fixnum-+ j 2))))))
                (declare (fixnum top))
                (when (< top 0)                           ; D6: one too many
                  (setq qhat (%fixnum-- qhat 1))
                  (setq top (%fixnum-+ top (the fixnum (%limbs-add-run v 0 bl 1 u (%fixnum-+ j 2))))))
                (setf (svref u k) (logand top +fixnum-max+)))
              (setf (svref q (%fixnum-+ j 2)) qhat))
            (setq j (%fixnum-- j 1))))
        ;; D8: the remainder is U / 2^BITS: times 2^(62 - BITS), one limb down
        (let ((r (make-array (%fixnum-+ bl 3))))
          (declare (type simple-vector r))
          (if (eq bits 0)
              (%limbs-mul-run u 2 bl 1 r 2)
              (setf (svref r (%fixnum-+ bl 1))
                    (the fixnum (%limbs-mul-run u 2 bl (modus.runtime::%pow2-limb (%fixnum-- 62 bits)) r 1))))
          (values (modus.runtime::%mag-result 1 q (%fixnum-+ m 1)) (modus.runtime::%mag-result 1 r bl))))))

(declaim (optimize (safety 1)))
