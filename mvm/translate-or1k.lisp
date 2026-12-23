;;;; translate-or1k.lisp - OpenRISC 1000 output for the RISC-V back end
;;;;
;;;; THE OR1K PORT IS THE RV32 TRANSLATOR WITH A DIFFERENT LAST STEP.  Every
;;;; RISC-V instruction the translator emits passes through RV-EMIT-U32, and in
;;;; OR1K mode (*RV-OR1K*) that function no longer writes the word: it hands it
;;;; here, and this file writes the OpenRISC instructions that do the same thing.
;;;; The compiler, the MVM, the register map and every emitter above the word
;;;; level are shared with :riscv32, so a fix in either back end is a fix in
;;;; both, and the arch ladder grades the one translator twice.
;;;;
;;;; The target is HX-Tech's HX3302B dash-cam SoC: OpenRISC 1000, LITTLE-ENDIAN,
;;;; no branch delay slot, 2 MiB of RAM at #x02000000.  Our QEMU fork models it
;;;; as `-cpu hx330x' / `-M hx3302b' (github.com/ynniv/qemu-hx330x).
;;;;
;;;; TWO ADDRESS SPACES.  The translator counts in RISC-V instructions: labels,
;;;; branch offsets, function starts and the literal distances its emitters
;;;; hand-count (`bge t2, t1, 28' skips six instructions) are all VIRTUAL, four
;;;; bytes per RISC-V instruction.  The OpenRISC code is longer -- a branch is a
;;;; compare plus a branch, a sign-extended logical immediate needs a scratch
;;;; register -- so its REAL offsets differ.  The buffer keeps the map from
;;;; virtual instruction index to real byte offset (VMAP), and every PC-relative
;;;; field is resolved through it: backward at once, forward when the target
;;;; index is emitted.  Offsets leaving the translator (the function map, the
;;;; li-const patch sites) are converted to real ones once, at the end
;;;; (OR1K-FINISH-TRANSLATION).  Because RV-BUFFER-POSITION stays virtual, the
;;;; translator's two-pass size check is untouched by any of this.
;;;;
;;;; REGISTERS.  RISC-V x3 (gp) and x4 (tp) are never used by the translator, so
;;;; their OpenRISC homes are the two scratch registers this file's expansions
;;;; need (K1, K2).  r0 must read zero: QEMU makes it so, real silicon needs the
;;;; boot stub to clear it, and nothing here ever writes it (a RISC-V write to x0
;;;; lands in K1).  x1 (ra) is r9, the OpenRISC link register, so a RISC-V call
;;;; is an OpenRISC call.  x2 (sp) is r1 and x8 (fp) is r2, the OpenRISC
;;;; conventions, so a debugger reads them as such.

(in-package :modus.mvm)

(defparameter *or1k-rv-reg*
  (let ((v (make-array 32 :initial-element nil)))
    (setf (aref v 0) 0 (aref v 1) 9 (aref v 2) 1 (aref v 8) 2)
    (loop for x in '(5 6 7 9) for r in '(3 4 5 6) do (setf (aref v x) r))
    (loop for x from 10 to 17 for r in '(7 8 10 11 12 13 14 15)
          do (setf (aref v x) r))
    (loop for x from 18 to 31 for r from 16 do (setf (aref v x) r))
    v)
  "RISC-V register number -> OpenRISC register number.  x3 and x4 have none:
   their registers, r30 and r31, are K1 and K2.")

(defconstant +ok-k1+ 30)
(defconstant +ok-k2+ 31)
(defconstant +ok-lr+ 9)
(defconstant +ok-nop+ #x15000000)
(defconstant +ok-machi-spr+ #x2802)   ; SPR group 5 (MAC), register 2

(defun ok-r (x)
  "The OpenRISC register for a RISC-V register that is READ."
  (or (aref *or1k-rv-reg* x)
      (error "or1k: RISC-V x~D has no OpenRISC home (x3/x4 are the scratch pair)" x)))

(defun ok-w (x)
  "The OpenRISC register for a RISC-V register that is WRITTEN: x0 is a
   discard, so it lands in K1 and r0 stays zero."
  (if (zerop x) +ok-k1+ (ok-r x)))

;;; ------------------------------------------------------------
;;; Real-space writing
;;; ------------------------------------------------------------

(defun ok-put-at (buf pos w)
  (let ((bytes (rv-buffer-bytes buf)))
    (when (>= (+ pos 4) (length bytes))
      (let ((new (make-array (max (* 2 (length bytes)) (+ pos 1024))
                             :element-type '(unsigned-byte 8) :initial-element 0)))
        (replace new bytes)
        (setf (rv-buffer-bytes buf) new
              bytes new)))
    (dotimes (i 4)
      (setf (aref bytes (+ pos i)) (logand (ash w (* i -8)) #xFF)))))

(defun ok-get-at (buf pos)
  (let ((b (rv-buffer-bytes buf)))
    (logior (aref b pos) (ash (aref b (+ pos 1)) 8)
            (ash (aref b (+ pos 2)) 16) (ash (aref b (+ pos 3)) 24))))

(defun ok-put (buf w)
  "Append one OpenRISC word at the real position.  Returns its offset."
  (let ((pos (rv-buffer-rpos buf)))
    (ok-put-at buf pos (logand w #xFFFFFFFF))
    (setf (rv-buffer-rpos buf) (+ pos 4))
    pos))

;;; ------------------------------------------------------------
;;; Encoders (ORBIS32)
;;; ------------------------------------------------------------

(defun ok-alu (low d a b) (logior #xE0000000 (ash d 21) (ash a 16) (ash b 11) low))
(defun ok-imm (op d a i) (logior (ash op 26) (ash d 21) (ash a 16) (logand i #xFFFF)))
(defun ok-store (op a b i)
  (logior (ash op 26) (ash (logand (ash i -11) #x1F) 21) (ash a 16) (ash b 11)
          (logand i #x7FF)))
(defun ok-sf (cond a b) (logior #xE4000000 (ash cond 21) (ash a 16) (ash b 11)))
(defun ok-sfi (cond a i) (logior #xBC000000 (ash cond 21) (ash a 16) (logand i #xFFFF)))
(defun ok-shi (type d a l) (logior #xB8000000 (ash d 21) (ash a 16) (ash type 6) (logand l 63)))

(defun ok-add (d a b) (ok-alu #x000 d a b))
(defun ok-sub (d a b) (ok-alu #x002 d a b))
(defun ok-and (d a b) (ok-alu #x003 d a b))
(defun ok-or  (d a b) (ok-alu #x004 d a b))
(defun ok-xor (d a b) (ok-alu #x005 d a b))
(defun ok-sll (d a b) (ok-alu #x008 d a b))
(defun ok-srl (d a b) (ok-alu #x048 d a b))
(defun ok-sra (d a b) (ok-alu #x088 d a b))
(defun ok-mul (d a b) (ok-alu #x306 d a b))
(defun ok-div (d a b) (ok-alu #x309 d a b))
(defun ok-divu (d a b) (ok-alu #x30A d a b))
(defun ok-muld (a b) (ok-alu #x307 0 a b))
(defun ok-muldu (a b) (ok-alu #x30C 0 a b))
(defun ok-addi (d a i) (ok-imm #x27 d a i))
(defun ok-andi (d a k) (ok-imm #x29 d a k))
(defun ok-ori  (d a k) (ok-imm #x2A d a k))
(defun ok-xori (d a i) (ok-imm #x2B d a i))
(defun ok-movhi (d k) (logior #x18000000 (ash d 21) (logand k #xFFFF)))
(defun ok-mfspr (d a k) (ok-imm #x2D d a k))
(defun ok-mov (d a) (ok-ori d a 0))
(defun ok-j (n) (logand n #x3FFFFFF))
(defun ok-jal (n) (logior #x04000000 (logand n #x3FFFFFF)))
(defun ok-bf (n) (logior #x10000000 (logand n #x3FFFFFF)))
(defun ok-jr (b) (logior #x44000000 (ash b 11)))
(defun ok-jalr (b) (logior #x48000000 (ash b 11)))
(defun ok-sys (k) (logior #x20000000 (logand k #xFFFF)))
(defun ok-trap (k) (logior #x21000000 (logand k #xFFFF)))

;; set-flag condition codes
(defconstant +ok-eq+ 0) (defconstant +ok-ne+ 1)
(defconstant +ok-gtu+ 2) (defconstant +ok-geu+ 3)
(defconstant +ok-ltu+ 4) (defconstant +ok-leu+ 5)
(defconstant +ok-gts+ #xA) (defconstant +ok-ges+ #xB)
(defconstant +ok-lts+ #xC) (defconstant +ok-les+ #xD)

;;; ------------------------------------------------------------
;;; Virtual <-> real
;;; ------------------------------------------------------------

(defun ok-init (buf)
  (unless (rv-buffer-vmap buf)
    (setf (rv-buffer-vmap buf) (make-array 1024 :adjustable t :fill-pointer 0)
          (rv-buffer-vwords buf) (make-array 1024 :adjustable t :fill-pointer 0)
          (rv-buffer-pending buf) (make-hash-table :test 'eql)
          (rv-buffer-fixat buf) (make-hash-table :test 'eql)
          (rv-buffer-auipcs buf) (make-hash-table :test 'eql))))

(defun ok-real (buf vpos)
  "The real byte offset of virtual byte offset VPOS (a RISC-V instruction
   boundary).  The current end of the buffer maps to the real end."
  (ok-init buf)
  (multiple-value-bind (v r) (floor vpos 4)
    (assert (zerop r) () "or1k: virtual offset ~D is not an instruction boundary" vpos)
    (let ((map (rv-buffer-vmap buf)))
      (cond ((< v (fill-pointer map)) (aref map v))
            ((= v (fill-pointer map)) (rv-buffer-rpos buf))
            (t (error "or1k: virtual offset ~D is past the end (~D instructions)"
                      vpos (fill-pointer map)))))))

;;; A FIXUP is a PC-relative field waiting for (or already given) its target:
;;;   #(kind real-pos target-vindex data alive)
;;; :rel26  -- an l.j/l.jal/l.bf word at REAL-POS; its 26-bit word offset.
;;; :auipc  -- an l.movhi/l.ori pair at REAL-POS loading K1 with
;;;            real(target) - DATA, DATA being (base-real . lo).

(defun ok-apply (buf fx)
  (let* ((pos (aref fx 1))
         (tv (aref fx 2))
         (treal (let ((map (rv-buffer-vmap buf)))
                  (if (< tv (fill-pointer map)) (aref map tv) (rv-buffer-rpos buf)))))
    (ecase (aref fx 0)
      (:rel26
       (let ((n (/ (- treal pos) 4)))
         (assert (< (- (ash 1 25)) n (ash 1 25)) () "or1k: branch out of range")
         (ok-put-at buf pos (logior (logand (ok-get-at buf pos) #xFC000000)
                                    (logand n #x3FFFFFF)))))
      (:auipc
       (destructuring-bind (base . lo) (aref fx 3)
         (let ((v (logand (- treal base lo) #xFFFFFFFF)))
           (ok-put-at buf pos (ok-movhi +ok-k1+ (ash v -16)))
           (ok-put-at buf (+ pos 4) (ok-ori +ok-k1+ +ok-k1+ (logand v #xFFFF)))))))))

(defun ok-ref (buf kind pos tv &optional data)
  "Make a fixup and resolve it now if its target is emitted, else on arrival."
  (let ((fx (vector kind pos tv data t))
        (map (rv-buffer-vmap buf)))
    (setf (gethash pos (rv-buffer-fixat buf)) fx)
    (if (< tv (fill-pointer map))
        (ok-apply buf fx)
        (push fx (gethash tv (rv-buffer-pending buf))))
    fx))

(defun ok-kill-range (buf start end)
  (loop for p from start below end by 4
        do (let ((fx (gethash p (rv-buffer-fixat buf))))
             (when fx
               (setf (aref fx 4) nil)
               (remhash p (rv-buffer-fixat buf))))))

(defun ok-resolve-pending (buf v)
  (let ((list (gethash v (rv-buffer-pending buf))))
    (when list
      (remhash v (rv-buffer-pending buf))
      (dolist (fx list)
        (when (aref fx 4) (ok-apply buf fx))))))

;;; ------------------------------------------------------------
;;; AUIPC: PC-relative, and only meaningful with its consumer
;;; ------------------------------------------------------------
;;;
;;; RISC-V builds a PC-relative address as AUIPC rd,hi + (ADDI|JALR|load|store)
;;; with lo(rd).  The target is virtual (auipc + hi<<12 + lo), so its real
;;; address is only known once the consumer -- the NEXT word -- is seen.  The
;;; AUIPC emits a fixed-size sequence that leaves rd = real(target) - lo, so the
;;; consumer's own +lo lands it: `l.jal .+4' reads the PC into r9 (saved in K2
;;; and restored, unless rd IS r9), then K1 = the distance, rd = r9 + K1.
;;; A record per AUIPC: #(vindex rd simm20 movhi-real base-real consumer lo fx)

(defun ok-emit-auipc (buf v rd simm20)
  (let ((d (ok-w rd)) movhi base)
    (if (= d +ok-lr+)
        (progn (ok-put buf (ok-jal 1))
               (setf base (rv-buffer-rpos buf) movhi base)
               (ok-put buf (ok-movhi +ok-k1+ 0))
               (ok-put buf (ok-ori +ok-k1+ +ok-k1+ 0))
               (ok-put buf (ok-add d +ok-lr+ +ok-k1+)))
        (progn (ok-put buf (ok-mov +ok-k2+ +ok-lr+))
               (ok-put buf (ok-jal 1))
               (setf base (rv-buffer-rpos buf) movhi base)
               (ok-put buf (ok-movhi +ok-k1+ 0))
               (ok-put buf (ok-ori +ok-k1+ +ok-k1+ 0))
               (ok-put buf (ok-add d +ok-lr+ +ok-k1+))
               (ok-put buf (ok-mov +ok-lr+ +ok-k2+))))
    (let ((rec (or (gethash v (rv-buffer-auipcs buf))
                   (setf (gethash v (rv-buffer-auipcs buf))
                         (vector v rd simm20 nil nil nil 0 nil)))))
      (setf (aref rec 1) rd (aref rec 2) simm20 (aref rec 3) movhi (aref rec 4) base)
      (if (aref rec 5)
          (ok-auipc-resolve buf rec)      ; re-emitted: its consumer is known
          (setf (rv-buffer-auipc-open buf) rec)))))

(defun ok-auipc-resolve (buf rec)
  (when (aref rec 7) (setf (aref (aref rec 7) 4) nil))
  (let* ((tvpos (+ (* 4 (aref rec 0)) (* 4096 (aref rec 2)) (aref rec 6))))
    (assert (and (>= tvpos 0) (zerop (mod tvpos 4))) ()
            "or1k: AUIPC target ~D is not an instruction boundary" tvpos)
    (setf (aref rec 7)
          (ok-ref buf :auipc (aref rec 3) (/ tvpos 4)
                  (cons (aref rec 4) (aref rec 6))))))

(defun ok-consumer-lo (word rd)
  "If WORD uses RD as its base the way an AUIPC consumer does, its lo12."
  (let ((opc (logand word #x7F))
        (rs1 (logand (ash word -15) 31))
        (f3 (logand (ash word -12) 7)))
    (when (= rs1 rd)
      (case opc
        ((#x13) (and (= f3 0) (ok-sext (ash word -20) 12)))   ; ADDI
        ((#x67 #x03) (ok-sext (ash word -20) 12))             ; JALR, loads
        ((#x23) (ok-sext (logior (ash (ash word -25) 5)
                                 (logand (ash word -7) 31)) 12))))))

(defun ok-close-auipc (buf next-v next-word)
  "Called before NEXT-WORD (or at the end, NEXT-WORD NIL) is emitted."
  (let ((rec (rv-buffer-auipc-open buf)))
    (when rec
      (setf (rv-buffer-auipc-open buf) nil)
      (let ((lo (and next-word (ok-consumer-lo next-word (aref rec 1)))))
        (when lo
          (setf (aref rec 5) next-v)
          (setf (gethash (- -1 next-v) (rv-buffer-auipcs buf)) rec))
        (setf (aref rec 6) (or lo 0))
        (ok-auipc-resolve buf rec)))))

;;; ------------------------------------------------------------
;;; The decoder
;;; ------------------------------------------------------------

(defun ok-sext (x bits)
  (let ((x (logand x (1- (ash 1 bits)))))
    (if (logbitp (1- bits) x) (- x (ash 1 bits)) x)))

(defun ok-setflag-to-reg (buf d)
  "rd = SR[F]: assume 1, and overwrite with 0 unless the flag is set."
  (ok-put buf (ok-addi d 0 1))
  (ok-put buf (ok-bf 2))
  (ok-put buf (ok-addi d 0 0)))

(defun ok-link-to (buf d)
  "d = the real address 16 bytes past the start of this 4-word preamble (the
   instruction after the jump that follows it), r9 preserved."
  (ok-put buf (ok-mov +ok-k2+ +ok-lr+))
  (ok-put buf (ok-jal 1))                       ; r9 = address of the next word
  (ok-put buf (ok-addi d +ok-lr+ 12))           ; = past the jump below
  (ok-put buf (ok-mov +ok-lr+ +ok-k2+)))

(defun ok-unimpl (buf key)
  (rv-note-unimpl key)
  (ok-put buf (ok-trap 1)))

(defun ok-translate (buf v w)
  "Write the OpenRISC equivalent of RISC-V word W, virtual index V."
  (let* ((opc (logand w #x7F))
         (rd (logand (ash w -7) 31))
         (f3 (logand (ash w -12) 7))
         (rs1 (logand (ash w -15) 31))
         (rs2 (logand (ash w -20) 31))
         (f7 (ash w -25))
         (immi (ok-sext (ash w -20) 12)))
    (case opc
      (#x13                                         ; OP-IMM
       (if (and (= rd 0) (member f3 '(0 2 3 4 6 7)))
           (ok-put buf +ok-nop+)
           (let ((d (ok-w rd)) (a (ok-r rs1)))
             (ecase f3
               (0 (ok-put buf (ok-addi d a immi)))
               (2 (ok-put buf (ok-sfi +ok-lts+ a immi)) (ok-setflag-to-reg buf d))
               (3 (ok-put buf (ok-sfi +ok-ltu+ a immi)) (ok-setflag-to-reg buf d))
               (4 (ok-put buf (ok-xori d a immi)))
               ((6 7)
                (if (>= immi 0)
                    (ok-put buf (if (= f3 6) (ok-ori d a immi) (ok-andi d a immi)))
                    (progn (ok-put buf (ok-addi +ok-k1+ 0 immi))
                           (ok-put buf (if (= f3 6) (ok-or d a +ok-k1+)
                                           (ok-and d a +ok-k1+))))))
               (1 (ok-put buf (ok-shi 0 d a (logand (ash w -20) 31))))
               (5 (ok-put buf (ok-shi (if (logbitp 30 w) 2 1) d a
                                      (logand (ash w -20) 31))))))))
      (#x33                                         ; OP
       (let ((d (ok-w rd)) (a (ok-r rs1)) (b (ok-r rs2)))
         (case f7
           (0 (ecase f3
                (0 (ok-put buf (ok-add d a b)))
                (1 (ok-put buf (ok-sll d a b)))
                (2 (ok-put buf (ok-sf +ok-lts+ a b)) (ok-setflag-to-reg buf d))
                (3 (ok-put buf (ok-sf +ok-ltu+ a b)) (ok-setflag-to-reg buf d))
                (4 (ok-put buf (ok-xor d a b)))
                (5 (ok-put buf (ok-srl d a b)))
                (6 (ok-put buf (ok-or d a b)))
                (7 (ok-put buf (ok-and d a b)))))
           (#x20 (ecase f3
                   (0 (ok-put buf (ok-sub d a b)))
                   (5 (ok-put buf (ok-sra d a b)))))
           (1 (ecase f3
                (0 (ok-put buf (ok-mul d a b)))
                (1 (ok-put buf (ok-muld a b))
                   (ok-put buf (ok-mfspr d 0 +ok-machi-spr+)))
                (3 (ok-put buf (ok-muldu a b))
                   (ok-put buf (ok-mfspr d 0 +ok-machi-spr+)))
                (2 (ok-unimpl buf #x20033))          ; MULHSU
                (4 (ok-put buf (ok-div d a b)))
                (5 (ok-put buf (ok-divu d a b)))
                ((6 7)
                 (ok-put buf (if (= f3 6) (ok-div +ok-k1+ a b) (ok-divu +ok-k1+ a b)))
                 (ok-put buf (ok-mul +ok-k1+ +ok-k1+ b))
                 (ok-put buf (ok-sub d a +ok-k1+)))))
           (t (error "or1k: OP funct7 #x~X" f7)))))
      (#x37                                         ; LUI -- always two words
       (let ((d (ok-w rd)) (val (logand w #xFFFFF000)))
         (ok-put buf (ok-movhi d (ash val -16)))
         (ok-put buf (ok-ori d d (logand val #xFFFF)))))
      (#x17                                         ; AUIPC
       (ok-emit-auipc buf v rd (ok-sext (ash w -12) 20)))
      (#x03                                         ; LOAD
       (ok-put buf (ok-imm (ecase f3 (0 #x24) (1 #x26) (2 #x21) (4 #x23) (5 #x25))
                           (ok-w rd) (ok-r rs1) immi)))
      (#x23                                         ; STORE
       (ok-put buf (ok-store (ecase f3 (0 #x36) (1 #x37) (2 #x35))
                             (ok-r rs1) (ok-r rs2)
                             (ok-sext (logior (ash f7 5) rd) 12))))
      (#x63                                         ; BRANCH
       (let* ((off (ok-sext (logior (ash (ldb (byte 1 31) w) 12)
                                    (ash (ldb (byte 1 7) w) 11)
                                    (ash (ldb (byte 6 25) w) 5)
                                    (ash (ldb (byte 4 8) w) 1))
                            13))
              (a (ok-r rs1)) (b (ok-r rs2)))
         (ok-put buf (ok-sf (ecase f3
                              (0 +ok-eq+) (1 +ok-ne+) (4 +ok-lts+)
                              (5 +ok-ges+) (6 +ok-ltu+) (7 +ok-geu+))
                            a b))
         (ok-ref buf :rel26 (ok-put buf (ok-bf 0)) (+ v (/ off 4)))))
      (#x6F                                         ; JAL
       (let ((tv (+ v (/ (ok-sext (logior (ash (ldb (byte 1 31) w) 20)
                                          (ash (ldb (byte 8 12) w) 12)
                                          (ash (ldb (byte 1 20) w) 11)
                                          (ash (ldb (byte 10 21) w) 1))
                                  21)
                         4))))
         (case rd
           (0 (ok-ref buf :rel26 (ok-put buf (ok-j 0)) tv))
           (1 (ok-ref buf :rel26 (ok-put buf (ok-jal 0)) tv))
           (t (ok-link-to buf (ok-w rd))
              (ok-ref buf :rel26 (ok-put buf (ok-j 0)) tv)))))
      (#x67                                         ; JALR
       (let ((target (ok-r rs1)))
         (unless (zerop immi)
           (ok-put buf (ok-addi +ok-k1+ target immi))
           (setf target +ok-k1+))
         (case rd
           (0 (ok-put buf (ok-jr target)))
           (1 (ok-put buf (ok-jalr target)))
           (t (unless (= target +ok-k1+)
                (ok-put buf (ok-mov +ok-k1+ target)))
              (ok-link-to buf (ok-w rd))
              (ok-put buf (ok-jr +ok-k1+))))))
      (#x0F (ok-put buf +ok-nop+))                  ; FENCE / FENCE.I
      (#x73                                         ; SYSTEM
       (cond ((= w #x00000073) (ok-put buf (ok-sys 0)))       ; ECALL
             ((= w #x00100073) (ok-put buf (ok-trap 0)))      ; EBREAK
             ((= w #x10500073) (ok-put buf +ok-nop+))         ; WFI
             ((/= f3 0)                                       ; CSRxx
              (rv-note-unimpl #x20073)
              (ok-put buf (if (zerop rd) +ok-nop+ (ok-addi (ok-w rd) 0 0))))
             (t (error "or1k: SYSTEM word #x~8,'0X" w))))
      (#x2F                                         ; AMO -- single core: plain
       (unless (and (= f3 2) (= (ash w -27) 1))
         (error "or1k: AMO word #x~8,'0X" w))
       (ok-put buf (ok-imm #x21 +ok-k1+ (ok-r rs1) 0))
       (ok-put buf (ok-store #x35 (ok-r rs1) (ok-r rs2) 0))
       (if (zerop rd) (ok-put buf +ok-nop+) (ok-put buf (ok-mov (ok-w rd) +ok-k1+))))
      ((#x07 #x27 #x43 #x47 #x4B #x4F #x53)        ; F/D: no FPU yet
       (ok-unimpl buf (+ #x20000 opc)))
      (t (error "or1k: no translation for RISC-V word #x~8,'0X" w)))))

;;; ------------------------------------------------------------
;;; Entry points from translate-riscv.lisp
;;; ------------------------------------------------------------

(defun ok-begin (buf word)
  "Start virtual instruction (RV-BUFFER-POSITION): map it, close an open AUIPC
   against it, and resolve everything that was waiting for it."
  (ok-init buf)
  (let ((v (floor (rv-buffer-position buf) 4))
        (map (rv-buffer-vmap buf)))
    (assert (= v (fill-pointer map)) () "or1k: virtual map out of step at ~D" v)
    (vector-push-extend (rv-buffer-rpos buf) map)
    (vector-push-extend word (rv-buffer-vwords buf))
    (ok-close-auipc buf v word)
    (ok-resolve-pending buf v)
    v))

(defun or1k-emit-rv (buf word)
  "RV-EMIT-U32 in OR1K mode."
  (let ((v (ok-begin buf word)))
    (ok-translate buf v word)
    (incf (rv-buffer-position buf) 4)))

(defun or1k-emit-data (buf word)
  "A data word in the code stream: copied, one virtual word to one real one."
  (ok-begin buf word)
  (ok-put buf word)
  (incf (rv-buffer-position buf) 4))

(defun or1k-read-word (buf vpos)
  (ok-init buf)
  (aref (rv-buffer-vwords buf) (floor vpos 4)))

(defun or1k-rewrite-word (buf vpos word)
  "Replace the RISC-V word at VPOS and re-translate it in place.  Its OpenRISC
   expansion must keep its size: every patched field (a branch or jump offset,
   an ADDI immediate) is one whose expansion does not depend on it."
  (let* ((v (floor vpos 4))
         (map (rv-buffer-vmap buf))
         (start (aref map v))
         (end (if (< (1+ v) (fill-pointer map)) (aref map (1+ v)) (rv-buffer-rpos buf)))
         (saved (rv-buffer-rpos buf)))
    (setf (aref (rv-buffer-vwords buf) v) word)
    (ok-kill-range buf start end)
    (setf (rv-buffer-rpos buf) start)
    (ok-translate buf v word)
    (assert (= (rv-buffer-rpos buf) end) ()
            "or1k: re-translating #x~8,'0X at ~D changed its size (~D -> ~D bytes)"
            word vpos (- end start) (- (rv-buffer-rpos buf) start))
    (setf (rv-buffer-rpos buf) saved)
    ;; an AUIPC's consumer carries its lo12: re-resolve the pair
    (let ((rec (gethash (- -1 v) (rv-buffer-auipcs buf))))
      (when rec
        (setf (aref rec 6) (or (ok-consumer-lo word (aref rec 1)) 0))
        (ok-auipc-resolve buf rec)))))

(defun or1k-finish (buf)
  "Resolve what was waiting for the end of the buffer.  Idempotent."
  (when (rv-buffer-vmap buf)
    (ok-close-auipc buf (fill-pointer (rv-buffer-vmap buf)) nil)
    (ok-resolve-pending buf (fill-pointer (rv-buffer-vmap buf)))
    (let ((left 0))
      (maphash (lambda (k l) (declare (ignore k))
                 (incf left (count-if (lambda (fx) (aref fx 4)) l)))
               (rv-buffer-pending buf))
      (assert (zerop left) () "or1k: ~D branch targets past the end of the code" left))))

(defun or1k-align-real (buf n)
  "Pad the REAL position to N bytes with l.nop, invisibly to the virtual count.
   Function entries must be 16-aligned in the real code (a tagged function
   pointer must not end in the collector's forward tag F), and the virtual
   alignment the translator does says nothing about the real one."
  (loop until (zerop (mod (rv-buffer-rpos buf) n))
        do (ok-put buf +ok-nop+)))

(defvar *or1k-last-buffer* nil
  "The last translation's buffer, for debugging: its VWORDS are the RISC-V
   stream and its VMAP says where each word's OpenRISC landed
   (OR1K-DUMP-LISTING).")

(defun or1k-dump-listing (path &optional (buf *or1k-last-buffer*))
  "Write `virtual real rv-word' per instruction: feed the words to a RISC-V
   disassembler and line them up with the OpenRISC by the real offsets."
  (with-open-file (o path :direction :output :if-exists :supersede)
    (let ((map (rv-buffer-vmap buf)) (words (rv-buffer-vwords buf)))
      (dotimes (v (fill-pointer map))
        (format o "~6,'0X ~6,'0X ~8,'0X~%" (* 4 v) (aref map v) (aref words v))))))

(defun or1k-finish-translation (buf fn-map)
  "Convert what leaves TRANSLATE-MVM-TO-RISCV from virtual offsets to real."
  (setf *or1k-last-buffer* buf)
  (or1k-finish buf)
  (when fn-map
    (maphash (lambda (k vpos) (setf (gethash k fn-map) (ok-real buf vpos))) fn-map))
  (setf *riscv-li-const-patches*
        (mapcar (lambda (e) (cons (ok-real buf (car e)) (cdr e)))
                *riscv-li-const-patches*))
  fn-map)

(defun or1k-buffer-to-bytes (buf)
  (or1k-finish buf)
  (let* ((raw (rv-buffer-bytes buf))
         (len (rv-buffer-rpos buf))
         (result (make-array len)))
    (dotimes (i len result)
      (setf (aref result i) (aref raw i)))))

;;; ------------------------------------------------------------
;;; Install
;;; ------------------------------------------------------------

(defparameter +hx-ram-base+ #x02000000)
(defparameter +hx-globals-base+ #x021E0000
  "The convention-slot block (nargs, cenv, mv-count, jmpbuf, handler stack):
   the same offsets bare riscv64 uses at #x80700000, inside the HX3302B's
   2 MiB.")

(defun install-or1k-translator ()
  "The RV32 translator with OpenRISC output, bare metal on the HX3302B."
  (install-riscv32-translator)
  (riscv-set-linux-mode nil)
  (setf *rv-or1k* t)
  (let ((base +hx-globals-base+))
    (setf *rv-globals-base*          base
          *rv-jmpbuf-addr*           (+ base #x180)
          *rv-longjmp-scratch-addr*  (+ base #x300)
          *rv-pending-fault-addr*    (+ base #xCB0)
          *rv-hstack-depth-addr*     (+ base #x400)
          *rv-hstack-base-addr*      (+ base #x408)
          *rv-hstack-max-depth*      21))
  *target-riscv32*)
