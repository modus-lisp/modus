;;;; x64-asm-host.lisp - MODUS.ASM's encoders for code the HOST builds and no image runs
;;;;
;;;; More of mvm/x64-asm.lisp's instruction encoder: the same package, the same code
;;;; buffer, the same EMIT-BYTE / REG-INFO / label fixups.  It adds what firmware and boot
;;;; code need and the translator does not -- system instructions (LIDT, control-register and MSR
;;;; moves, VMGEXIT, PVALIDATE), memory operands with an index, an absolute address or a
;;;; RIP-relative label, byte and word stores, and ALU / shift forms at the operand size of
;;;; the register named (x64-asm.lisp's own ALU-immediate and shift forms are always 64-bit).
;;;; Users: scripts/snp-stage0-builder.lisp and snp-stage0-payload.lisp, through scripts/snp-asm.lisp.
;;;;
;;;; A separate file only because x64-asm.lisp is baked into every x86-64 image (the JIT),
;;;; and nothing here is needed there: lib/load-mvm.lisp loads this on the build host, no
;;;; build bakes it, and no image changes.  (So on a modus host, which uses its own baked
;;;; MODUS.ASM, these are not present.)
;;;;
;;;; Checked: test/snp/asm-host.lisp encodes a battery of every form here, edge cases
;;;; included (RSP/R12 and RBP/R13 bases, extended registers, absolute, RIP), and requires
;;;; GNU as and llvm-mc to produce the same bytes from its AT&T rendering.
;;;;
;;;; A memory operand is a list (:MEM BASE DISP [INDEX SCALE]):
;;;;   BASE  a 64-bit register, NIL (absolute: DISP is the address), or :RIP (DISP is a
;;;;         LABEL, or the buffer position of the target)
;;;;   INDEX a 64-bit register, SCALE 1/2/4/8.
;;;; The operand size comes from the register an instruction names, or is given (8/16/32/64).

(in-package :modus.asm)

(defun %mem-p (x) (and (consp x) (eq (car x) :mem)))
(defun %mem-base (m) (second m))
(defun %mem-disp (m) (or (third m) 0))
(defun %mem-index (m) (fourth m))
(defun %mem-scale (m) (or (fifth m) 1))

(defun %reg-num (reg) (second (reg-info reg)))

(defun %emit-op-prefix (buf size reg rm)
  "The operand-size prefix and REX for an instruction of SIZE whose ModR/M.reg names REG
   (a register, or NIL for an opcode extension) and whose r/m is RM (a register or memory
   operand)."
  (when (= size 16) (emit-byte buf #x66))
  (let* ((w (= size 64))
         (r (and reg (>= (%reg-num reg) 8)))
         (x (and (%mem-p rm) (%mem-index rm) (>= (%reg-num (%mem-index rm)) 8)))
         (b (cond ((%mem-p rm) (and (%mem-base rm) (not (eq (%mem-base rm) :rip))
                                    (>= (%reg-num (%mem-base rm)) 8)))
                  (rm (>= (%reg-num rm) 8))))
         (byte-reg (or (and reg (= (reg-size reg) 8) (fourth (reg-info reg)))
                       (and rm (not (%mem-p rm)) (= (reg-size rm) 8) (fourth (reg-info rm))))))
    (when (or w r x b byte-reg)
      (emit-byte buf (asm-rex-prefix w r x b)))))

(defun %emit-rm (buf reg-field rm &optional (imm-bytes 0))
  "ModR/M (+ SIB, + displacement) for /REG-FIELD with r/m RM.  IMM-BYTES is the size of an
   immediate that follows, which a RIP-relative displacement must count."
  (if (not (%mem-p rm))
      (emit-byte buf (asm-modrm #b11 reg-field (reg-code rm)))
      (let ((base (%mem-base rm)) (disp (%mem-disp rm)) (index (%mem-index rm)))
        (cond
          ((eq base :rip)
           (emit-byte buf (asm-modrm #b00 reg-field 5))
           (if (label-p disp)
               (progn
                 (assert (zerop imm-bytes) () "a RIP label operand cannot precede an immediate")
                 (emit-label-ref-rel32 buf disp))
               (emit-s32 buf (- disp (+ (code-buffer-position buf) 4 imm-bytes)))))
          ((null base)                    ; absolute: SIB with no base and no index
           (emit-byte buf (asm-modrm #b00 reg-field 4))
           (emit-byte buf (if index
                              (logior (ash (position (%mem-scale rm) '(1 2 4 8)) 6)
                                      (ash (reg-code index) 3) 5)
                              #x25))
           (emit-s32 buf disp))
          (t
           (let* ((sib (or index (= (reg-code base) 4)))
                  (mod (cond ((and (zerop disp) (/= (reg-code base) 5)) #b00)
                             ((<= -128 disp 127) #b01)
                             (t #b10))))
             (emit-byte buf (asm-modrm mod reg-field (if sib 4 (reg-code base))))
             (when sib
               (emit-byte buf (logior (ash (if index (position (%mem-scale rm) '(1 2 4 8)) 0) 6)
                                      (ash (if index (reg-code index) 4) 3)
                                      (reg-code base))))
             (case mod
               (#b01 (emit-byte buf (logand disp #xFF)))
               (#b10 (emit-s32 buf disp)))))))))

(defun %emit-insn (buf size opcodes reg-or-ext rm &optional (imm-bytes 0))
  "Prefixes, OPCODES, then ModR/M for REG-OR-EXT (a register or an opcode extension 0-7)."
  (%emit-op-prefix buf size (and (symbolp reg-or-ext) reg-or-ext) rm)
  (dolist (o opcodes) (emit-byte buf o))
  (%emit-rm buf (if (symbolp reg-or-ext) (reg-code reg-or-ext) reg-or-ext) rm imm-bytes))

(defun %emit-imm (buf size imm)
  (ecase size
    (8 (emit-byte buf (logand imm #xFF)))
    (16 (emit-u16 buf (logand imm #xFFFF)))
    ((32 64) (emit-u32 buf (logand imm #xFFFFFFFF)))))

(defun %imm8-p (imm) (<= -128 imm 127))

;;; ---- MOV

(defun emit-mov-load (buf reg mem)
  "MOV reg, mem (8/16/32/64 as REG)."
  (let ((size (reg-size reg)))
    (%emit-insn buf size (list (if (= size 8) #x8A #x8B)) reg mem)))

(defun emit-mov-store (buf mem reg)
  "MOV mem, reg (8/16/32/64 as REG)."
  (let ((size (reg-size reg)))
    (%emit-insn buf size (list (if (= size 8) #x88 #x89)) reg mem)))

(defun emit-mov8-reg-reg (buf dst src)
  "MOV dst8, src8."
  (%emit-insn buf 8 '(#x88) src dst))

(defun emit-mov-mem-imm (buf size mem imm)
  "MOV SIZE mem, imm (64: imm32 sign-extended)."
  (when (= size 64) (assert (<= -2147483648 imm 2147483647)))
  (let ((n (if (= size 64) 4 (/ size 8))))
    (%emit-insn buf size (list (if (= size 8) #xC6 #xC7)) 0 mem n)
    (%emit-imm buf size imm)))

(defun emit-lea-mem (buf reg mem)
  "LEA reg, mem."
  (%emit-insn buf (reg-size reg) '(#x8D) reg mem))

(defun emit-movzx-byte (buf reg src)
  "MOVZX reg, r/m8 (SRC an 8-bit register or a memory operand)."
  (%emit-insn buf (reg-size reg) '(#x0F #xB6) reg src))

(defun emit-bswap (buf reg)
  (%emit-op-prefix buf (reg-size reg) nil reg)
  (emit-bytes buf #x0F (+ #xC8 (reg-code reg))))

;;; ---- ALU at the register's size, and with memory operands

(defparameter *alu-ext* '(:add 0 :or 1 :adc 2 :sbb 3 :and 4 :sub 5 :xor 6 :cmp 7))

(defun emit-alu-reg-imm* (buf op reg imm)
  "OP reg, imm at REG's size (x64-asm.lisp's EMIT-op-REG-IMM are always 64-bit)."
  (let ((ext (getf *alu-ext* op)) (size (reg-size reg)))
    (cond ((and (/= size 8) (%imm8-p imm))
           (%emit-insn buf size '(#x83) ext reg) (%emit-imm buf 8 imm))
          ((= (%reg-num reg) 0)           ; AL/AX/EAX/RAX short form
           (%emit-op-prefix buf size nil nil)
           (emit-byte buf (+ (* 8 ext) (if (= size 8) 4 5)))
           (%emit-imm buf size imm))
          (t (%emit-insn buf size (list (if (= size 8) #x80 #x81)) ext reg)
             (%emit-imm buf size imm)))))

(defun emit-alu-mem-imm (buf op size mem imm)
  "OP SIZE mem, imm."
  (let ((ext (getf *alu-ext* op)))
    (cond ((= size 8) (%emit-insn buf 8 '(#x80) ext mem 1) (%emit-imm buf 8 imm))
          ((%imm8-p imm) (%emit-insn buf size '(#x83) ext mem 1) (%emit-imm buf 8 imm))
          (t (%emit-insn buf size '(#x81) ext mem (if (= size 16) 2 4))
             (%emit-imm buf size imm)))))

(defun emit-alu-reg-mem (buf op reg mem)
  "OP reg, mem."
  (let ((ext (getf *alu-ext* op)) (size (reg-size reg)))
    (%emit-insn buf size (list (+ (* 8 ext) (if (= size 8) 2 3))) reg mem)))

(defun emit-alu-mem-reg (buf op mem reg)
  "OP mem, reg."
  (let ((ext (getf *alu-ext* op)) (size (reg-size reg)))
    (%emit-insn buf size (list (+ (* 8 ext) (if (= size 8) 0 1))) reg mem)))

(defun emit-test-reg-imm* (buf reg imm)
  "TEST reg, imm at REG's size (x64-asm.lisp's EMIT-TEST-REG-IMM is 64-bit, or TEST AL)."
  (let ((size (reg-size reg)))
    (if (= (%reg-num reg) 0)
        (progn (%emit-op-prefix buf size nil nil)
               (emit-byte buf (if (= size 8) #xA8 #xA9)))
        (%emit-insn buf size (list (if (= size 8) #xF6 #xF7)) 0 reg))
    (%emit-imm buf size imm)))

(defun emit-test-mem-imm (buf size mem imm)
  "TEST SIZE mem, imm."
  (%emit-insn buf size (list (if (= size 8) #xF6 #xF7)) 0 mem (min 4 (/ size 8)))
  (%emit-imm buf size imm))

;;; ---- shifts, rotates, unary

(defun emit-shift (buf op reg count)
  "OP reg, COUNT at REG's size: OP :ROL :ROR :SHL :SHR :SAR, COUNT an integer or :CL."
  (let ((ext (getf '(:rol 0 :ror 1 :shl 4 :shr 5 :sar 7) op)) (size (reg-size reg)))
    (cond ((eq count :cl) (%emit-insn buf size (list (if (= size 8) #xD2 #xD3)) ext reg))
          ((= count 1) (%emit-insn buf size (list (if (= size 8) #xD0 #xD1)) ext reg))
          (t (%emit-insn buf size (list (if (= size 8) #xC0 #xC1)) ext reg)
             (emit-byte buf count)))))

(defun emit-unary (buf op rm &optional size)
  "OP rm: :INC :DEC :NOT :NEG.  RM a register, or a memory operand of SIZE."
  (let ((size (or size (reg-size rm))))
    (multiple-value-bind (opc ext)
        (ecase op (:inc (values #xFE 0)) (:dec (values #xFE 1)) (:not (values #xF6 2))
                  (:neg (values #xF6 3)))
      (%emit-insn buf size (list (if (= size 8) opc (1+ opc))) ext rm))))

;;; ---- system and string instructions

(defun emit-lidt (buf mem) (%emit-insn buf 32 '(#x0F #x01) 3 mem))
(defun emit-lgdt (buf mem) (%emit-insn buf 32 '(#x0F #x01) 2 mem))
(defun emit-ltr-ax (buf) "LTR AX: the task register from the selector in AX." (emit-bytes buf #x0F #x00 #xD8))
(defun emit-cld (buf) (emit-byte buf #xFC))
(defun emit-rdmsr (buf) (emit-bytes buf #x0F #x32))
(defun emit-wrmsr (buf) (emit-bytes buf #x0F #x30))
(defun emit-cli (buf) (emit-byte buf #xFA))
(defun emit-hlt (buf) (emit-byte buf #xF4))
(defun emit-rep-movsb (buf) (emit-bytes buf #xF3 #xA4))
(defun emit-rep-stosb (buf) (emit-bytes buf #xF3 #xAA))
(defun emit-rep-movsq (buf) (emit-bytes buf #xF3 #x48 #xA5))
(defun emit-rep-stosq (buf) (emit-bytes buf #xF3 #x48 #xAB))
(defun emit-repe-cmpsb (buf) (emit-bytes buf #xF3 #xA6))
(defun emit-vmgexit (buf)
  "VMGEXIT (REP VMMCALL): the SEV-ES/SNP guest's exit to the hypervisor (AMD APM vol 3)."
  (emit-bytes buf #xF3 #x0F #x01 #xD9))
(defun emit-pvalidate (buf)
  "PVALIDATE: RAX the page, ECX 0 = 4 KB / 1 = 2 MB, EDX 1 = validate (AMD APM vol 3)."
  (emit-bytes buf #xF2 #x0F #x01 #xFF))

;;; ---- control registers

(defun emit-mov-reg-cr (buf reg cr)
  "MOV reg64, CRn."
  (when (>= (%reg-num reg) 8) (emit-byte buf (asm-rex-prefix nil nil nil t)))
  (emit-bytes buf #x0F #x20)
  (emit-byte buf (asm-modrm #b11 cr (reg-code reg))))

(defun emit-mov-cr-reg (buf cr reg)
  "MOV CRn, reg64."
  (when (>= (%reg-num reg) 8) (emit-byte buf (asm-rex-prefix nil nil nil t)))
  (emit-bytes buf #x0F #x22)
  (emit-byte buf (asm-modrm #b11 cr (reg-code reg))))


;;; ---- SSE / AES-NI on XMM registers
;;;
;;; An XMM register is a symbol XMM0..XMM15 (any package); it is not in *REGISTERS*, which
;;; x64-asm.lisp bakes into images.  The r/m operand is an XMM register or a memory operand.
;;; Legacy SSE encoding: mandatory prefix, then REX (W=0), then the opcode, then ModR/M.

(defun xmm-reg-p (x)
  (and (symbolp x) x
       (let ((s (symbol-name x)))
         (and (> (length s) 3) (string= "XMM" s :end2 3)
              (every #'digit-char-p (subseq s 3))
              (< (parse-integer s :start 3) 16)))))

(defun %xmm-num (x)
  (unless (xmm-reg-p x) (error "not an XMM register: ~S" x))
  (parse-integer (symbol-name x) :start 3))

(defun %emit-sse (buf prefix opcodes reg rm &optional (imm-bytes 0))
  "PREFIX (or NIL), REX if needed, OPCODES, ModR/M.  REG is an XMM register or an opcode
   extension 0-7; RM an XMM register or a memory operand."
  (when prefix (emit-byte buf prefix))
  (let* ((rn (if (integerp reg) reg (%xmm-num reg)))
         (r (>= rn 8))
         (x (and (%mem-p rm) (%mem-index rm) (>= (%reg-num (%mem-index rm)) 8)))
         (b (if (%mem-p rm)
                (and (%mem-base rm) (not (eq (%mem-base rm) :rip)) (>= (%reg-num (%mem-base rm)) 8))
                (>= (%xmm-num rm) 8))))
    (when (or r x b) (emit-byte buf (asm-rex-prefix nil r x b)))
    (dolist (o opcodes) (emit-byte buf o))
    (if (%mem-p rm)
        (%emit-rm buf (logand rn 7) rm imm-bytes)
        (emit-byte buf (asm-modrm #b11 (logand rn 7) (logand (%xmm-num rm) 7))))))

(defun emit-movdqu-load (buf xmm mem) "MOVDQU xmm, m128." (%emit-sse buf #xF3 '(#x0F #x6F) xmm mem))
(defun emit-movdqu-store (buf mem xmm) "MOVDQU m128, xmm." (%emit-sse buf #xF3 '(#x0F #x7F) xmm mem))
(defun emit-movdqa-reg-reg (buf dst src) "MOVDQA xmm, xmm." (%emit-sse buf #x66 '(#x0F #x6F) dst src))
(defun emit-pxor (buf dst src) "PXOR xmm, xmm/m128 (m128 16-byte aligned)." (%emit-sse buf #x66 '(#x0F #xEF) dst src))
(defun emit-pshufd (buf dst src imm)
  "PSHUFD xmm, xmm/m128, imm8."
  (%emit-sse buf #x66 '(#x0F #x70) dst src 1) (emit-byte buf (logand imm #xFF)))
(defun emit-pslldq (buf xmm imm)
  "PSLLDQ xmm, imm8 (shift left by IMM bytes)."
  (%emit-sse buf #x66 '(#x0F #x73) 7 xmm 1) (emit-byte buf (logand imm #xFF)))
(defun emit-aesenc (buf dst src) "AESENC xmm, xmm/m128." (%emit-sse buf #x66 '(#x0F #x38 #xDC) dst src))
(defun emit-aesenclast (buf dst src) "AESENCLAST xmm, xmm/m128." (%emit-sse buf #x66 '(#x0F #x38 #xDD) dst src))
(defun emit-aeskeygenassist (buf dst src imm)
  "AESKEYGENASSIST xmm, xmm/m128, imm8 (the round constant)."
  (%emit-sse buf #x66 '(#x0F #x3A #xDF) dst src 1) (emit-byte buf (logand imm #xFF)))
(defun emit-pclmulqdq (buf dst src imm)
  "PCLMULQDQ xmm, xmm/m128, imm8."
  (%emit-sse buf #x66 '(#x0F #x3A #x44) dst src 1) (emit-byte buf (logand imm #xFF)))
(defun emit-pshufb (buf dst src) "PSHUFB xmm, xmm/m128 (m128 16-byte aligned)." (%emit-sse buf #x66 '(#x0F #x38 #x00) dst src))
(defun emit-ptest (buf dst src) "PTEST xmm, xmm/m128 (m128 16-byte aligned): ZF when no bit is set in both." (%emit-sse buf #x66 '(#x0F #x38 #x17) dst src))
(defun emit-paddd (buf dst src) "PADDD xmm, xmm/m128 (m128 16-byte aligned)." (%emit-sse buf #x66 '(#x0F #xFE) dst src))
(defun emit-pcmpeqb (buf dst src) "PCMPEQB xmm, xmm/m128 (m128 16-byte aligned)." (%emit-sse buf #x66 '(#x0F #x74) dst src))
(defun emit-movq-load (buf xmm mem) "MOVQ xmm, m64: the high half zeroed." (%emit-sse buf #xF3 '(#x0F #x7E) xmm mem))
(defun emit-pmovmskb (buf reg xmm)
  "PMOVMSKB reg32, xmm."
  (let ((g (%reg-num reg)) (x (%xmm-num xmm)))
    (emit-byte buf #x66)
    (when (or (>= g 8) (>= x 8)) (emit-byte buf (asm-rex-prefix nil (>= g 8) nil (>= x 8))))
    (emit-bytes buf #x0F #xD7 (asm-modrm #b11 (logand g 7) (logand x 7)))))
