;;;; translate-riscv.lisp - MVM → RISC-V 64-bit (RV64GC) native code translator
;;;;
;;;; Translates MVM bytecode to native RISC-V machine code. Includes a
;;;; complete RV64GC instruction encoder (R/I/S/B/U/J-type formats) and
;;;; translation patterns for all MVM instructions.
;;;;
;;;; RISC-V register mapping (from target.lisp):
;;;;   V0  -> a0  (x10)    V1  -> a1  (x11)    V2  -> a2  (x12)   V3  -> a3  (x13)
;;;;   V4  -> s0  (x8)     V5  -> s1  (x9)     V6  -> s2  (x18)   V7  -> s3  (x19)
;;;;   V8  -> s4  (x20)    V9  -> s5  (x21)    V10 -> s6  (x22)   V11 -> s7  (x23)
;;;;   V12-V15 -> stack spill
;;;;   VR  -> a0  (x10)    VA  -> s8  (x24)    VL  -> s9  (x25)   VN  -> s10 (x26)
;;;;   VSP -> sp  (x2)     VFP -> fp  (x8, alias of s0)
;;;;
;;;; Scratch temporaries: t0-t6 (x5-x7, x28-x31)

(in-package :modus.mvm)

;;; ============================================================
;;; RISC-V Physical Register Encoding
;;; ============================================================

;; Standard RISC-V register numbers (x0-x31)
(defconstant +rv-x0+   0)   ; zero (hardwired zero)
(defconstant +rv-ra+    1)   ; x1  - return address
(defconstant +rv-sp+    2)   ; x2  - stack pointer
(defconstant +rv-gp+    3)   ; x3  - global pointer
(defconstant +rv-tp+    4)   ; x4  - thread pointer
(defconstant +rv-t0+    5)   ; x5  - temporary 0
(defconstant +rv-t1+    6)   ; x6  - temporary 1
(defconstant +rv-t2+    7)   ; x7  - temporary 2
(defconstant +rv-s0+    8)   ; x8  - saved 0 / frame pointer
(defconstant +rv-fp+    8)   ; x8  - frame pointer (alias of s0)
(defconstant +rv-s1+    9)   ; x9  - saved 1
(defconstant +rv-a0+   10)   ; x10 - argument 0 / return value
(defconstant +rv-a1+   11)   ; x11 - argument 1
(defconstant +rv-a2+   12)   ; x12 - argument 2
(defconstant +rv-a3+   13)   ; x13 - argument 3
(defconstant +rv-a4+   14)   ; x14 - argument 4
(defconstant +rv-a5+   15)   ; x15 - argument 5
(defconstant +rv-a6+   16)   ; x16 - argument 6
(defconstant +rv-a7+   17)   ; x17 - argument 7
(defconstant +rv-s2+   18)   ; x18 - saved 2
(defconstant +rv-s3+   19)   ; x19 - saved 3
(defconstant +rv-s4+   20)   ; x20 - saved 4
(defconstant +rv-s5+   21)   ; x21 - saved 5
(defconstant +rv-s6+   22)   ; x22 - saved 6
(defconstant +rv-s7+   23)   ; x23 - saved 7
(defconstant +rv-s8+   24)   ; x24 - saved 8
(defconstant +rv-s9+   25)   ; x25 - saved 9
(defconstant +rv-s10+  26)   ; x26 - saved 10
(defconstant +rv-s11+  27)   ; x27 - saved 11
(defconstant +rv-t3+   28)   ; x28 - temporary 3
(defconstant +rv-t4+   29)   ; x29 - temporary 4
;; The Linux syscall numbers the hosted traps use (see *RISCV-LINUX-MODE*
;; below for why they are named).  DEFINED HERE, BEFORE ANY USE: the image's
;; own compiler folds a constant only if its DEFCONSTANT came first, and
;; modus-sh bakes this file (the RV32 DDC); defined at the end, every hosted
;; write/read/exit trap compiled in-image loaded garbage into a7 (W32 M1).
(defconstant +rv-linux-sys-read+  63)
(defconstant +rv-linux-sys-write+ 64)
(defconstant +rv-linux-sys-exit+  93)
(defconstant +rv-t5+   30)   ; x30 - temporary 5
(defconstant +rv-t6+   31)   ; x31 - temporary 6

;;; MVM virtual register -> RISC-V physical register mapping
;;; NIL for registers that spill to stack.
(defparameter *riscv-reg-map*
  (vector +rv-a0+    ; V0  -> a0  (x10)
          +rv-a1+    ; V1  -> a1  (x11)
          +rv-a2+    ; V2  -> a2  (x12)
          +rv-a3+    ; V3  -> a3  (x13)
          +rv-s11+   ; V4  -> s11 (x27)  [NOT s0/fp — that's the frame pointer]
          +rv-s1+    ; V5  -> s1  (x9)
          +rv-s2+    ; V6  -> s2  (x18)
          +rv-s3+    ; V7  -> s3  (x19)
          +rv-s4+    ; V8  -> s4  (x20)
          +rv-s5+    ; V9  -> s5  (x21)
          +rv-s6+    ; V10 -> s6  (x22)
          +rv-s7+    ; V11 -> s7  (x23)
          nil        ; V12 -> spill
          nil        ; V13 -> spill
          nil        ; V14 -> spill
          nil        ; V15 -> spill
          +rv-a0+    ; VR  -> a0  (x10, aliases V0)
          +rv-s8+    ; VA  -> s8  (x24)
          +rv-s9+    ; VL  -> s9  (x25)
          +rv-s10+   ; VN  -> s10 (x26)
          +rv-sp+    ; VSP -> sp  (x2)
          +rv-fp+    ; VFP -> fp  (x8, alias of s0)
          nil))      ; VPC -> not mapped

;;; ============================================================
;;; RISC-V Native Code Buffer
;;; ============================================================

(defstruct rv-buffer
  ;; An OCTET vector: every store is a byte (LOGAND #xFF).  A generic vector
  ;; costs a WORD per byte -- 8x on a 64-bit host -- and the doubling below
  ;; takes a CL image's ~36 MB of RV32 code to a 64M-slot, 512 MB vector, which
  ;; killed modus-sh --compile-riscv32 (the RV32 DDC) once the input passed 90%
  ;; of the dump: every prefix up to 22 MB of native code compiled, the whole
  ;; dump segfaulted.  (W32 M1.)
  (bytes (make-array 131072 :element-type '(unsigned-byte 8) :initial-element 0))
  (position 0)
  (labels (make-hash-table :test 'eql))
  (fixups nil))    ; list of (byte-position label-id type)

(defun rv-emit-u32 (buf word)
  "Emit a 32-bit instruction word (little-endian), DOUBLING the byte array when
   it would overflow.

   THE FIXED 131072-BYTE ARRAY WAS NOT A BUDGET, IT WAS A CLIFF.  The real CL
   image's native code is about 36 MB, so the translator aborted mid-emit with
   `Invalid index 131072' and the build printed `giving up on translator, using
   partial result' — a PARTIAL IMAGE that would have been written and shipped.
   It was caught only because check-compiler-warns refuses a degraded build,
   which is exactly the silent-degradation class that check exists for.

   Same fix, same class, as ARM32-EMIT's 262144 cliff (fixed earlier in this
   campaign) and A64-EMIT's.  Four spare bytes of headroom because one call
   writes four."
  (rv-emit-halves buf (logand (ash word -16) #xFFFF) (logand word #xFFFF)))

(defun rv-emit-halves (buf hi lo)
  "Emit the instruction whose upper and lower 16 bits are HI and LO: every instruction goes
   through here.  Halves, because this file also runs INSIDE an RV32 image (the native tier),
   where a 32-bit word is a bignum: encoding one took 4.5 us, sixty times RV64's."
  (let ((bytes (rv-buffer-bytes buf))
        (pos (rv-buffer-position buf)))
    (when (>= (+ pos 4) (length bytes))
      (let ((new (make-array (* 2 (length bytes)) :element-type '(unsigned-byte 8)
                             :initial-element 0)))
        (replace new bytes)
        (setf (rv-buffer-bytes buf) new)
        (setf bytes new)))
    (setf (aref bytes pos)       (logand lo #xFF))
    (setf (aref bytes (+ pos 1)) (ash lo -8))
    (setf (aref bytes (+ pos 2)) (logand hi #xFF))
    (setf (aref bytes (+ pos 3)) (ash hi -8))
    (setf (rv-buffer-position buf) (+ pos 4))))

(defun rv-patch-branch-here (buf branch-pos)
  "Back-patch the B-type branch at BRANCH-POS to land at the CURRENT position.

   HAND-COUNTED BRANCH DISTANCES ARE A BUG FACTORY.  The first version of the
   handler-case triple counted instructions to size its forward branches and was
   off by three — a silent jump into the middle of a frame copy.  Emitting the
   branch with a placeholder and patching it from the MEASURED position removes
   the whole class, and costs one function.

   B-type scrambles the immediate: imm[12|10:5] in bits 31..25 and
   imm[4:1|11] in bits 11..7, with imm[0] always zero."
  (let* ((bytes (rv-buffer-bytes buf))
         (target (rv-buffer-position buf))
         (off (- target branch-pos))
         (w (logior (aref bytes branch-pos)
                    (ash (aref bytes (+ branch-pos 1)) 8)
                    (ash (aref bytes (+ branch-pos 2)) 16)
                    (ash (aref bytes (+ branch-pos 3)) 24))))
    (assert (and (>= off -4096) (< off 4096) (evenp off)) ()
            "rv-patch-branch-here: offset ~D out of B-type range" off)
    ;; clear the two immediate fields, then re-scatter
    (setf w (logand w #x01FFF07F))
    (setf w (logior w
                    (ash (logand (ash off -12) #x1) 31)
                    (ash (logand (ash off -5) #x3F) 25)
                    (ash (logand (ash off -1) #xF) 8)
                    (ash (logand (ash off -11) #x1) 7)))
    (dotimes (i 4)
      (setf (aref bytes (+ branch-pos i)) (logand (ash w (* i -8)) #xFF)))))

(defun rv-patch-jal-here (buf jal-pos)
  "Back-patch the J-type JAL at JAL-POS to land at the CURRENT position.
   J-type immediate: imm[20|10:1|11|19:12] — the same scramble cross.lisp's
   entry jump builds by hand."
  (let* ((bytes (rv-buffer-bytes buf))
         (target (rv-buffer-position buf))
         (off (- target jal-pos))
         (w (logior (aref bytes jal-pos)
                    (ash (aref bytes (+ jal-pos 1)) 8)
                    (ash (aref bytes (+ jal-pos 2)) 16)
                    (ash (aref bytes (+ jal-pos 3)) 24))))
    (assert (and (>= off -1048576) (< off 1048576) (evenp off)) ()
            "rv-patch-jal-here: offset ~D out of J-type range" off)
    (setf w (logand w #x00000FFF))
    (setf w (logior w
                    (ash (logand (ash off -20) #x1) 31)
                    (ash (logand (ash off -1) #x3FF) 21)
                    (ash (logand (ash off -11) #x1) 20)
                    (ash (logand (ash off -12) #xFF) 12)))
    (dotimes (i 4)
      (setf (aref bytes (+ jal-pos i)) (logand (ash w (* i -8)) #xFF)))))

(defun rv-patch-addi-imm (buf pos imm12)
  "Rewrite the I-type immediate of the instruction at POS.  Used to fill in an
   AUIPC+ADDI pair's low half once the target offset is known."
  (let* ((bytes (rv-buffer-bytes buf))
         (w (logior (aref bytes pos)
                    (ash (aref bytes (+ pos 1)) 8)
                    (ash (aref bytes (+ pos 2)) 16)
                    (ash (aref bytes (+ pos 3)) 24))))
    (setf w (logior (logand w #x000FFFFF) (ash (logand imm12 #xFFF) 20)))
    (dotimes (i 4)
      (setf (aref bytes (+ pos i)) (logand (ash w (* i -8)) #xFF)))))

(defun rv-current-offset (buf)
  "Return the current emission offset in bytes."
  (rv-buffer-position buf))

(defun rv-emit-label (buf label-id)
  "Record the current position as the target of LABEL-ID."
  (setf (gethash label-id (rv-buffer-labels buf))
        (rv-buffer-position buf)))

(defun rv-patch-u32 (buf byte-pos word)
  "Overwrite 4 bytes at BYTE-POS with WORD (little-endian)."
  (let ((bytes (rv-buffer-bytes buf)))
    (setf (aref bytes byte-pos)       (logand word #xFF))
    (setf (aref bytes (+ byte-pos 1)) (logand (ash word -8) #xFF))
    (setf (aref bytes (+ byte-pos 2)) (logand (ash word -16) #xFF))
    (setf (aref bytes (+ byte-pos 3)) (logand (ash word -24) #xFF))))

;;; THE IN-PLACE COLLECTOR's words (translate-riscv-inplace.lisp).  Here, ahead of every use:
;;; the in-image translator, baked from this file, reads a DEFCONSTANT it has not seen as NIL.
(defvar *rv-inplace-gc* nil
  "T: hosted riscv32's collector is the IN-PLACE one: one heap, not two semispaces, swept, and
   slid together only when no run fits.  MODUS_RV32_INPLACE=0: the copying one, as on riscv64.")
(defconstant +rv-igc-block+ #x10000E50
  "ppc32's block (fixed-addresses.lisp :PPC-IGC-BLOCK), and its words, stride 4.")
(defconstant +rv-igc-gap-end+   0)     ; VL as the collector left it
(defconstant +rv-igc-cursor+    1)     ; swept below, not yet above
(defconstant +rv-igc-hint+      2)     ; where the last big search ended
(defconstant +rv-igc-stash-va+  3)     ; the small gap set aside, or 0
(defconstant +rv-igc-stash-vl+  4)
(defconstant +rv-igc-stash-obj+ 5)     ; the big object it was set aside for
(defconstant +rv-igc-ms-base+   6)
(defconstant +rv-igc-ms-end+    7)
(defconstant +rv-igc-live+      8)     ; bytes the last marking found
(defconstant +rv-igc-deferred+  9)     ; the mark stack overflowed
(defconstant +rv-igc-done+     10)     ; this call has collected (1), compacted (2)
(defconstant +rv-igc-request+  11)     ; nonzero: the next collection compacts
(defconstant +rv-igc-run-end+  19)     ; the run the last big object came off still ends here

;;; ============================================================
;;; RISC-V Instruction Encoding (RV64GC)
;;; ============================================================
;;;
;;; All instructions are 32 bits. Formats:
;;; R-type: [funct7:7][rs2:5][rs1:5][funct3:3][rd:5][opcode:7]
;;; I-type: [imm[11:0]:12][rs1:5][funct3:3][rd:5][opcode:7]
;;; S-type: [imm[11:5]:7][rs2:5][rs1:5][funct3:3][imm[4:0]:5][opcode:7]
;;; B-type: [imm[12|10:5]:7][rs2:5][rs1:5][funct3:3][imm[4:1|11]:5][opcode:7]
;;; U-type: [imm[31:12]:20][rd:5][opcode:7]
;;; J-type: [imm[20|10:1|11|19:12]:20][rd:5][opcode:7]

;;; RV-EMIT-x-TYPE emits one, in halves (see RV-EMIT-HALVES).

(defun rv-low-half (rs1 funct3 rd opcode)
  "Bits 15..0 of every format but U and J; S and B keep part of the immediate in RD's place."
  (logior (ash (logand rs1 1) 15)
          (ash (logand funct3 #x07) 12)
          (ash (logand rd #x1F) 7)
          (logand opcode #x7F)))

(defun rv-emit-r-type (buf funct7 rs2 rs1 funct3 rd opcode)
  (rv-emit-halves buf
                  (logior (ash (logand funct7 #x7F) 9)
                          (ash (logand rs2 #x1F) 4)
                          (ash (logand rs1 #x1F) -1))
                  (rv-low-half rs1 funct3 rd opcode)))

(defun rv-emit-i-type (buf imm12 rs1 funct3 rd opcode)
  "IMM12 is a sign-extended 12-bit immediate."
  (rv-emit-halves buf
                  (logior (ash (logand imm12 #xFFF) 4)
                          (ash (logand rs1 #x1F) -1))
                  (rv-low-half rs1 funct3 rd opcode)))

(defun rv-emit-s-type (buf imm12 rs2 rs1 funct3 opcode)
  "IMM12 split across two fields."
  (rv-emit-r-type buf (ash imm12 -5) rs2 rs1 funct3 imm12 opcode))

(defun rv-emit-b-type (buf imm13 rs2 rs1 funct3 opcode)
  "IMM13 is a signed 13-bit offset (bit 0 always 0).
   Layout: [imm[12]][imm[10:5]] | rs2 | rs1 | funct3 | [imm[4:1]][imm[11]] | opcode"
  (unless (<= -4096 imm13 4095)
    (error "RISC-V B-type imm13 ~D out of range [-4096, 4095] — ~
            would silently truncate to ±4KB conditional branch"
           imm13))
  (rv-emit-r-type buf
                  (logior (ash (logand (ash imm13 -12) #x01) 6) (logand (ash imm13 -5) #x3F))
                  rs2 rs1 funct3
                  (logior (logand imm13 #x1E) (logand (ash imm13 -11) #x01))
                  opcode))

(defun rv-emit-u-type (buf imm20 rd opcode)
  "IMM20 is the instruction's bits [31:12]."
  (rv-emit-halves buf
                  (logand (ash imm20 -4) #xFFFF)
                  (logior (ash (logand imm20 #x0F) 12)
                          (ash (logand rd #x1F) 7)
                          (logand opcode #x7F))))

(defun rv-emit-j-type (buf imm21 rd opcode)
  "IMM21 is a signed 21-bit offset (bit 0 always 0).
   Layout: [imm[20]][imm[10:1]][imm[11]][imm[19:12]] | rd | opcode"
  (unless (<= -1048576 imm21 1048575)
    (error "RISC-V J-type imm21 ~D out of range [-1MB, 1MB-1] — ~
            would silently truncate JAL/J branch"
           imm21))
  (rv-emit-halves buf
                  (logior (ash (logand (ash imm21 -20) #x01) 15)
                          (ash (logand imm21 #x7FE) 4)             ; imm[10:1]
                          (ash (logand (ash imm21 -11) #x01) 4)
                          (logand (ash imm21 -16) #x0F))
                  (logior (ash (logand (ash imm21 -12) #x0F) 12)
                          (ash (logand rd #x1F) 7)
                          (logand opcode #x7F))))

(defun rv-encoded (emit-fn &rest args)
  "The word EMIT-FN, one of the above, emits for ARGS: for a caller that patches or assembles."
  (let* ((bytes (make-array 8 :element-type '(unsigned-byte 8) :initial-element 0)))
    (apply emit-fn (make-rv-buffer :bytes bytes) args)
    (logior (aref bytes 0) (ash (aref bytes 1) 8) (ash (aref bytes 2) 16) (ash (aref bytes 3) 24))))

(defun rv-encode-r-type (funct7 rs2 rs1 funct3 rd opcode)
  (rv-encoded #'rv-emit-r-type funct7 rs2 rs1 funct3 rd opcode))
(defun rv-encode-i-type (imm12 rs1 funct3 rd opcode)
  (rv-encoded #'rv-emit-i-type imm12 rs1 funct3 rd opcode))
(defun rv-encode-s-type (imm12 rs2 rs1 funct3 opcode)
  (rv-encoded #'rv-emit-s-type imm12 rs2 rs1 funct3 opcode))
(defun rv-encode-b-type (imm13 rs2 rs1 funct3 opcode)
  (rv-encoded #'rv-emit-b-type imm13 rs2 rs1 funct3 opcode))
(defun rv-encode-j-type (imm21 rd opcode)
  (rv-encoded #'rv-emit-j-type imm21 rd opcode))

(defun rv-relocate-branch (buf pos target)
  "Point the B-type branch at POS, emitted with offset 0, at TARGET."
  (let ((bytes (rv-buffer-bytes buf)) (off (- target pos)))
    (assert (<= -4096 off 4094) () "rv-relocate-branch: offset ~D out of B-type range" off)
    (rv-patch-u32 buf pos (logior (rv-encode-b-type off 0 0 0 0)
                                  (aref bytes pos) (ash (aref bytes (+ pos 1)) 8)
                                  (ash (aref bytes (+ pos 2)) 16)
                                  (ash (aref bytes (+ pos 3)) 24)))))

;;; ============================================================
;;; RISC-V Instruction Emitters
;;; ============================================================
;;; Convenience functions that encode and emit common instructions.

;; --- R-type ALU (opcode #b0110011 = #x33) ---

(defun rv-emit-add (buf rd rs1 rs2)
  "ADD rd, rs1, rs2"
  (rv-emit-r-type buf #x00 rs2 rs1 #x0 rd #x33))

(defun rv-emit-sub (buf rd rs1 rs2)
  "SUB rd, rs1, rs2"
  (rv-emit-r-type buf #x20 rs2 rs1 #x0 rd #x33))

(defun rv-emit-and (buf rd rs1 rs2)
  "AND rd, rs1, rs2"
  (rv-emit-r-type buf #x00 rs2 rs1 #x7 rd #x33))

(defun rv-emit-or (buf rd rs1 rs2)
  "OR rd, rs1, rs2"
  (rv-emit-r-type buf #x00 rs2 rs1 #x6 rd #x33))

(defun rv-emit-xor (buf rd rs1 rs2)
  "XOR rd, rs1, rs2"
  (rv-emit-r-type buf #x00 rs2 rs1 #x4 rd #x33))

(defun rv-emit-sll (buf rd rs1 rs2)
  "SLL rd, rs1, rs2 (shift left logical, shift amount in rs2[4:0])"
  (rv-emit-r-type buf #x00 rs2 rs1 #x1 rd #x33))

(defun rv-emit-srl (buf rd rs1 rs2)
  "SRL rd, rs1, rs2 (shift right logical)"
  (rv-emit-r-type buf #x00 rs2 rs1 #x5 rd #x33))

(defun rv-emit-sra (buf rd rs1 rs2)
  "SRA rd, rs1, rs2 (shift right arithmetic)"
  (rv-emit-r-type buf #x20 rs2 rs1 #x5 rd #x33))

(defun rv-emit-slt (buf rd rs1 rs2)
  "SLT rd, rs1, rs2 (set less than, signed)"
  (rv-emit-r-type buf #x00 rs2 rs1 #x2 rd #x33))

(defun rv-emit-sltu (buf rd rs1 rs2)
  "SLTU rd, rs1, rs2 (set less than, unsigned).  W32's w32-ltu."
  (rv-emit-r-type buf #x00 rs2 rs1 #x3 rd #x33))

;; --- RV64 R-type word ops (opcode #b0111011 = #x3B) ---

(defun rv-emit-addw (buf rd rs1 rs2)
  "ADDW rd, rs1, rs2 (32-bit add)"
  (rv-emit-r-type buf #x00 rs2 rs1 #x0 rd #x3B))

(defun rv-emit-subw (buf rd rs1 rs2)
  "SUBW rd, rs1, rs2 (32-bit sub)"
  (rv-emit-r-type buf #x20 rs2 rs1 #x0 rd #x3B))

;; --- M extension (multiply/divide, funct7=#x01) ---

(defun rv-emit-mul (buf rd rs1 rs2)
  "MUL rd, rs1, rs2 (multiply, low 64 bits)"
  (rv-emit-r-type buf #x01 rs2 rs1 #x0 rd #x33))

(defun rv-emit-mulh (buf rd rs1 rs2)
  "MULH rd, rs1, rs2 (multiply high, signed x signed)"
  (rv-emit-r-type buf #x01 rs2 rs1 #x1 rd #x33))

(defun rv-emit-mulhu (buf rd rs1 rs2)
  "MULHU rd, rs1, rs2 -- high XLEN bits of the UNSIGNED product."
  (rv-emit-r-type buf #x01 rs2 rs1 #x3 rd #x33))

;;; --- RV64D: double-precision floating point (opcode 0x53) ---
;;;
;;; FP R-type: funct7[31:25] | rs2[24:20] | rs1[19:15] | rm[14:12] | rd[11:7] | 0x53
;;; RM is the rounding mode: 0 = RNE (nearest-even, the IEEE default) and
;;; 1 = RTZ (toward zero), which is what a float->int TRUNCATION needs.
;;;
;;; THE FPU HAS TO BE ON.  RISC-V gates every FP instruction on mstatus.FS: if FS
;;; is 0 the instruction is ILLEGAL, not slow.  Linux sets FS for userspace, so
;;; the hosted port needs nothing; a BARE-metal image must set it in its boot
;;; stub, which boot-riscv.lisp does not yet do.  That is the same reason
;;; CLAUDE.md gives for the float opcodes being unimplemented everywhere.
(defun rv-emit-fp-r (buf funct7 rs2 rs1 rm rd)
  (rv-emit-r-type buf funct7 rs2 rs1 rm rd #x53))

(defun rv-emit-fadd-d (buf fd fs1 fs2) (rv-emit-fp-r buf #x01 fs2 fs1 0 fd))
(defun rv-emit-fsub-d (buf fd fs1 fs2) (rv-emit-fp-r buf #x05 fs2 fs1 0 fd))
(defun rv-emit-fmul-d (buf fd fs1 fs2) (rv-emit-fp-r buf #x09 fs2 fs1 0 fd))
(defun rv-emit-fdiv-d (buf fd fs1 fs2) (rv-emit-fp-r buf #x0D fs2 fs1 0 fd))

(defun rv-emit-fmv-d-x (buf fd rs1)
  "FMV.D.X fd, rs1 -- move 64 raw bits from an INTEGER register into an FP one.
   RV64 ONLY: on RV32 there is no 64-bit integer register to move from, so a
   32-bit port has to bounce the value through memory with FLD instead."
  (rv-emit-fp-r buf #x79 0 rs1 0 fd))

(defun rv-emit-fmv-x-d (buf rd fs1)
  "FMV.X.D rd, fs1 -- move 64 raw bits from an FP register into an integer one."
  (rv-emit-fp-r buf #x71 0 fs1 0 rd))

(defun rv-emit-fcvt-s-d (buf fd fs1)
  "FCVT.S.D fd, fs1, rne -- double to single, round to nearest even."
  (rv-emit-fp-r buf #x20 1 fs1 0 fd))

(defun rv-emit-fcvt-d-s (buf fd fs1)
  "FCVT.D.S fd, fs1 -- single to double (exact)."
  (rv-emit-fp-r buf #x21 0 fs1 0 fd))

(defun rv-emit-fcvt-d-l (buf fd rs1)
  "FCVT.D.L fd, rs1 -- signed 64-bit integer to double."
  (rv-emit-fp-r buf #x69 2 rs1 0 fd))

(defun rv-emit-fcvt-l-d (buf rd fs1)
  "FCVT.L.D rd, fs1, rtz -- double to signed 64-bit integer, TRUNCATING toward
   zero, which is what :ftoi is specified to do."
  (rv-emit-fp-r buf #x61 2 fs1 1 rd))

(defun rv-emit-fcvt-d-w (buf fd rs1)
  "FCVT.D.W fd, rs1 -- signed 32-bit integer to double.  RV32's FCVT.D.L: a
   fixnum's value always fits in 32 bits there, so nothing is lost."
  (rv-emit-fp-r buf #x69 0 rs1 0 fd))

(defun rv-emit-fcvt-w-d (buf rd fs1)
  "FCVT.W.D rd, fs1, rtz -- double to signed 32-bit integer, truncating."
  (rv-emit-fp-r buf #x61 0 fs1 1 rd))

(defun rv-emit-lhu (buf rd rs1 imm12)
  "LHU rd, imm12(rs1) (load halfword unsigned)"
  (rv-emit-i-type buf imm12 rs1 #x5 rd #x03))

(defun rv-emit-flw (buf fd rs1 imm12)
  "FLW fd, imm12(rs1) -- load a single into an FP register."
  (rv-emit-i-type buf imm12 rs1 #x2 fd #x07))

(defun rv-emit-fsw (buf fs2 rs1 imm12)
  "FSW fs2, imm12(rs1) -- store a single from an FP register."
  (rv-emit-s-type buf imm12 fs2 rs1 #x2 #x27))

(defun rv-emit-fld (buf fd rs1 imm12)
  "FLD fd, imm12(rs1) -- load a double into an FP register (D extension)."
  (rv-emit-i-type buf imm12 rs1 #x3 fd #x07))

(defun rv-emit-fsd (buf fs2 rs1 imm12)
  "FSD fs2, imm12(rs1) -- store a double from an FP register (D extension)."
  (rv-emit-s-type buf imm12 fs2 rs1 #x3 #x27))

(defun rv-emit-div (buf rd rs1 rs2)
  "DIV rd, rs1, rs2 (signed divide)"
  (rv-emit-r-type buf #x01 rs2 rs1 #x4 rd #x33))

(defun rv-emit-rem (buf rd rs1 rs2)
  "REM rd, rs1, rs2 (signed remainder)"
  (rv-emit-r-type buf #x01 rs2 rs1 #x6 rd #x33))

;; --- I-type ALU (opcode #b0010011 = #x13) ---

(defun rv-emit-addi (buf rd rs1 imm12)
  "ADDI rd, rs1, imm12"
  (rv-emit-i-type buf imm12 rs1 #x0 rd #x13))

(defun rv-emit-andi (buf rd rs1 imm12)
  "ANDI rd, rs1, imm12"
  (rv-emit-i-type buf imm12 rs1 #x7 rd #x13))

(defun rv-emit-ori (buf rd rs1 imm12)
  "ORI rd, rs1, imm12"
  (rv-emit-i-type buf imm12 rs1 #x6 rd #x13))

(defun rv-emit-xori (buf rd rs1 imm12)
  "XORI rd, rs1, imm12"
  (rv-emit-i-type buf imm12 rs1 #x4 rd #x13))

(defun rv-emit-slti (buf rd rs1 imm12)
  "SLTI rd, rs1, imm12 (set less than immediate, signed)"
  (rv-emit-i-type buf imm12 rs1 #x2 rd #x13))

(defun rv-shamt (shamt)
  "Mask an immediate shift amount to the SHAMT FIELD OF THIS WIDTH: 6 bits on
   RV64, 5 on RV32.  The extra bit is not merely ignored on RV32 -- bit 25 is
   part of the funct7 field there, so a shamt of 40 does not shift by 8, it
   decodes as a reserved instruction.  Every width-dependent shift distance in
   this file goes through a derived helper (RV-WORD-SHIFT, RV-MASK24-SHIFT,
   RV-MASK26-SHIFT); this is the backstop for the rest."
  (logand shamt (if *riscv-64-bit* #x3F #x1F)))

(defun rv-emit-slli (buf rd rs1 shamt)
  "SLLI rd, rs1, shamt (shift left logical immediate)"
  (rv-emit-i-type buf (rv-shamt shamt) rs1 #x1 rd #x13))

(defun rv-emit-srli (buf rd rs1 shamt)
  "SRLI rd, rs1, shamt (shift right logical immediate)"
  (rv-emit-i-type buf (rv-shamt shamt) rs1 #x5 rd #x13))

(defun rv-emit-srai (buf rd rs1 shamt)
  "SRAI rd, rs1, shamt (shift right arithmetic immediate)"
  (rv-emit-i-type buf (logior #x400 (rv-shamt shamt))
                                      rs1 #x5 rd #x13))

;; --- RV64 I-type word ops (opcode #b0011011 = #x1B) ---

(defun rv-emit-addiw (buf rd rs1 imm12)
  "ADDIW rd, rs1, imm12 (32-bit add immediate)"
  (rv-emit-i-type buf imm12 rs1 #x0 rd #x1B))

;; --- Load instructions (opcode #b0000011 = #x03) ---

(defparameter *riscv-64-bit* t
  "T for RV64, NIL for RV32.  Same shape as *PPC-64-BIT*: one translator, two
   word sizes, chosen by the installer.

   RV32 IS THE EMBEDDED RISC-V.  RV64 is what servers and QEMU virt run; the
   parts that cost ten cents — CH32V003, ESP32-C3 — are RV32IMC.  A 3 KB bare
   image that computes is only interesting if it can be flashed onto one of
   those, and that means emitting 4-byte words and a 30-bit fixnum tower, which
   the MVM already derives from (TARGET-WORD-SIZE ...).")

(defun rv-word-size ()
  "Current word size in bytes: 8 on RV64, 4 on RV32."
  (if *riscv-64-bit* 8 4))

(defun rv-index-shift ()
  "Shift that turns a TAGGED index (2k) into a word byte-offset (k*word):
   log2(word) - 1.  2 on RV64, 1 on RV32."
  (if *riscv-64-bit* 2 1))

(defparameter *riscv-record-unimpl* t
  "Record every MVM opcode and trap code that reaches this translator's default
   arm, in *RISCV-UNIMPL-OPS*.

   i386 learned this the hard way and says why: a silent placeholder is the worst
   failure mode when bringing a target up, because the image BUILDS CLEAN and
   then dies with no explanation.  Worse here, because the real CL image is 40 MB
   and one unimplemented opcode buried in it is not something you find by
   reading.  The census turns that into a list.")

(defvar *riscv-unimpl-ops* nil
  "Hash of key -> count.  An opcode is its own number; a TRAP is #x10000 + its
   code, so the two cannot collide in one table.")

(defun rv-note-unimpl (key)
  (when *riscv-record-unimpl*
    (let ((tbl (or *riscv-unimpl-ops*
                   (setf *riscv-unimpl-ops* (make-hash-table :test 'eql)))))
      (incf (gethash key tbl 0)))))

(defun riscv-unimplemented-report ()
  "Alist of (key . count) for everything that fell through to the default arm
   during the last translation, most frequent first.  Keys >= #x10000 are traps."
  (let ((acc nil))
    (when *riscv-unimpl-ops*
      (maphash (lambda (k v) (push (cons k v) acc)) *riscv-unimpl-ops*))
    (sort acc #'> :key #'cdr)))

(defvar *riscv-li-const-patches* nil
  "List of (NATIVE-BYTE-OFFSET . POOL-INDEX) recorded by +OP-LI-CONST+.

   Each entry says: at NATIVE-BYTE-OFFSET there is a FIVE-INSTRUCTION
   shift-and-add chain whose three ADDI immediate fields must be patched with
   the tagged constant-pool address of slot POOL-INDEX, once the image layout is
   final.  cross.lisp's APPLY-LI-CONST-PATCHES does it, exactly as it does for
   x64's MOVABS immediate and AArch64's MOVZ/MOVK quad.

   WHY A CHAIN AND NOT `LUI + ADDI'.  LUI SIGN-EXTENDS ON RV64, so any address
   with bit 31 set -- every bare-metal DRAM address, since QEMU virt starts DRAM
   at 0x80000000 -- would come out as 0xFFFFFFFF_8.......  The chain builds the
   value from three NON-NEGATIVE sub-2048 chunks (11 + 11 + 10 bits = 32), so
   nothing sign-extends and each field is independent, which is what makes it
   patchable at all.  Same split RV-EMIT-LI's 64-bit case uses, and it is the
   same bug that case was rebuilt to avoid.")

(defun rv-word-shift ()
  "Shift that multiplies a count by the word size: 3 on RV64, 2 on RV32."
  (if *riscv-64-bit* 3 2))

(defun rv-object-tag ()
  "The low-nibble tag on an object pointer: 9, +TAG-OBJECT+, at both widths.

   EVERY POINTER TAG MUST BE ODD.  The shared compiler recognises a fixnum by
   its low bit alone -- compile-integerp is `test dest, 1' -- and recognises an
   array or string by comparing OBJ-TAG with a baked +TAG-OBJECT+ of 9.  With
   objects tagged 2 (as RISC-V once did), (integerp <string>) is T and
   (stringp <string>) NIL for every object in the image; measured in the real
   CL image as SYMBOL-NAME taking its integer branch for a symbol.

   Tag 9 needs 16-byte objects, which is why rv-granule is 16 at both widths."
  9)

(defun rv-granule ()
  "Allocation granule: SIXTEEN BYTES AT BOTH WIDTHS.

   Pointer types are read from the low FOUR bits (+tag-mask+ #x0F: cons 0001,
   function 0011, object 1001), so every heap object must start 16-aligned or
   bit 3 of its address leaks into the tag.  RV32 used a word pair -- eight
   bytes -- which left half of all objects at 8 mod 16, where a cons (tag 1)
   reads as 9 and an object (tag 9) as 1.  That is also why RV32 had been given
   object tag 2, which the shared compiler cannot use (it needs every pointer
   tag ODD; see rv-object-tag).  A cons on RV32 now wastes eight bytes; in
   exchange the tag scheme is the same on every port."
  16)

(defun rv-mask26-shift ()
  "Shift-out/shift-back distance that masks a value to its low 26 bits:
   register width minus 26.  38 on RV64, 6 on RV32."
  (- (* 8 (rv-word-size)) 26))

(defun rv-mask24-shift ()
  "Shift-out/shift-back distance that masks a value to its low 24 bits:
   register width minus 24.  40 on RV64, 8 on RV32.  RV32's SLLI takes a 5-bit
   shamt, so 40 is not merely wrong there — it is unencodable."
  (- (* 8 (rv-word-size)) 24))

(defun rv-emit-alloc-zero-tail (buf)
  "Zero an allocation's payload, then bump the allocation pointer: with S8 the
   new object's base and T1 its granule-rounded size, store zero at every word
   in [S8 + word, S8 + T1), then S8 += T1.  Uses T0 as the cursor and T1 as
   the end.  The payload is at least one word (sizes are whole granules of two
   words), so the loop runs at least once.

   x64, aarch64 and i386 hand out zeroed arrays, and Lisp code relies on it:
   the bignum kernel's digit vectors (8ce31cc, `(make-array n)' with no
   :initial-element because 'the inline allocation is zeroed') and the
   compact hash-table index (0 = empty slot).  Unzeroed, once a collection had
   reused memory, every bignum on riscv read garbage digits and a fresh table
   index had no empty slot -- the riscv32 CLI evaluated nothing from 10-15."
  (rv-emit-add buf +rv-t1+ +rv-s8+ +rv-t1+)          ; end
  (rv-emit-addi buf +rv-t0+ +rv-s8+ (rv-word-size))  ; cursor: past the header
  (let ((top (rv-buffer-position buf)))
    (rv-emit-store-word buf +rv-x0+ +rv-t0+ 0)
    (rv-emit-addi buf +rv-t0+ +rv-t0+ (rv-word-size))
    (rv-emit-bltu buf +rv-t0+ +rv-t1+ (- top (rv-buffer-position buf))))
  (rv-emit-mv buf +rv-s8+ +rv-t1+))

(defun rv-emit-store-word (buf rs2 rs1 imm12)
  "Store one Lisp word: SD on RV64, SW on RV32."
  (if *riscv-64-bit*
      (rv-emit-sd buf rs2 rs1 imm12)
      (rv-emit-sw buf rs2 rs1 imm12)))

(defun rv-emit-load-word (buf rd rs1 imm12)
  "Load one Lisp word: LD on RV64, LW on RV32."
  (if *riscv-64-bit*
      (rv-emit-ld buf rd rs1 imm12)
      (rv-emit-lw buf rd rs1 imm12)))

(defun rv-emit-ld (buf rd rs1 imm12)
  "LD rd, imm12(rs1) (load doubleword, 64-bit)"
  (rv-emit-i-type buf imm12 rs1 #x3 rd #x03))

(defun rv-emit-lw (buf rd rs1 imm12)
  "LW rd, imm12(rs1) (load word, 32-bit sign-extended)"
  (rv-emit-i-type buf imm12 rs1 #x2 rd #x03))

(defun rv-emit-lh (buf rd rs1 imm12)
  "LH rd, imm12(rs1) (load halfword, 16-bit sign-extended)"
  (rv-emit-i-type buf imm12 rs1 #x1 rd #x03))

(defun rv-emit-lb (buf rd rs1 imm12)
  "LB rd, imm12(rs1) (load byte, 8-bit sign-extended)"
  (rv-emit-i-type buf imm12 rs1 #x0 rd #x03))

(defun rv-emit-lbu (buf rd rs1 imm12)
  "LBU rd, imm12(rs1) (load byte unsigned)"
  (rv-emit-i-type buf imm12 rs1 #x4 rd #x03))

(defun rv-emit-lwu (buf rd rs1 imm12)
  "LWU rd, imm12(rs1) (load word unsigned)"
  (rv-emit-i-type buf imm12 rs1 #x6 rd #x03))

;; --- Store instructions (opcode #b0100011 = #x23) ---

(defun rv-emit-sd (buf rs2 rs1 imm12)
  "SD rs2, imm12(rs1) (store doubleword, 64-bit)"
  (rv-emit-s-type buf imm12 rs2 rs1 #x3 #x23))

(defun rv-emit-sw (buf rs2 rs1 imm12)
  "SW rs2, imm12(rs1) (store word, 32-bit)"
  (rv-emit-s-type buf imm12 rs2 rs1 #x2 #x23))

(defun rv-emit-sh (buf rs2 rs1 imm12)
  "SH rs2, imm12(rs1) (store halfword, 16-bit)"
  (rv-emit-s-type buf imm12 rs2 rs1 #x1 #x23))

(defun rv-emit-sb (buf rs2 rs1 imm12)
  "SB rs2, imm12(rs1) (store byte, 8-bit)"
  (rv-emit-s-type buf imm12 rs2 rs1 #x0 #x23))

;; --- Branch instructions (opcode #b1100011 = #x63) ---

(defun rv-emit-beq (buf rs1 rs2 offset)
  "BEQ rs1, rs2, offset (branch if equal)"
  (rv-emit-b-type buf offset rs2 rs1 #x0 #x63))

(defun rv-emit-bne (buf rs1 rs2 offset)
  "BNE rs1, rs2, offset (branch if not equal)"
  (rv-emit-b-type buf offset rs2 rs1 #x1 #x63))

(defun rv-emit-blt (buf rs1 rs2 offset)
  "BLT rs1, rs2, offset (branch if less than, signed)"
  (rv-emit-b-type buf offset rs2 rs1 #x4 #x63))

(defun rv-emit-bge (buf rs1 rs2 offset)
  "BGE rs1, rs2, offset (branch if greater or equal, signed)"
  (rv-emit-b-type buf offset rs2 rs1 #x5 #x63))

(defun rv-emit-bltu (buf rs1 rs2 offset)
  "BLTU rs1, rs2, offset (branch if less than, unsigned)"
  (rv-emit-b-type buf offset rs2 rs1 #x6 #x63))

(defun rv-emit-bgeu (buf rs1 rs2 offset)
  "BGEU rs1, rs2, offset (branch if greater or equal, unsigned)"
  (rv-emit-b-type buf offset rs2 rs1 #x7 #x63))

;; --- U-type instructions ---

(defun rv-emit-lui (buf rd imm20)
  "LUI rd, imm20 (load upper immediate, bits [31:12])"
  (rv-emit-u-type buf imm20 rd #x37))

(defun rv-emit-auipc (buf rd imm20)
  "AUIPC rd, imm20 (add upper immediate to PC)"
  (rv-emit-u-type buf imm20 rd #x17))

;; --- J-type / JALR ---

(defun rv-emit-jal (buf rd offset)
  "JAL rd, offset (jump and link, 21-bit signed offset)"
  (rv-emit-j-type buf offset rd #x6F))

(defun rv-emit-jalr (buf rd rs1 imm12)
  "JALR rd, rs1, imm12 (jump and link register)"
  (rv-emit-i-type buf imm12 rs1 #x0 rd #x67))

;; --- System instructions ---

(defun rv-emit-fence-i (buf)
  "FENCE.I -- order this hart's instruction fetch after its own stores."
  (rv-emit-u32 buf #x0000100F))

(defun rv-emit-ecall (buf)
  "ECALL (environment call)"
  (rv-emit-i-type buf #x000 +rv-x0+ #x0 +rv-x0+ #x73))

(defun rv-emit-ebreak (buf)
  "EBREAK (breakpoint)"
  (rv-emit-i-type buf #x001 +rv-x0+ #x0 +rv-x0+ #x73))

(defun rv-emit-fence (buf pred succ)
  "FENCE pred, succ (memory ordering).
   pred/succ are 4-bit masks: bit3=i, bit2=o, bit1=r, bit0=w."
  (rv-emit-i-type buf (logior (ash (logand pred #xF) 4)
                                              (logand succ #xF))
                                      +rv-x0+ #x0 +rv-x0+ #x0F))

(defun rv-emit-wfi (buf)
  "WFI (wait for interrupt, needs M-mode privilege)"
  (rv-emit-i-type buf #x105 +rv-x0+ #x0 +rv-x0+ #x73))

;; --- CSR instructions ---

(defun rv-emit-csrrs (buf rd csr rs1)
  "CSRRS rd, csr, rs1 (read-set CSR)"
  (rv-emit-i-type buf csr rs1 #x2 rd #x73))

(defun rv-emit-csrrw (buf rd csr rs1)
  "CSRRW rd, csr, rs1 (read-write CSR)"
  (rv-emit-i-type buf csr rs1 #x1 rd #x73))

(defun rv-emit-csrrc (buf rd csr rs1)
  "CSRRC rd, csr, rs1 (read-clear CSR)"
  (rv-emit-i-type buf csr rs1 #x3 rd #x73))

;; --- Atomic (A extension, opcode #b0101111 = #x2F) ---

(defun rv-emit-amoswap (buf rd rs2 rs1 aqrl)
  "AMOSWAP.D (RV64) / AMOSWAP.W (RV32) rd, rs2, (rs1) with acquire/release.
   AQRL: bit1=aq, bit0=rl.  AMOSWAP.D DOES NOT EXIST ON RV32 -- funct3 is the
   access width, so emitting 011 there is an illegal instruction, not a wider
   swap."
  (rv-emit-u32 buf (logior (ash #x01 27)              ; funct5 = 00001
                            (ash (logand aqrl #x3) 25) ; aq/rl
                            (ash (logand rs2 #x1F) 20)
                            (ash (logand rs1 #x1F) 15)
                            (ash (if *riscv-64-bit* #x3 #x2) 12) ; width: D or W
                            (ash (logand rd #x1F) 7)
                            #x2F)))

(defun rv-emit-amoswap-d (buf rd rs2 rs1 aqrl)
  "Deprecated name kept for callers; dispatches on width."
  (rv-emit-amoswap buf rd rs2 rs1 aqrl))

;; --- Pseudo-instructions ---

(defun rv-emit-nop (buf)
  "NOP (addi x0, x0, 0)"
  (rv-emit-addi buf +rv-x0+ +rv-x0+ 0))

(defun rv-emit-mv (buf rd rs1)
  "MV rd, rs1 (addi rd, rs1, 0)"
  (rv-emit-addi buf rd rs1 0))

(defun rv-emit-li (buf rd imm64)
  "Load a 64-bit immediate into RD. Uses the minimal instruction sequence:
   - Small values (fits in 12-bit signed): addi rd, x0, imm
   - 32-bit values: lui + addi
   - Large values: lui + addi + slli + addi (up to 6 instructions for full 64-bit)"
  ;; RV32: every immediate IS 32 bits.  Re-read it as signed-32 so cases 1 and 2
  ;; cover the whole range and the 64-bit chain below is unreachable.
  ;; (Within 30 bits it already is, and the masking makes bignums in an RV32 image.)
  (unless (or *riscv-64-bit* (< #x-20000000 imm64 #x20000000))
    (let ((v (logand imm64 #xFFFFFFFF)))
      (setf imm64 (if (logbitp 31 v) (- v #x100000000) v))))
  (cond
    ;; Case 1: fits in signed 12-bit [-2048, 2047]
    ((and (>= imm64 -2048) (<= imm64 2047))
     (rv-emit-addi buf rd +rv-x0+ (logand imm64 #xFFF)))

    ;; Case 2: fits in signed 32-bit -- AND, on RV64, so does the LUI part
    ;; after ADDI's rounding.  #x7FFFF800..#x7FFFFFFF round UP to LUI #x80000,
    ;; which RV64 sign-extends to #xFFFFFFFF80000000, and the ADDI then leaves
    ;; #xFFFFFFFF7FFFFxxx.  That is the tagged #x3FFFFFFF: RANDOM's
    ;; (LOGAND ... #x3FFFFFFF) kept every bit above 31, the seed grew by the
    ;; multiplier on every call, and every random float ran off past its limit
    ;; (upstream FLOOR.3-6, SIN.2, RATIONAL.3 ... on riscv64).  Those take case 3.
    ((or (not *riscv-64-bit*)
         (and (>= imm64 (- (ash 1 31))) (<= imm64 (1- (ash 1 31)))
              (let* ((lo12 (logand imm64 #xFFF))
                     (lo12-sext (if (>= lo12 #x800) (- lo12 #x1000) lo12)))
                (<= (- imm64 lo12-sext) (1- (ash 1 31))))))
     (let* ((lo12 (logand imm64 #xFFF))
            (lo12-sext (if (>= lo12 #x800) (- lo12 #x1000) lo12))
            (hi20 (ash (- imm64 lo12-sext) -12)))
       (rv-emit-lui buf rd (logand hi20 #xFFFFF))
       (when (/= lo12-sext 0)
         (rv-emit-addi buf rd rd (logand lo12-sext #xFFF)))))

    ;; Case 3: full 64-bit immediate — shift-and-add, no scratch register.
    ;;
    ;; TWO BUGS LIVED IN THE OLD `lui scratch,hi20; add rd,rd,scratch` form:
    ;;
    ;;   1. The scratch was hard-coded to t0, and every caller of this path
    ;;      passes t0 AS RD -- so the LUI destroyed the high half that had just
    ;;      been shifted into place, leaving twice the low half.
    ;;   2. LUI SIGN-EXTENDS on RV64.  Any low half with bit 31 set (which is
    ;;      every virt DRAM address, since DRAM starts at 0x80000000) came out
    ;;      as 0xFFFFFFFF_8......, so the store faulted on a nonsense address.
    ;;
    ;; Building the value as one signed-32 head plus three NON-NEGATIVE
    ;; sub-2048 ADDI chunks avoids both: ADDI's immediate is never negative
    ;; here, so nothing sign-extends, and RD is the only register touched.
    ;; Fixed six instructions, so the two-pass size measurement stays stable.
    (t
     (let* ((val (if (minusp imm64) (logand imm64 #xFFFFFFFFFFFFFFFF) imm64))
            (hi32 (logand (ash val -32) #xFFFFFFFF))
            (lo32 (logand val #xFFFFFFFF))
            (c-a (logand (ash lo32 -21) #x7FF))   ; bits 31..21  (11 bits)
            (c-b (logand (ash lo32 -10) #x7FF))   ; bits 20..10  (11 bits)
            (c-c (logand lo32 #x3FF)))            ; bits  9..0   (10 bits)
       ;; Upper 32 bits via the signed-32 path (recursion terminates: case 2).
       (rv-emit-li buf rd (if (logbitp 31 hi32)
                              (- hi32 #x100000000)
                              hi32))
       (rv-emit-slli buf rd rd 11)
       (rv-emit-addi buf rd rd c-a)
       (rv-emit-slli buf rd rd 11)
       (rv-emit-addi buf rd rd c-b)
       (rv-emit-slli buf rd rd 10)
       (rv-emit-addi buf rd rd c-c)))))

;;; ============================================================
;;; Convention slots (nargs / cenv / mv-count)
;;; ============================================================
;;;
;;; x64 and aarch64 keep these in spare PHYSICAL registers.  RISC-V has spare
;;; registers too, but the i386 translator already established the portable
;;; shape -- fixed absolute slots written by the caller and read by the callee
;;; -- and single-threaded cooperative execution makes a memory slot exactly as
;;; correct as a register.  Mirroring i386 keeps one contract to reason about.
;;;
;;; Placed at 0x80700000: inside virt's DRAM, above the page tables
;;; (0x80500000) and well below wired memory (0x82000000), so it collides with
;;; neither the downward stack (top 0x80400000) nor the heap.
(defparameter *rv-globals-base* #x80700000
  "Base of the RISC-V absolute-address convention slot block.

   #x80700000 IS BARE-METAL ONLY.  It is DRAM on QEMU virt, chosen because the
   shared #x10000000 block is the NS16550 UART's MMIO window there.  Under
   hosted Linux neither address is special and #x80700000 is simply NOT MAPPED:
   INSTALL-RISCV-TRANSLATOR moves this into the mmap'd heap when
   *RISCV-LINUX-MODE* is set.  Measured before it did — the hosted image
   mmap'd its heap successfully and then took SIGSEGV at si_addr=0x80700000 on
   the first :set-nargs, which qemu-riscv64-static -strace named in one line.

   RISCV64 is not one target.  Bare and hosted are different memory maps,
   and every absolute address this back end bakes has to follow that.")
(defparameter *rv-hosted-globals-base* #x10000380
  "Convention slots for the HOSTED port, inside the mmap'd heap and above the
   Cheney metadata at #x10000040: in the free span below the handler stack,
   past the longjmp scratch (#x300).  (#x360 held the old BALANCED-CAP's
   capped-push count; nothing uses it now.)

   NOT #x10000A00, where it was (i386's choice).  i386 and ARM32 stack 4-byte
   words, so their 21 handler frames end at #x100006A8; this port's frames are
   96 bytes, and frame N is at #x10000408 + 96*N, so frames 15..20 covered
   #x10000A00.  The closure-env slot (+8) was FRAME 16's saved SP: every
   closure call overwrote it, and a longjmp to that frame restored a tagged
   closure-env pointer as the stack pointer.  Measured: a HANDLER-BIND handler
   invoking a RESTART-CASE restart inside a DEFUN, nested under one more
   HANDLER-BIND, runs at depth 16-18 and jumped to e9..1bfcfc with sp
   = #x1bfcfd91 (restart-case-semantics, both widths).")
(defun rv-nargs-addr ()
  "THE NARGS SLOT IS THE SHARED CONTRACT ADDRESS #x10000150 IN HOSTED MODE, not
   globals_base+0, and that is a correctness requirement rather than tidiness.

   mvm/cl-eval.lisp reads the RAW LITERAL #x10000150 in two places — the macro
   expander shims, which check `(= nargs 2)'.  A back end that writes nargs
   anywhere else leaves those reads looking at a word nothing ever wrote, so the
   comparison is against zero and every (funcall (macro-function 'X) form env)
   signals PROGRAM-ERROR.  This is the i386 #260 defect, whose fix (route the
   shims through the %GET-NARGS primitive) is written but NOT merged, because it
   converted four ladder libraries from exit 0 to exit 139 for reasons still
   unfound.  Rather than inherit an unmerged fix, this port does what #261 did for
   mv-count: a convention slot that SHARED SOURCE reads lives at the shared
   address, full stop.

   HOW IT PRESENTED, because the symptom names nothing: the real CL image built,
   booted, ran ~885 blocks, and died building the string \"force-output requires 0
   or 1 arguments\" — an ARITY error, because the &rest prologue read a stale nargs
   and made a list with too many elements.  The error reporter then faulted at
   si_addr=0x56, so the visible failure was a wild pointer two layers below the
   cause.  Reconstructing that string out of the instruction trace (the stores are
   tagged character codes) is what turned it into a one-line fix.

   #x10000150 is inside the mmap'd heap and below the allocator start, exactly
   where the shared low-memory map puts it.  BARE metal keeps globals_base+0: no
   shared-source read reaches it there, and #x10000150 is UART MMIO on virt."
  (if *riscv-linux-mode* #x10000150 (+ *rv-globals-base* #x00)))
(defun rv-cenv-addr ()  (+ *rv-globals-base* #x08))
;;; MV-COUNT DIVERGES FROM THE SHARED CONTRACT ADDRESS, AND MUST.
;;; modus.mvm::+mv-count-addr+ is #x10000090, baked into compiler-emitted
;;; mem-refs and into shared CL source.  On QEMU virt that address is not RAM
;;; at all -- it is INSIDE the NS16550 UART's MMIO window at 0x10000000 -- so
;;; honouring the shared address would turn every epilogue's "I returned one
;;; value" reset into a UART register write.  A private slot is therefore the
;;; only safe choice here, with the consequence stated plainly: MULTIPLE-VALUE
;;; forms that read the shared literal will NOT see what :set-mv-count wrote,
;;; so multiple values are not yet correct on RISC-V.  Fixing that properly
;;; means making +mv-count-addr+ per-target, which is a change to shared code.
;;; The MV-count slot is NO LONGER private to this back end.  It is
;;; +MV-COUNT-ADDR+, set per target in mvm/target.lisp (RISC-V's value is
;;; #x80700010, in DRAM, because #x10000090 is UART MMIO on virt) and injected
;;; into every compilation, so compiler-expanded mem-refs, shared CL source and
;;; this :set-mv-count all name the same word.  Read it at EMISSION time: the
;;; target is chosen before translation, not when this file loads.

(defparameter *rv-tls-window* nil
  "THE PER-THREAD WINDOW (hosted RV64 with native threads; translate-riscv-threads.lisp).
   The convention slots at #x10000000 + n that belong to one thread -- argument count, multiple
   values, handler frames, closure environment -- are at that address plus the register TP: 0
   on the main thread, a worker's window block - #x10000000 on a worker.  NIL: one thread, and
   the addresses are constants.")

(defun rv-window-split (addr)
  "(values HI LO): ADDR = (HI << 12) + LO, LO signed."
  (let ((hi (ash (+ addr #x800) -12)))
    (values hi (- addr (ash hi 12)))))

(defun rv-emit-window-addr (buf rd addr)
  "RD = this thread's address of the convention slot ADDR.  Clobbers nothing else."
  (if *rv-tls-window*
      (multiple-value-bind (hi lo) (rv-window-split addr)
        (rv-emit-lui buf rd hi)
        (rv-emit-add buf rd rd +rv-tp+)
        (unless (eql lo 0) (rv-emit-addi buf rd rd lo)))
      (rv-emit-li buf rd addr)))

(defun rv-emit-abs-base (buf rd addr)
  "RD = a base near ADDR; returns the rest, for a load's or store's 12-bit offset.  One
   LUI, but on RV64 a LUI that would sign-extend (bare metal's #x80700000) is the whole
   address."
  (if (or (not *riscv-64-bit*) (< addr #x7FFFF800))
      (multiple-value-bind (hi lo) (rv-window-split addr)
        (rv-emit-lui buf rd (logand hi #xFFFFF))
        lo)
      (progn (rv-emit-li buf rd addr) 0)))

(defun rv-emit-store-abs (buf src-reg addr)
  "Store SRC-REG (one WORD, 8 or 4 bytes) to convention slot ADDR via t1, so t0 stays free."
  (if *rv-tls-window*
      (multiple-value-bind (hi lo) (rv-window-split addr)
        (rv-emit-lui buf +rv-t1+ hi)
        (rv-emit-add buf +rv-t1+ +rv-t1+ +rv-tp+)
        (rv-emit-store-word buf src-reg +rv-t1+ lo))
      (let ((lo (rv-emit-abs-base buf +rv-t1+ addr)))
        (rv-emit-store-word buf src-reg +rv-t1+ lo))))

(defun rv-emit-load-abs (buf rd addr)
  "Load one WORD (8 or 4 bytes) from convention slot ADDR into RD (via t1)."
  (if *rv-tls-window*
      (multiple-value-bind (hi lo) (rv-window-split addr)
        (rv-emit-lui buf +rv-t1+ hi)
        (rv-emit-add buf +rv-t1+ +rv-t1+ +rv-tp+)
        (rv-emit-load-word buf rd +rv-t1+ lo))
      (let ((lo (rv-emit-abs-base buf +rv-t1+ addr)))
        (rv-emit-load-word buf rd +rv-t1+ lo))))

(defun rv-emit-branch (buf kind rs1 rs2 offset)
  "The one-instruction branch: +/-4 KB."
  (ecase kind
    (:beq (rv-emit-beq buf rs1 rs2 offset))
    (:bne (rv-emit-bne buf rs1 rs2 offset))
    (:blt (rv-emit-blt buf rs1 rs2 offset))
    (:bge (rv-emit-bge buf rs1 rs2 offset))))

(defun rv-emit-branch-far (buf kind rs1 rs2 offset short)
  "Emit a conditional branch to OFFSET: SHORT, as itself, else so that it can reach
   ANYWHERE within JAL range, as the INVERTED condition skipping an unconditional jump:

       <inverted> rs1, rs2, +8
       jal  x0, offset-4

   WHO DECIDES.  Never this function: pass 1 builds the label map WHILE measuring,
   so an early branch sees no target yet, and a size chosen here from OFFSET would
   differ in pass 2.  Pass 1 measures every branch long; then RV-PLAN-SHORT chooses,
   once, the ones whose long distance fits, and the caller passes its answer
   (*RV-SHORT*) in every later pass.

   The JAL's displacement is measured from the JAL, which sits 4 bytes after the
   branch OFFSET was measured from -- hence offset-4."
  (if short
      (rv-emit-branch buf kind rs1 rs2 offset)
      (progn
        ;; The inverse of each test, because the jump is what the
        ;; ORIGINAL condition should reach.
        (rv-emit-branch buf (ecase kind (:beq :bne) (:bne :beq) (:blt :bge) (:bge :blt))
                        rs1 rs2 8)
        (rv-emit-j buf (- offset 4)))))

(defun rv-emit-j (buf offset)
  "J offset (unconditional jump, jal x0, offset)"
  (rv-emit-jal buf +rv-x0+ offset))

(defun rv-emit-ret (buf)
  "RET (jalr x0, ra, 0)"
  (rv-emit-jalr buf +rv-x0+ +rv-ra+ 0))

(defun rv-emit-call (buf offset)
  "CALL offset (auipc ra, hi20; jalr ra, ra, lo12) for +-2GB range."
  (let* ((lo12 (logand offset #xFFF))
         (lo12-sext (if (>= lo12 #x800) (- lo12 #x1000) lo12))
         (hi20 (logand (ash (- offset lo12-sext) -12) #xFFFFF)))
    (rv-emit-auipc buf +rv-ra+ hi20)
    (rv-emit-jalr buf +rv-ra+ +rv-ra+ (logand lo12-sext #xFFF))))

(defun rv-emit-neg (buf rd rs1)
  "NEG rd, rs1 (sub rd, x0, rs1)"
  (rv-emit-sub buf rd +rv-x0+ rs1))

(defun rv-emit-not (buf rd rs1)
  "NOT rd, rs1 (xori rd, rs1, -1)"
  (rv-emit-xori buf rd rs1 #xFFF))

(defun rv-emit-seqz (buf rd rs1)
  "SEQZ rd, rs1 (sltiu rd, rs1, 1)"
  (rv-emit-i-type buf 1 rs1 #x3 rd #x13))

(defun rv-emit-snez (buf rd rs1)
  "SNEZ rd, rs1 (sltu rd, x0, rs1)"
  (rv-emit-r-type buf #x00 rs1 +rv-x0+ #x3 rd #x33))

;;; ============================================================
;;; Virtual Register Resolution
;;; ============================================================

(defun rv-resolve-vreg (vreg)
  "Map an MVM virtual register to a RISC-V physical register number.
   Returns NIL for spilled registers (V12-V15, VPC)."
  (when (< vreg (length *riscv-reg-map*))
    (aref *riscv-reg-map* vreg)))

(defconstant +rv-spill-base-offset+ -120
  "FP-relative offset for the first spill slot (V12).
   Spill slots are below the save area (14 regs * 8 = 112 bytes).
   V12 at FP-120, V13 at FP-128, V14 at FP-136, V15 at FP-144.")

(defconstant +rv-frame-slot-base+ -152
  "FP-relative offset for frame slot 0 (local variables via obj-ref VFP).
   Frame slots grow downward: slot N is at FP + frame-slot-base + N*(-8).
   This is below all spill slots (which end at FP-144) to avoid overlap.")

(defconstant +rv-local-frame-size+ 1056
  "Bytes reserved for locals: 4 spill slots (32) + 128 frame slots (1024).
   Total frame = this + 112 (save area) = 1168.

   ONE HUNDRED TWENTY-EIGHT FRAME SLOTS, THE SAME COUNT AS translate-x64's
   +frame-slot-base+ AREA -- not eight.  The MVM compiler addresses let-bound
   locals as `obj-ref VFP <idx>' with an index it chooses per function, and
   nothing tells the back end a bound; x64 reserves 128 slots (1024 bytes,
   total frame 1120) precisely because the index is not bounded by anything
   the translator can see.

   RISC-V reserved EIGHT.  A function with a ninth local then addressed
   fp-160-8*8 = fp-216, which is BELOW a 208-byte frame -- memory the next
   CALL's own frame occupies, so the local read back whatever the callee
   left there.  Measured in the real CL image: %GV-CELL's `%gv-holder' read
   RAW 0 out of its slot, and 0 is neither NIL (#xDEAD0001) nor cons-tagged,
   so `(car %gv-holder)' fell into %SIGNAL-TYPE-ERROR -- whose own use of a
   special re-entered %GV-CELL, giving the infinite mutual recursion that
   looked like a hang.  %GV-CELL binds eight locals and calls two functions.

   THE 12-BIT IMMEDIATE IS THE CEILING HERE.  Every prologue offset is
   sp-relative and every slot offset fp-relative, and RISC-V I-type
   immediates are signed 12-bit: -2048..2047.  Total frame 1168 and the
   deepest slot at fp-1168 both fit; a larger frame would need the offsets
   materialised into a register first, so raising this count is not free.")

(defvar *rv-locals-bytes* +rv-local-frame-size+
  "Locals region of the function being translated, set by its FRAME-ENTER.")

(defun rv-locals-bytes (slots)
  "Locals region for SLOTS frame slots: slot N is at fp-152-N*word, the save
   area takes the 112 above, so 40+SLOTS*word covers them; rounded to 16.  The
   unsized frame keeps its 1056 bytes."
  (if (= slots +frame-legacy-slots+)
      +rv-local-frame-size+
      (logand (+ 40 (* slots (rv-word-size)) 15) (lognot 15))))

(defun rv-emit-frame-slot-access (buf load-p reg idx)
  "Load (LOAD-P) or store REG at frame slot IDX.  Slots past the 12-bit reach
   of fp go through t0 (load) or t6 (store) as the address."
  (let ((off (+ +rv-frame-slot-base+ (* idx (- (rv-word-size))))))
    (if (>= off -2048)
        (if load-p
            (rv-emit-load-word buf reg +rv-fp+ off)
            (rv-emit-store-word buf reg +rv-fp+ off))
        (let ((addr (if load-p +rv-t0+ +rv-t6+)))
          (rv-emit-li buf addr off)
          (rv-emit-add buf addr +rv-fp+ addr)
          (if load-p
              (rv-emit-load-word buf reg addr 0)
              (rv-emit-store-word buf reg addr 0))))))

(defun rv-spill-offset (vreg)
  "Compute the FP-relative offset for a spilled vreg (V12-V15)."
  (+ +rv-spill-base-offset+ (* (- vreg 12) -8)))

(defun rv-vreg-spills-p (vreg)
  "Does VREG live in a spill slot?  ONLY V12-V15 DO.

   `rv-resolve-vreg' answers NIL for two different things: a vreg that spills
   (V12-V15) and a vreg that HAS NO LOCATION AT ALL -- VPC, index 22, marked
   `nil ; VPC -> not mapped' in *riscv-reg-map*, and any index past the map's
   end.  Treating the second as the first is silent: `rv-spill-offset'
   extrapolates its arithmetic happily and hands back fp-200 for VPC, which is
   a REAL, LIVE address inside the frame, so the mistake becomes a load of
   someone else's local rather than an error.  translate-x64 draws this line
   explicitly (`vreg-spills-p' is (and (>= vreg 9) (<= vreg 15)) and both
   emit-load-vreg and emit-store-vreg ERROR otherwise); RISC-V did not."
  (and (>= vreg 12) (<= vreg 15)))

(defun rv-vreg-or-load (buf vreg target-phys)
  "Resolve VREG to a physical register. If VREG is spilled, load it from
   the frame into TARGET-PHYS (a scratch register) and return TARGET-PHYS.
   Otherwise return the physical register directly."
  (let ((phys (rv-resolve-vreg vreg)))
    (cond (phys phys)
          ((rv-vreg-spills-p vreg)
           (rv-emit-load-word buf target-phys +rv-fp+ (rv-spill-offset vreg))
           target-phys)
          (t (error "MVM RISC-V: cannot load vreg ~D -- it has no location" vreg)))))

(defun rv-store-vreg (buf vreg phys)
  "If VREG is spilled, store PHYS back to the frame slot for VREG.
   If VREG is in a register, emit a move if PHYS differs from the target."
  (let ((dest (rv-resolve-vreg vreg)))
    (cond (dest
           (when (/= dest phys)
             (rv-emit-mv buf dest phys)))
          ((rv-vreg-spills-p vreg)
           (rv-emit-store-word buf phys +rv-fp+ (rv-spill-offset vreg)))
          (t (error "MVM RISC-V: cannot store vreg ~D -- it has no location" vreg)))))

(defun rv-vreg-dest (vreg)
  "VREG's physical register, or t0 when it spills."
  (or (rv-resolve-vreg vreg) +rv-t0+))

;;; ============================================================
;;; MVM -> RISC-V Translation
;;; ============================================================

(defvar *rv-last-cmp-rs1* +rv-t3+
  "Physical register holding the first operand of the most recent MVM-CMP.")
(defvar *rv-last-cmp-rs2* +rv-t4+
  "Physical register holding the second operand of the most recent MVM-CMP.")

;;; RISC-V has no flags: CMP keeps its operands for the branch.  In t3 and t4, when anything
;;; may lie between; but nearly always the branch is the next instruction and nothing else
;;; reads them, and then the branch compares CMP's own operands (RV-PLAN-FUNCTION).
(defvar *rv-marks* nil
  "What the translator knows of each position of the bytecode it is on: a byte for each, of
   +RV-MARK-TARGET+ (a branch lands here), +RV-MARK-FUSED+ (the compare that ends here is its
   branch's own) and +RV-MARK-SHORT+ (the conditional branch that ends here is within one
   instruction's reach).  NIL: nothing is known.")
(defvar *rv-marks-base* 0 "The position *RV-MARKS*' first byte is for.")
(defconstant +rv-mark-target+ 1)
(defconstant +rv-mark-fused+ 2)
(defconstant +rv-mark-short+ 4)

(defun rv-make-marks (start end)
  "Marks for the bytecode in [START, END), and for END, where its last instruction ends."
  (make-array (+ (- end start) 1) :element-type '(unsigned-byte 8) :initial-element 0))

(defun rv-marked-p (pc mark)
  (let ((marks *rv-marks*))
    (and marks (logtest mark (aref marks (- pc *rv-marks-base*))))))

(defun rv-mark (pc mark)
  (let ((i (- pc *rv-marks-base*)))
    (setf (aref *rv-marks* i) (logior mark (aref *rv-marks* i)))))

(defun rv-plan-function (bytes start end)
  "Mark in *RV-MARKS* the branch targets of the function in [START, END) of BYTES, and its fused
   compares: all of them when every branch on a comparison directly follows one and is no
   branch's target, else none.  Returns how many conditional branches it has."
  (let ((fused t) (compare nil) (pc start) (n 0))
    (map-branch-targets (lambda (target)
                          (when (<= start target end) (rv-mark target +rv-mark-target+)))
                        bytes start end)
    (loop while (< pc end)
          do (let ((op (aref bytes pc)) (next 0))
               (setf next (+ pc (instruction-size (aref bytes pc))))
               (when (<= +op-beq+ op +op-bnnull+)
                 (incf n)
                 (when (<= op +op-bgt+)
                   (if (and compare (not (rv-marked-p pc +rv-mark-target+)))
                       (rv-mark pc +rv-mark-fused+)
                       (setf fused nil))))
               (setf compare (or (= op +op-cmp+) (= op +op-test+)
                                 (= op +op-cmp-imm+) (= op +op-test-imm+))
                     pc next)))
    (unless fused
      (loop for i from (- start *rv-marks-base*) to (- end *rv-marks-base*)
            do (setf (aref *rv-marks* i) (logand (aref *rv-marks* i) (lognot +rv-mark-fused+)))))
    n))

(defun rv-plan-short (bytes start end place label-map)
  "Mark the conditional branches in [START, END) of BYTES whose target LABEL-MAP, measured
   with every branch long, puts within +/-4 KB.  Shorter branches only bring things nearer.
   PLACE gives a branch's own place, asked of each in turn."
  (let ((pc start))
    (loop while (< pc end)
          do (let ((op (aref bytes pc)) (next (+ pc (instruction-size (aref bytes pc)))))
               (when (and (<= +op-beq+ op +op-bnnull+)
                          (< -4080 (- (gethash (+ next (insn-branch-offset
                                                        op (cadr (decode-instruction bytes pc))))
                                               label-map 1000000)
                                      (funcall place pc))
                             4080))
                 (rv-mark next +rv-mark-short+))
               (setf pc next)))))

;;; SHARED ROUTINES, once per image after the handler stack's slow paths
;;; (RV-EMIT-SHARED-ROUTINES); the runtime native tier calls the image's.
(defvar *rv-shared-offsets* nil
  "Their native offsets while translating, a vector in RV-EMIT-SHARED-ROUTINES' order, or
   :MEASURE; NIL: the sequences stay inline.")

(defun rv-emit-shared-call (buf index)
  "Call shared routine INDEX: 8 bytes, t1 the link register."
  (rv-emit-stub-call buf (if (vectorp *rv-shared-offsets*)
                             (aref *rv-shared-offsets* index)
                             *rv-shared-offsets*)
                     +rv-t1+))

;;; ============================================================
;;; Checked arithmetic: overflow promotes to a bignum
;;; ============================================================

(defvar *riscv-genarith-offsets* nil
  "Alist (NAME . bytecode-offset) of GENERIC-ADD / GENERIC-SUBTRACT /
   GENERIC-MULTIPLY in the module being translated, bound by cross.lisp's
   TRANSLATE-MODULE-TO-NATIVE.  The :ADD-CHECKED family calls them when the
   fixnum result overflows.  NIL, or a name missing, means the module has no
   generic arithmetic (the small ladder images): those ops then wrap, as on
   aarch64 without its offsets.")

(defun rv-genarith-offset (name)
  (cdr (assoc name *riscv-genarith-offsets* :test #'string=)))

(defun rv-emit-genarith-call (buf ra rb bc-offset function-table)
  "The overflow slow path: GENERIC-xxx(RA, RB), result in t2.  An arithmetic
   op is not a call to the compiler, so everything it may consider live
   survives: a0-a3 (V0-V3) are saved here, s1-s7/s11 (V4-V11) and fp by the
   callee's own prologue; VA/VL/VN are global and must NOT be restored.  RA
   and RB may be any of a0-a3/t0/t1, so both are staged in t3/t4 before a0/a1
   (or t1, which STORE-ABS uses) are written.  Fixed size in both passes: the
   call is always AUIPC+JALR, and the target is only known in pass 2."
  (let ((w (rv-word-size)))
    (rv-emit-mv buf +rv-t3+ ra)
    (rv-emit-mv buf +rv-t4+ rb)
    (rv-emit-addi buf +rv-sp+ +rv-sp+ (logand (- (* 4 w)) #xFFF))
    (rv-emit-store-word buf +rv-a0+ +rv-sp+ 0)
    (rv-emit-store-word buf +rv-a1+ +rv-sp+ w)
    (rv-emit-store-word buf +rv-a2+ +rv-sp+ (* 2 w))
    (rv-emit-store-word buf +rv-a3+ +rv-sp+ (* 3 w))
    (rv-emit-mv buf +rv-a0+ +rv-t3+)
    (rv-emit-mv buf +rv-a1+ +rv-t4+)
    (rv-emit-li buf +rv-t2+ 2)
    (rv-emit-store-abs buf +rv-t2+ (rv-nargs-addr))
    (let* ((target (and function-table (gethash bc-offset function-table)))
           (rel (if target (- target (rv-current-offset buf)) 0)))
      (rv-emit-call buf rel))
    (rv-emit-mv buf +rv-t2+ +rv-a0+)
    (rv-emit-load-word buf +rv-a0+ +rv-sp+ 0)
    (rv-emit-load-word buf +rv-a1+ +rv-sp+ w)
    (rv-emit-load-word buf +rv-a2+ +rv-sp+ (* 2 w))
    (rv-emit-load-word buf +rv-a3+ +rv-sp+ (* 3 w))
    (rv-emit-addi buf +rv-sp+ +rv-sp+ (* 4 w))))

(defun rv-genarith-call-size (ra rb)
  "Byte size of RV-EMIT-GENARITH-CALL, measured by emitting it."
  (let ((tmp (make-rv-buffer)))
    (rv-emit-genarith-call tmp ra rb 0 nil)
    (rv-current-offset tmp)))

(defun rv-emit-header-field (buf rd rs load)
  "RD = what LOAD, called with BUF, makes of the header of the object in RS; the fixnum 0
   when RS is anything else.  RD is not RS.  Clobbers t2 and t3.

   T has the object tag and is no object: T-9 is unmapped.  Hosted RV32 keeps every object
   below 2^30, and T is negative as a signed word; elsewhere it is NIL + #x1008, from the
   NIL register (RV-EMIT-LI would take six instructions on RV64)."
  (let ((skips nil))
    (rv-emit-andi buf +rv-t2+ rs #x0F)                    ; +tag-mask+
    (rv-emit-addi buf +rv-t2+ +rv-t2+ (- (rv-object-tag)))
    (unless (and *riscv-linux-mode* (not *riscv-64-bit*))
      (multiple-value-bind (hi lo) (rv-window-split (- (ct-t-value) (ct-nil-value)))
        (rv-emit-lui buf +rv-t3+ hi)
        (rv-emit-add buf +rv-t3+ +rv-t3+ +rv-s10+)
        (rv-emit-addi buf +rv-t3+ +rv-t3+ lo)))
    (rv-emit-mv buf rd +rv-x0+)
    (push (rv-current-offset buf) skips)
    (rv-emit-bne buf +rv-t2+ +rv-x0+ 0)
    (push (rv-current-offset buf) skips)
    (if (and *riscv-linux-mode* (not *riscv-64-bit*))
        (rv-emit-blt buf rs +rv-x0+ 0)
        (rv-emit-beq buf rs +rv-t3+ 0))
    (funcall load buf)
    (dolist (at skips) (rv-patch-branch-here buf at))))

(defun rv-emit-obj-subtag (buf rd rs)
  "RD = the tagged subtag of the object in RS, or 0: the header's low byte."
  (rv-emit-header-field buf rd rs
                        (lambda (buf)
                          (rv-emit-lbu buf rd rs (- (rv-object-tag)))
                          (rv-emit-slli buf rd rd 1))))

(defun rv-emit-array-len (buf rd rs)
  "RD = the tagged length in the header of the object in RS, or 0: bits 8..31."
  (rv-emit-header-field buf rd rs
                        (lambda (buf)
                          (if *riscv-64-bit*
                              (rv-emit-i-type buf (- (rv-object-tag)) rs #x6 rd #x03) ; LWU
                              (rv-emit-lw buf rd rs (- (rv-object-tag))))
                          (rv-emit-srli buf rd rd 8)
                          (rv-emit-slli buf rd rd 1))))

(defun rv-emit-overflow-routine (buf gen function-table)
  "t2 = GEN(t3, t4), its bytecode offset: the checked arithmetic's slow path, as
   RV-EMIT-GENARITH-CALL.  Entered with t1 the return address."
  (let ((w (rv-word-size)) (args (list +rv-a0+ +rv-a1+ +rv-a2+ +rv-a3+ +rv-t1+)))
    (rv-emit-addi buf +rv-sp+ +rv-sp+ (* -8 w))
    (loop for r in args for i from 0 do (rv-emit-store-word buf r +rv-sp+ (* i w)))
    (rv-emit-mv buf +rv-a0+ +rv-t3+)
    (rv-emit-mv buf +rv-a1+ +rv-t4+)
    (rv-emit-li buf +rv-t2+ 2)
    (rv-emit-store-abs buf +rv-t2+ (rv-nargs-addr))
    (let ((target (and function-table (gethash gen function-table))))
      (rv-emit-call buf (if target (- target (rv-current-offset buf)) 0)))
    (rv-emit-mv buf +rv-t2+ +rv-a0+)
    (loop for r in args for i from 0 do (rv-emit-load-word buf r +rv-sp+ (* i w)))
    (rv-emit-addi buf +rv-sp+ +rv-sp+ (* 8 w))
    (rv-emit-jalr buf +rv-x0+ +rv-t1+ 0)))

(defun rv-emit-shared-routines (buf function-table)
  "The overflow of the checked add, subtract and multiply; each returns through t1.  Returns
   their offsets, a vector.  Fixed size."
  (let ((at nil))
    (dolist (name '("GENERIC-ADD" "GENERIC-SUBTRACT" "GENERIC-MULTIPLY"))
      (push (rv-current-offset buf) at)
      (let ((gen (rv-genarith-offset name)))
        (when gen (rv-emit-overflow-routine buf gen function-table))))
    (coerce (nreverse at) 'vector)))

(defun rv-emit-overflow-call (buf ra rb index gen function-table)
  "The slow path of a checked operation on RA and RB, result in t2: shared routine INDEX, or
   inline."
  (if *rv-shared-offsets*
      (progn (rv-emit-mv buf +rv-t3+ ra)
             (rv-emit-mv buf +rv-t4+ rb)
             (rv-emit-shared-call buf index))
      (rv-emit-genarith-call buf ra rb gen function-table)))

(defun rv-overflow-call-size (ra rb)
  (if *rv-shared-offsets* 16 (rv-genarith-call-size ra rb)))

;;; ============================================================
;;; RV64: opcodes only runtime-compiled code uses
;;; ============================================================
;;;
;;; The shared 64-bit pea layers and the in-image compiler use these; the image's own code does
;;; not (its shape has no unboxed floats), so they came with the native tier.  FP vreg Fn is
;;; f(2+n): f0 and f1 are the boxed ops' scratch.  The compiler keeps none across a call.
;;; NOT here, so a function using one stays interpreted: the four-lane V4-* and integer-lane
;;; VI-* classes, which would need the V extension, and what only x86-64 emits.
(defun rv-fp-phys (n)
  (if (<= 0 n 29) (+ n 2) (error "MVM RISC-V: no FP register for F~D" n)))

(defun rv-emit-lane-address (buf arr idx shift)
  "t2 = ARR + (IDX << SHIFT), IDX a tagged index."
  (rv-emit-slli buf +rv-t2+ idx shift)
  (rv-emit-add buf +rv-t2+ +rv-t2+ arr))

(defun rv-translate-runtime-op (buf op o0 o1 o2 o3)
  "Emit OP, whose operands are O0..O3 (NIL past its own), and return T; NIL, with nothing
   emitted, when it is not one of these.  Scratch: t0/t1 hold spilled operands."
  (let ((t0 +rv-t0+) (t1 +rv-t1+) (t2 +rv-t2+) (t3 +rv-t3+) (t4 +rv-t4+) (t5 +rv-t5+)
        (word-at (- (rv-word-size) (rv-object-tag))))
    (cond
      ;; ---- integers ----
      ((or (= op +op-li-addr+) (= op +op-li-taddr+))
       (rv-emit-li buf t0 (if (= op +op-li-taddr+) (ash o1 1) o1))
       (rv-store-vreg buf o0 t0) t)
      ((= op +op-add-imm+)
       (let ((ra (rv-vreg-or-load buf o1 t0)) (k (%imm32-signed o2)))
         (if (<= -2048 k 2047)
             (rv-emit-addi buf t0 ra k)
             (progn (rv-emit-li buf t1 k) (rv-emit-add buf t0 ra t1)))
         (rv-store-vreg buf o0 t0) t))
      ((or (= op +op-and-imm+) (= op +op-or-imm+) (= op +op-xor-imm+))
       (let ((ra (rv-vreg-or-load buf o1 t0))
             (k (if (logbitp 63 o2) (- o2 #x10000000000000000) o2)))
         (if (<= -2048 k 2047)
             (cond ((= op +op-and-imm+) (rv-emit-andi buf t0 ra k))
                   ((= op +op-or-imm+) (rv-emit-ori buf t0 ra k))
                   (t (rv-emit-xori buf t0 ra k)))
             (progn
               (rv-emit-li buf t1 k)
               (cond ((= op +op-and-imm+) (rv-emit-and buf t0 ra t1))
                     ((= op +op-or-imm+) (rv-emit-or buf t0 ra t1))
                     (t (rv-emit-xor buf t0 ra t1)))))
         (rv-store-vreg buf o0 t0) t))
      ((or (= op +op-mulsplit-lo+) (= op +op-mulsplit-hi+))
       ;; the SIGNED 128-bit product of the untagged operands, split at bit O3
       (rv-emit-srai buf t0 (rv-vreg-or-load buf o1 t0) 1)
       (rv-emit-srai buf t1 (rv-vreg-or-load buf o2 t1) 1)
       (rv-emit-mul buf t2 t0 t1)
       (if (= op +op-mulsplit-hi+)
           (progn (rv-emit-mulh buf t0 t0 t1)
                  (rv-emit-slli buf t0 t0 (- 64 o3))
                  (rv-emit-srli buf t2 t2 o3)
                  (rv-emit-or buf t0 t0 t2))
           (progn (rv-emit-slli buf t0 t2 (- 64 o3))
                  (rv-emit-srli buf t0 t0 (- 64 o3))))
       (rv-emit-slli buf t0 t0 1)
       (rv-store-vreg buf o0 t0) t)
      ((or (= op +op-mul64lo+) (= op +op-mul64hi+))
       (let ((ra (rv-vreg-or-load buf o1 t0)) (rb (rv-vreg-or-load buf o2 t1)))
         (if (= op +op-mul64lo+) (rv-emit-mul buf t0 ra rb) (rv-emit-mulhu buf t0 ra rb))
         (rv-store-vreg buf o0 t0) t))
      ((= op +op-acc128+)
       ;; mem128[O0] += O2:O1, all raw
       (let ((addr (rv-vreg-or-load buf o0 t0)) (lo (rv-vreg-or-load buf o1 t1))
             (hi (rv-vreg-or-load buf o2 t2)))
         (rv-emit-ld buf t3 addr 0)
         (rv-emit-add buf t3 t3 lo)
         (rv-emit-sltu buf t4 t3 lo)                ; the carry
         (rv-emit-sd buf t3 addr 0)
         (rv-emit-ld buf t5 addr 8)
         (rv-emit-add buf t5 t5 hi)
         (rv-emit-add buf t5 t5 t4)
         (rv-emit-sd buf t5 addr 8) t))
      ;; ---- FP registers: moves in and out ----
      ((or (= op +op-fp-unbox+) (= op +op-fpd-unbox+))
       (rv-float-load-bits buf (rv-vreg-or-load buf o1 t1) t0 t2)
       (rv-emit-fmv-d-x buf (rv-fp-phys o0) t0)
       (when (= op +op-fp-unbox+)
         (rv-emit-fcvt-s-d buf (rv-fp-phys o0) (rv-fp-phys o0)))
       t)
      ((or (= op +op-fp-box+) (= op +op-fpd-box+))
       (if (= op +op-fp-box+)
           (progn (rv-emit-fcvt-d-s buf 0 (rv-fp-phys o1)) (rv-emit-fmv-x-d buf t0 0))
           (rv-emit-fmv-x-d buf t0 (rv-fp-phys o1)))
       (rv-float-box buf t0 t1 t2 (if (= op +op-fp-box+) #x64 #x60))
       (rv-store-vreg buf o0 t2) t)
      ;; packed singles start one word in, doubles 16 bytes (RV-EMIT-GC-COLLECTOR's SIZE-RULE)
      ((or (= op +op-fp-lane-load+) (= op +op-fpd-lane-load+))
       (let ((arr (rv-vreg-or-load buf o1 t0)) (idx (rv-vreg-or-load buf o2 t1)))
         (if (= op +op-fp-lane-load+)
             (progn (rv-emit-lane-address buf arr idx 1)
                    (rv-emit-flw buf (rv-fp-phys o0) t2 word-at))
             (progn (rv-emit-lane-address buf arr idx 2)
                    (rv-emit-fld buf (rv-fp-phys o0) t2 (- 16 (rv-object-tag)))))
         t))
      ((or (= op +op-fp-lane-store+) (= op +op-fpd-lane-store+))
       (let ((arr (rv-vreg-or-load buf o0 t0)) (idx (rv-vreg-or-load buf o1 t1)))
         (if (= op +op-fp-lane-store+)
             (progn (rv-emit-lane-address buf arr idx 1)
                    (rv-emit-fsw buf (rv-fp-phys o2) t2 word-at))
             (progn (rv-emit-lane-address buf arr idx 2)
                    (rv-emit-fsd buf (rv-fp-phys o2) t2 (- 16 (rv-object-tag)))))
         t))
      ((= op +op-fp-mov+)
       ;; all 64 bits, a single's NaN box included: FSGNJ.D
       (unless (= o0 o1)
         (rv-emit-fp-r buf #x11 (rv-fp-phys o1) (rv-fp-phys o1) 0 (rv-fp-phys o0)))
       t)
      ((or (= op +op-fpd-li+) (= op +op-fp-li+))
       (rv-emit-li buf t0 (logior (ash (logand o1 #xFFFFFFFF) 32) (logand o2 #xFFFFFFFF)))
       (rv-emit-fmv-d-x buf (rv-fp-phys o0) t0)
       (when (= op +op-fp-li+)
         (rv-emit-fcvt-s-d buf (rv-fp-phys o0) (rv-fp-phys o0)))
       t)
      ((and (= op +op-fp-spill+) (< o2 2))
       ;; fixnums, so the frame stays words the collector may scan: a single's 32 bits, or a
       ;; double's high and low halves in O1 and O1+1
       (if (= o2 0)
           (rv-emit-fp-r buf #x70 0 (rv-fp-phys o0) 0 t1)             ; FMV.X.W
           (progn (rv-emit-fmv-x-d buf t1 (rv-fp-phys o0))
                  (rv-emit-srli buf t2 t1 32)
                  (rv-emit-slli buf t2 t2 1)
                  (rv-emit-frame-slot-access buf nil t2 o1)))
       (rv-emit-slli buf t1 t1 32)
       (rv-emit-srli buf t1 t1 31)
       (rv-emit-frame-slot-access buf nil t1 (if (= o2 0) o1 (+ o1 1))) t)
      ((and (= op +op-fp-reload+) (< o2 2))
       (rv-emit-frame-slot-access buf t t1 o1)
       (rv-emit-srli buf t1 t1 1)
       (if (= o2 0)
           (rv-emit-fp-r buf #x78 0 t1 0 (rv-fp-phys o0))              ; FMV.W.X
           (progn (rv-emit-frame-slot-access buf t t2 (+ o1 1))
                  (rv-emit-srli buf t2 t2 1)
                  (rv-emit-slli buf t1 t1 32)
                  (rv-emit-or buf t1 t1 t2)
                  (rv-emit-fmv-d-x buf (rv-fp-phys o0) t1)))
       t)
      ;; ---- FP arithmetic ----
      ((member op '(#.+op-fp-add+ #.+op-fp-sub+ #.+op-fp-mul+ #.+op-fp-div+
                    #.+op-fpd-add+ #.+op-fpd-sub+ #.+op-fpd-mul+ #.+op-fpd-div+))
       (rv-emit-fp-r buf (cond ((= op +op-fp-add+) #x00) ((= op +op-fp-sub+) #x04)
                               ((= op +op-fp-mul+) #x08) ((= op +op-fp-div+) #x0C)
                               ((= op +op-fpd-add+) #x01) ((= op +op-fpd-sub+) #x05)
                               ((= op +op-fpd-mul+) #x09) (t #x0D))
                     (rv-fp-phys o2) (rv-fp-phys o1) 0 (rv-fp-phys o0))
       t)
      ((= op +op-fp-op1+)
       (let ((fd (rv-fp-phys o0)) (fs (rv-fp-phys o1)))
         (cond ((= o2 0) (rv-emit-fp-r buf #x10 fs fs 2 fd))           ; FSGNJX.S: fabs
               ((= o2 1) (rv-emit-fp-r buf #x11 fs fs 2 fd))
               ((= o2 2) (rv-emit-fcvt-d-s buf fd fs))
               (t (rv-emit-fcvt-s-d buf fd fs)))
         t))
      ((= op +op-fp-op2+)
       ;; max.s min.s max.d min.d: FMIN is rm 0, FMAX rm 1
       (rv-emit-fp-r buf (if (< o3 2) #x14 #x15) (rv-fp-phys o2) (rv-fp-phys o1)
                     (if (evenp o3) 1 0) (rv-fp-phys o0))
       t)
      ((or (= op +op-fpd-lt+) (= op +op-fpd-le+) (= op +op-fp-cmp+))
       ;; FLT is rm 1, FLE rm 0; both 0 for an unordered pair
       (rv-emit-fp-r buf (if (= op +op-fp-cmp+) #x50 #x51) (rv-fp-phys o2) (rv-fp-phys o1)
                     (if (if (= op +op-fp-cmp+) (= o3 0) (= op +op-fpd-lt+)) 1 0) t0)
       (rv-emit-slli buf t0 t0 1)
       (rv-store-vreg buf o0 t0) t)
      ((= op +op-fp-toi+)
       ;; FCVT.L.S / .D; the rounding modes RNE RTZ RDN RUP are 0..3, as O2's low bits are
       (rv-emit-fp-r buf (if (< o2 4) #x60 #x61) 2 (rv-fp-phys o1) (logand o2 3) t0)
       (rv-emit-slli buf t0 t0 1)
       (rv-store-vreg buf o0 t0) t)
      ((= op +op-fpd-itof+)
       (rv-emit-srai buf t0 (rv-vreg-or-load buf o1 t0) 1)
       (rv-emit-fcvt-d-l buf (rv-fp-phys o0) t0) t)
      ((= op +op-fpd-scale+)
       ;; the double 2^k from its exponent bits, then FMUL.D
       (rv-emit-srai buf t0 (rv-vreg-or-load buf o1 t0) 1)
       (rv-emit-addi buf t0 t0 1023)
       (rv-emit-slli buf t0 t0 52)
       (rv-emit-fmv-d-x buf 0 t0)
       (rv-emit-fmul-d buf (rv-fp-phys o0) (rv-fp-phys o0) 0) t)
      (t nil))))

;;; RV32 has no 64-bit integer register, so a double's bits pass through the stack (see
;;; RV32-FLOAT-UNBOX).  NOT here besides what RV-TRANSLATE-RUNTIME-OP leaves out: the 64-bit
;;; multiplies, packed doubles (no 32-bit target has them) and FP-SPILL / FP-RELOAD, whose
;;; halves are 32 bits each, more than a fixnum -- as on ppc, arm32 and i386.
(defun rv32-translate-runtime-op (buf op o0 o1 o2 o3)
  "RV-TRANSLATE-RUNTIME-OP for RV32."
  (let ((t0 +rv-t0+) (t2 +rv-t2+) (t3 +rv-t3+) (sp +rv-sp+))
    (flet ((push-pair (lo hi fd)
             ;; FD = the double whose words are in registers LO and HI
             (rv-emit-addi buf sp sp -16)
             (rv-emit-sw buf lo sp 0)
             (rv-emit-sw buf hi sp 4)
             (rv-emit-fld buf fd sp 0)
             (rv-emit-addi buf sp sp 16)))
      (cond
        ((or (= op +op-fp-unbox+) (= op +op-fpd-unbox+))
         (rv32-float-unbox buf (rv-vreg-or-load buf o1 t0) (rv-fp-phys o0) t3)
         (when (= op +op-fp-unbox+)
           (rv-emit-fcvt-s-d buf (rv-fp-phys o0) (rv-fp-phys o0)))
         t)
        ((or (= op +op-fp-box+) (= op +op-fpd-box+))
         (if (= op +op-fp-box+)
             (progn (rv-emit-fcvt-d-s buf 0 (rv-fp-phys o1))
                    (rv32-float-box buf 0 t3 t2 #x64))
             (rv32-float-box buf (rv-fp-phys o1) t3 t2 #x60))
         (rv-store-vreg buf o0 t2) t)
        ((or (= op +op-fpd-li+) (= op +op-fp-li+))
         (rv-emit-li buf t0 o2)
         (rv-emit-li buf t2 o1)
         (push-pair t0 t2 (rv-fp-phys o0))
         (when (= op +op-fp-li+)
           (rv-emit-fcvt-s-d buf (rv-fp-phys o0) (rv-fp-phys o0)))
         t)
        ((= op +op-fp-toi+)
         ;; FCVT.W.S / .D; the rounding modes as in RV-TRANSLATE-RUNTIME-OP
         (rv-emit-fp-r buf (if (< o2 4) #x60 #x61) 0 (rv-fp-phys o1) (logand o2 3) t0)
         (rv-emit-slli buf t0 t0 1)
         (rv-store-vreg buf o0 t0) t)
        ((= op +op-fpd-itof+)
         (rv-emit-srai buf t0 (rv-vreg-or-load buf o1 t0) 1)
         (rv-emit-fcvt-d-w buf (rv-fp-phys o0) t0) t)
        ((= op +op-fpd-scale+)
         (rv-emit-srai buf t0 (rv-vreg-or-load buf o1 t0) 1)
         (rv-emit-addi buf t0 t0 1023)
         (rv-emit-slli buf t0 t0 20)                 ; the high word of 2^k
         (push-pair +rv-x0+ t0 0)
         (rv-emit-fmul-d buf (rv-fp-phys o0) (rv-fp-phys o0) 0) t)
        ;; the same instructions at both widths
        ((member op '(#.+op-li-addr+ #.+op-li-taddr+ #.+op-add-imm+ #.+op-and-imm+ #.+op-or-imm+
                      #.+op-xor-imm+ #.+op-fp-lane-load+ #.+op-fp-lane-store+ #.+op-fp-mov+
                      #.+op-fp-add+ #.+op-fp-sub+ #.+op-fp-mul+ #.+op-fp-div+
                      #.+op-fpd-add+ #.+op-fpd-sub+ #.+op-fpd-mul+ #.+op-fpd-div+
                      #.+op-fp-op1+ #.+op-fp-op2+ #.+op-fpd-lt+ #.+op-fpd-le+ #.+op-fp-cmp+))
         (rv-translate-runtime-op buf op o0 o1 o2 o3))
        (t nil)))))

;;; ============================================================
;;; Tail calls
;;; ============================================================
(defun rv-emit-tail-frame-pop (buf)
  "What :TAILCALL does before its jump: the callee-saved registers and RA back from this
   frame, then the frame popped.  NOT s8/s9/s10 (VA, VL, NIL): global state, never saved by
   the prologue -- see RV-EMIT-EPILOGUE.  This reloaded all three from those never-written
   slots once, i.e. rolled the allocation pointer back to whatever stale word sat there.
   Through fp, as the epilogue does."
  (let ((total-frame 112))
    (rv-emit-addi buf +rv-sp+ +rv-fp+ -112)
    (rv-emit-load-word buf +rv-ra+  +rv-sp+ (- total-frame 8))
    (rv-emit-load-word buf +rv-fp+  +rv-sp+ (- total-frame 16))
    (rv-emit-load-word buf +rv-s1+  +rv-sp+ (- total-frame 24))
    (rv-emit-load-word buf +rv-s2+  +rv-sp+ (- total-frame 32))
    (rv-emit-load-word buf +rv-s3+  +rv-sp+ (- total-frame 40))
    (rv-emit-load-word buf +rv-s4+  +rv-sp+ (- total-frame 48))
    (rv-emit-load-word buf +rv-s5+  +rv-sp+ (- total-frame 56))
    (rv-emit-load-word buf +rv-s6+  +rv-sp+ (- total-frame 64))
    (rv-emit-load-word buf +rv-s7+  +rv-sp+ (- total-frame 72))
    (rv-emit-load-word buf +rv-s11+ +rv-sp+ (- total-frame 104))
    (rv-emit-addi buf +rv-sp+ +rv-sp+ total-frame)))

;;; ============================================================
;;; W32 (RV32 only; see the arm in TRANSLATE-MVM-INSN-RISCV)
;;; ============================================================
(defun rv-translate-w32 (buf op o0 o1 o2)
  "Emit one W32 opcode on RV32.  O0..O2 are its decoded operands (registers,
   or the immediate in its place).  A vreg is put in a physical register as
   TRANSLATE-MVM-INSN-RISCV's RESOLVE / RESOLVE2 do (t0 / t1 when spilled), and
   results go back through t0.  Plain calls, not the arm's local functions, so
   nothing here closes over them (this file is baked into modus-sh)."
  (let ((t0 +rv-t0+) (t1 +rv-t1+))
    (cond
      ((= op +op-w32-li+)
       (rv-emit-li buf t0 o1)
       (rv-store-vreg buf o0 t0))
      ((= op +op-w32-store+)
       ;; (w32-store Vaddr Vs off): Vaddr holds a RAW address
       (let ((ra (rv-vreg-or-load buf o0 t0)) (rs (rv-vreg-or-load buf o1 t1)))
         (rv-emit-sw buf rs ra o2)))
      ((= op +op-w32-load+)
       (let ((ra (rv-vreg-or-load buf o1 t0)))
         (rv-emit-lw buf t0 ra o2)
         (rv-store-vreg buf o0 t0)))
      ((or (= op +op-w32-not+) (= op +op-w32-from-fix+)
           (= op +op-w32-hi16+) (= op +op-w32-lo16+))
       (let ((rs (rv-vreg-or-load buf o1 t0)))
         (cond ((= op +op-w32-not+)      (rv-emit-not buf t0 rs))
               ((= op +op-w32-from-fix+) (rv-emit-srai buf t0 rs 1))   ; untag
               ((= op +op-w32-hi16+)     (rv-emit-srli buf t0 rs 16)
                                         (rv-emit-slli buf t0 t0 1))   ; tag
               (t                        (rv-emit-slli buf t0 rs 16)   ; lo16:
                                         (rv-emit-srli buf t0 t0 15))) ; lo<<1, tagged
         (rv-store-vreg buf o0 t0)))
      ((or (= op +op-w32-shl+) (= op +op-w32-shr+) (= op +op-w32-sar+)
           (= op +op-w32-rotl+))
       (let ((rs (rv-vreg-or-load buf o1 t0)) (n o2))
         (cond ((= op +op-w32-shl+) (rv-emit-slli buf t0 rs n))
               ((= op +op-w32-shr+) (rv-emit-srli buf t0 rs n))
               ((= op +op-w32-sar+) (rv-emit-srai buf t0 rs n))
               ((= n 0)             (rv-emit-mv buf t0 rs))
               ;; rotl: the right half first, into t1 -- RS may BE t0
               (t (rv-emit-srli buf t1 rs (- 32 n))
                  (rv-emit-slli buf t0 rs n)
                  (rv-emit-or buf t0 t0 t1)))
         (rv-store-vreg buf o0 t0)))
      ((= op +op-w32-join+)
       ;; o1, o2: tagged fixnums 0..65535 (hi<<1, lo<<1) -> hi*2^16 + lo
       (let ((ra (rv-vreg-or-load buf o1 t0)))
         (rv-emit-slli buf t0 ra 15)                 ; (hi<<1)<<15 = hi<<16
         (let ((rb (rv-vreg-or-load buf o2 t1)))
           (rv-emit-srli buf t1 rb 1)                ; untag lo
           (rv-emit-or buf t0 t0 t1)))
       (rv-store-vreg buf o0 t0))
      (t
       (let ((ra (rv-vreg-or-load buf o1 t0)) (rb (rv-vreg-or-load buf o2 t1)))
         (cond ((= op +op-w32-add+)   (rv-emit-add buf t0 ra rb))
               ((= op +op-w32-sub+)   (rv-emit-sub buf t0 ra rb))
               ((= op +op-w32-mul+)   (rv-emit-mul buf t0 ra rb))
               ((= op +op-w32-mulhu+) (rv-emit-mulhu buf t0 ra rb))
               ((= op +op-w32-and+)   (rv-emit-and buf t0 ra rb))
               ((= op +op-w32-or+)    (rv-emit-or buf t0 ra rb))
               ((= op +op-w32-xor+)   (rv-emit-xor buf t0 ra rb))
               ((= op +op-w32-ltu+)   (rv-emit-sltu buf t0 ra rb) (rv-emit-slli buf t0 t0 1))
               ((= op +op-w32-lts+)   (rv-emit-slt buf t0 ra rb) (rv-emit-slli buf t0 t0 1))
               (t                     (rv-emit-xor buf t0 ra rb)            ; eq
                                      (rv-emit-seqz buf t0 t0)
                                      (rv-emit-slli buf t0 t0 1)))
         (rv-store-vreg buf o0 t0))))))

(defun translate-mvm-insn-riscv (buf opcode operands mvm-pc
                                  &key (pass2 nil) label-map function-table)
  "Translate a single MVM instruction to RISC-V native code.
   BUF is an rv-buffer. OPCODE and OPERANDS come from decode-instruction.
   MVM-PC is the bytecode offset of this instruction (for branch resolution).
   LABEL-MAP maps MVM bytecode offsets to rv-buffer offsets.
   FUNCTION-TABLE maps function indices to native code offsets."
  (let ((short (rv-marked-p mvm-pc +rv-mark-short+)))
   (flet ((vreg (n) (nth n operands))
         (resolve (vreg &optional (scratch +rv-t0+))
           (rv-vreg-or-load buf vreg scratch))
         (resolve2 (vreg)
           (rv-vreg-or-load buf vreg +rv-t1+))
         (store-result (vreg phys)
           (rv-store-vreg buf vreg phys))
         ;; where an op's last instruction may put VREG's value: its own register, or t0
         ;; on the way to its frame slot (STORE-RESULT does the rest)
         (dest (vreg)
           (rv-vreg-dest vreg))
         ;; the comparison's operands are in RA and RB: there for the branch that follows,
         ;; or copied to t3 and t4
         (compared (ra rb)
           (if (rv-marked-p mvm-pc +rv-mark-fused+)
               (setf *rv-last-cmp-rs1* ra *rv-last-cmp-rs2* rb)
               (progn
                 (setf *rv-last-cmp-rs1* +rv-t3+ *rv-last-cmp-rs2* +rv-t4+)
                 (unless (eql ra +rv-t3+) (rv-emit-mv buf +rv-t3+ ra))
                 (unless (eql rb +rv-t4+) (rv-emit-mv buf +rv-t4+ rb)))))
         (branch-offset (mvm-target-pc)
           ;; Native byte offset from here to the target, via pass 1's label map.
           ;;
           ;; 0 WHILE MEASURING: the map is being built (a forward target is not in
           ;; it) or was measured with other branch sizes (a distance may not fit
           ;; its instruction), and only sizes are wanted, which no offset changes.
           ;;
           ;; In PASS 2 the map is complete.  A miss is a target that is not an
           ;; instruction boundary: a compiler or decoder bug.  It is fatal and
           ;; names the target, because offset 0 would emit a branch TO ITSELF --
           ;; an infinite self-loop, one basic block, no diagnostic, which the
           ;; real CL image once ran 300,000 times.
           (if pass2
               (- (or (gethash mvm-target-pc label-map)
                      (error "riscv PASS 2 branch target ~D is not in the label ~
                              map (opcode #x~2,'0X at mvm-pc ~D); a 0 offset here ~
                              would branch to itself"
                             mvm-target-pc opcode mvm-pc))
                  (rv-current-offset buf))
               0)))

    (case opcode
      ;; ---- Special ----
      (#.+op-nop+
       (rv-emit-nop buf))

      (#.+op-break+
       (rv-emit-ebreak buf))

      (#.+op-trap+
       (let ((code (vreg 0)))
         (cond
           ((frame-enter-code-p code)
            ;; Frame-enter: CODE carries the function's parameter count.  Emit the
            ;; prologue, then COPY PARAMETERS 5.. INTO FRAME SLOTS 4.. .
            ;;
            ;; Only V0-V3 travel in registers.  The caller PUSHes the rest before
            ;; the CALL, and the compiled body reads parameter i as
            ;; `obj-ref VFP i' -- so the prologue has to put it there.
            ;; translate-x64 does exactly this ("If > 4 params, copy overflow args
            ;; from caller's stack to local frame slots"); RISC-V emitted the
            ;; prologue and nothing else, so every function with a fifth
            ;; parameter read it from an UNINITIALISED frame slot.
            ;;
            ;; Measured in the real CL image: the first INTERN of %INIT-PACKAGES
            ;; reaches COPY-SEQ -> (%bulk-copy result 0 array 0 len), and LEN is
            ;; the fifth argument.  It arrived as stack garbage, so the loop test
            ;; (>= i n) went down the generic NUMERIC->= path on a non-number and
            ;; never came true -- the image sat in NUMERIC-VALUE-LESS-P /
            ;; %IEEE-FLOAT-P forever, 70 functions into boot, printing nothing.
            ;;
            ;; LAYOUT.  PUSH is always `addi sp,sp,-8; store' (8 bytes on both
            ;; widths), the compiler pushes overflow args in reverse so arg 4 is
            ;; pushed LAST, and JALR puts the return address in ra rather than on
            ;; the stack.  The prologue sets fp to the caller's sp at the call, so
            ;; arg i lives at fp + (i-4)*8.  x64's version reads rbp+16+(i-4)*8;
            ;; its 16 is the return address and saved rbp that RISC-V does not push.
            (setq *rv-locals-bytes* (rv-locals-bytes (frame-enter-slots code)))
            (rv-emit-prologue buf *rv-locals-bytes*)
            (when (> (frame-enter-nparams code) (frame-enter-slots code))
              (error "MVM RISC-V: ~D parameters exceed the ~D-slot frame"
                     (frame-enter-nparams code) (frame-enter-slots code)))
            (loop for i from 4 below (frame-enter-nparams code)
                  do (rv-emit-load-word buf +rv-t0+ +rv-fp+ (* (- i 4) 8))
                     (rv-emit-frame-slot-access buf nil +rv-t0+ i)))
           ((< code #x0300)
            ;; Frame-alloc/frame-free: NOP for now
            nil)
           ((and (= code #x0520) *rv-tls-window*)
            ;; INSTALL-SIGNAL-HANDLERS, a fault record per thread.
            (rvt-emit-install-signal-handlers buf))
           ((and (= code #x0520) *riscv-linux-mode*)
            ;; INSTALL-SIGNAL-HANDLERS, hosted: SIGSEGV/SIGBUS/SIGFPE/SIGILL
            ;; longjmp into the innermost handler-case (TRAP #x0511's body), as
            ;; on x64, aarch64 and now i386; nothing armed -> exit_group(139).
            ;; rt_sigaction (134) with the asm-generic struct { handler; flags;
            ;; mask } -- RISC-V has no sa_restorer, the kernel returns through
            ;; the vDSO -- and SA_SIGINFO|SA_NODEFER: the handler never
            ;; returns, so without NODEFER the signal would stay blocked and a
            ;; second fault would kill.  a0-a3 are saved: this is not a call.
            (let ((w (rv-word-size))
                  (skip (rv-current-offset buf)))
              (rv-emit-jal buf +rv-x0+ 0)                      ; over the stub
              (let ((stub (rv-current-offset buf)))
                ;; Record the signal (a0) for %TAKE-PENDING-FAULT, which
                ;; builds the condition in the handler-case dispatch.  Stored
                ;; even if nothing is armed: the process then exits anyway.
                (rv-emit-li buf +rv-t0+ #x10000CB0)
                (rv-emit-sw buf +rv-a0+ +rv-t0+ 0)
                ;; Unblock SEGV/BUS/FPE/ILL (mask #x4C8) before leaving: the
                ;; handler never returns through sigreturn, and qemu-riscv64
                ;; left SIGSEGV blocked despite SA_NODEFER -- the SECOND fault
                ;; then killed the process.  rt_sigprocmask(SIG_UNBLOCK) is
                ;; right whatever the kernel does with NODEFER.
                (rv-emit-addi buf +rv-sp+ +rv-sp+ -16)
                (rv-emit-li buf +rv-t0+ #x4C8)
                (rv-emit-sw buf +rv-t0+ +rv-sp+ 0)
                (rv-emit-sw buf +rv-x0+ +rv-sp+ 4)
                (rv-emit-addi buf +rv-a0+ +rv-x0+ 1)           ; SIG_UNBLOCK
                (rv-emit-mv buf +rv-a1+ +rv-sp+)
                (rv-emit-mv buf +rv-a2+ +rv-x0+)
                (rv-emit-addi buf +rv-a3+ +rv-x0+ 8)
                (rv-emit-addi buf +rv-a7+ +rv-x0+ 135)         ; rt_sigprocmask
                (rv-emit-ecall buf)
                (rv-emit-addi buf +rv-sp+ +rv-sp+ 16)
                (rv-emit-longjmp-to-armed
                 buf (lambda () (rv-emit-uncaught-fault-report buf)))
                (rv-patch-jal-here buf skip)
                (rv-emit-addi buf +rv-sp+ +rv-sp+ -64)
                (rv-emit-store-word buf +rv-a0+ +rv-sp+ 32)
                (rv-emit-store-word buf +rv-a1+ +rv-sp+ 40)
                (rv-emit-store-word buf +rv-a2+ +rv-sp+ 48)
                (rv-emit-store-word buf +rv-a3+ +rv-sp+ 56)
                ;; act at sp: handler, flags, 8-byte mask (0)
                ;; Full AUIPC hi20/lo12 split: on RV64 the stub (64-bit LIs,
                ;; the handler pop) is more than ADDI's +/-2 KB back.
                (let* ((here (rv-current-offset buf))
                       (off (- stub here))
                       (lo12 (logand off #xFFF))
                       (lo12-sext (if (>= lo12 #x800) (- lo12 #x1000) lo12))
                       (hi20 (logand (ash (- off lo12-sext) -12) #xFFFFF)))
                  (rv-emit-auipc buf +rv-t1+ hi20)
                  (rv-emit-addi buf +rv-t1+ +rv-t1+ (logand lo12-sext #xFFF)))
                (rv-emit-store-word buf +rv-t1+ +rv-sp+ 0)
                (rv-emit-li buf +rv-t1+ #x40000004)
                (rv-emit-store-word buf +rv-t1+ +rv-sp+ w)
                (rv-emit-sw buf +rv-x0+ +rv-sp+ (* 2 w))
                (rv-emit-sw buf +rv-x0+ +rv-sp+ (+ (* 2 w) 4))
                (dolist (sig '(11 7 8 4))
                  (rv-emit-addi buf +rv-a0+ +rv-x0+ sig)
                  (rv-emit-mv buf +rv-a1+ +rv-sp+)
                  (rv-emit-mv buf +rv-a2+ +rv-x0+)
                  (rv-emit-addi buf +rv-a3+ +rv-x0+ 8)
                  (rv-emit-addi buf +rv-a7+ +rv-x0+ 134)
                  (rv-emit-ecall buf))
                (rv-emit-load-word buf +rv-a0+ +rv-sp+ 32)
                (rv-emit-load-word buf +rv-a1+ +rv-sp+ 40)
                (rv-emit-load-word buf +rv-a2+ +rv-sp+ 48)
                (rv-emit-load-word buf +rv-a3+ +rv-sp+ 56)
                (rv-emit-addi buf +rv-sp+ +rv-sp+ 64))))
           ((= code #x0520)
            ;; BARE: INSTALL-SIGNAL-HANDLERS -- a deliberate, named NOP, exactly as on
            ;; i386 (*i386-safe-nop-traps*): a pure side effect with no result
            ;; and no control transfer, so skipping it makes a hardware fault
            ;; fatal instead of recovered into a handler-case -- worse
            ;; diagnostics, never a wrong value.  Every OTHER unimplemented trap
            ;; stops loudly.  (x64/aarch64 install SIGSEGV/SIGBUS -> condition;
            ;; doing that here is real work, not this.)
            nil)
           ((= code #x0530)
            ;; COPY-OVERFLOW-ARGS -- the &rest/&key prologue's RUNTIME copy of
            ;; arguments 4.. into frame slots 4.., mirroring translate-x64's and
            ;; translate-i386's #x0530 arms.
            ;;
            ;; The compiler emits this at the head of every &rest ladder
            ;; (compile-rest-prologue): the ladder then loads argument k as
            ;; `obj-ref VFP k' for EVERY k, so arguments past the four register
            ;; ones have to be in the frame first -- and how many there are is
            ;; only known at run time, from the nargs slot.  RISC-V had no arm
            ;; for it at all.  An earlier census wrote it off as "the JIT seam,
            ;; inert as on i386"; i386 in fact implements it.  Missing, every
            ;; &key call with more than four arguments parsed its keywords out
            ;; of uninitialised slots: in the real CL image, "unknown keyword
            ;; argument" with garbage values while evaluating genera-compat and
            ;; sb-shims, where x64 reports nothing.
            ;;
            ;; Layout as in the fixed-count copy on frame-enter: argument i is
            ;; at fp + (i-4)*8, slot i at fp + frame-slot-base - i*word.  Capped
            ;; at 121 arguments, as x64 and i386 cap it: +APPLY-SPREAD-MAX+
            ;; positional and the tail-list word of a +REST-TAIL-NARGS+ (254)
            ;; call.  Every branch skips a fixed run, so the arm is size-stable;
            ;; n < 5 falls straight out because i starts at 4.
            (rv-emit-window-addr buf +rv-t3+ (rv-nargs-addr))
            (rv-emit-load-word buf +rv-t1+ +rv-t3+ 0)          ; n (raw)
            (rv-emit-addi buf +rv-t2+ +rv-x0+ 121)
            (rv-emit-bge buf +rv-t2+ +rv-t1+ 8)                ; n <= 121: keep
            (rv-emit-mv buf +rv-t1+ +rv-t2+)                   ; n = 121
            (rv-emit-addi buf +rv-t2+ +rv-x0+ 4)               ; i = 4
            (rv-emit-addi buf +rv-t3+ +rv-fp+ 0)               ; src = fp
            (rv-emit-addi buf +rv-t4+ +rv-fp+                  ; dst = slot 4
                          (+ +rv-frame-slot-base+ (* 4 (- (rv-word-size)))))
            ;; top:
            (rv-emit-bge buf +rv-t2+ +rv-t1+ 28)               ; i >= n -> done
            (rv-emit-load-word buf +rv-t0+ +rv-t3+ 0)
            (rv-emit-store-word buf +rv-t0+ +rv-t4+ 0)
            (rv-emit-addi buf +rv-t3+ +rv-t3+ 8)               ; pushes are 8 bytes
            (rv-emit-addi buf +rv-t4+ +rv-t4+ (- (rv-word-size)))
            (rv-emit-addi buf +rv-t2+ +rv-t2+ 1)
            (rv-emit-j buf -24))                               ; -> top
           ((and (= code #x0300) *riscv-linux-mode*)
            ;; HOSTED: serial write becomes write(1, &byte, 1).  The byte goes
            ;; on the stack because write(2) wants an address, and a0 has to be
            ;; freed for the fd — so the char is untagged into t0 FIRST.
            (rv-emit-srai buf +rv-t0+ +rv-a0+ 1)
            (rv-emit-addi buf +rv-sp+ +rv-sp+ -16)
            (rv-emit-sb buf +rv-t0+ +rv-sp+ 0)
            (rv-emit-li buf +rv-a0+ 1)                 ; fd = stdout
            (rv-emit-mv buf +rv-a1+ +rv-sp+)           ; buf
            (rv-emit-li buf +rv-a2+ 1)                 ; count
            (rv-emit-li buf +rv-a7+ +rv-linux-sys-write+)
            (rv-emit-ecall buf)
            (rv-emit-addi buf +rv-sp+ +rv-sp+ 16))
           ((and (= code #x0301) *riscv-linux-mode*)
            ;; HOSTED: serial read becomes read(0, &byte, 1); the byte comes
            ;; back TAGGED in V0 (a0), matching the bare-metal arm's contract.
            (rv-emit-addi buf +rv-sp+ +rv-sp+ -16)
            (rv-emit-li buf +rv-a0+ 0)                 ; fd = stdin
            (rv-emit-mv buf +rv-a1+ +rv-sp+)
            (rv-emit-li buf +rv-a2+ 1)
            (rv-emit-li buf +rv-a7+ +rv-linux-sys-read+)
            (rv-emit-ecall buf)
            (rv-emit-lbu buf +rv-t0+ +rv-sp+ 0)
            (rv-emit-addi buf +rv-sp+ +rv-sp+ 16)
            (rv-emit-slli buf +rv-a0+ +rv-t0+ 1))      ; tag as fixnum
           ((= code #x0510)
            ;; SETJMP.  Stack the outer frame, then save sp / fp / resume-ip and
            ;; the eight callee-saved V-regs.  Returns NIL the first time; a
            ;; LONGJMP re-enters at the SAME point with V0 already holding T.
            ;;
            ;; The resume address is AUIPC-relative and points at the
            ;; instruction AFTER the whole block, so both the first call and the
            ;; longjmp land there — no skip-branch, exactly x64's shape.
            ;; The push always stores the outer frame (or, when it cannot,
            ;; longjmps loudly to it and never returns), so this site always
            ;; arms.  See THE HANDLER-FRAME STACK HAS NO SILENT CEILING.
            (rv-emit-handler-push buf)
            (progn
              (rv-emit-window-addr buf +rv-t0+ *rv-jmpbuf-addr*)
              (rv-emit-store-word buf +rv-sp+ +rv-t0+ 0)
              (rv-emit-store-word buf +rv-fp+ +rv-t0+ 8)
              ;; resume-ip: AUIPC gives PC-of-this-instruction, and the landing
              ;; point is a fixed number of BYTES further on — computed after the
              ;; fact would need another patcher, so it is counted here and the
              ;; count is CHECKED by an assert below.
              (let ((auipc-pos (rv-current-offset buf)))
                (rv-emit-auipc buf +rv-t1+ 0)
                (rv-emit-addi buf +rv-t1+ +rv-t1+ 0)           ; patched
                (rv-emit-store-word buf +rv-t1+ +rv-t0+ 16)
                (dotimes (i 8)
                  (rv-emit-store-word buf (rv-resolve-vreg (+ 4 i))
                                      +rv-t0+ (* 8 (+ 3 i))))
                ;; First return: NIL, which lives in VN.
                (rv-emit-mv buf +rv-a0+ +rv-s10+)          ; VN
                ;; Patch the ADDI so auipc+addi == the address of the NEXT
                ;; instruction, which is where LONGJMP jumps back to.
                (let ((delta (- (rv-current-offset buf) auipc-pos)))
                  (assert (< delta 2048) () "riscv setjmp: resume delta ~D too large" delta)
                  (rv-patch-addi-imm buf (+ auipc-pos 4) delta)))))

           ((= code #x0511)
            ;; LONGJMP.  Copy the jmpbuf to scratch FIRST — the pop restores the
            ;; OUTER frame over it, and we still need the INNER one we are about
            ;; to jump to.  Then restore and jump with V0 = T.
            ;;
            ;; Word 0 == 0 is the "no handler armed" sentinel.  With nothing
            ;; armed this falls through to a TRAP rather than jumping to address
            ;; zero, so an unhandled condition is an honest crash at a named
            ;; instruction instead of a wild branch.
            (rv-emit-longjmp-to-armed
             buf (lambda ()
                   ;; No handler armed: trap with the code in a7, so the failure
                   ;; names itself.  mvm-eval prints "LONGJMP with no active
                   ;; handler-case" on the arches that can; this one at least
                   ;; stops HERE.
                   (rv-emit-addi buf +rv-a7+ +rv-x0+ #x0511)
                   (rv-emit-ebreak buf))))

           ((= code #x0512)
            ;; CLEAR-HANDLER: pop one frame.  V0 carries the handler-case's
            ;; RESULT at this point, so the pop must not touch it — which is why
            ;; RV-EMIT-HANDLER-POP works in t0..t6 and never in a0.
            (rv-emit-handler-pop buf))

           ((and (= code #x0502) *riscv-linux-mode*)
            ;; GENERIC 3-ARG SYSCALL.  V0 = number, V1..V3 = args, all TAGGED;
            ;; result comes back TAGGED in V0.  V0..V3 are a0..a3 here, so the
            ;; number has to move OUT of a0 before the args shift DOWN into it —
            ;; hence t0 first, and the shifts strictly left-to-right.
            ;;
            ;; NO NUMBER REMAPPING, deliberately.  translate-aarch64's version of
            ;; this trap carries a cmp/csel chain that rewrites x86-64 syscall
            ;; numbers into generic-ABI ones, because cl-fileio.lisp hardcodes the
            ;; x86-64 table.  i386 instead OVERRIDES the %sys-* functions in its
            ;; arch slot with the right numbers, which keeps the ABI knowledge in
            ;; one readable place instead of a branch chain in the code generator.
            ;; This port follows i386.
            (rv-emit-srai buf +rv-t0+ +rv-a0+ 1)        ; t0 = syscall number
            (rv-emit-srai buf +rv-a0+ +rv-a1+ 1)        ; a0 = arg1
            (rv-emit-srai buf +rv-a1+ +rv-a2+ 1)        ; a1 = arg2
            (rv-emit-srai buf +rv-a2+ +rv-a3+ 1)        ; a2 = arg3
            (rv-emit-mv buf +rv-a7+ +rv-t0+)
            (rv-emit-ecall buf)
            (rv-emit-slli buf +rv-a0+ +rv-a0+ 1))       ; tag the result
           ((and (= code #x050B) *riscv-linux-mode*)
            ;; GENERIC 6-ARG SYSCALL.  V0 = number, V1..V6 = args 1..6, tagged.
            ;; This is what lets the arch slot express openat/unlinkat/mkdirat/
            ;; renameat/newfstatat — the asm-generic ABI dropped open/stat/unlink
            ;; in favour of *at forms that take FOUR arguments, one more than
            ;; syscall3 carries.  AArch64 added five dedicated traps for them
            ;; (#x0506..#x050A); one general trap covers the same ground.
            ;;
            ;; V4/V5/V6 are s11/s1/s2 — NOT s0, which is the frame pointer.
            (rv-emit-srai buf +rv-t0+ +rv-a0+ 1)        ; t0 = syscall number
            (rv-emit-srai buf +rv-a0+ +rv-a1+ 1)        ; a0 = arg1
            (rv-emit-srai buf +rv-a1+ +rv-a2+ 1)        ; a1 = arg2
            (rv-emit-srai buf +rv-a2+ +rv-a3+ 1)        ; a2 = arg3
            (rv-emit-srai buf +rv-a3+ +rv-s11+ 1)       ; a3 = arg4 (V4)
            (rv-emit-srai buf +rv-a4+ +rv-s1+ 1)        ; a4 = arg5 (V5)
            (rv-emit-srai buf +rv-a5+ +rv-s2+ 1)        ; a5 = arg6 (V6)
            (rv-emit-mv buf +rv-a7+ +rv-t0+)
            (rv-emit-ecall buf)
            (rv-emit-slli buf +rv-a0+ +rv-a0+ 1))       ; tag the result
           ((and (= code #x0503) *riscv-linux-mode*)
            ;; RAW 3-ARG SYSCALL: number TAGGED in V0, args V1..V3 passed as
            ;; they are, result RAW in V0 -- translate-x64/aarch64/i386's
            ;; contract.  Same register shuffle as #x0502, minus the shifts.
            (rv-emit-srai buf +rv-t0+ +rv-a0+ 1)
            (rv-emit-mv buf +rv-a0+ +rv-a1+)
            (rv-emit-mv buf +rv-a1+ +rv-a2+)
            (rv-emit-mv buf +rv-a2+ +rv-a3+)
            (rv-emit-mv buf +rv-a7+ +rv-t0+)
            (rv-emit-ecall buf))
           ((and (= code #x0310) *riscv-linux-mode*)
            ;; RDTSC: a monotonic counter, TAGGED, in VR; (cntfrq) is its rate.
            ;; The CPU counters are no good here -- Linux may deny rdcycle to
            ;; user mode and rdtime's rate is a device-tree fact -- so it is
            ;; clock_gettime(CLOCK_MONOTONIC).  a1 is saved: this is not a call.
            ;;   RV64: nanoseconds, rate 10^9 (62 bits: centuries).
            ;;   RV32: MILLISECONDS SINCE THE FIRST READ, rate 1000.  A 30-bit
            ;;         fixnum holds 12.4 days of that and no absolute counter at
            ;;         all; the first read's seconds are kept, tagged (so the
            ;;         collector's low-block scan sees a fixnum), +1 so that 0
            ;;         still means unset, at #x10000FB8 (free; save-image stages
            ;;         it, so a restored process starts its own epoch).
            (progn
              (rv-emit-addi buf +rv-sp+ +rv-sp+ -32)
              (rv-emit-store-word buf +rv-a1+ +rv-sp+ 16)
              (rv-emit-addi buf +rv-a0+ +rv-x0+ 1)             ; CLOCK_MONOTONIC
              (rv-emit-mv buf +rv-a1+ +rv-sp+)
              (rv-emit-addi buf +rv-a7+ +rv-x0+ (if *riscv-64-bit* 113 403))
              (rv-emit-ecall buf)
              (rv-emit-load-word buf +rv-t0+ +rv-sp+ 0)         ; tv_sec (low word)
              (rv-emit-load-word buf +rv-t1+ +rv-sp+ 8)         ; tv_nsec
              (if *riscv-64-bit*
                  (progn
                    (rv-emit-li buf +rv-t2+ 1000000000)
                    (rv-emit-mul buf +rv-t0+ +rv-t0+ +rv-t2+)
                    (rv-emit-add buf +rv-t0+ +rv-t0+ +rv-t1+))
                  (progn
                    (rv-emit-li buf +rv-t2+ #x10000FB8)
                    (rv-emit-lw buf +rv-t3+ +rv-t2+ 0)
                    (rv-emit-bne buf +rv-t3+ +rv-x0+ 16)          ; epoch set?
                    (rv-emit-addi buf +rv-t3+ +rv-t0+ 1)
                    (rv-emit-slli buf +rv-t3+ +rv-t3+ 1)
                    (rv-emit-sw buf +rv-t3+ +rv-t2+ 0)
                    (rv-emit-srai buf +rv-t3+ +rv-t3+ 1)
                    (rv-emit-addi buf +rv-t3+ +rv-t3+ -1)         ; epoch seconds
                    (rv-emit-sub buf +rv-t0+ +rv-t0+ +rv-t3+)
                    (rv-emit-li buf +rv-t2+ 1000)
                    (rv-emit-mul buf +rv-t0+ +rv-t0+ +rv-t2+)
                    (rv-emit-li buf +rv-t2+ 1000000)
                    (rv-emit-div buf +rv-t1+ +rv-t1+ +rv-t2+)
                    (rv-emit-add buf +rv-t0+ +rv-t0+ +rv-t1+)))
              (rv-emit-slli buf +rv-a0+ +rv-t0+ 1)
              (rv-emit-load-word buf +rv-a1+ +rv-sp+ 16)
              (rv-emit-addi buf +rv-sp+ +rv-sp+ 32)))
           ((and (= code #x0311) *riscv-linux-mode*)
            ;; CNTFRQ: the rate of #x0310's counter, TAGGED.  See #x0310.
            (rv-emit-li buf +rv-a0+ (ash (if *riscv-64-bit* 1000000000 1000) 1)))
           ((and (member code '(#x0531 #x0504)) *riscv-linux-mode*)
            ;; #x0504 %MMAP-SHARED-PAGE is this with PROT_RW (3) and
            ;; MAP_SHARED|MAP_ANONYMOUS (#x21).
            ;; %MMAP-EXEC-PAGE size: mmap(NULL, size, RWX, PRIVATE|ANON, -1, 0),
            ;; address TAGGED in V0 (negative errno on failure).  RV32: an
            ;; address at or above 2^30 has no fixnum, so the mapping is given
            ;; back and -ENOMEM returned rather than a wrapped address.
            (rv-emit-srai buf +rv-a1+ +rv-a0+ 1)
            (rv-emit-mv buf +rv-t2+ +rv-a1+)
            (rv-emit-mv buf +rv-a0+ +rv-x0+)
            (rv-emit-addi buf +rv-a2+ +rv-x0+ (if (= code #x0504) 3 7))
            (rv-emit-addi buf +rv-a3+ +rv-x0+ (if (= code #x0504) #x21 #x22))
            (rv-emit-addi buf +rv-a4+ +rv-x0+ -1)
            (rv-emit-mv buf +rv-a5+ +rv-x0+)
            (rv-emit-addi buf +rv-a7+ +rv-x0+ 222)
            (rv-emit-ecall buf)
            (rv-emit-slli buf +rv-t0+ +rv-a0+ 1)
            (unless *riscv-64-bit*
              (rv-emit-srai buf +rv-t1+ +rv-t0+ 1)
              (rv-emit-beq buf +rv-t1+ +rv-a0+ 24)             ; fits: done
              (rv-emit-mv buf +rv-a1+ +rv-t2+)
              (rv-emit-addi buf +rv-a7+ +rv-x0+ 215)          ; munmap
              (rv-emit-ecall buf)
              (rv-emit-addi buf +rv-t0+ +rv-x0+ -24)          ; tagged -ENOMEM
              (rv-emit-nop buf))
            (rv-emit-mv buf +rv-a0+ +rv-t0+))
           ((and (= code #x0532) *riscv-linux-mode*)
            ;; %JIT-CALL entry: untag and call; the callee's value is in a0 = VR.
            ;; ra is the enclosing function's, saved by its prologue.
            (rv-emit-srai buf +rv-t0+ +rv-a0+ 1)
            (rv-emit-jalr buf +rv-ra+ +rv-t0+ 0))
           ((and (= code #x0533) *riscv-linux-mode*)
            ;; %JIT-ICACHE-FLUSH base len: FENCE.I for this hart, then
            ;; riscv_flush_icache(base, base+len, 0) (syscall 259) for the others.
            (rv-emit-fence-i buf)
            (rv-emit-srai buf +rv-a0+ +rv-a0+ 1)
            (rv-emit-srai buf +rv-a1+ +rv-a1+ 1)
            (rv-emit-add buf +rv-a1+ +rv-a1+ +rv-a0+)
            (rv-emit-mv buf +rv-a2+ +rv-x0+)
            (rv-emit-addi buf +rv-a7+ +rv-x0+ 259)
            (rv-emit-ecall buf)
            (rv-emit-slli buf +rv-a0+ +rv-a0+ 1))
           ((and (= code #x0534) *riscv-linux-mode*)
            ;; %JIT-FREE-PAGE base len: munmap, result tagged.
            (rv-emit-srai buf +rv-a0+ +rv-a0+ 1)
            (rv-emit-srai buf +rv-a1+ +rv-a1+ 1)
            (rv-emit-addi buf +rv-a7+ +rv-x0+ 215)
            (rv-emit-ecall buf)
            (rv-emit-slli buf +rv-a0+ +rv-a0+ 1))
           ((and (= code #x0302) *rv-tls-window*)          ; a full memory barrier
            (rv-emit-fence buf #xF #xF))
           ((and (= code #x0400) *rv-tls-window*)
            ;; SWITCH-IDLE-STACK: SP = the per-CPU block's idle-stack top.
            (rv-emit-percpu-base buf +rv-t0+)
            (rv-emit-ld buf +rv-sp+ +rv-t0+ #x38))
           ((and (= code #x0540) *rv-tls-window*)
            (rv-emit-clone buf))
           ((and (= code #x0541) *rv-tls-window*)
            ;; %SET-THREAD-DELTA: this thread's window delta, tagged in V0.  Returns 0.
            (rv-emit-srai buf +rv-tp+ +rv-a0+ 1)
            (rv-emit-mv buf +rv-a0+ +rv-x0+))
           ((and (= code #x0542) *rv-tls-window*)          ; %GC-SAFE-ENTER; returns NIL
            (rv-emit-stub-call buf *rv-safe-enter-offset*))
           ((and (= code #x0543) *rv-tls-window*)          ; %GC-SAFE-LEAVE; returns NIL
            (rv-emit-stub-call buf *rv-safe-leave-offset*))
           ((and (= code #x0544) *rv-tls-window*)
            ;; %GC-COLLECT-NOW: the caller has set the limit to the pointer.  Returns NIL.
            (rv-emit-mv buf +rv-t2+ +rv-s8+)
            (rv-emit-stub-call buf *rv-gc-collector-offset* +rv-t1+)
            (rv-emit-mv buf +rv-a0+ +rv-s10+))
           ((and (= code #x0500) *riscv-linux-mode*)
            ;; HOSTED: exit(status), status arriving TAGGED in V0.
            (rv-emit-srai buf +rv-a0+ +rv-a0+ 1)
            ;; (exit_group with threads: exit alone would end only this one)
            (rv-emit-li buf +rv-a7+ (if *rv-tls-window* 94 +rv-linux-sys-exit+))
            (rv-emit-ecall buf))
           ((= code #x0300)
            ;; BARE METAL: serial write: V0 (a0) contains tagged fixnum char code
            ;; srai t0, a0, 1 (untag)
            (rv-emit-srai buf +rv-t0+ +rv-a0+ 1)
            ;; lui t1, 0x10000 (t1 = 0x10000000, QEMU virt UART base)
            (rv-emit-lui buf +rv-t1+ #x10000)
            ;; sb t0, 0(t1) (store byte to UART data register)
            (rv-emit-sb buf +rv-t0+ +rv-t1+ 0))
           (t
            ;; An unhandled TRAP CODE.  Recorded as #x10000+code so the build
            ;; report distinguishes "this opcode is missing" from "this trap is".
            (rv-note-unimpl (+ #x10000 code))
            (rv-emit-addi buf +rv-a7+ +rv-x0+ code)
            ;; Hosted, an ECALL here would be a real syscall numbered by the
            ;; trap code (#x533 = 1331, ...), whose error return lands in a0.
            ;; EBREAK stops with the code in a7 instead; bare keeps the ecall
            ;; its machine-mode handler expects.
            (if *riscv-linux-mode*
                (rv-emit-ebreak buf)
                (rv-emit-ecall buf))))))

      ;; ---- Data Movement ----
      (#.+op-mov+
       (let* ((vd (vreg 0))
              (vs (vreg 1))
              (rs (resolve vs (dest vd))))
         (store-result vd rs)
         ;; A limit set by hand is a collection asked for.  The in-place collector tells by the
         ;; limit differing from the one it left, and a full gap's does not: say so in the word
         ;; it compares with.
         (when (and *rv-inplace-gc* (= vd +vreg-vl+))
           (rv-emit-lui buf +rv-t4+ (ash (+ +rv-igc-block+ #x800) -12))
           (rv-emit-sw buf +rv-x0+ +rv-t4+ (- (logand +rv-igc-block+ #xFFF) #x1000)))))

      (#.+op-li+
       (let ((vd (vreg 0))
             (imm (vreg 1)))
         (rv-emit-li buf (dest vd) imm)
         (store-result vd (dest vd))))

      (#.+op-push+
       (let ((rs (resolve (vreg 0))))
         ;; addi sp, sp, -8; sd rs, 0(sp)
         (rv-emit-addi buf +rv-sp+ +rv-sp+ -8)
         (rv-emit-store-word buf rs +rv-sp+ 0)))

      (#.+op-pop+
       (let ((vd (vreg 0)))
         ;; ld vd, 0(sp); addi sp, sp, 8
         (rv-emit-load-word buf (dest vd) +rv-sp+ 0)
         (rv-emit-addi buf +rv-sp+ +rv-sp+ 8)
         (store-result vd (dest vd))))

      ;; ---- Arithmetic (tagged fixnums: value << 1 | 0) ----
      ;; For add/sub the tag bits cancel out: (a<<1) + (b<<1) = (a+b)<<1
      ((#.+op-add+ #.+op-add-checked+ #.+op-adds+)
       ;; :ADDS shares this clause.  :adds/:subs are "arithmetic that also sets
       ;; the overflow flag", for a following :bvs to branch on.  The result
       ;; they compute is identical to :add/:sub -- translate-i386 uses the
       ;; very same code for both pairs -- so the value is right here too.
       ;; What is NOT provided is :bvs, which still traps: these back ends do
       ;; not promote on overflow (see the :add-checked note), so a :bvs that
       ;; silently fell through would be a quiet wrong answer rather than a
       ;; visible gap.  RISC-V has no condition flags at all, so a faithful
       ;; :bvs there needs the operands, not a flag -- that is a real design
       ;; question, and it should stay loud until someone answers it.
       ;; :ADD-CHECKED shares this clause.  The checked opcodes mean "tagged
       ;; arithmetic that promotes to a bignum on overflow"; implementing the
       ;; promotion needs the generic-arith slow path, which these back ends do
       ;; not have yet.  Falling back to plain WRAPPING arithmetic is exactly
       ;; what translate-x64 and translate-i386 do when a module has no
       ;; generic-arith entry (see *i386-checked-arith-slowpath*), so this is
       ;; the documented degrade rather than a new invention -- and it is a
       ;; large step up from the previous behaviour, which was to trap.

       ;;
       ;; UPDATE: :ADD-CHECKED now promotes, below, whenever the module carries
       ;; GENERIC-ADD (every CL image).  The wrap was not a harmless degrade:
       ;; the reader builds a float's mantissa with (* m 10), so 5d18 read as
       ;; -4.2d18 and (truncate -1d20) came out positive.
       (let* ((vd (vreg 0))
              (ra (resolve (vreg 1)))
              (rb (resolve2 (vreg 2)))
              (gen (and (= opcode +op-add-checked+) (rv-genarith-offset "GENERIC-ADD"))))
         (if gen
             ;; Tags cancel: tag(a)+tag(b) = tag(a+b).  Signed overflow iff the
             ;; result's sign differs from BOTH operands': ((a^r) & (b^r)) < 0.
             (progn
               (rv-emit-add buf +rv-t2+ ra rb)
               (rv-emit-xor buf +rv-t3+ ra +rv-t2+)
               (rv-emit-xor buf +rv-t4+ rb +rv-t2+)
               (rv-emit-and buf +rv-t3+ +rv-t3+ +rv-t4+)
               (rv-emit-bge buf +rv-t3+ +rv-x0+ (+ 4 (rv-overflow-call-size ra rb)))
               (rv-emit-overflow-call buf ra rb 0 gen function-table)
               (store-result vd +rv-t2+))
             (progn
               (rv-emit-add buf (dest vd) ra rb)
               (store-result vd (dest vd))))))

      ((#.+op-sub+ #.+op-sub-checked+ #.+op-subs+)
       ;; :SUBS shares this clause.  :adds/:subs are "arithmetic that also sets
       ;; the overflow flag", for a following :bvs to branch on.  The result
       ;; they compute is identical to :add/:sub -- translate-i386 uses the
       ;; very same code for both pairs -- so the value is right here too.
       ;; What is NOT provided is :bvs, which still traps: these back ends do
       ;; not promote on overflow (see the :add-checked note), so a :bvs that
       ;; silently fell through would be a quiet wrong answer rather than a
       ;; visible gap.  RISC-V has no condition flags at all, so a faithful
       ;; :bvs there needs the operands, not a flag -- that is a real design
       ;; question, and it should stay loud until someone answers it.
       ;; :SUB-CHECKED shares this clause.  The checked opcodes mean "tagged
       ;; arithmetic that promotes to a bignum on overflow"; implementing the
       ;; promotion needs the generic-arith slow path, which these back ends do
       ;; not have yet.  Falling back to plain WRAPPING arithmetic is exactly
       ;; what translate-x64 and translate-i386 do when a module has no
       ;; generic-arith entry (see *i386-checked-arith-slowpath*), so this is
       ;; the documented degrade rather than a new invention -- and it is a
       ;; large step up from the previous behaviour, which was to trap.

       (let* ((vd (vreg 0))
              (ra (resolve (vreg 1)))
              (rb (resolve2 (vreg 2)))
              (gen (and (= opcode +op-sub-checked+) (rv-genarith-offset "GENERIC-SUBTRACT"))))
         (if gen
             ;; Overflow iff the operands' signs differ AND the result's sign
             ;; differs from a's: ((a^b) & (a^r)) < 0.  See :ADD-CHECKED.
             (progn
               (rv-emit-sub buf +rv-t2+ ra rb)
               (rv-emit-xor buf +rv-t3+ ra rb)
               (rv-emit-xor buf +rv-t4+ ra +rv-t2+)
               (rv-emit-and buf +rv-t3+ +rv-t3+ +rv-t4+)
               (rv-emit-bge buf +rv-t3+ +rv-x0+ (+ 4 (rv-overflow-call-size ra rb)))
               (rv-emit-overflow-call buf ra rb 1 gen function-table)
               (store-result vd +rv-t2+))
             (progn
               (rv-emit-sub buf (dest vd) ra rb)
               (store-result vd (dest vd))))))

      ((#.+op-mul+ #.+op-mul-checked+)
       ;; :MUL-CHECKED shares this clause.  The checked opcodes mean "tagged
       ;; arithmetic that promotes to a bignum on overflow"; implementing the
       ;; promotion needs the generic-arith slow path, which these back ends do
       ;; not have yet.  Falling back to plain WRAPPING arithmetic is exactly
       ;; what translate-x64 and translate-i386 do when a module has no
       ;; generic-arith entry (see *i386-checked-arith-slowpath*), so this is
       ;; the documented degrade rather than a new invention -- and it is a
       ;; large step up from the previous behaviour, which was to trap.

       ;; Tagged multiply: untag one operand first.
       ;; (a<<1) * (b>>1) = a*b << 1 (preserves single tag bit)
       (let* ((vd (vreg 0))
              (ra (resolve (vreg 1)))
              (rb (resolve2 (vreg 2)))
              (gen (and (= opcode +op-mul-checked+) (rv-genarith-offset "GENERIC-MULTIPLY"))))
         (if gen
             ;; untag(a) * tag(b) = tag(a*b).  The XLEN x XLEN product fits iff
             ;; MULH (the high word) is the sign-extension of the low word.
             ;; t5 holds untag(a) so RA itself stays intact for the slow path.
             (progn
               (rv-emit-srai buf +rv-t5+ ra 1)
               (rv-emit-mul buf +rv-t2+ +rv-t5+ rb)
               (rv-emit-mulh buf +rv-t3+ +rv-t5+ rb)
               (rv-emit-srai buf +rv-t4+ +rv-t2+ (1- (* 8 (rv-word-size))))
               (rv-emit-beq buf +rv-t3+ +rv-t4+ (+ 4 (rv-overflow-call-size ra rb)))
               (rv-emit-overflow-call buf ra rb 2 gen function-table)
               (store-result vd +rv-t2+))
             (progn
               (rv-emit-srai buf +rv-t0+ ra 1)       ; untag first operand
               (rv-emit-mul buf +rv-t0+ +rv-t0+ rb)  ; multiply (result has one tag bit)
               (store-result vd +rv-t0+)))))

      (#.+op-mul26lo+
       ;; Low 26 bits of untag(Va)*untag(Vb), tagged
       (let* ((vd (vreg 0))
              (ra (resolve (vreg 1)))
              (rb (resolve2 (vreg 2))))
         (rv-emit-srai buf +rv-t0+ ra 1)        ; untag a
         (rv-emit-srai buf +rv-t1+ rb 1)        ; untag b
         (rv-emit-mul buf +rv-t0+ +rv-t0+ +rv-t1+) ; 64-bit result
         ;; Mask to 26 bits (the low 26 of the product are in the low word
         ;; on both widths, so this arm needs no high half)
         (rv-emit-slli buf +rv-t0+ +rv-t0+ (rv-mask26-shift))
         (rv-emit-srli buf +rv-t0+ +rv-t0+ (rv-mask26-shift))
         (rv-emit-slli buf (dest vd) +rv-t0+ 1)   ; retag
         (store-result vd (dest vd))))

      (#.+op-mul26hi+
       ;; Bits 26+ of untag(Va)*untag(Vb), tagged
       (let* ((vd (vreg 0))
              (ra (resolve (vreg 1)))
              (rb (resolve2 (vreg 2))))
         (rv-emit-srai buf +rv-t0+ ra 1)        ; untag a
         (rv-emit-srai buf +rv-t1+ rb 1)        ; untag b
         ;; Bits 26+ need the FULL product.  On RV64 one MUL holds it; on RV32
         ;; the product of two 26-bit operands is up to 52 bits, so the high
         ;; half must be brought down -- MULHU is what makes this arm correct
         ;; on 32 bits rather than silently truncated.
         (if *riscv-64-bit*
             (progn
               (rv-emit-mul buf +rv-t0+ +rv-t0+ +rv-t1+)
               (rv-emit-srli buf +rv-t0+ +rv-t0+ 26))
             (progn
               (rv-emit-mulhu buf +rv-t2+ +rv-t0+ +rv-t1+)  ; high 32
               (rv-emit-mul buf +rv-t0+ +rv-t0+ +rv-t1+)    ; low 32
               (rv-emit-srli buf +rv-t0+ +rv-t0+ 26)
               (rv-emit-slli buf +rv-t2+ +rv-t2+ 6)
               (rv-emit-or buf +rv-t0+ +rv-t0+ +rv-t2+)))
         (rv-emit-slli buf (dest vd) +rv-t0+ 1)   ; retag
         (store-result vd (dest vd))))

      (#.+op-div+
       ;; Tagged divide: untag both, divide, retag
       ;; (a>>1) / (b>>1) then <<1
       (let* ((vd (vreg 0))
              (ra (resolve (vreg 1)))
              (rb (resolve2 (vreg 2))))
         (rv-emit-srai buf +rv-t0+ ra 1)        ; untag a
         (rv-emit-srai buf +rv-t1+ rb 1)        ; untag b
         (rv-emit-div buf +rv-t0+ +rv-t0+ +rv-t1+) ; divide
         (rv-emit-slli buf (dest vd) +rv-t0+ 1)   ; retag
         (store-result vd (dest vd))))

      (#.+op-mod+
       ;; Tagged mod: untag both, remainder, retag
       (let* ((vd (vreg 0))
              (ra (resolve (vreg 1)))
              (rb (resolve2 (vreg 2))))
         (rv-emit-srai buf +rv-t0+ ra 1)
         (rv-emit-srai buf +rv-t1+ rb 1)
         (rv-emit-rem buf +rv-t0+ +rv-t0+ +rv-t1+)
         (rv-emit-slli buf +rv-t0+ +rv-t0+ 1)
         (store-result vd +rv-t0+)))

      (#.+op-neg+
       ;; Negate tagged: sub from 0 preserves tag (0 - (v<<1) = (-v)<<1)
       (let* ((vd (vreg 0))
              (rs (resolve (vreg 1))))
         (rv-emit-neg buf (dest vd) rs)
         (store-result vd (dest vd))))

      (#.+op-inc+
       ;; Tagged increment: add 2 (one fixnum = shift 1, so +1 is +2 in tagged)
       (let* ((vd (vreg 0))
              (rd (resolve vd)))
         (rv-emit-addi buf rd rd 2)
         (store-result vd rd)))                  ; a spilled VD was only loaded

      (#.+op-dec+
       ;; Tagged decrement: sub 2
       (let* ((vd (vreg 0))
              (rd (resolve vd)))
         (rv-emit-addi buf rd rd -2)
         (store-result vd rd)))                  ; a spilled VD was only loaded

      ;; ---- Bitwise ----
      (#.+op-and+
       (let* ((vd (vreg 0))
              (ra (resolve (vreg 1)))
              (rb (resolve2 (vreg 2))))
         (rv-emit-and buf (dest vd) ra rb)
         (store-result vd (dest vd))))

      (#.+op-or+
       (let* ((vd (vreg 0))
              (ra (resolve (vreg 1)))
              (rb (resolve2 (vreg 2))))
         (rv-emit-or buf (dest vd) ra rb)
         (store-result vd (dest vd))))

      (#.+op-xor+
       (let* ((vd (vreg 0))
              (ra (resolve (vreg 1)))
              (rb (resolve2 (vreg 2))))
         (rv-emit-xor buf (dest vd) ra rb)
         (store-result vd (dest vd))))

      ;; An IMMEDIATE shift distance can reach or pass the register width -- the
      ;; compiler inlines (ash x -32) as `:sar 32', which is how mvm-emit-u64
      ;; extracts the high word.  The shamt field cannot hold it (RV-SHAMT masks
      ;; 32 to 0 on RV32), so a wide shift must be spelled by its RESULT: SHL and
      ;; SHR give 0, SAR gives the sign fill, i.e. a shift by width-1.  Before
      ;; this, `(ash v -32)' on RV32 returned V itself, and every 64-bit MVM
      ;; immediate the in-image compiler wrote (char literals, quote-pool
      ;; indices) had its low word duplicated into the high word.
      (#.+op-shl+
       (let* ((vd (vreg 0))
              (rs (resolve (vreg 1)))
              (amt (vreg 2)))
         (if (>= amt (* 8 (rv-word-size)))
             (store-result vd +rv-x0+)
             (progn (rv-emit-slli buf (dest vd) rs amt)
                    (store-result vd (dest vd))))))

      (#.+op-shr+
       (let* ((vd (vreg 0))
              (rs (resolve (vreg 1)))
              (amt (vreg 2)))
         (if (>= amt (* 8 (rv-word-size)))
             (store-result vd +rv-x0+)
             (progn (rv-emit-srli buf (dest vd) rs amt)
                    (store-result vd (dest vd))))))

      (#.+op-sar+
       (let* ((vd (vreg 0))
              (rs (resolve (vreg 1)))
              (amt (min (vreg 2) (1- (* 8 (rv-word-size))))))
         (rv-emit-srai buf (dest vd) rs amt)
         (store-result vd (dest vd))))

      (#.+op-shlv+
       ;; (shlv Vd Vs Vc) — shift left by register
       (let* ((vd (vreg 0))
              (rs (resolve (vreg 1)))
              (rc (resolve2 (vreg 2))))
         (rv-emit-srai buf +rv-t1+ rc 1)              ; untag the count
         (rv-emit-sll buf (dest vd) rs +rv-t1+)
         (store-result vd (dest vd))))

      (#.+op-sarv+
       ;; (sarv Vd Vs Vc) — arithmetic shift right by register
       (let* ((vd (vreg 0))
              (rs (resolve (vreg 1)))
              (rc (resolve2 (vreg 2))))
         (rv-emit-srai buf +rv-t1+ rc 1)              ; untag the count
         (rv-emit-sra buf (dest vd) rs +rv-t1+)
         (store-result vd (dest vd))))

      (#.+op-ldb+
       ;; Bit field extract: (src >> pos) & ((1 << size) - 1)
       (let* ((vd (vreg 0))
              (rs (resolve (vreg 1)))
              (pos (vreg 2))
              (size (vreg 3))
              (mask (1- (ash 1 size))))
         (rv-emit-srli buf +rv-t0+ rs pos)
         (if (<= mask 2047)
             (rv-emit-andi buf +rv-t0+ +rv-t0+ mask)
             (progn
               (rv-emit-li buf +rv-t1+ mask)
               (rv-emit-and buf +rv-t0+ +rv-t0+ +rv-t1+)))
         (store-result vd +rv-t0+)))

      ;; ---- Comparison ----
      (#.+op-cmp+
       ;; Save both operands for subsequent conditional branch
       (let ((ra (resolve (vreg 0)))
             (rb (resolve2 (vreg 1))))
         (compared ra rb)))

      (#.+op-test+
       ;; AND and save result for branch
       (let ((ra (resolve (vreg 0)))
             (rb (resolve2 (vreg 1))))
         (rv-emit-and buf +rv-t3+ ra rb)
         (compared +rv-t3+ +rv-x0+)))

      ;; (cmp-imm / test-imm Va imm32): as CMP / TEST with the immediate in
      ;; the second comparison register
      (#.+op-cmp-imm+
       (let ((ra (resolve (vreg 0))))
         (if (eql (vreg 1) 0)
             (compared ra +rv-x0+)
             (progn (rv-emit-li buf +rv-t4+ (%imm32-signed (vreg 1)))
                    (compared ra +rv-t4+)))))

      (#.+op-test-imm+
       (let ((ra (resolve (vreg 0))) (imm (%imm32-signed (vreg 1))))
         (if (<= -2048 imm 2047)
             (rv-emit-andi buf +rv-t3+ ra imm)
             (progn (rv-emit-li buf +rv-t4+ imm)
                    (rv-emit-and buf +rv-t3+ ra +rv-t4+)))
         (compared +rv-t3+ +rv-x0+)))

      ;; ---- Branch ----
      (#.+op-br+
       (let* ((mvm-offset (vreg 0))
              (target-pc (+ mvm-pc mvm-offset))
              (native-off (branch-offset target-pc)))
         (rv-emit-j buf native-off)))

      (#.+op-beq+
       (let* ((mvm-offset (vreg 0))
              (target-pc (+ mvm-pc mvm-offset))
              (native-off (branch-offset target-pc)))
         (rv-emit-branch-far buf :beq *rv-last-cmp-rs1* *rv-last-cmp-rs2* native-off short)))

      (#.+op-bne+
       (let* ((mvm-offset (vreg 0))
              (target-pc (+ mvm-pc mvm-offset))
              (native-off (branch-offset target-pc)))
         (rv-emit-branch-far buf :bne *rv-last-cmp-rs1* *rv-last-cmp-rs2* native-off short)))

      (#.+op-blt+
       (let* ((mvm-offset (vreg 0))
              (target-pc (+ mvm-pc mvm-offset))
              (native-off (branch-offset target-pc)))
         (rv-emit-branch-far buf :blt *rv-last-cmp-rs1* *rv-last-cmp-rs2* native-off short)))

      (#.+op-bge+
       (let* ((mvm-offset (vreg 0))
              (target-pc (+ mvm-pc mvm-offset))
              (native-off (branch-offset target-pc)))
         (rv-emit-branch-far buf :bge *rv-last-cmp-rs1* *rv-last-cmp-rs2* native-off short)))

      (#.+op-ble+
       ;; BLE a,b = BGE b,a (swap operands)
       (let* ((mvm-offset (vreg 0))
              (target-pc (+ mvm-pc mvm-offset))
              (native-off (branch-offset target-pc)))
         (rv-emit-branch-far buf :bge *rv-last-cmp-rs2* *rv-last-cmp-rs1* native-off short)))

      (#.+op-bgt+
       ;; BGT a,b = BLT b,a (swap operands)
       (let* ((mvm-offset (vreg 0))
              (target-pc (+ mvm-pc mvm-offset))
              (native-off (branch-offset target-pc)))
         (rv-emit-branch-far buf :blt *rv-last-cmp-rs2* *rv-last-cmp-rs1* native-off short)))

      (#.+op-bnull+
       ;; Branch if register equals VN (NIL)
       (let* ((rs (resolve (vreg 0)))
              (mvm-offset (vreg 1))
              (target-pc (+ mvm-pc mvm-offset))
              (native-off (branch-offset target-pc)))
         (rv-emit-branch-far buf :beq rs +rv-s10+ native-off short)))

      (#.+op-bnnull+
       ;; Branch if register is not VN (NIL)
       (let* ((rs (resolve (vreg 0)))
              (mvm-offset (vreg 1))
              (target-pc (+ mvm-pc mvm-offset))
              (native-off (branch-offset target-pc)))
         (rv-emit-branch-far buf :bne rs +rv-s10+ native-off short)))

      ;; ---- List operations ----
      (#.+op-car+
       ;; Cons cell layout: [car|cdr] with tag bit 0 = 1 for cons.
       ;; ld rd, -1(rs)  -- untag cons pointer (subtract tag), load car
       (let* ((vd (vreg 0))
              (rs (resolve (vreg 1))))
         (rv-emit-load-word buf (dest vd) rs -1)
         (store-result vd (dest vd))))

      (#.+op-cdr+
       ;; ld rd, ws-1(rs)  -- untag cons (-1), offset to cdr (+ws)
       (let* ((vd (vreg 0))
              (rs (resolve (vreg 1))))
         (rv-emit-load-word buf (dest vd) rs (1- (rv-word-size)))
         (store-result vd (dest vd))))

      (#.+op-cons+
       ;; Allocate cons from bump pointer VA (s8):
       ;; sd car, 0(VA); sd cdr, 8(VA); addi result, VA, 1; addi VA, VA, 16
       (let* ((vd (vreg 0))
              (ra (resolve (vreg 1)))          ; car
              (rb (resolve2 (vreg 2))))        ; cdr
         (rv-emit-alloc-mark buf :cons (rv-granule))
         (rv-emit-store-word buf ra +rv-s8+ 0)          ; store car at alloc ptr
         (rv-emit-store-word buf rb +rv-s8+ (rv-word-size))  ; cdr at alloc ptr + word
         (rv-emit-addi buf (dest vd) +rv-s8+ 1)   ; tag: cons tag = 1
         (rv-emit-addi buf +rv-s8+ +rv-s8+ (rv-granule))  ; bump alloc pointer
         (store-result vd (dest vd))))

      (#.+op-setcar+
       ;; Store value into car slot: sd vs, -1(vd)
       (let ((rd (resolve (vreg 0)))
             (rs (resolve2 (vreg 1))))
         (rv-emit-store-guard buf rs rd)
         (rv-emit-store-word buf rs rd -1)))

      (#.+op-setcdr+
       ;; Store value into cdr slot: sd vs, ws-1(vd)
       (let ((rd (resolve (vreg 0)))
             (rs (resolve2 (vreg 1))))
         (rv-emit-store-guard buf rs rd)
         (rv-emit-store-word buf rs rd (1- (rv-word-size)))))

      ;; PREDICATES MUST ANSWER NIL OR T, NEVER A RAW 0/1.
      ;;
      ;; These two returned 0 for false and #x16 for true, with a comment that
      ;; admitted the muddle ("Result: tagged boolean... Actually, simplify: store
      ;; raw boolean result as fixnum").  Every CALLER tests the result against VN
      ;; -- `bne s1, s10' -- so neither value is ever NIL and (CONSP x) WAS ALWAYS
      ;; TRUE on this target.
      ;;
      ;; Measured consequence: the real CL image walked a cdr chain in
      ;; %CDR-IS-ARRAY-OR-WRAPPER-P straight off the end and faulted taking the
      ;; cdr of 0.  No ladder rung caught it because none uses CONSP -- r08-cons
      ;; calls car/cdr directly -- which is the same "a rung per OPCODE, not per
      ;; data type" gap that hid :setcar on PowerPC.
      ;;
      ;; T IS MATERIALISED BEFORE THE BRANCH.  +T-VALUE+ is #xDEAD1009, which
      ;; RV-EMIT-LI builds in several instructions, and a multi-instruction
      ;; sequence inside a hand-counted branch span is how the handler triple's
      ;; first version went wrong.  So both answers are in registers first and the
      ;; branch skips exactly one MV.
      (#.+op-consp+
       (let* ((vd (vreg 0))
              (rs (resolve (vreg 1))))
         ;; TEST RS BEFORE TOUCHING t0.  RESOLVE hands back t0 when the vreg is
         ;; SPILLED, so writing the default answer into t0 first would destroy the
         ;; argument -- and NIL is #xDEAD0001, whose low three bits are 1, THE CONS
         ;; TAG, so the answer would then be T for everything.  Exactly the
         ;; always-true bug this arm was rewritten to fix, one register apart.
         ;; AND NIL IS NOT A CONS.  The tag mask is FOUR bits (+tag-mask+ #x0F:
         ;; cons 0001, function 0011, object 1001) -- a three-bit mask makes
         ;; +T-VALUE+ #xDEAD1009, whose nibble is 1001, read as 001 and so
         ;; answer T to (consp T).  And NIL's nibble IS +tag-cons+ by design, so
         ;; the tag test alone answers T for NIL: x64 compares against R15 and
         ;; i386 against *vn-addr* before testing the tag for exactly that
         ;; reason, and translate-i386's own comment records what the omission
         ;; costs -- `(loop while (consp cur) ... (setq cur (cdr cur)))' never
         ;; terminates, because (car NIL) is NIL and the walk recurses on NIL
         ;; forever.  Both answers are in registers before any branch and each
         ;; branch skips exactly one 4-byte MV, so the arm is size-stable.
         (rv-emit-li buf +rv-t2+ (ct-t-value))
         (rv-emit-andi buf +rv-t1+ rs #x0F)   ; +tag-mask+   ; read RS while it is still RS
         (rv-emit-xor buf +rv-t4+ rs +rv-s10+)      ; t4 = 0 iff RS is NIL
         (rv-emit-addi buf +rv-t3+ +rv-x0+ (ct-tag-cons))
         (rv-emit-mv buf +rv-t0+ +rv-s10+)          ; default NIL
         (rv-emit-bne buf +rv-t1+ +rv-t3+ 8)        ; not a cons -> keep NIL
         (rv-emit-mv buf +rv-t0+ +rv-t2+)           ; cons-tagged -> T
         (rv-emit-bne buf +rv-t4+ +rv-x0+ 8)        ; not NIL -> that answer stands
         (rv-emit-mv buf +rv-t0+ +rv-s10+)          ; NIL is an ATOM, not a cons
         (store-result vd +rv-t0+)))

      (#.+op-atom+
       ;; ATOM is the exact inverse: T unless the tag says cons.
       (let* ((vd (vreg 0))
              (rs (resolve (vreg 1))))
         ;; Same ordering requirement as :consp — read RS before writing t0.
         ;; Four-bit mask and the NIL exclusion, both for the reasons given on
         ;; :consp -- (atom NIL) is T.
         (rv-emit-li buf +rv-t2+ (ct-t-value))
         (rv-emit-andi buf +rv-t1+ rs #x0F)   ; +tag-mask+
         (rv-emit-xor buf +rv-t4+ rs +rv-s10+)      ; t4 = 0 iff RS is NIL
         (rv-emit-addi buf +rv-t3+ +rv-x0+ (ct-tag-cons))
         (rv-emit-mv buf +rv-t0+ +rv-t2+)           ; default T
         (rv-emit-bne buf +rv-t1+ +rv-t3+ 8)        ; not a cons -> keep T
         (rv-emit-mv buf +rv-t0+ +rv-s10+)          ; cons-tagged -> NIL
         (rv-emit-bne buf +rv-t4+ +rv-x0+ 8)        ; not NIL -> that answer stands
         (rv-emit-mv buf +rv-t0+ +rv-t2+)           ; NIL is an atom
         (store-result vd +rv-t0+)))

      ;; ---- Object operations ----
      (#.+op-alloc-obj+
       ;; Allocate object: size in imm16 (words), subtag in imm8
       ;; Build header: (size << 8) | subtag, store at VA, tag pointer
       (let* ((vd (vreg 0))
              (size-words (vreg 1))
              (subtag (vreg 2))
              ;; Align to the granule to keep the cons alloc pointer aligned
              (g (rv-granule))
              (total-bytes (logand (+ (* (1+ size-words) (rv-word-size)) (1- g))
                                   (lognot (1- g)))))
         (rv-emit-alloc-mark buf :start total-bytes)
         ;; Build and store header
         (rv-emit-li buf +rv-t0+ (logior (ash size-words 8) subtag))
         (rv-emit-store-word buf +rv-t0+ +rv-s8+ 0)
         ;; Tag pointer: (rv-object-tag) -- 9 on RV64, 2 on RV32.  In T2: the
         ;; zero fill below uses T0/T1.
         (rv-emit-addi buf +rv-t2+ +rv-s8+ (rv-object-tag))
         ;; ZERO THE PAYLOAD, then bump.  The compiler inlines (MAKE-ARRAY
         ;; <constant>) as ALLOC-OBJ, and Lisp code relies on that array being
         ;; zero (81c5271 zeroed ALLOC-ARRAY / ALLOC-U8 and missed this one):
         ;; once a collection reused memory, CLOS's 256-entry generic-function
         ;; cache (%GF-DM-FILL) came back holding stale words, one with a cons
         ;; tag, and %FIND-GF took its CAR -- a memory fault in DEFMETHOD while
         ;; loading the upstream suite on riscv64, riscv32 and arm32.
         ;; T1 = the size; RV-EMIT-ALLOC-ZERO-TAIL loads it with LI, which
         ;; covers sizes past ADDI's 12-bit immediate (a 4096-char stream
         ;; buffer is 16400 bytes, and ADDI once wrapped it to 16).
         (rv-emit-li buf +rv-t1+ total-bytes)
         (rv-emit-alloc-zero-tail buf)
         (store-result vd +rv-t2+)))

      (#.+op-obj-ref+
       ;; Load object slot: untag (-2), offset by (1+idx)*8 to skip header
       (let* ((vd (vreg 0))
              (vobj (vreg 1))
              (idx (vreg 2)))
         (if (= vobj +vreg-vfp+)
             ;; Frame slot access: use safe FP-relative offset below spill area
             (rv-emit-frame-slot-access buf t (dest vd) idx)
             ;; Normal object slot access
             (let* ((robj (resolve vobj))
                    (offset (- (* (1+ idx) (rv-word-size)) (rv-object-tag))))  ; (1+idx)*word - tag
               (if (and (>= offset -2048) (<= offset 2047))
                   (rv-emit-load-word buf (dest vd) robj offset)
                   (progn
                     (rv-emit-li buf +rv-t0+ offset)
                     (rv-emit-add buf +rv-t0+ robj +rv-t0+)
                     (rv-emit-load-word buf (dest vd) +rv-t0+ 0)))))
         (store-result vd (dest vd))))

      (#.+op-obj-set+
       ;; Store object slot
       (let* ((vobj (vreg 0))
              (idx (vreg 1))
              (rs (resolve2 (vreg 2))))
         (if (= vobj +vreg-vfp+)
             ;; Frame slot store: use safe FP-relative offset below spill area
             (rv-emit-frame-slot-access buf nil rs idx)
             ;; Normal object slot store
             (let* ((robj (resolve vobj))
                    (offset (- (* (1+ idx) (rv-word-size)) (rv-object-tag))))
               (rv-emit-store-guard buf rs robj)
               (if (and (>= offset -2048) (<= offset 2047))
                   (rv-emit-store-word buf rs robj offset)
                   (progn
                     (rv-emit-li buf +rv-t0+ offset)
                     (rv-emit-add buf +rv-t0+ robj +rv-t0+)
                     (rv-emit-store-word buf rs +rv-t0+ 0)))))))

      (#.+op-obj-tag+
       ;; Extract the FOUR-bit tag (+tag-mask+) and return it TAGGED as a
       ;; fixnum, matching translate-x64 and translate-i386 -- both AND with
       ;; #x0F and then SHL 1.  A three-bit mask cannot tell object (1001)
       ;; from cons (0001), and an untagged result is read as half its value.
       (let* ((vd (vreg 0))
              (rs (resolve (vreg 1))))
         (rv-emit-andi buf +rv-t0+ rs #x0F)   ; +tag-mask+
         (rv-emit-slli buf (dest vd) +rv-t0+ 1)       ; tag as fixnum
         (store-result vd (dest vd))))

      (#.+op-obj-subtag+
       ;; Extract 8-bit subtag from header word: load header, andi 0xFF
       (let* ((vd (vreg 0))
              (rs (resolve (vreg 1) +rv-t4+)))
         ;; translate-x64's contract, which the shared compiler is written
         ;; against: a TAGGED fixnum subtag for a real heap object, and 0 for
         ;; anything else -- never a dereference of a non-object.
         ;;
         ;; RISC-V returned the RAW byte, and read the header of whatever it
         ;; was given.  The compiler compares against TAGGED constants
         ;; ((ash +subtag-bignum+ +fixnum-shift+) and friends), so a raw
         ;; subtag never matched -- and worse, an odd one looks like a pointer:
         ;; %CL-SYM-P's (= (obj-subtag x) #x50) handed = the keyword subtag
         ;; #x53, whose low nibble 3 is the FUNCTION tag, so = took the generic
         ;; numeric path and %IEEE-FLOAT-P dereferenced #x53.  SIGSEGV, in the
         ;; real CL image, the moment object tag 9 let SYMBOL-NAME get that far.
         ;;
         ;; T is excluded explicitly (RV-EMIT-HEADER-FIELD).
         (let ((rd (if (eql (dest vd) rs) +rv-t0+ (dest vd))))
           (rv-emit-obj-subtag buf rd rs)
           (store-result vd rd))))

      ;; ---- Memory (raw) ----
      (#.+op-load+
       ;; MASK +WIDTH-TLS-BIT+ (widths 4..7 are 0..3 plus "this is a per-thread
       ;; window slot").  With *RV-TLS-WINDOW* such an access adds TP; without
       ;; threads the bit is dropped, as translate-i386 does.  It is
       ;; masked rather than ignored because an unmatched CASE here emits
       ;; NOTHING, and a load that silently emits nothing is a wrong value.
       ;;
       ;; Width 3 is :u64.  On RV32 it degrades to a 32-bit access, which is
       ;; what the other 32-bit back ends do; the compiler splits a promoting
       ;; width into halves on a 30-bit tower anyway.
       (let* ((vd (vreg 0))
              (raddr (resolve (vreg 1)))
              (width (logand (vreg 2) 3)))
         (when (and *rv-tls-window* (logtest (vreg 2) 4))
           (rv-emit-add buf +rv-t0+ raddr +rv-tp+)
           (setq raddr +rv-t0+))
         (case width
           (0 (rv-emit-lbu buf (dest vd) raddr 0))   ; u8
           ;; ZERO-EXTENDING loads: these widths are :u16 and :u32.  LH and
           ;; (on RV64) LW SIGN-extend, so a halfword with bit 15 set, or a word
           ;; with bit 31 set, read back NEGATIVE.  Found on RV32, where a u32
           ;; mem-ref is built from two u16 halves: the staged argv pointer
           ;; #x1000A027 came back as #x1000A027 - #x10000 because its low half
           ;; #xA027 was sign-extended.  On RV64 the same LW made every u32 at
           ;; or above 2^31 negative -- latent there, not yet hit.
           (1 (rv-emit-lhu buf (dest vd) raddr 0))    ; u16
           (2 (if *riscv-64-bit*
                  (rv-emit-i-type buf 0 raddr #x6 (dest vd) #x03) ; LWU
                  (rv-emit-lw buf (dest vd) raddr 0)))  ; u32 (RV32: a full word)
           (3 (rv-emit-load-word buf (dest vd) raddr 0)))    ; u64 (one word)
         (store-result vd (dest vd))))

      (#.+op-store+
       (let* ((raddr (resolve (vreg 0)))
              (rs (resolve2 (vreg 1)))
              (width (logand (vreg 2) 3)))   ; +WIDTH-TLS-BIT+: see op-load
         (when (and *rv-tls-window* (logtest (vreg 2) 4))
           (rv-emit-add buf +rv-t2+ raddr +rv-tp+)     ; t0 and t1 may hold the operands
           (setq raddr +rv-t2+))
         (case width
           (0 (rv-emit-sb buf rs raddr 0))
           (1 (rv-emit-sh buf rs raddr 0))
           (2 (rv-emit-sw buf rs raddr 0))
           (3 (rv-emit-store-word buf rs raddr 0)))))

      (#.+op-fence+
       ;; Full memory barrier: fence iorw, iorw
       (rv-emit-fence buf #xF #xF))

      ;; ---- Function Calling ----
      (#.+op-call+
       ;; Call function by index. Look up native offset in function-table.
       (let* ((target-idx (vreg 0))
              (target-offset (if function-table
                                 (gethash target-idx function-table)
                                 0))
              (rel-offset (if target-offset
                              (- target-offset (rv-current-offset buf))
                              0)))
         ;; ALWAYS the two-instruction form.  NEVER size this by distance.
         ;;
         ;; This used to be `if the offset fits in JAL's +/-1 MB, emit 4 bytes,
         ;; else emit 8' — and that is a PASS-DEPENDENT SIZE, which corrupts the
         ;; whole label map.  Pass 1 measures sizes while BUILDING the function
         ;; table, so a call whose target is not yet known measures with
         ;; rel-offset 0 (short); pass 2 knows the real distance and may emit
         ;; long.  One call that changes size shifts every native offset after
         ;; it, and every branch that resolves through the map then lands in the
         ;; wrong place.
         ;;
         ;; MEASURED, and the shape is worth remembering: the real CL image ran
         ;; ~885 blocks and then a plain `j' inside MAKE-ARRAY jumped 92 KB
         ;; BACKWARD into the middle of SLOT-VALUE, onto an instruction that
         ;; happened to be an ECALL — so the visible failure was a nonsense
         ;; mmap(NULL, 956301312, MAP_FIXED) returning EPERM, then a SIGSEGV at
         ;; si_addr=0x56.  Three layers between the cause and the symptom.
         ;;
         ;; Invisible on every ladder image, because a few-KB image has every
         ;; call inside +/-1 MB, so both passes agree on 4 bytes.  Same cliff
         ;; class as the code buffer, the conditional branch and the entry jump:
         ;; a SIZE that depends on a DISTANCE is a bug in a two-pass assembler
         ;; unless the passes are iterated to a fixpoint.
         (rv-emit-call buf rel-offset)))

      ;; ---- Double-precision floating point ----
      ;;
      ;; A double is a FOUR-SLOT object, subtag #x60, whose 64 IEEE bits live as
      ;; four TAGGED 16-BIT CHUNKS — slot k holds bits (63-16k)..(48-16k) — because
      ;; a raw 64-bit pattern does not fit in a slot that carries a 62-bit fixnum.
      ;; Exactly translate-x64's representation; the only difference here is WHERE
      ;; the slots are, since this target tags objects with 2 and has no padding
      ;; word: slot k is at tagged + (1+k)*word - 2, i.e. +6/+14/+22/+30.
      ;;
      ;; RV32 GOES THROUGH MEMORY.  FMV.D.X / FMV.X.D and FCVT.D.L / FCVT.L.D are
      ;; RV64-only, so each arm below has an RV32 branch using rv32-float-unbox /
      ;; rv32-float-box (SH chunks + FLD, FSD + LHU chunks) and the 32-bit
      ;; converts.  Zfa's FMVH.X.D / FMVP.D.X would do it in registers, but plenty
      ;; of RV32D hardware lacks Zfa, so it is not the baseline.
      ((#.+op-fadd+ #.+op-fsub+ #.+op-fmul+ #.+op-fdiv+)
       (if (not *riscv-64-bit*)
           ;; RV32: through memory -- see rv32-float-unbox.  t3 is the chunk
           ;; scratch because RESOLVE/RESOLVE2 may hand back t0/t1 as ra/rb.
           (let* ((vd (vreg 0))
                  (ra (resolve (vreg 1)))
                  (rb (resolve2 (vreg 2))))
             (rv32-float-unbox buf ra 0 +rv-t3+)
             (rv32-float-unbox buf rb 1 +rv-t3+)
             (cond ((= opcode +op-fadd+) (rv-emit-fadd-d buf 0 0 1))
                   ((= opcode +op-fsub+) (rv-emit-fsub-d buf 0 0 1))
                   ((= opcode +op-fmul+) (rv-emit-fmul-d buf 0 0 1))
                   (t                    (rv-emit-fdiv-d buf 0 0 1)))
             (rv32-float-box buf 0 +rv-t3+ +rv-t2+)
             (store-result vd +rv-t2+))
           (let* ((vd (vreg 0))
                  (ra (resolve (vreg 1)))
                  (rb (resolve2 (vreg 2))))
             ;; Unbox both operands into f0 and f1.
             (rv-float-load-bits buf ra +rv-t0+ +rv-t1+)
             (rv-emit-fmv-d-x buf 0 +rv-t0+)
             (rv-float-load-bits buf rb +rv-t0+ +rv-t1+)
             (rv-emit-fmv-d-x buf 1 +rv-t0+)
             (cond ((= opcode +op-fadd+) (rv-emit-fadd-d buf 0 0 1))
                   ((= opcode +op-fsub+) (rv-emit-fsub-d buf 0 0 1))
                   ((= opcode +op-fmul+) (rv-emit-fmul-d buf 0 0 1))
                   (t                    (rv-emit-fdiv-d buf 0 0 1)))
             (rv-emit-fmv-x-d buf +rv-t0+ 0)
             (rv-float-box buf +rv-t0+ +rv-t1+ +rv-t2+)
             (store-result vd +rv-t2+))))

      (#.+op-fsqrt+
       ;; (fsqrt Vd Vs): FSQRT.D of the payload, boxed as a fresh DOUBLE --
       ;; FROUND32's shape below.
       (let* ((vd (vreg 0))
              (rs (resolve (vreg 1))))
         (if (not *riscv-64-bit*)
             (progn
               (rv32-float-unbox buf rs 0 +rv-t3+)
               (rv-emit-fp-r buf #x2D 0 0 0 0)          ; FSQRT.D f0, f0
               (rv32-float-box buf 0 +rv-t3+ +rv-t2+ #x60))
             (progn
               (rv-float-load-bits buf rs +rv-t0+ +rv-t1+)
               (rv-emit-fmv-d-x buf 0 +rv-t0+)
               (rv-emit-fp-r buf #x2D 0 0 0 0)          ; FSQRT.D f0, f0
               (rv-emit-fmv-x-d buf +rv-t0+ 0)
               (rv-float-box buf +rv-t0+ +rv-t1+ +rv-t2+ #x60)))
         (store-result vd +rv-t2+)))

      (#.+op-fround32+
       ;; (fround32 Vd Vs): the double payload rounded to single precision and
       ;; boxed as a SINGLE-FLOAT (#x64) -- %ROUND-TO-SINGLE's native op.  It
       ;; had no arm here, so the default trap fired on EVERY single-float
       ;; operation, the reader's `1.5' included (i386 had the same gap until
       ;; 51b0c83).  FCVT.S.D then FCVT.D.S, like x64's CVTSD2SS/CVTSS2SD.
       (let* ((vd (vreg 0))
              (rs (resolve (vreg 1))))
         (if (not *riscv-64-bit*)
             (progn
               (rv32-float-unbox buf rs 0 +rv-t3+)
               (rv-emit-fcvt-s-d buf 0 0)
               (rv-emit-fcvt-d-s buf 0 0)
               (rv32-float-box buf 0 +rv-t3+ +rv-t2+ #x64))
             (progn
               (rv-float-load-bits buf rs +rv-t0+ +rv-t1+)
               (rv-emit-fmv-d-x buf 0 +rv-t0+)
               (rv-emit-fcvt-s-d buf 0 0)
               (rv-emit-fcvt-d-s buf 0 0)
               (rv-emit-fmv-x-d buf +rv-t0+ 0)
               (rv-float-box buf +rv-t0+ +rv-t1+ +rv-t2+ #x64)))
         (store-result vd +rv-t2+)))

      (#.+op-itof+
       ;; Tagged integer -> a fresh double.  The value arrives TAGGED, so it is
       ;; untagged with an arithmetic shift first: FCVT.D.L converts the integer
       ;; VALUE, not its tagged encoding.
       (if (not *riscv-64-bit*)
           ;; RV32: FCVT.D.L is RV64-only; a 32-bit fixnum's value fits FCVT.D.W.
           (let* ((vd (vreg 0))
                  (rs (resolve (vreg 1))))
             (rv-emit-srai buf +rv-t0+ rs 1)
             (rv-emit-fcvt-d-w buf 0 +rv-t0+)
             (rv32-float-box buf 0 +rv-t3+ +rv-t2+)
             (store-result vd +rv-t2+))
           (let* ((vd (vreg 0))
                  (rs (resolve (vreg 1))))
             (rv-emit-srai buf +rv-t0+ rs 1)
             (rv-emit-fcvt-d-l buf 0 +rv-t0+)
             (rv-emit-fmv-x-d buf +rv-t0+ 0)
             (rv-float-box buf +rv-t0+ +rv-t1+ +rv-t2+)
             (store-result vd +rv-t2+))))

      (#.+op-ftoi+
       ;; Double -> tagged integer, truncating toward zero (FCVT.L.D with rm=RTZ).
       (if (not *riscv-64-bit*)
           ;; RV32: unbox through memory, truncate with FCVT.W.D (rm=RTZ).
           (let* ((vd (vreg 0))
                  (rs (resolve (vreg 1))))
             (rv32-float-unbox buf rs 0 +rv-t3+)
             (rv-emit-fcvt-w-d buf +rv-t0+ 0)
             (rv-emit-slli buf +rv-t0+ +rv-t0+ 1)      ; tag as a fixnum
             (store-result vd +rv-t0+))
           (let* ((vd (vreg 0))
                  (rs (resolve (vreg 1))))
             (rv-float-load-bits buf rs +rv-t0+ +rv-t1+)
             (rv-emit-fmv-d-x buf 0 +rv-t0+)
             (rv-emit-fcvt-l-d buf +rv-t0+ 0)
             (rv-emit-slli buf +rv-t0+ +rv-t0+ 1)      ; tag as a fixnum
             (store-result vd +rv-t0+))))

      (#.+op-fn-addr+
       ;; (fn-addr Vd target:imm32) — the native address of a function, TAGGED
       ;; with +tag-function+ (3), which is how funcall dispatch and FUNCTIONP
       ;; tell it from a cons (tag 1) or an object (tag 9).
       ;;
       ;; RISC-V has AUIPC, so this is a clean two-instruction PC-relative
       ;; materialisation -- no literal pool and none of i386's call/pop dance.
       ;; AUIPC's PC is the address of the AUIPC ITSELF, so the displacement is
       ;; measured from this instruction's own offset.
       ;;
       ;; The 0x800 in the split is the standard AUIPC+ADDI correction: ADDI's
       ;; immediate is SIGN-extended, so when lo12 >= 0x800 the high part must be
       ;; pre-incremented or the result is 4096 too low.
       ;;
       ;; OR-3 IS EXACT HERE because every instruction this back end emits is
       ;; four bytes, so a function's native offset is always a multiple of 4 and
       ;; the low two bits are free.  :call-ind below subtracts the same 3.
       ;;
       ;; Fixed three instructions, so the two-pass size measurement is stable.
       (let* ((vd (vreg 0))
              (target-idx (vreg 1))
              (target-offset (if function-table
                                 (gethash target-idx function-table)
                                 0))
              ;; the function object is past its call pad
              (rel (if target-offset
                       (- (+ target-offset (call-pad-bytes)) (rv-current-offset buf))
                       0))
              (hi20 (ash (+ rel #x800) -12))
              (lo12 (- rel (ash hi20 12))))
         ;; #xFFFFFFF0 is the compiler's UNDEFINED-NAME sentinel: load NIL so
         ;; FUNCALL signals UNDEFINED-FUNCTION (translate-x64's contract).  A
         ;; miss used to give rel 0 -- a pointer to this very AUIPC, tagged as a
         ;; function.  Tested on the operand VALUE, so both passes emit the same
         ;; three instructions.
         (if (= target-idx #xFFFFFFF0)
             (progn (rv-emit-mv buf +rv-t0+ +rv-s10+)
                    (rv-emit-nop buf)
                    (rv-emit-nop buf))
             (progn
               (rv-emit-auipc buf +rv-t0+ (logand hi20 #xFFFFF))
               (rv-emit-addi buf +rv-t0+ +rv-t0+ (logand lo12 #xFFF))
               (rv-emit-ori buf +rv-t0+ +rv-t0+ (ct-tag-function))))
         (store-result vd +rv-t0+)))

      (#.+op-li-const+
       ;; (li-const Vd idx) — load the TAGGED address of constant-pool slot IDX.
       ;;
       ;; The address is not known until the image is assembled, so this emits a
       ;; FIXED-SIZE placeholder and records the site; see
       ;; *RISCV-LI-CONST-PATCHES* for why the shape is a shift-and-add chain
       ;; rather than the obvious LUI+ADDI.
       ;;
       ;; Five instructions, ALWAYS, so the two-pass size measurement is stable
       ;; and the patcher knows exactly where the three ADDI words are: at
       ;; +0, +8 and +16 from the start of the sequence.
       (let* ((vd (vreg 0))
              (idx (vreg 1))
              (start (rv-current-offset buf)))
         ;; V = (a << 21) | (b << 10) | c, i.e. ((a << 11) | b) << 10 | c.
         ;; THE SECOND SHIFT IS 10, NOT 11 — the chunk widths are 11/11/10 and
         ;; each SLLI must be the width of everything still to come, not the
         ;; width of the chunk just added.
         (rv-emit-addi buf +rv-t0+ +rv-x0+ 0)      ; chunk a  <- patched
         (rv-emit-slli buf +rv-t0+ +rv-t0+ 11)
         (rv-emit-addi buf +rv-t0+ +rv-t0+ 0)      ; chunk b  <- patched
         (rv-emit-slli buf +rv-t0+ +rv-t0+ 10)
         (rv-emit-addi buf +rv-t0+ +rv-t0+ 0)      ; chunk c  <- patched
         (push (cons start idx) *riscv-li-const-patches*)
         (store-result vd +rv-t0+)))

      (#.+op-call-ind+
       ;; Indirect call through a register holding a TAGGED function pointer
       ;; (tag 3 — see :fn-addr).  The tag must be stripped before the jump.
       ;;
       ;; THIS IS HALF OF A PAIR.  Until :fn-addr existed here, nothing on this
       ;; target produced a tagged function pointer, so the bare JALR was
       ;; accidentally right; with :fn-addr it would jump THREE BYTES into the
       ;; function, which on RISC-V is not even an instruction boundary.
       ;;
       ;; Stripping into t1 rather than in place: RESOLVE may hand back a live
       ;; vreg, and a funcall inside a loop would otherwise untag the caller's
       ;; own copy of the function pointer once per iteration.
       (let ((rs (resolve (vreg 0))))
         (rv-emit-addi buf +rv-t1+ rs (- (ct-tag-function)))
         (rv-emit-jalr buf +rv-ra+ +rv-t1+ 0)))

      (#.+op-ret+
       (rv-emit-epilogue buf *rv-locals-bytes*))

      (#.+op-tailcall+
       ;; Tail call: restore frame, then jump (not jal)
       (let* ((target-idx (vreg 0))
              (target-offset (if function-table
                                 (gethash target-idx function-table)
                                 0)))
         (rv-emit-tail-frame-pop buf)
         ;; Jump to target
         (let ((rel-offset (if target-offset
                               (- target-offset (rv-current-offset buf))
                               0)))
           (rv-emit-j buf rel-offset))))

      ;; ---- GC and Allocation ----
      (#.+op-alloc-cons+
       ;; Bump-allocate a cons cell into Vd (just reserve 16 bytes)
       ;; addi vd, VA, 1 (tag); addi VA, VA, 16
       (let ((vd (vreg 0)))
         (rv-emit-alloc-mark buf :cons (rv-granule))
         (rv-emit-addi buf +rv-t0+ +rv-s8+ 1)    ; tagged cons pointer
         (rv-emit-addi buf +rv-s8+ +rv-s8+ (rv-granule))  ; bump alloc
         (store-result vd +rv-t0+)))

      ((#.+op-gc-check+ #.+op-gc-check-n+ #.+op-gc-check-r+)
       ;; :GC-CHECK-N and :GC-CHECK-R share this clause.  They carry an
       ;; allocation SIZE (a constant, or a runtime value), and hosted the check
       ;; is `VA + n < VL`, as on ppc, arm32 and 68k: VL is only the collector's
       ;; 1 MB margin below the conses it copied to the top of to-space, so a
       ;; bigger allocation made near VL was laid over live conses.
       ;; Compare VA (alloc pointer) with VL (alloc limit)
       ;; If VA >= VL, call GC
       ;; blt VA, VL, +8  (skip ecall if below limit)
       ;; ecall            (invoke GC through SBI or trap handler)
       ;;
       ;; HOSTED, THE OVER-LIMIT ARM IS A LOUD STOP, NOT AN ECALL.  There is no
       ;; hosted RISC-V collector yet, so VA >= VL means the heap is exhausted.
       ;; The bare-metal `ecall' here traps to a machine-mode handler; hosted it
       ;; was a real SYSCALL with whatever a7 held, the kernel answered ENOSYS
       ;; (-38) IN a0 -- which is V0 -- and every allocation after the limit
       ;; silently clobbered a live register.  The hosted RV32 CL image crossed
       ;; the limit during boot and died far away in BIGNUM-ASH with a0 = -38.
       ;; EBREAK with a7 = #x0F0 ("heap exhausted") stops at the allocation that
       ;; ran out, which is where the answer is.  Size-stable: two arms of the
       ;; same length.
       ;; HOSTED: call the native collector (RV-EMIT-GC-COLLECTOR, emitted
       ;; once at the end of the translated code) through AUIPC+JALR with t1
       ;; as the link register -- t1 is per-op scratch and never holds a vreg,
       ;; and the collector saves and restores every other register.  The
       ;; pair is 8 bytes at any distance, so pass 1 (which does not know
       ;; where the collector lands) measures the same size as pass 2.
       (cond
        (*rv-tls-window*
           ;; WITH THREADS the check is by SIZE, and T2 tells the collector the end the
           ;; allocation wants: a limit a poll clamped to 0 brings a thread here that has room
           ;; (translate-riscv-threads, RVT-STW-ENTRY-CODE).  KIND 0 counts words, untagged;
           ;; KIND 1 bytes, tagged (mvm.lisp +OP-GC-CHECK-R+).
           (cond
             ((= opcode +op-gc-check-r+)
              (let ((rc (resolve (vreg 0))))
                (if (eql (vreg 1) 0)
                    (rv-emit-slli buf +rv-t2+ rc 3)
                    (rv-emit-srli buf +rv-t2+ rc 1)))
              (rv-emit-addi buf +rv-t2+ +rv-t2+ 32)
              (rv-emit-add buf +rv-t2+ +rv-t2+ +rv-s8+)
              (rv-emit-blt buf +rv-t2+ +rv-s9+ 12))
             ((= opcode +op-gc-check-n+)
              (if (<= (vreg 0) 2047)
                  (rv-emit-addi buf +rv-t2+ +rv-s8+ (vreg 0))
                  (progn (rv-emit-li buf +rv-t2+ (vreg 0))
                         (rv-emit-add buf +rv-t2+ +rv-t2+ +rv-s8+)))
              (rv-emit-blt buf +rv-t2+ +rv-s9+ 12))
             (t (rv-emit-blt buf +rv-s8+ +rv-s9+ 16)
                (rv-emit-mv buf +rv-t2+ +rv-s8+)))
           (rv-emit-stub-call buf *rv-gc-collector-offset* +rv-t1+))
        ((and *riscv-linux-mode* *rv-inplace-gc*))   ; each allocation makes its own room
        (*riscv-linux-mode*
           ;; T2 = the bytes the allocation wants, for the collector's last test (does it fit
           ;; now?).  0 from the plain check and for a constant size the margin absorbs.  KIND 0
           ;; counts words, untagged (or tagged 4-byte lanes: at least as many bytes); KIND 1
           ;; bytes, tagged.  Unsigned: a huge count passes 2^31 on RV32.
           (progn
             (cond
               ((or (= opcode +op-gc-check-r+)
                    (and (= opcode +op-gc-check-n+) (>= (vreg 0) #x10000)))
                (if (= opcode +op-gc-check-n+)
                    (rv-emit-li buf +rv-t2+ (vreg 0))
                    (let ((rc (resolve (vreg 0))))
                      (if (eql (vreg 1) 0)
                          (rv-emit-slli buf +rv-t2+ rc (rv-word-shift))
                          (rv-emit-srli buf +rv-t2+ rc 1))
                      (rv-emit-addi buf +rv-t2+ +rv-t2+ 32)))
                (rv-emit-add buf +rv-t0+ +rv-t2+ +rv-s8+)
                (rv-emit-bltu buf +rv-t0+ +rv-s9+ 12))
               (t (rv-emit-blt buf +rv-s8+ +rv-s9+ 16)  ; skip if VA < VL
                  (rv-emit-mv buf +rv-t2+ +rv-x0+)))
             (let* ((off (if *rv-gc-collector-offset*
                             (- *rv-gc-collector-offset* (rv-current-offset buf))
                             0))
                    (lo12 (logand off #xFFF))
                    (lo12-sext (if (>= lo12 #x800) (- lo12 #x1000) lo12))
                    (hi20 (logand (ash (- off lo12-sext) -12) #xFFFFF)))
               (rv-emit-auipc buf +rv-t1+ hi20)
               (rv-emit-jalr buf +rv-t1+ +rv-t1+ (logand lo12-sext #xFFF)))))
        (t
           (progn
             (rv-emit-blt buf +rv-s8+ +rv-s9+ 8)        ; skip if VA < VL
             (rv-emit-ecall buf)                        ; trigger GC (bare)
             (rv-emit-nop buf)))))

      (#.+op-write-barrier+
       ;; Mark card table dirty for the object.
       ;; For now: no-op (placeholder for generational GC)
       (rv-emit-nop buf))

      ;; ---- Actor / Concurrency ----
      ((#.+op-save-ctx+ #.+op-restore-ctx+)
       (if *rv-tls-window*
           (rv-emit-hosted-ctx buf opcode (vreg 0))
           (rv-emit-bare-ctx buf opcode)))

      ((#.+op-yield+ #.+op-safepoint+)
       ;; Preemption check, which the compiler plants at EVERY LOOP BACK-EDGE
       ;; (:SAFEPOINT where a pea's portable layer does: the same here).
       ;;
       ;; HOSTED IT IS A NOP, as translate-x64 makes it under *x64-linux-mode*
       ;; ("LINUX: NOP (no scheduler, no deadline)") and as i386, ppc, 68k and
       ;; arm32 make it everywhere.  RISC-V emitted `li a7, 10; ecall' -- a
       ;; placeholder "yield syscall" -- and on Linux syscall 10 is FGETXATTR.
       ;; So every iteration of every loop in the image made a real system call
       ;; that failed with EFAULT on its Lisp-value arguments: 192,180 of them in
       ;; the first 30 s of boot, seen with `qemu-riscv64-static -strace'.  That
       ;; was essentially the whole of the real CL image's 866 s boot against
       ;; x64's 2.7 s -- the same algorithm (package tables measured identical)
       ;; paying a kernel round trip through qemu's syscall layer per iteration.
       ;;
       ;; Bare metal keeps the ecall: there it traps to the machine-mode handler
       ;; the bare boot installs, and the bare gate passes with it.
       ;;
       ;; WITH THREADS it is the stop-the-world poll: the stop flag set, YIELD clamps the
       ;; allocation limit (the next allocation parks) and SAFEPOINT parks here.
       (cond
         (*rv-tls-window*
          (rv-emit-lui buf +rv-t0+ #x10001)
          (rv-emit-lwu buf +rv-t0+ +rv-t0+ -56)       ; the stop flag, #x10000FC8
          (rv-emit-beq buf +rv-t0+ +rv-x0+ 12)
          (rv-emit-stub-call buf (if (= opcode +op-safepoint+)
                                     *rv-safepoint-offset*
                                     *rv-clamp-offset*)))
         (*riscv-linux-mode* (rv-emit-nop buf))
         (t (rv-emit-addi buf +rv-a7+ +rv-x0+ #x0A)  ; yield trap number
            (rv-emit-ecall buf))))

      (#.+op-atomic-xchg+
       ;; Atomic exchange: amoswap.d rd, rs, (raddr) with aq+rl
       (let* ((vd (vreg 0))
              (raddr (resolve (vreg 1)))
              (rs (resolve2 (vreg 2))))
         (rv-emit-amoswap-d buf +rv-t0+ rs raddr #x3) ; aq=1, rl=1
         (store-result vd +rv-t0+)))

      ;; ---- System / Platform ----
      (#.+op-io-read+
       ;; RISC-V has memory-mapped I/O, so treat port as address
       ;; Load port address into t0, then load from it
       (let* ((vd (vreg 0))
              (port (vreg 1))
              (width (vreg 2)))
         (rv-emit-li buf +rv-t0+ port)
         (case width
           (0 (rv-emit-lbu buf +rv-t1+ +rv-t0+ 0))
           (1 (rv-emit-lh buf +rv-t1+ +rv-t0+ 0))
           (2 (rv-emit-lw buf +rv-t1+ +rv-t0+ 0))
           (3 (rv-emit-load-word buf +rv-t1+ +rv-t0+ 0)))
         (store-result vd +rv-t1+)))

      (#.+op-io-write+
       ;; Memory-mapped I/O write
       (let* ((port (vreg 0))
              (rs (resolve (vreg 1)))
              (width (vreg 2)))
         (rv-emit-li buf +rv-t0+ port)
         (case width
           (0 (rv-emit-sb buf rs +rv-t0+ 0))
           (1 (rv-emit-sh buf rs +rv-t0+ 0))
           (2 (rv-emit-sw buf rs +rv-t0+ 0))
           (3 (rv-emit-store-word buf rs +rv-t0+ 0)))))

      (#.+op-halt+
       ;; WFI loop: wfi; j -4 (loop back to wfi)
       (rv-emit-wfi buf)
       (rv-emit-j buf -4))

      (#.+op-cli+
       ;; Disable interrupts: clear MIE bit in mstatus
       ;; csrci mstatus, 0x8 -- but csrci uses zimm, so:
       ;; li t0, 8; csrrc x0, mstatus, t0
       (rv-emit-addi buf +rv-t0+ +rv-x0+ 8)
       (rv-emit-csrrc buf +rv-x0+ #x300 +rv-t0+))  ; mstatus = 0x300

      (#.+op-sti+
       ;; Enable interrupts: set MIE bit in mstatus
       (rv-emit-addi buf +rv-t0+ +rv-x0+ 8)
       (rv-emit-csrrs buf +rv-x0+ #x300 +rv-t0+))

      (#.+op-percpu-ref+
       ;; Read per-CPU data: use tp (thread pointer) as base
       ;; With threads TP is the window delta, and the block's address is in the window.
       (let* ((vd (vreg 0))
              (offset (vreg 1))
              (base (if *rv-tls-window* +rv-t0+ +rv-tp+)))
         (when *rv-tls-window* (rv-emit-percpu-base buf +rv-t0+))
         (if (and (>= offset -2048) (<= offset 2047))
             (rv-emit-load-word buf +rv-t0+ base offset)
             (progn
               (when *rv-tls-window* (error "riscv: per-CPU offset ~D" offset))
               (rv-emit-li buf +rv-t0+ offset)
               (rv-emit-add buf +rv-t0+ +rv-tp+ +rv-t0+)
               (rv-emit-load-word buf +rv-t0+ +rv-t0+ 0)))
         (store-result vd +rv-t0+)))

      (#.+op-percpu-set+
       ;; Write per-CPU data
       (let* ((offset (vreg 0))
              (rs (resolve (vreg 1)))
              (base (if *rv-tls-window* +rv-t2+ +rv-tp+)))    ; t0 may hold RS
         (when *rv-tls-window* (rv-emit-percpu-base buf +rv-t2+))
         (if (and (>= offset -2048) (<= offset 2047))
             (rv-emit-store-word buf rs base offset)
             (progn
               (when *rv-tls-window* (error "riscv: per-CPU offset ~D" offset))
               (rv-emit-li buf +rv-t0+ offset)
               (rv-emit-add buf +rv-t0+ +rv-tp+ +rv-t0+)
               (rv-emit-store-word buf rs +rv-t0+ 0)))))

      ;; ---- Arrays ----
      ;; Object layout, as alloc-obj/obj-ref already use it on this target:
      ;; tag (rv-object-tag) T, header at obj-T, element k at obj-T + (1+k)*word.  The index
      ;; arrives TAGGED (2k), so k*8 == tagged*4 and the element sits at
      ;; obj + tagged*4 + 6 -- which is 8-aligned, since obj is raw+2.
      (#.+op-alloc-array+
       ;; (alloc-array Vd Vcount) — Vcount is UNTAGGED (the compiler SAR'd it).
       (let* ((vd (vreg 0))
              (rc (resolve (vreg 1) +rv-t2+)))
         (rv-emit-alloc-mark buf :start (cons :words rc))
         ;; header = (count << 8) | #x32   (array subtag, as on i386/arm32)
         (rv-emit-slli buf +rv-t0+ rc 8)
         (rv-emit-addi buf +rv-t0+ +rv-t0+ #x32)
         (rv-emit-store-word buf +rv-t0+ +rv-s8+ 0)
         ;; bytes = align-to-granule((count + 1) * word)
         (rv-emit-addi buf +rv-t1+ rc 1)
         (rv-emit-slli buf +rv-t1+ +rv-t1+ (rv-word-shift))
         (rv-emit-addi buf +rv-t1+ +rv-t1+ (1- (rv-granule)))
         (rv-emit-andi buf +rv-t1+ +rv-t1+ (- (rv-granule)))
         ;; result = VA + 2 (VA stays granule-aligned -- 16 on RV64, 8 on RV32 --
         ;; so (rv-object-tag) is exact at both widths); kept on the stack-free
         ;; side: T2 holds it across the zero fill, which uses T0/T1
         (rv-emit-addi buf +rv-t2+ +rv-s8+ (rv-object-tag))
         (rv-emit-alloc-zero-tail buf)
         (store-result vd +rv-t2+)))

      (#.+op-aref+
       (let* ((vd (vreg 0))
              (ridx (resolve2 (vreg 2))))
         (if (= (vreg 1) +vreg-vfp+)
             (progn
               ;; VARIABLE-INDEX FRAME SLOT load: the &rest prologue's loop
               ;; (emit-rest-prologue) walks frame slots with `aref VFP idx'.  The
               ;; constant-index VFP case in OBJ-REF addresses frame slots, not an
               ;; object; without the same arm here the loop read object-formula
               ;; addresses off the frame pointer, and every &rest call with more
               ;; than three rest arguments in an image built since adebd4f got a
               ;; garbage list (x64 and aarch64 had this arm already).
               ;; Slot N is at fp + base - N*word.
               (rv-emit-slli buf +rv-t2+ ridx (rv-index-shift))
               (rv-emit-sub buf +rv-t2+ +rv-fp+ +rv-t2+)
               (rv-emit-load-word buf (dest vd) +rv-t2+ +rv-frame-slot-base+))
             (let ((robj (resolve (vreg 1))))
               (rv-emit-slli buf +rv-t2+ ridx (rv-index-shift))
               (rv-emit-add buf +rv-t2+ +rv-t2+ robj)
               (rv-emit-load-word buf (dest vd) +rv-t2+ (- (rv-word-size) (rv-object-tag)))))
         (store-result vd (dest vd))))

      (#.+op-aset+
       ;; (aset Vobj Vidx Vs).  The value is materialised BEFORE t1 is reused
       ;; as the address, and neither resolve target can be t1.
       (let* ((robj (resolve (vreg 0)))
              (rval (rv-vreg-or-load buf (vreg 2) +rv-t2+))
              (ridx (rv-vreg-or-load buf (vreg 1) +rv-t1+)))
         (rv-emit-store-guard buf rval robj)
         (rv-emit-slli buf +rv-t1+ ridx (rv-index-shift))
         (rv-emit-add buf +rv-t1+ +rv-t1+ robj)
         (rv-emit-store-word buf rval +rv-t1+ (- (rv-word-size) (rv-object-tag)))))

      (#.+op-array-len+
       ;; count = (header >> 8) & 0xFFFFFF, returned TAGGED.
       (let* ((vd (vreg 0))
              (rs (resolve (vreg 1) +rv-t4+)))
         ;; Tag-safe, as OBJ-SUBTAG above and translate-x64: 0 for a word that is not an
         ;; object, or is T, so the bounds check of a non-array signals.
         (let ((rd (if (eql (dest vd) rs) +rv-t0+ (dest vd))))
           (rv-emit-array-len buf rd rs)
           (store-result vd rd))))

      ;; ---- Byte vectors and strings ----
      ;; Payload starts right after the header word, at obj - 2 + 8 = obj + 6.
      ;; Mirrors translate-i386's shapes exactly, including which operands
      ;; arrive TAGGED: :alloc-u8 takes a tagged count and untags it here,
      ;; while :alloc-string's count has already been SAR'd by the compiler
      ;; (see the :alloc-array/:alloc-string note in cross.lisp).
      (#.+op-alloc-u8+
       (let* ((vd (vreg 0))
              (rc (resolve (vreg 1) +rv-t2+)))
         (rv-emit-alloc-mark buf :start (cons :u8 rc))
         (rv-emit-srai buf +rv-t2+ rc 1)              ; N = count >> 1
         ;; header = (N << 8) | #x11   (u8-vector subtag)
         (rv-emit-slli buf +rv-t0+ +rv-t2+ 8)
         (rv-emit-addi buf +rv-t0+ +rv-t0+ #x11)
         (rv-emit-store-word buf +rv-t0+ +rv-s8+ 0)
         ;; bytes = align-to-granule(N + word) — header word plus the byte payload
         (rv-emit-addi buf +rv-t1+ +rv-t2+ (rv-word-size))
         (rv-emit-addi buf +rv-t1+ +rv-t1+ (1- (rv-granule)))
         (rv-emit-andi buf +rv-t1+ +rv-t1+ (- (rv-granule)))
         (rv-emit-addi buf +rv-t2+ +rv-s8+ (rv-object-tag))
         (rv-emit-alloc-zero-tail buf)                ; payload zeroed, s8 bumped
         (store-result vd +rv-t2+)))

      ;; ---- Packed single-float vectors (subtag #x12) ----
      ;; Header (N << 8) | #x12 with N in LANES, then N 4-byte IEEE32 lanes
      ;; right after the header word (no padding word on this target, as for
      ;; u8 vectors): lane i at tagged + w - tag + 4i.  Size = align(w + 4N),
      ;; the collector's #x12 rule.  #x12 is a leaf: lanes are never scanned.
      (#.+op-alloc-f32+
       (let* ((vd (vreg 0))
              (rc (resolve (vreg 1) +rv-t2+))
              (w (rv-word-size)))
         (rv-emit-alloc-mark buf :start (cons :f32 rc))
         (rv-emit-srai buf +rv-t2+ rc 1)              ; N
         (rv-emit-slli buf +rv-t0+ +rv-t2+ 8)
         (rv-emit-addi buf +rv-t0+ +rv-t0+ #x12)
         (rv-emit-store-word buf +rv-t0+ +rv-s8+ 0)
         (rv-emit-slli buf +rv-t1+ +rv-t2+ 2)
         (rv-emit-addi buf +rv-t1+ +rv-t1+ w)
         (rv-emit-addi buf +rv-t1+ +rv-t1+ (1- (rv-granule)))
         (rv-emit-andi buf +rv-t1+ +rv-t1+ (- (rv-granule)))
         ;; ZERO the lanes: a new vector reads 0.0f0 (%MAKE-F32-VECTOR's
         ;; contract), and the bump region may hold a dead object's bytes.
         (rv-emit-addi buf +rv-t0+ +rv-s8+ w)
         (rv-emit-add buf +rv-t3+ +rv-s8+ +rv-t1+)
         (rv-emit-bgeu buf +rv-t0+ +rv-t3+ 16)          ; loop: done?
         (rv-emit-sw buf +rv-x0+ +rv-t0+ 0)
         (rv-emit-addi buf +rv-t0+ +rv-t0+ 4)
         (rv-emit-jal buf +rv-x0+ -12)
         (rv-emit-addi buf +rv-t0+ +rv-s8+ (rv-object-tag))
         (rv-emit-add buf +rv-s8+ +rv-s8+ +rv-t1+)
         (store-result vd +rv-t0+)))

      (#.+op-f32-ref+
       ;; (f32-ref Vd Varr Vidx) -- the lane's raw 32 bits as a TAGGED fixnum.
       ;; RV64 only: 32 bits do not fit RV32's 31-bit fixnum, so on 30-bit
       ;; towers COMPILE-F32-REF expands %F32-BITS-REF into byte reads and
       ;; generic arithmetic instead, and this opcode never reaches RV32.
       (if (not *riscv-64-bit*)
           (progn (rv-note-unimpl opcode)
                  (rv-emit-addi buf +rv-a7+ +rv-x0+ opcode)
                  (rv-emit-ebreak buf))
           (let* ((vd (vreg 0))
                  (rarr (resolve (vreg 1)))
                  (ridx (resolve2 (vreg 2))))
             (rv-emit-srai buf +rv-t2+ ridx 1)
             (rv-emit-slli buf +rv-t2+ +rv-t2+ 2)
             (rv-emit-add buf +rv-t2+ +rv-t2+ rarr)
             (rv-emit-lwu buf +rv-t2+ +rv-t2+ (- (rv-word-size) (rv-object-tag)))
             (rv-emit-slli buf +rv-t2+ +rv-t2+ 1)
             (store-result vd +rv-t2+))))

      (#.+op-f32-set+
       ;; (f32-set Varr Vidx Vval) -- store the low 32 bits of the untagged
       ;; value.  RV64 only, for the reason at :F32-REF.
       (if (not *riscv-64-bit*)
           (progn (rv-note-unimpl opcode)
                  (rv-emit-addi buf +rv-a7+ +rv-x0+ opcode)
                  (rv-emit-ebreak buf))
           (let* ((rarr (resolve (vreg 0)))
                  (ridx (rv-vreg-or-load buf (vreg 1) +rv-t1+))
                  (rval (rv-vreg-or-load buf (vreg 2) +rv-t2+)))
             (rv-emit-srai buf +rv-t1+ ridx 1)
             (rv-emit-slli buf +rv-t1+ +rv-t1+ 2)
             (rv-emit-add buf +rv-t1+ +rv-t1+ rarr)
             (rv-emit-srai buf +rv-t2+ rval 1)
             (rv-emit-sw buf +rv-t2+ +rv-t1+ (- (rv-word-size) (rv-object-tag))))))

      (#.+op-f32-load+
       ;; (f32-load Vd Varr Vidx) -- lane -> FCVT.D.S -> fresh boxed single.
       (let* ((vd (vreg 0))
              (rarr (resolve (vreg 1)))
              (ridx (resolve2 (vreg 2))))
         (rv-emit-srai buf +rv-t3+ ridx 1)
         (rv-emit-slli buf +rv-t3+ +rv-t3+ 2)
         (rv-emit-add buf +rv-t3+ +rv-t3+ rarr)
         (rv-emit-flw buf 0 +rv-t3+ (- (rv-word-size) (rv-object-tag)))
         (rv-emit-fcvt-d-s buf 0 0)
         (if (not *riscv-64-bit*)
             (rv32-float-box buf 0 +rv-t3+ +rv-t2+ #x64)
             (progn
               (rv-emit-fmv-x-d buf +rv-t0+ 0)
               (rv-float-box buf +rv-t0+ +rv-t1+ +rv-t2+ #x64)))
         (store-result vd +rv-t2+)))

      (#.+op-f32-store+
       ;; (f32-store Varr Vidx Vval) -- boxed float payload -> FCVT.S.D (RNE)
       ;; -> lane.  The lane address is formed FIRST, in t3, because unboxing
       ;; the value uses t0/t1, which may be the array's and index's scratch.
       (let* ((rarr (resolve (vreg 0)))
              (ridx (resolve2 (vreg 1))))
         (rv-emit-srai buf +rv-t3+ ridx 1)
         (rv-emit-slli buf +rv-t3+ +rv-t3+ 2)
         (rv-emit-add buf +rv-t3+ +rv-t3+ rarr)
         (let ((rval (rv-vreg-or-load buf (vreg 2) +rv-t2+)))
           (if (not *riscv-64-bit*)
               (progn
                 ;; rv32-float-unbox's temporary must not be the address.
                 (rv-emit-mv buf +rv-t5+ +rv-t3+)
                 (rv32-float-unbox buf rval 0 +rv-t4+)
                 (rv-emit-mv buf +rv-t3+ +rv-t5+))
               (progn
                 (rv-float-load-bits buf rval +rv-t0+ +rv-t1+)
                 (rv-emit-fmv-d-x buf 0 +rv-t0+))))
         (rv-emit-fcvt-s-d buf 0 0)
         (rv-emit-fsw buf 0 +rv-t3+ (- (rv-word-size) (rv-object-tag)))))

      (#.+op-alloc-string+
       ;; One character CODE per WORD, as on every other target.
       (let* ((vd (vreg 0))
              (rc (resolve (vreg 1) +rv-t2+)))
         (rv-emit-alloc-mark buf :start (cons :words rc))
         (rv-emit-slli buf +rv-t0+ rc 8)
         (rv-emit-addi buf +rv-t0+ +rv-t0+ #x31)      ; string subtag
         (rv-emit-store-word buf +rv-t0+ +rv-s8+ 0)
         (rv-emit-addi buf +rv-t1+ rc 1)
         (rv-emit-slli buf +rv-t1+ +rv-t1+ (rv-word-shift))
         (rv-emit-addi buf +rv-t1+ +rv-t1+ (1- (rv-granule)))
         (rv-emit-andi buf +rv-t1+ +rv-t1+ (- (rv-granule)))
         (rv-emit-addi buf +rv-t0+ +rv-s8+ (rv-object-tag))
         (rv-emit-add buf +rv-s8+ +rv-s8+ +rv-t1+)
         (store-result vd +rv-t0+)))

      (#.+op-u8-ref+
       ;; (u8-ref Vd Varr Vidx) — Vidx TAGGED, result TAGGED.
       (let* ((vd (vreg 0))
              (rarr (resolve (vreg 1)))
              (ridx (resolve2 (vreg 2))))
         (rv-emit-srai buf +rv-t2+ ridx 1)
         (rv-emit-add buf +rv-t2+ +rv-t2+ rarr)
         (rv-emit-lbu buf +rv-t2+ +rv-t2+ (- (rv-word-size) (rv-object-tag)))
         (rv-emit-slli buf +rv-t2+ +rv-t2+ 1)
         (store-result vd +rv-t2+)))

      (#.+op-u8-set+
       ;; (u8-set Varr Vidx Vval) — Vidx and Vval both TAGGED.
       ;; The address lands in t1 and the untagged value in t2, so neither
       ;; can be the other's input.
       (let* ((rarr (resolve (vreg 0)))
              (ridx (rv-vreg-or-load buf (vreg 1) +rv-t1+))
              (rval (rv-vreg-or-load buf (vreg 2) +rv-t2+)))
         (rv-emit-srai buf +rv-t1+ ridx 1)
         (rv-emit-add buf +rv-t1+ +rv-t1+ rarr)
         (rv-emit-srai buf +rv-t2+ rval 1)
         (rv-emit-sb buf +rv-t2+ +rv-t1+ (- (rv-word-size) (rv-object-tag)))))

      ;; ---- System area pointers ----
      ;; A SAP is a one-slot object, subtag #x16: header (1<<8)|#x16 then the
      ;; raw address.  Header plus slot is exactly ONE GRANULE at either width.
      (#.+op-sap-new+
       (let* ((vd (vreg 0))
              (raddr (resolve (vreg 1) +rv-t2+)))
         (rv-emit-alloc-mark buf :start (rv-granule))
         (rv-emit-li buf +rv-t0+ #x116)
         (rv-emit-store-word buf +rv-t0+ +rv-s8+ 0)
         (rv-emit-store-word buf raddr +rv-s8+ (rv-word-size))
         (rv-emit-addi buf +rv-t0+ +rv-s8+ (rv-object-tag))
         (rv-emit-addi buf +rv-s8+ +rv-s8+ (rv-granule))
         (store-result vd +rv-t0+)))

      (#.+op-sap-addr+
       ;; Raw address out, TAGGED as a fixnum (as on x64/i386) so it can be
       ;; handed to a syscall that untags every argument.
       (let* ((vd (vreg 0))
              (rsap (resolve (vreg 1))))
         ;; Payload offset is WORD - TAG, not a constant 6: the SAP's one slot
         ;; sits immediately after its header word, and the pointer in hand is
         ;; already tag-2.  Reading 6 on RV32 reads PAST the slot and returns 0,
         ;; which is what r13-sap measured.
         (rv-emit-load-word buf +rv-t0+ rsap (- (rv-word-size) (rv-object-tag)))
         (rv-emit-slli buf +rv-t0+ +rv-t0+ 1)
         (store-result vd +rv-t0+)))

      ;; ---- Calling-convention slots ----
      ;; These used to fall into the OTHERWISE trap below, which emits
      ;; `li a7,<opcode>; ebreak`.  :set-nargs is emitted before EVERY call,
      ;; so the first function call in any image trapped -- that is why an
      ;; arithmetic-only probe ran and a two-function one did not.

      ;; nargs is stored RAW (untagged); :get-nargs tags it on the way out so
      ;; the tagged IR world can compare it against :li values.  Same
      ;; convention as i386.
      (#.+op-set-nargs+
       (let ((n (logand (vreg 0) #xFF)))
         (rv-emit-li buf +rv-t2+ n)
         (rv-emit-store-abs buf +rv-t2+ (rv-nargs-addr))))

      (#.+op-get-nargs+
       (let ((vd (vreg 0)))
         (rv-emit-load-abs buf +rv-t0+ (rv-nargs-addr))
         (rv-emit-slli buf +rv-t0+ +rv-t0+ 1)   ; tag as fixnum
         (store-result vd +rv-t0+)))

      (#.+op-set-cenv+
       (let ((rs (resolve (vreg 0) +rv-t2+)))
         (rv-emit-store-abs buf rs (rv-cenv-addr))))

      (#.+op-get-cenv+
       (let ((vd (vreg 0)))
         (rv-emit-load-abs buf (dest vd) (rv-cenv-addr))
         (store-result vd (dest vd))))

      (#.+op-set-mv-count+
       ;; The count is stored TAGGED (<<1), matching i386/x64.
       (let ((tagged (ash (vreg 0) 1)))
         (rv-emit-li buf +rv-t2+ tagged)
         (rv-emit-store-abs buf +rv-t2+ (ct-mv-count-addr))))

;; ---- W32: native 32-bit words (docs/w32.md, spec 4.4) ----------------
      ;; RV32 ONLY: a W32 operand is a raw word in a 32-bit register, so each
      ;; op is one RV32 instruction (and a tag where the result is a fixnum).
      ;; On RV64 there is no such word in a register, and the compiler never
      ;; emits these for a 64-bit target (C1); reaching one there is recorded
      ;; as a gap and traps, like any unimplemented opcode.  Scratch: RESOLVE
      ;; loads into t0, RESOLVE2 into t1, results go through t0 -- each arm
      ;; orders its steps so a source living in t0/t1 is read before it is
      ;; overwritten.
      ((#.+op-w32-li+ #.+op-w32-add+ #.+op-w32-sub+ #.+op-w32-mul+ #.+op-w32-mulhu+
        #.+op-w32-and+ #.+op-w32-or+ #.+op-w32-xor+ #.+op-w32-not+
        #.+op-w32-shl+ #.+op-w32-shr+ #.+op-w32-sar+ #.+op-w32-rotl+
        #.+op-w32-ltu+ #.+op-w32-lts+ #.+op-w32-eq+ #.+op-w32-from-fix+
        #.+op-w32-hi16+ #.+op-w32-lo16+ #.+op-w32-join+ #.+op-w32-load+ #.+op-w32-store+)
       (if *riscv-64-bit*
           (progn (rv-note-unimpl opcode)
                  (rv-emit-addi buf +rv-a7+ +rv-x0+ opcode)
                  (rv-emit-ebreak buf))
           (rv-translate-w32 buf opcode (vreg 0) (vreg 1) (vreg 2))))

      ;; ---- What only runtime-compiled code uses, then unknown opcodes ----
      (otherwise
       ;; Unrecognised opcode: trap with the number in a7, and RECORD it so a
       ;; build reports the gap instead of shipping a landmine.
       (unless (funcall (if *riscv-64-bit* 'rv-translate-runtime-op 'rv32-translate-runtime-op)
                        buf opcode (vreg 0) (vreg 1) (vreg 2) (vreg 3))
         (rv-note-unimpl opcode)
         (rv-emit-addi buf +rv-a7+ +rv-x0+ opcode)
         (rv-emit-ebreak buf)))))))

;;; ============================================================
;;; Function Prologue / Epilogue
;;; ============================================================

;;; ============================================================
;;; handler-case: the SETJMP / LONGJMP / CLEAR-HANDLER triple
;;; ============================================================
;;;
;;; These three traps ARE handler-case, and the real CL image emits 1540 of them
;;; (clear-handler 709, setjmp 708, longjmp 123 — measured, not guessed).
;;;
;;; THE FRAME PUSH AND POP ARE INLINED, where i386 and AArch64 call a helper.
;;; This translator resolves branches through a label map keyed by BYTECODE
;;; OFFSET, so it has no way to name an arbitrary emitted label and no
;;; call-a-helper idiom; adding one is a bigger change than inlining twenty
;;; instructions.  Cost, stated: ~1400 sites x ~15 instructions x 4 bytes is
;;; about 84 KB in a 40 MB image.
;;;
;;; EVERY BRANCH DISTANCE HERE IS COUNTED BY HAND, in units of whole
;;; instructions, because every instruction this back end emits is four bytes.
;;; That is only safe as long as the emitters below stay one instruction each --
;;; RV-EMIT-LI IS NOT ONE INSTRUCTION and must never appear between a branch and
;;; its target.  Where an address is needed inside a branched region it is
;;; materialised BEFORE the branch.

(defparameter *rv-jmpbuf-addr* #x80700180  ; BARE default; riscv-set-linux-mode moves it
  "Twelve words: sp, fp, resume-ip, then V4..V11.

   WHY ALL EIGHT V-REGS.  V4..V11 map to s11,s1..s7 — every one a CALLEE-SAVED
   register, saved by the prologue of whichever function uses it and restored by
   that function's EPILOGUE.  A longjmp jumps over those epilogues, so anything
   the abandoned computation put in them would still be there.  x64 saves only
   RBX because its V5..V8 are caller-saved and live in frame slots; here they are
   not, so all eight travel in the jmpbuf.

   VA / VL / VN (s8/s9/s10) are DELIBERATELY ABSENT.  Restoring the allocation
   pointer would un-allocate everything the abandoned computation built — the
   condition object among it, which the handler is about to read.")
(defconstant +rv-jmpbuf-words+ 12)
(defconstant +rv-jmpbuf-size+ 96)

(defparameter *rv-hstack-depth-addr* #x80700400  ; BARE default; riscv-set-linux-mode moves it
  "Handler-stack depth.  The mmap'd heap is MAP_ANONYMOUS, so it starts at 0.")
(defparameter *rv-hstack-base-addr* #x80700408  ; BARE default; riscv-set-linux-mode moves it
  "Frame 0.  Frame N is at base + 96*N.")
(defparameter *rv-hstack-max-depth* 21
  "Frames held in the fixed area: 21 between the bare stack base and the end
   of the bare block's frame span (#x80700BE8), +RV-HOSTED-HSTACK-MAX-DEPTH+
   hosted (RISCV-SET-LINUX-MODE).  A push past them goes OUT OF LINE: to the
   hosted extension, or to the loud overflow -- see THE HANDLER-FRAME STACK HAS
   NO SILENT CEILING (RISC-V).")

;;; 21 IS NOT ENOUGH FOR A HOSTED CL IMAGE.  A LOAD from inside a LOAD, with
;;; the fasl cache recording, is deeper than 21: the cache's %FASL-REJECT
;;; (every EVAL-WHEN, every DEFMACRO) escaped to LOAD's catch-all, and the
;;; upstream ANSI suite could not even load its own aux files.  So hosted keeps
;;; its first 256 frames in a region of their own, and every deeper one in the
;;; extension (below).
(defconstant +rv-hosted-hstack-frames-offset+ #x20000
  "Hosted: the frame area, as an offset from the heap base.  Its own region,
   above everything the low block already holds (RV32's staged argv ends at
   #x1E000), and below the allocator's start, so the collector's scan of the
   whole low block still covers every frame stored there.")
(defconstant +rv-hosted-hstack-max-depth+ 256
  "Hosted in-memory frames: 256 x 96 bytes = #x6000, ending at #x26000.")

(defparameter *rv-longjmp-scratch-addr* #x80700300  ; BARE default; riscv-set-linux-mode moves it
  "Twelve words.  LONGJMP copies the jmpbuf here BEFORE the pop overwrites it --
   the pop restores the OUTER frame into the jmpbuf, and longjmp still needs the
   INNER one it is jumping to.  #x300 because #x250..#x3FF is the one free span
   in the fixed block below the handler stack.")

;;; ------------------------------------------------------------------
;;; THE HANDLER-FRAME STACK HAS NO SILENT CEILING (RISC-V)
;;; ------------------------------------------------------------------
;;;
;;; The RISC-V twin of translate-x64's and translate-aarch64's sections of the
;;; same name.  Every CATCH / UNWIND-PROTECT / HANDLER-CASE keeps one 96-byte
;;; frame (the jmpbuf it shadows: sp, fp, resume ip, V4..V11) while its body
;;; runs.  The frames used to be a fixed array with a BALANCED CAP: a push past
;;; it stored nothing and bumped a "capped" count, the SETJMP site skipped
;;; arming, the matching pop absorbed -- so a longjmp from below the cap went
;;; straight to the deepest STORED frame and every cleanup past the cap was
;;; silently skipped (r36: 255 of 301 cleanups ran, both widths, hosted).
;;;
;;; HOSTED (Linux, both widths): frames 0..255 stay where they were (heap
;;; +#x20000..+#x25FFF; the fast path is the old code plus one compare).
;;; Frame 256 and up go to an EXTENSION the push's out-of-line slow path
;;; reserves on first use -- mmap(MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE),
;;; 222 on both widths (mmap2 on RV32, offset 0), RV-HSTACK-EXT-FRAMES frames,
;;; address space only -- its address in the word at heap +#x26000.  Heap
;;; +#x26008 is a TEST-ONLY lower limit on extension frames (0 = none).  Both
;;; words sit in the gap between the frame area's end (#x26000) and the
;;; allocator's start (#x28000), which nothing else in mvm/, boot/, net/ or
;;; lib/ names; the heap is a fresh MAP_ANONYMOUS mapping (boot-linux-riscv*,
;;; MAP_FIXED, no image restore on this port), so both start at 0.  The
;;; image is single-threaded (no hosted-actors layer on RISC-V), so one
;;; process-global extension is the whole story.
;;;
;;; A push that cannot be stored -- past the extension, past the test limit,
;;; or the reservation refused -- is LOUD: it records #x0F0F in the
;;; pending-fault word (#x10000CB0 hosted, where %TAKE-PENDING-FAULT reads it)
;;; and longjmps to the frame that is armed now, exactly as TRAP #x0511 does.
;;; That frame is the one enclosing the form whose push failed; it receives a
;;; HANDLER-STACK-EXHAUSTED.  The failed frame was never stored, so the stack
;;; stays balanced and every enclosing cleanup runs.  Nothing armed: a message
;;; on fd 2 and exit_group(70) hosted, EBREAK with a7 = #x0F0F bare -- never a
;;; branch through a zero jmpbuf.
;;;
;;; BARE METAL has no mmap and no consumer for the pending-fault word: the
;;; push past frame 21 is the same loud overflow, recording #x0F0F at
;;; #x80700CB0 (the bare block's twin of #x10000CB0; #x10000CB0 itself is
;;; next to the UART's MMIO window on virt) and longjmping to the armed frame.
;;;
;;; GC.  A frame holds V4..V11, which are heap pointers, so frames ARE roots.
;;; The fixed area is covered by the collector's whole-low-block scan; the
;;; extension is not, so RV-EMIT-GC-COLLECTOR scans its LIVE frames
;;; [ext, ext + (depth - 256) * 96) explicitly.
;;;
;;; The push and pop stay inline at every site with their fast path; the slow
;;; paths are emitted ONCE per translation, after the code (RV-EMIT-HSTACK-
;;; STUBS), and reached through a fixed-size AUIPC+JALR with t0 as the link.

(defconstant +rv-threads-hstack-max-depth+ 42
  "Frames in a thread's window: 42 x 96 bytes from #x10010008, in the block's last 4 KB.")
(defconstant +rv-threads-pending-fault-addr+ #x10005610
  "The thread's fault record (code, address, pc), translate-aarch64's place for it.")
(defconstant +rv-hstack-ext-addr+ #x10026000
  "Hosted: ABSOLUTE address of the extension (frames 256 and up), 0 until the
   first push past 256 reserves it.")
(defconstant +rv-hstack-ext-limit-addr+ #x10026008
  "Hosted: 0, or a TEST-ONLY lower limit on extension frames (a push of
   extension frame >= limit overflows).")
(defun rv-hstack-ext-addr ()
  "The word holding the extension's address: with threads, in the window."
  (if *rv-tls-window* #x10005600 +rv-hstack-ext-addr+))
(defun rv-hstack-ext-limit-addr ()
  (if *rv-tls-window* #x10005608 +rv-hstack-ext-limit-addr+))
(defun rv-hstack-ext-frames ()
  "Frames in the extension: 1M (96 MB of address space) on RV64, 256K (24 MB)
   on RV32 -- either way far past what a default 8 MB native stack can nest."
  (if *riscv-64-bit* #x100000 #x40000))
(defconstant +rv-hstack-overflow-code+ #x0F0F
  "Recorded in the pending-fault word by an overflowing push;
   %TAKE-PENDING-FAULT turns it into HANDLER-STACK-EXHAUSTED.")
(defparameter *rv-pending-fault-addr* #x80700CB0  ; BARE default; riscv-set-linux-mode moves it
  "Where an overflowing push records #x0F0F: the shared #x10000CB0 hosted (the
   signal stub's word too); bare, the same offset in the DRAM block, past the
   21 bare frames (which end at #x80700BE8).")

(defparameter *rv-hstack-push-slow-offset* nil
  "Native offset of the push's out-of-line slow path while translating; :MEASURE
   in pass 1, NIL outside a translation.")
(defparameter *rv-hstack-pop-slow-offset* nil
  "Native offset of the pop's out-of-line slow path (hosted only), as above.")

;;; The hosted convention slots must lie OUTSIDE the handler stack: a frame
;;; push writes over them silently, and they write over a live frame.
(assert (let ((stack-lo #x10000400)
              (stack-hi #x10000408)
              (g *rv-hosted-globals-base*))
          (or (>= g stack-hi) (<= (+ g 16) stack-lo)))
        () "riscv: hosted globals #x~X overlap the handler stack" *rv-hosted-globals-base*)

(defun rv-emit-stub-call (buf target &optional (link +rv-t0+))
  "Call an out-of-line routine at native offset TARGET with LINK as the link
   register: AUIPC+JALR, 8 bytes at any distance, so pass 1 (TARGET
   :MEASURE) measures what pass 2 emits."
  (let* ((off (cond ((integerp target) (- target (rv-current-offset buf)))
                    ((eq target :measure) 0)
                    (t (error "riscv: an out-of-line routine is called outside ~
                               TRANSLATE-MVM-TO-RISCV, which emits it"))))
         (lo12 (logand off #xFFF))
         (lo12-sext (if (>= lo12 #x800) (- lo12 #x1000) lo12))
         (hi20 (logand (ash (- off lo12-sext) -12) #xFFFFF)))
    (rv-emit-auipc buf link hi20)
    (rv-emit-jalr buf link link (logand lo12-sext #xFFF))))

;;; Native offsets of translate-riscv-threads.lisp's routines while translating, as the handler
;;; stack's slow paths' above and the collector's below; NIL without threads.
(defparameter *rv-guard-offset* nil)
(defparameter *rv-clamp-offset* nil)
(defparameter *rv-safepoint-offset* nil)
(defparameter *rv-safe-enter-offset* nil)
(defparameter *rv-safe-leave-offset* nil)

(defun rv-emit-store-guard (buf value target)
  "VALUE is about to be stored in the heap object TARGET (tagged).  On a worker, call the
   shared-store guard, which traps when that leaves a pointer into this thread's own region in
   an object outside it.  Clobbers ra, a4..a7 and t3..t6."
  (when *rv-tls-window*
    (rv-emit-beq buf +rv-tp+ +rv-x0+ 20)
    (rv-emit-mv buf +rv-a4+ value)
    (rv-emit-mv buf +rv-a5+ target)
    (rv-emit-stub-call buf *rv-guard-offset* +rv-ra+)))

;; Written with the plain emitters, not translate-riscv-threads.lisp's assembler, which the
;; image does not carry: code compiled at run time may spawn too (test/clone-tls.lisp).
(defun rv-emit-clone (buf)
  "#x0540 %SPAWN-THREAD (translate-aarch64's arm): a0 = the entry address, a1 = the new stack's
   top, a2 = the tid word, all tagged.  The parent gets the tid or -errno, tagged; the child
   takes the window its spawner left at #x10005020 (its parent's if that is 0), runs the entry
   and exits -- the thread, not the process."
  (let ((saved (list +rv-a1+ +rv-a2+ +rv-a3+ +rv-a4+ +rv-a7+)) (to-child nil) (to-done nil))
    (rv-emit-addi buf +rv-sp+ +rv-sp+ -48)
    (let ((off 0)) (dolist (r saved) (rv-emit-sd buf r +rv-sp+ off) (setq off (+ off 8))))
    (rv-emit-srai buf +rv-t0+ +rv-a0+ 1)
    (rv-emit-srai buf +rv-a1+ +rv-a1+ 1)
    (rv-emit-srai buf +rv-a2+ +rv-a2+ 1)          ; parent_tid
    (rv-emit-mv buf +rv-a4+ +rv-a2+)              ; child_tid
    (rv-emit-mv buf +rv-a3+ +rv-x0+)              ; tls: none, the child sets tp itself
    ;; VM|FS|FILES|SIGHAND|THREAD|SYSVSEM|PARENT_SETTID|CHILD_CLEARTID
    (rv-emit-li buf +rv-a0+ #x350F00)
    (rv-emit-addi buf +rv-a7+ +rv-x0+ 220)
    (rv-emit-ecall buf)
    (setq to-child (rv-current-offset buf))
    (rv-emit-beq buf +rv-a0+ +rv-x0+ 0)
    (rv-emit-slli buf +rv-a0+ +rv-a0+ 1)
    (let ((off 0)) (dolist (r saved) (rv-emit-ld buf r +rv-sp+ off) (setq off (+ off 8))))
    (rv-emit-addi buf +rv-sp+ +rv-sp+ 48)
    (setq to-done (rv-current-offset buf))
    (rv-emit-jal buf +rv-x0+ 0)
    (rv-patch-branch-here buf to-child)
    (rv-emit-mv buf +rv-fp+ +rv-x0+)
    (rv-emit-mv buf +rv-ra+ +rv-x0+)
    (rv-emit-li buf +rv-t1+ #x10005020)
    (rv-emit-ld buf +rv-t1+ +rv-t1+ 0)            ; the one word every thread reads at delta 0
    (let ((on-parents (rv-current-offset buf)))
      (rv-emit-beq buf +rv-t1+ +rv-x0+ 0)
      (rv-emit-mv buf +rv-tp+ +rv-t1+)
      (rv-patch-branch-here buf on-parents))
    (rv-emit-jalr buf +rv-ra+ +rv-t0+ 0)
    (rv-emit-mv buf +rv-a0+ +rv-x0+)
    (rv-emit-addi buf +rv-a7+ +rv-x0+ 93)         ; exit: this thread
    (rv-emit-ecall buf)
    (rv-emit-ebreak buf)
    (rv-patch-jal-here buf to-done)))

(defun rv-emit-percpu-base (buf rd)
  "RD = this thread's per-CPU block (threads only)."
  (rv-emit-lui buf rd #x10010)
  (rv-emit-add buf rd rd +rv-tp+)
  (rv-emit-ld buf rd rd -24))                              ; #x1000FFE8

(defun rv-emit-bare-ctx (buf opcode)
  "SAVE-CTX / RESTORE-CTX without threads: the callee-saved registers on the stack."
  (let ((regs (list +rv-s10+ +rv-s9+ +rv-s8+ +rv-s7+ +rv-s6+ +rv-s5+ +rv-s4+ +rv-s3+ +rv-s2+
                    +rv-s1+ +rv-s0+ +rv-ra+)))
    (cond
      ((= opcode +op-save-ctx+)
       (rv-emit-addi buf +rv-sp+ +rv-sp+ -96)
       (loop for r in (reverse regs) for o from 88 by 8
             do (rv-emit-store-word buf r +rv-sp+ (- 176 o))))
      (t
       (loop for r in (reverse regs) for o from 88 by 8
             do (rv-emit-load-word buf r +rv-sp+ (- 176 o)))
       (rv-emit-addi buf +rv-sp+ +rv-sp+ 96)))))

(defun rv-emit-hosted-ctx (buf opcode vd)
  "SAVE-CTX / RESTORE-CTX with threads: translate-x64's contract, which net/actors.lisp and the
   hosted actor layer are written against.  VD holds the save area's address: +0 SP, +8 FP,
   +#x10 the closure environment, +#x18 V4, +#x28 the continuation.  SAVE returns 0 and, when
   resumed, tagged 1; V5.. are in the enclosing function's frame.  The allocation registers are
   the thread's and do not move.  RESTORE releases the hosted scheduler lock once it is off the
   old stack."
  (let ((pa (rv-vreg-or-load buf vd +rv-t0+)))
    (cond
      ((= opcode +op-save-ctx+)
       (rv-emit-sd buf +rv-sp+ pa 0)
       (rv-emit-sd buf +rv-fp+ pa 8)
       (rv-emit-load-abs buf +rv-t2+ (rv-cenv-addr))
       (rv-emit-sd buf +rv-t2+ pa #x10)
       (rv-emit-sd buf +rv-s11+ pa #x18)
       (rv-emit-auipc buf +rv-t2+ 0)
       (rv-emit-addi buf +rv-t2+ +rv-t2+ 20)              ; the resume entry
       (rv-emit-sd buf +rv-t2+ pa #x28)
       (rv-emit-mv buf +rv-t2+ +rv-x0+)
       (rv-emit-j buf 8)
       (rv-emit-addi buf +rv-t2+ +rv-x0+ 2)
       (rv-store-vreg buf vd +rv-t2+))
      (t
       (rv-emit-mv buf +rv-t0+ pa)
       (rv-emit-ld buf +rv-t2+ +rv-t0+ #x10)
       (rv-emit-store-abs buf +rv-t2+ (rv-cenv-addr))
       (rv-emit-ld buf +rv-t2+ +rv-t0+ #x28)
       (rv-emit-ld buf +rv-s11+ +rv-t0+ #x18)
       (rv-emit-ld buf +rv-fp+ +rv-t0+ 8)
       (rv-emit-ld buf +rv-sp+ +rv-t0+ 0)
       (rv-emit-fence buf #xF #xF)
       (rv-emit-lui buf +rv-t1+ #x10001)
       (rv-emit-sd buf +rv-x0+ +rv-t1+ -64)                ; #x10000FC0
       (rv-emit-fence buf #xF #xF)
       (rv-emit-jalr buf +rv-x0+ +rv-t2+ 0)))))

(defun rv-emit-frame-addr (buf base index)
  "BASE += INDEX*96, built as 64+32 through t4 so nothing here is multi-word."
  (rv-emit-slli buf +rv-t4+ index 6)
  (rv-emit-add buf base base +rv-t4+)
  (rv-emit-slli buf +rv-t4+ index 5)
  (rv-emit-add buf base base +rv-t4+))

(defun rv-emit-handler-push (buf)
  "Stack the CURRENT jmpbuf so a nested handler-case does not overwrite it.
   Clobbers t0..t6.  Always stores the frame, or does not return (the loud
   overflow longjmps to the armed frame).

   NESTING IS NOT DEFERRABLE.  SEQUENTIAL handler-cases work with a single-level
   implementation -- and that is exactly what init-all-globals does, one per init
   thunk -- so an implementation without this passes the early milestones and
   fails later, the worst available failure shape.

   Branch distances are BACK-PATCHED from measured positions, never counted."
  (rv-emit-window-addr buf +rv-t1+ *rv-hstack-depth-addr*)
  (rv-emit-load-word buf +rv-t2+ +rv-t1+ 0)              ; t2 = depth
  (rv-emit-addi buf +rv-t4+ +rv-x0+ *rv-hstack-max-depth*)
  ;; Both addresses are materialised BEFORE the branch; the slow path takes
  ;; t1 (depth address), t2 (depth) and t6 (jmpbuf) from here.
  (rv-emit-window-addr buf +rv-t5+ *rv-hstack-base-addr*)
  (rv-emit-window-addr buf +rv-t6+ *rv-jmpbuf-addr*)
  (let ((to-slow (rv-current-offset buf)))
    ;; SIGNED, as before: a real depth is never negative.
    (rv-emit-bge buf +rv-t2+ +rv-t4+ 0)                  ; patched below
    (rv-emit-frame-addr buf +rv-t5+ +rv-t2+)
    (dotimes (i +rv-jmpbuf-words+)
      (rv-emit-load-word buf +rv-t0+ +rv-t6+ (* 8 i))
      (rv-emit-store-word buf +rv-t0+ +rv-t5+ (* 8 i)))
    (rv-emit-addi buf +rv-t2+ +rv-t2+ 1)
    (rv-emit-store-word buf +rv-t2+ +rv-t1+ 0)
    (let ((to-done (rv-current-offset buf)))
      (rv-emit-jal buf +rv-x0+ 0)                        ; patched below
      (rv-patch-branch-here buf to-slow)
      (rv-emit-stub-call buf *rv-hstack-push-slow-offset*)
      (rv-patch-jal-here buf to-done))))

(defun rv-emit-handler-pop (buf)
  "Restore the top stacked frame into the jmpbuf, or ZERO the jmpbuf when the
   stack is empty.  Clobbers t0..t6 only (V0 carries a handler-case's result
   here).  Hosted, a frame past the fixed area is restored by the out-of-line
   slow path, from the extension."
  (rv-emit-window-addr buf +rv-t1+ *rv-hstack-depth-addr*)
  (rv-emit-load-word buf +rv-t2+ +rv-t1+ 0)
  (rv-emit-window-addr buf +rv-t5+ *rv-hstack-base-addr*)
  (rv-emit-window-addr buf +rv-t6+ *rv-jmpbuf-addr*)
  (let ((to-empty (rv-current-offset buf))
        (to-slow nil)
        (dones nil))
    (rv-emit-beq buf +rv-t2+ +rv-x0+ 0)                  ; patched
    (rv-emit-addi buf +rv-t2+ +rv-t2+ -1)
    (rv-emit-store-word buf +rv-t2+ +rv-t1+ 0)
    (when *riscv-linux-mode*
      (rv-emit-addi buf +rv-t4+ +rv-x0+ *rv-hstack-max-depth*)
      (setq to-slow (rv-current-offset buf))
      (rv-emit-bge buf +rv-t2+ +rv-t4+ 0))               ; patched
    (rv-emit-frame-addr buf +rv-t5+ +rv-t2+)
    (dotimes (i +rv-jmpbuf-words+)
      (rv-emit-load-word buf +rv-t0+ +rv-t5+ (* 8 i))
      (rv-emit-store-word buf +rv-t0+ +rv-t6+ (* 8 i)))
    (push (rv-current-offset buf) dones)
    (rv-emit-jal buf +rv-x0+ 0)                          ; patched
    (when to-slow
      (rv-patch-branch-here buf to-slow)
      (rv-emit-stub-call buf *rv-hstack-pop-slow-offset*)
      (push (rv-current-offset buf) dones)
      (rv-emit-jal buf +rv-x0+ 0))                       ; patched
    (rv-patch-branch-here buf to-empty)
    ;; Empty.  ZERO THE WHOLE JMPBUF, not just word 0.  Word 0 = 0 is the "no
    ;; handler armed" sentinel LONGJMP tests, but leaving the other eleven
    ;; words holding a dead frame's callee-saved registers would leave stale
    ;; values for the next restore to load.
    (dotimes (i +rv-jmpbuf-words+)
      (rv-emit-store-word buf +rv-x0+ +rv-t6+ (* 8 i)))
    (dolist (d dones) (rv-patch-jal-here buf d))))

(defun rv-emit-hstack-pop-slow (buf)
  "Hosted pop slow path.  Entered with t2 = the new depth (>= the fixed area's
   frames, already stored), t6 = the jmpbuf, t0 = return address.
   jmpbuf := extension frame (t2 - 256).  Clobbers t3..t5."
  (rv-emit-window-addr buf +rv-t4+ (rv-hstack-ext-addr))
  (rv-emit-load-word buf +rv-t5+ +rv-t4+ 0)
  (rv-emit-addi buf +rv-t3+ +rv-t2+ (- *rv-hstack-max-depth*))
  (rv-emit-frame-addr buf +rv-t5+ +rv-t3+)
  (dotimes (i +rv-jmpbuf-words+)
    (rv-emit-load-word buf +rv-t4+ +rv-t5+ (* 8 i))
    (rv-emit-store-word buf +rv-t4+ +rv-t6+ (* 8 i)))
  (rv-emit-jalr buf +rv-x0+ +rv-t0+ 0))

(defun rv-emit-write-stderr (buf text)
  "Hosted: write TEXT to fd 2.  The bytes follow a JAL that skips them; a1
   points at them through AUIPC.  Clobbers a0-a2, a7."
  (let* ((bytes (map 'list #'char-code text))
         (padded (append bytes (make-list (mod (- (length bytes)) 4) :initial-element 0))))
    (rv-emit-auipc buf +rv-a1+ 0)
    (rv-emit-addi buf +rv-a1+ +rv-a1+ 12)
    (let ((over (rv-current-offset buf)))
      (rv-emit-jal buf +rv-x0+ 0)
      (loop for (b0 b1 b2 b3) on padded by #'cddddr
            do (rv-emit-u32 buf (logior b0 (ash b1 8) (ash b2 16) (ash b3 24))))
      (rv-patch-jal-here buf over))
    (rv-emit-addi buf +rv-a0+ +rv-x0+ 2)
    (rv-emit-li buf +rv-a2+ (length bytes))
    (rv-emit-addi buf +rv-a7+ +rv-x0+ 64)                 ; write
    (rv-emit-ecall buf)))

(defun rv-emit-fatal (buf text status)
  "Hosted: TEXT on stderr, then exit_group(STATUS).  Never returns."
  (rv-emit-write-stderr buf text)
  (rv-emit-li buf +rv-a0+ status)
  (rv-emit-addi buf +rv-a7+ +rv-x0+ 94)                   ; exit_group
  (rv-emit-ecall buf))

;;; A HARDWARE FAULT WITH NO HANDLER ARMED SAYS WHAT IT WAS (translate-x64's
;;; story).  It was exit_group(139) and not a word.  The signal is in the
;;; pending-fault word the stub just wrote; one line names it, exit 70 as on
;;; x86-64 and AArch64.  (No address or PC: this port's fault record is the
;;; one word.)
(defun rv-emit-uncaught-fault-report (buf)
  (progn
    (rv-emit-li buf +rv-t3+ *rv-pending-fault-addr*)
    (rv-emit-lw buf +rv-t3+ +rv-t3+ 0)
    (dolist (k '((11 . "memory fault (SIGSEGV)") (7 . "bus error (SIGBUS)")
                 (8 . "arithmetic fault (SIGFPE)") (4 . "illegal instruction (SIGILL)")))
      (rv-emit-li buf +rv-t4+ (car k))
      (let ((next (rv-current-offset buf)))
        (rv-emit-bne buf +rv-t3+ +rv-t4+ 0)
        (rv-emit-fatal buf (format nil "~%modus: ~A with no handler armed; stopping.~%" (cdr k)) 70)
        (rv-patch-branch-here buf next)))
    (rv-emit-fatal buf (format nil "~%modus: hardware fault with no handler armed; stopping.~%") 70)))

(defun rv-emit-hstack-overflow (buf)
  "The loud end of a push that cannot store its frame.  Record #x0F0F for
   %TAKE-PENDING-FAULT -- the channel a hardware fault uses, since this code
   cannot allocate a condition -- and LONGJMP to the armed frame exactly as
   TRAP #x0511 does (copy aside, pop, restore, jump with V0 = T)."
  (rv-emit-window-addr buf +rv-t3+ *rv-pending-fault-addr*)
  (rv-emit-li buf +rv-t4+ +rv-hstack-overflow-code+)
  (if *rv-tls-window*
      (rv-emit-sd buf +rv-t4+ +rv-t3+ 0)
      (rv-emit-sw buf +rv-t4+ +rv-t3+ 0))
  (rv-emit-longjmp-to-armed
   buf (lambda ()
         (if *riscv-linux-mode*
             (rv-emit-fatal buf (format nil "modus: handler-frame stack exhausted ~
                                            with no handler armed~%")
                            70)
             (progn
               (rv-emit-li buf +rv-a7+ +rv-hstack-overflow-code+)
               (rv-emit-ebreak buf))))))

(defun rv-emit-hstack-push-slow (buf)
  "Push slow path: the frame does not fit the fixed area.  Entered with t1 =
   the depth word's address, t2 = depth (>= the fixed area's frames), t6 = the
   jmpbuf, t0 = return address.  Hosted: store it in the extension (reserving
   that on first use), depth += 1, return; clobbers t2..t5.  Otherwise, or past
   the extension / test limit / a refused reservation: the loud overflow,
   which does not return."
  (if (not *riscv-linux-mode*)
      (rv-emit-hstack-overflow buf)
      (let ((overflows nil) (have nil))
        (rv-emit-addi buf +rv-t3+ +rv-t2+ (- *rv-hstack-max-depth*)) ; index
        (rv-emit-window-addr buf +rv-t4+ (rv-hstack-ext-limit-addr))
        (rv-emit-load-word buf +rv-t4+ +rv-t4+ 0)
        (let ((no-limit (rv-current-offset buf)))
          (rv-emit-beq buf +rv-t4+ +rv-x0+ 0)
          (push (rv-current-offset buf) overflows)
          (rv-emit-bgeu buf +rv-t3+ +rv-t4+ 0)
          (rv-patch-branch-here buf no-limit))
        (rv-emit-li buf +rv-t4+ (rv-hstack-ext-frames))
        (push (rv-current-offset buf) overflows)
        (rv-emit-bgeu buf +rv-t3+ +rv-t4+ 0)
        (rv-emit-window-addr buf +rv-t4+ (rv-hstack-ext-addr))
        (rv-emit-load-word buf +rv-t5+ +rv-t4+ 0)
        (setq have (rv-current-offset buf))
        (rv-emit-bne buf +rv-t5+ +rv-x0+ 0)
        ;; First use: mmap(0, frames*96, PROT_READ|PROT_WRITE,
        ;; MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0).  The kernel
        ;; changes only a0; the argument registers are the caller's live
        ;; values (V0..V3 and more), so a0..a5 and a7 are saved around it.
        ;; t0..t6 survive the ECALL.
        (rv-emit-addi buf +rv-sp+ +rv-sp+ -64)
        (loop for r in (list +rv-a0+ +rv-a1+ +rv-a2+ +rv-a3+ +rv-a4+ +rv-a5+ +rv-a7+)
              for k from 0
              do (rv-emit-store-word buf r +rv-sp+ (* 8 k)))
        (rv-emit-addi buf +rv-a0+ +rv-x0+ 0)
        (rv-emit-li buf +rv-a1+ (* +rv-jmpbuf-size+ (rv-hstack-ext-frames)))
        (rv-emit-addi buf +rv-a2+ +rv-x0+ 3)
        (rv-emit-li buf +rv-a3+ #x4022)
        (rv-emit-addi buf +rv-a4+ +rv-x0+ -1)
        (rv-emit-addi buf +rv-a5+ +rv-x0+ 0)
        (rv-emit-addi buf +rv-a7+ +rv-x0+ 222)               ; mmap / mmap2
        (rv-emit-ecall buf)
        (rv-emit-mv buf +rv-t5+ +rv-a0+)
        (loop for r in (list +rv-a0+ +rv-a1+ +rv-a2+ +rv-a3+ +rv-a4+ +rv-a5+ +rv-a7+)
              for k from 0
              do (rv-emit-load-word buf r +rv-sp+ (* 8 k)))
        (rv-emit-addi buf +rv-sp+ +rv-sp+ 64)
        (rv-emit-li buf +rv-t4+ -4096)
        (push (rv-current-offset buf) overflows)
        (rv-emit-bgeu buf +rv-t5+ +rv-t4+ 0)                 ; -errno: refused
        (rv-emit-window-addr buf +rv-t4+ (rv-hstack-ext-addr))
        (rv-emit-store-word buf +rv-t5+ +rv-t4+ 0)
        (rv-patch-branch-here buf have)
        ;; frame := ext + index*96
        (rv-emit-frame-addr buf +rv-t5+ +rv-t3+)
        (dotimes (i +rv-jmpbuf-words+)
          (rv-emit-load-word buf +rv-t4+ +rv-t6+ (* 8 i))
          (rv-emit-store-word buf +rv-t4+ +rv-t5+ (* 8 i)))
        (rv-emit-addi buf +rv-t2+ +rv-t2+ 1)
        (rv-emit-store-word buf +rv-t2+ +rv-t1+ 0)
        (rv-emit-jalr buf +rv-x0+ +rv-t0+ 0)
        (dolist (o overflows) (rv-patch-branch-here buf o))
        (rv-emit-hstack-overflow buf))))

(defun rv-emit-hstack-stubs (buf function-table)
  "Emit the handler stack's out-of-line slow paths at BUF's current offset:
   the pop's (hosted only) first, then the push's; then the shared routines.
   Returns the offsets of the push, the pop and (a vector) the routines.  Fixed
   size: every call in it is AUIPC+JALR."
  (let ((pop (and *riscv-linux-mode* (rv-current-offset buf))))
    (when pop (rv-emit-hstack-pop-slow buf))
    (let ((push (rv-current-offset buf)))
      (rv-emit-hstack-push-slow buf)
      (values push pop (rv-emit-shared-routines buf function-table)))))

(defun rv-float-load-bits (buf ptr acc tmp)
  "Reassemble the four tagged 16-bit chunks of the double whose TAGGED pointer is
   in PTR into the 64-bit IEEE pattern in ACC.  TMP is clobbered.

   Each `slli 48 / srli N' pair both MASKS the chunk to 16 bits and positions it,
   so a slot carrying junk above bit 15 cannot corrupt its neighbour — the same
   reason translate-x64's version shifts rather than ands."
  (let ((ws (rv-word-size)))
    ;; slot 0 -> bits 63..48
    (rv-emit-load-word buf acc ptr (- ws (rv-object-tag)))
    (rv-emit-srai buf acc acc 1)
    (rv-emit-slli buf acc acc 48)
    ;; slots 1..3 -> bits 47..32, 31..16, 15..0
    (loop for k from 1 to 3
          do (rv-emit-load-word buf tmp ptr (- (* (1+ k) ws) (rv-object-tag)))
             (rv-emit-srai buf tmp tmp 1)
             (rv-emit-slli buf tmp tmp 48)
             (rv-emit-srli buf tmp tmp (* 16 k))
             (rv-emit-or buf acc acc tmp))))

(defun rv-float-box (buf bits tmp out &optional (subtag #x60))
  "Allocate a fresh double object holding the 64 IEEE bits in BITS, leaving its
   TAGGED pointer in OUT.  TMP is clobbered; BITS is preserved.

   Header is (count=4)<<8 | subtag #x60, then the four tagged 16-bit chunks.  The
   allocation is FIVE words (header + 4 slots) rounded up to the granule, so the
   bump pointer stays aligned and (rv-object-tag) remains exact."
  (let* ((ws (rv-word-size))
         (g (rv-granule))
         (bytes (logand (+ (* 5 ws) (1- g)) (lognot (1- g)))))
    (rv-emit-alloc-mark buf :start bytes)
    (rv-emit-li buf tmp (logior subtag (ash 4 8)))   ; #x60 double, #x64 single
    (rv-emit-store-word buf tmp +rv-s8+ 0)
    ;; chunk k = bits (63-16k)..(48-16k), stored TAGGED.
    (loop for k from 0 to 3
          do (rv-emit-srli buf tmp bits (- 48 (* 16 k)))
             (rv-emit-slli buf tmp tmp 48)         ; mask to 16 bits
             (rv-emit-srli buf tmp tmp 48)
             (rv-emit-slli buf tmp tmp 1)          ; tag as a fixnum
             (rv-emit-store-word buf tmp +rv-s8+ (* (1+ k) ws)))
    (rv-emit-addi buf out +rv-s8+ (rv-object-tag)) ; object tag
    (rv-emit-addi buf +rv-s8+ +rv-s8+ bytes)))

(defun rv32-float-unbox (buf ptr fd tmp)
  "RV32: load the double whose TAGGED pointer is in PTR into FP register FD.

   RV32D HAS NO FMV.D.X -- there is no 64-bit integer register to move from --
   so the value goes through memory, the standard RV32D route.  And since a
   boxed double is already four tagged 16-bit chunks, the chunks are written
   straight into a 16-byte stack scratch with SH (which keeps the low 16 bits,
   so it also masks) and loaded with one FLD: no 64-bit integer arithmetic,
   which RV32 cannot do in a register anyway.  Little-endian, so chunk k -- bits
   (63-16k)..(48-16k) -- lives at byte offset 6-2k.  The scratch is allocated by
   moving sp, not taken from below it: on hosted Linux a signal frame may be
   written below sp at any instruction.  TMP must not be PTR."
  (let ((ws (rv-word-size)))
    (rv-emit-addi buf +rv-sp+ +rv-sp+ -16)
    (loop for k from 0 to 3
          do (rv-emit-load-word buf tmp ptr (- (* (1+ k) ws) (rv-object-tag)))
             (rv-emit-srai buf tmp tmp 1)                ; untag the chunk
             (rv-emit-sh buf tmp +rv-sp+ (- 6 (* 2 k))))
    (rv-emit-fld buf fd +rv-sp+ 0)
    (rv-emit-addi buf +rv-sp+ +rv-sp+ 16)))

(defun rv32-float-box (buf fs tmp out &optional (subtag #x60))
  "RV32: box the double in FP register FS as a fresh four-chunk object, leaving
   its TAGGED pointer in OUT.  The inverse of rv32-float-unbox: FSD to a stack
   scratch, then LHU each 16-bit chunk back out, tag it, and store it in its
   slot.  Same layout and granule rounding as rv-float-box."
  (let* ((ws (rv-word-size))
         (g (rv-granule))
         (bytes (logand (+ (* 5 ws) (1- g)) (lognot (1- g)))))
    (rv-emit-alloc-mark buf :start bytes)         ; before the raw bits are on the stack, a root
    (rv-emit-addi buf +rv-sp+ +rv-sp+ -16)
    (rv-emit-fsd buf fs +rv-sp+ 0)
    (rv-emit-li buf tmp (logior subtag (ash 4 8)))   ; #x60 double, #x64 single
    (rv-emit-store-word buf tmp +rv-s8+ 0)
    (loop for k from 0 to 3
          do (rv-emit-lhu buf tmp +rv-sp+ (- 6 (* 2 k)))
             (rv-emit-slli buf tmp tmp 1)                ; tag as a fixnum
             (rv-emit-store-word buf tmp +rv-s8+ (* (1+ k) ws)))
    (rv-emit-addi buf +rv-sp+ +rv-sp+ 16)
    (rv-emit-addi buf out +rv-s8+ (rv-object-tag))
    (rv-emit-addi buf +rv-s8+ +rv-s8+ bytes)))

(defun rv-emit-prologue (buf frame-size)
  "Emit a RISC-V function prologue.
   FRAME-SIZE is the number of bytes needed for locals/spills.
   Saves ra, fp, and callee-saved registers used by MVM.

   A frame whose total reaches past the signed 12-bit immediate (a sized frame
   of more than ~240 slots) cannot be carved with one ADDI or saved with
   sp-relative offsets from its far end.  It saves the 112-byte area first,
   sets fp, then lowers sp through t6.  Same layout either way: fp = the
   caller's sp, registers at fp-8.., slot N at fp+frame-slot-base-N*word."
  (let ((total-frame (+ frame-size 112)))  ; 14 callee-saved regs * 8 = 112
    (when (> total-frame 2048) (setq total-frame 112))
    ;; Allocate stack frame
    (rv-emit-addi buf +rv-sp+ +rv-sp+ (- total-frame))
    ;; Save return address and frame pointer
    (rv-emit-store-word buf +rv-ra+ +rv-sp+ (- total-frame 8))
    (rv-emit-store-word buf +rv-fp+ +rv-sp+ (- total-frame 16))
    ;; Save callee-saved registers (s1-s11 used by MVM)
    (rv-emit-store-word buf +rv-s1+  +rv-sp+ (- total-frame 24))
    (rv-emit-store-word buf +rv-s2+  +rv-sp+ (- total-frame 32))
    (rv-emit-store-word buf +rv-s3+  +rv-sp+ (- total-frame 40))
    (rv-emit-store-word buf +rv-s4+  +rv-sp+ (- total-frame 48))
    (rv-emit-store-word buf +rv-s5+  +rv-sp+ (- total-frame 56))
    (rv-emit-store-word buf +rv-s6+  +rv-sp+ (- total-frame 64))
    (rv-emit-store-word buf +rv-s7+  +rv-sp+ (- total-frame 72))
    ;; s8 (VA), s9 (VL) and s10 (VN) ARE DELIBERATELY NOT SAVED.  Their three
    ;; slots at total-frame-80/-88/-96 stay unused; see rv-emit-epilogue.
    (rv-emit-store-word buf +rv-s11+ +rv-sp+ (- total-frame 104))
    ;; Set up frame pointer
    (rv-emit-addi buf +rv-fp+ +rv-sp+ total-frame)
    (when (> (+ frame-size 112) 2048)
      (rv-emit-li buf +rv-t6+ frame-size)
      (rv-emit-sub buf +rv-sp+ +rv-sp+ +rv-t6+))))

(defun rv-emit-epilogue (buf frame-size)
  "Emit a RISC-V function epilogue. Restores callee-saved registers and returns.
   It first points sp at the 112-byte save area, which sits at fp-112 (see
   rv-emit-prologue).  FROM FP, NEVER FROM SP: a RETURN-FROM among a call's
   arguments, (list b (return-from f 0)), leaves with those already evaluated
   still pushed, and restoring sp-relative then returned through them."
  (declare (ignore frame-size))
  (let ((total-frame 112))
    (rv-emit-addi buf +rv-sp+ +rv-fp+ -112)
    ;; Restore callee-saved registers
    (rv-emit-load-word buf +rv-ra+  +rv-sp+ (- total-frame 8))
    (rv-emit-load-word buf +rv-fp+  +rv-sp+ (- total-frame 16))
    (rv-emit-load-word buf +rv-s1+  +rv-sp+ (- total-frame 24))
    (rv-emit-load-word buf +rv-s2+  +rv-sp+ (- total-frame 32))
    (rv-emit-load-word buf +rv-s3+  +rv-sp+ (- total-frame 40))
    (rv-emit-load-word buf +rv-s4+  +rv-sp+ (- total-frame 48))
    (rv-emit-load-word buf +rv-s5+  +rv-sp+ (- total-frame 56))
    (rv-emit-load-word buf +rv-s6+  +rv-sp+ (- total-frame 64))
    (rv-emit-load-word buf +rv-s7+  +rv-sp+ (- total-frame 72))
    ;; VA, VL AND VN ARE GLOBAL STATE AND MUST NOT BE RESTORED.
    ;;
    ;; s8 is VA, THE ALLOCATION POINTER.  Restoring it on return rolls the heap
    ;; pointer back over everything the callee allocated, so the caller's next
    ;; CONS is handed memory that is already live.  translate-x64's
    ;; emit-function-prologue states the rule -- "In kernel mode, R12 (alloc
    ;; ptr), R14 (alloc limit), R15 (nil) are global state that must NOT be
    ;; saved/restored.  RBX (V4) is callee-saved" -- and saves RBX alone.
    ;; RISC-V saved and restored s1-s11, all eleven.
    ;;
    ;; MEASURED, in the real CL image, as the FIRST NINE CONSES EVER ALLOCATED.
    ;; (make-hash-table) with no options builds its table innermost-cons-first:
    ;; (cons 0 t), then the bucket-holder around it, then six metadata cells,
    ;; then the table.  Conses 3-9 were correct and conses 1-2 held a
    ;; (name-hash . value) pair and a one-element list of it -- the alist that
    ;; SET-SYMBOL-VALUE's puthash built AFTERWARDS, on top of them, because
    ;; make-hash-table's return had rolled VA back to the start of the heap.
    ;; %GV-CELL then read the clobbered holder, found a cons where the bucket
    ;; vector belongs, AREF'd it, got 0 out of unwritten heap, and signalled a
    ;; type error -- from a function %SIGNAL-TYPE-ERROR itself needs, so the
    ;; two recursed and the image presented as a hang in init with an empty log.
    ;; It is also why only ONE global of 683 was ever registered.
    ;;
    ;; s9 is VL, the allocation LIMIT, which a collection legitimately moves,
    ;; and s10 is VN, a constant.  Neither belongs to a frame either.  V4 (s11)
    ;; is a real virtual register and stays callee-saved, exactly as RBX is.
    (rv-emit-load-word buf +rv-s11+ +rv-sp+ (- total-frame 104))
    ;; Deallocate stack frame and return
    (rv-emit-addi buf +rv-sp+ +rv-sp+ total-frame)
    (rv-emit-ret buf)))

;;; ============================================================
;;; Two-Pass Translation
;;; ============================================================

;;; ============================================================
;;; Hosted allocation bitmaps
;;; ============================================================
;;;
;;; TWO bitmaps, one bit per 16-byte granule of the whole hosted heap mapping:
;;; START (a headered object begins here) and CONS (a cons cell begins here).
;;; The collector accepts a tag-9 candidate only on a START bit and a tag-1
;;; candidate only on a CONS bit, so a stale conservative word -- RISC-V frames
;;; reserve 128 slots nobody initialises -- can neither be read as a header in
;;; the middle of something else nor as a cons that is really an object.
;;; MEASURED without them: a stale frame slot held a tag-9 pointer to what was
;;; by then a CONS whose car is NIL, #xDEAD0001 read as a header is a
;;; simple-vector of 14.5M elements, and the collector copied 58 MB of garbage
;;; and overflowed to-space.  Same two bitmaps x64 and i386 carry, for the same
;;; reason.
;;;
;;; They live in the heap's own mapping, just past the guard band, so both
;;; bases are compile-time constants: nothing to publish, nothing to load.

(defvar *rv-image-heap-geometry* nil
  "In an image, RV-HOSTED-HEAP-GEOMETRY's values as a list: the native tier has no boot file.
   RISCV-NATIVE-COINIT-TEXT writes them.")

(defun rv-hosted-heap-geometry ()
  "(values heap-base heap-size guard) for the width being built, read from its
   boot file so the translator and the boot stub cannot disagree."
  (when *rv-image-heap-geometry*
    (return-from rv-hosted-heap-geometry (values-list *rv-image-heap-geometry*)))
  (flet ((c (name)
           (let ((sym (find-symbol name :modus.mvm)))
             (unless (and sym (boundp sym))
               (error "hosted RISC-V: ~A is not defined -- boot file not loaded" name))
             (symbol-value sym))))
    (if *riscv-64-bit*
        (values (c "+LINUX-RISCV-HEAP-ADDR+") (c "+LINUX-RISCV-HEAP-SIZE+")
                (c "+LINUX-RISCV-GC-GUARD+"))
        (values (c "+LINUX-RISCV32-HEAP-ADDR+") (c "+LINUX-RISCV32-HEAP-SIZE+")
                (c "+LINUX-RISCV32-GC-GUARD+")))))

(defun rv-hosted-bitmap-bytes (heap-size)
  "Bytes in ONE bitmap: a bit per 16-byte granule."
  (/ heap-size 128))

(defun rv-hosted-bitmaps ()
  "(values start-bitmap cons-bitmap heap-base) as absolute addresses."
  (multiple-value-bind (base size guard) (rv-hosted-heap-geometry)
    (let ((start (+ base size guard)))
      (values start (+ start (rv-hosted-bitmap-bytes size)) base))))

;;; WITH THREADS the heap is a mapping of its own (boot/boot-linux-riscv.lisp), and the bitmaps
;;; are placed so that the byte for address A is (A >> 7) + K, K one LUI.
(defconstant +rv-threads-heap-addr+ #x2000000000)
(defconstant +rv-threads-heap-size+ #x71000000 "Two semispaces, as hosted x86-64's and AArch64's.")
(defconstant +rv-threads-heap-guard+ #x1000000)
(defconstant +rv-threads-bitmap-addr+ #x60000000 "START, then CONS.")
(defun rv-threads-bitmap-bytes ()
  (/ (+ +rv-threads-heap-size+ +rv-threads-heap-guard+) 128))
(defun rv-thread-bitmap-k (kind)
  (- (+ +rv-threads-bitmap-addr+ (if (eq kind :cons) (rv-threads-bitmap-bytes) 0))
     (ash +rv-threads-heap-addr+ -7)))

(defun rv-emit-bitmap-bit (buf addr-reg kind op r1 r2 r3)
  "OP :SET -- set the KIND (:start / :cons) bit for the granule at ADDR-REG.
   OP :TEST -- leave (byte & mask) in R1, zero iff the bit is clear.
   Clobbers R1..R3; ADDR-REG is preserved (it must not be one of them)."
  (progn
    (if *rv-tls-window*
        (progn
          (rv-emit-lui buf r1 (ash (rv-thread-bitmap-k kind) -12))
          (rv-emit-srli buf r3 addr-reg 7)
          (rv-emit-srli buf r2 addr-reg 4)
          (rv-emit-add buf r3 r3 r1))
        (multiple-value-bind (start cons base) (rv-hosted-bitmaps)
          (rv-emit-li buf r1 base)
          (rv-emit-sub buf r2 addr-reg r1)
          (rv-emit-srli buf r2 r2 4)                  ; granule index
          (rv-emit-srli buf r3 r2 3)
          (rv-emit-li buf r1 (if (eq kind :cons) cons start))
          (rv-emit-add buf r3 r3 r1)))                ; byte address
    (rv-emit-andi buf r2 r2 7)
    (rv-emit-addi buf r1 +rv-x0+ 1)
    (rv-emit-sll buf r1 r1 r2)                  ; mask
    (rv-emit-lbu buf r2 r3 0)
    (ecase op
      (:set  (rv-emit-or buf r2 r2 r1)
             (rv-emit-sb buf r2 r3 0))
      (:test (rv-emit-and buf r1 r2 r1)))))

(defun rv-kind-lui ()
  "IN PLACE: the kind byte for address A is at (A >> 4) + this << 12.  One byte for each 16 bytes
   of heap, past the largest heap and its guard: 1 an object, 2 a cons starts here."
  (multiple-value-bind (base size guard) (rv-hosted-heap-geometry)
    (let ((k (- (+ base size guard) (ash base -4))))
      (assert (zerop (logand k #xFFF)))
      (ash k -12))))

(defun rv-emit-alloc-room (buf size)
  "IN PLACE: leave room for SIZE bytes at VA, or call the collector with VA + the size in T4 and
   T5 as the link.  SIZE is a byte count (a multiple of 16), or (KIND . REG) for a count in REG:
   :WORDS untagged slots, :U8 a tagged byte count, :F32 a tagged lane count -- the sizes the arms
   compute.  Every allocation is exactly sized: a gap may be 16 bytes.  Clobbers t4..t6."
  (cond
    ((integerp size)
     (cond ((<= size 2047) (rv-emit-addi buf +rv-t4+ +rv-s8+ size))
           (t (rv-emit-li buf +rv-t4+ size)
              (rv-emit-add buf +rv-t4+ +rv-t4+ +rv-s8+)))
     (rv-emit-bgeu buf +rv-s9+ +rv-t4+ 12))
    (t
     (let ((r (cdr size)))
       (ecase (car size)
         (:words (rv-emit-slli buf +rv-t4+ r 2))
         (:u8 (rv-emit-srai buf +rv-t4+ r 1))
         (:f32 (rv-emit-srai buf +rv-t4+ r 1)
               (rv-emit-slli buf +rv-t4+ +rv-t4+ 2))))
     (rv-emit-addi buf +rv-t4+ +rv-t4+ 19)              ; the header, rounded up
     (rv-emit-andi buf +rv-t4+ +rv-t4+ -16)
     ;; against the room left, so a size near 2^32 cannot wrap past VL
     (rv-emit-sub buf +rv-t6+ +rv-s9+ +rv-s8+)
     (rv-emit-bgeu buf +rv-t6+ +rv-t4+ 16)
     (rv-emit-add buf +rv-t4+ +rv-t4+ +rv-s8+)))
  (rv-emit-stub-call buf (or *rv-gc-collector-offset* :measure) +rv-t5+))

(defun rv-emit-alloc-mark (buf kind size)
  "Hosted only: mark the allocation that is about to start at VA (s8).  Uses
   t4..t6, which no allocation site uses (rv32-float-box's temporary is t3).  SIZE is
   RV-EMIT-ALLOC-ROOM's; only the in-place collector asks for it (the copying one's room was
   made by the :GC-CHECK before)."
  (cond
    ((not *riscv-linux-mode*))
    (*rv-inplace-gc*
     (rv-emit-alloc-room buf size)
     (rv-emit-lui buf +rv-t4+ (rv-kind-lui))
     (rv-emit-srli buf +rv-t5+ +rv-s8+ 4)
     (rv-emit-add buf +rv-t4+ +rv-t4+ +rv-t5+)
     (rv-emit-addi buf +rv-t5+ +rv-x0+ (if (eq kind :cons) 2 1))
     (rv-emit-sb buf +rv-t5+ +rv-t4+ 0))
    (t (rv-emit-bitmap-bit buf +rv-s8+ kind :set +rv-t4+ +rv-t5+ +rv-t6+))))

;;; ============================================================
;;; Hosted collector
;;; ============================================================
;;;
;;; A Cheney copying collector in native RISC-V, one routine for both widths
;;; (every word access is RV-EMIT-LOAD-WORD / RV-EMIT-STORE-WORD).  Called from
;;; :gc-check on hosted Linux, where it replaced a loud EBREAK: before it, the
;;; hosted RISC-V images simply died when the first semispace filled.
;;;
;;; ROOTS.  (1) The register file: the entry saves x1..x31 on the stack and the
;;; stack scan starts AT that frame, so every register that holds a pointer is
;;; forwarded in place and restored forwarded (the aarch64 fc25505 lesson).
;;; (2) The stack, [sp, stack_base).  (3) The whole low convention block,
;;; [#x10000000, heap + alloc-start): globals alist, symbol/keyword/package
;;; tables, MV values, closure env, the handler jmpbuf and EVERY handler-stack
;;; frame.  Scanning the block whole rather than a list of slots is what keeps a
;;; slot added later covered by construction -- the i386 CENV invisible-root
;;; class.  Non-pointer words there (raw addresses, counts, staged argv bytes)
;;; fail the tag or the from-space range test.
;;;
;;; TO-SPACE IS SPLIT BY SHAPE: objects are copied UP from to_start, conses
;;; DOWN from to_end.  So the Cheney scan always knows what it is looking at --
;;; a header, or a two-word cell -- and can SKIP leaf payloads (byte vectors,
;;; SAPs, floats).  i386's collector scans to-space word by word instead, which
;;; forwards any raw byte pattern that happens to look like a heap pointer, i.e.
;;; silently rewrites binary data.  The mutator then allocates in the gap
;;; between the two, which is why VL is the cons frontier minus a margin.
;;;
;;; THE MARGIN.  The plain :gc-check tests VA < VL BEFORE an allocation whose
;;; size it does not know, so that allocation can run past VL by its own size --
;;; on this layout, onto live conses.  +RV-GC-OVERSHOOT-MARGIN+ absorbs that for
;;; small objects; every size known only at run time, and constants from 64 KB,
;;; are tested by size (:GC-CHECK-R, :GC-CHECK-N), and the collector is told the
;;; size in T2.  Test: test/gc-big-array-straddle.lisp.
;;;
;;; FAILURE IS LOUD.  After a collection that leaves less than the margin free,
;;; or a to-space overflow mid-copy, the collector EBREAKs with a7 = #xF0 / #xF1
;;; rather than returning into a heap it cannot keep.

(defconstant +rv-gc-overshoot-margin+ #x100000
  "Bytes kept free below VL, at most: RV-EMIT-GC-MARGIN; see the collector header.  1 MB.")

(defun rv-emit-gc-margin (buf rd size tmp)
  "RD = the margin for a semispace of SIZE bytes (a register, kept): min(1 MB, a quarter)."
  (rv-emit-srli buf rd size 2)
  (rv-emit-andi buf rd rd -16)
  (rv-emit-li buf tmp +rv-gc-overshoot-margin+)
  (rv-emit-bgeu buf tmp rd 8)
  (rv-emit-mv buf rd tmp))

(defparameter *rv-gc-collector-offset* nil
  "Native offset of the hosted collector while translating (pass 1's end), so
   every :gc-check can reach it with a fixed-size AUIPC+JALR.  NIL otherwise.")

(defconstant +rv-hosted-convention-base+ #x10000000)
(defconstant +rv-hosted-gc-meta+ #x10000040
  "from_start, to_start, space_size, stack_base, gc_count -- 8 bytes apart on
   both widths (a WORD in each, zero high half on RV32), gc.lisp's layout.")

(defun rv-hosted-root-block-end ()
  "End of the low convention block = heap + the allocator's start offset, read
   from the boot file of the width being built so the two cannot drift."
  (let ((sym (if *riscv-64-bit*
                 (find-symbol "+LINUX-RISCV-HEAP-ALLOC-START+" :modus.mvm)
                 (find-symbol "+LINUX-RISCV32-HEAP-ALLOC-START+" :modus.mvm))))
    (unless (and sym (boundp sym))
      (error "hosted RISC-V collector: the ~:[RV32~;RV64~] boot file is not ~
              loaded, so the root block's end is unknown" *riscv-64-bit*))
    (+ +rv-hosted-convention-base+ (symbol-value sym))))

(defun rv-emit-gc-collector (buf)
  "Emit the hosted collector.  Entered with t1 = return address."
  (let* ((w (rv-word-size))
         (wsh (rv-word-shift))
         (frame (* 32 w))
         (scan-calls nil)
         (exhausted nil))
    (labels ((fwd (emit-fn a b)
               (let ((pos (rv-current-offset buf)))
                 (funcall emit-fn buf a b 0) pos))
             (here (pos) (rv-patch-branch-here buf pos))
             (back (emit-fn a b target)
               (funcall emit-fn buf a b (- target (rv-current-offset buf))))
             (jmp-back (target)
               (rv-emit-jal buf +rv-x0+ (- target (rv-current-offset buf))))
             (jmp-fwd ()
               (let ((pos (rv-current-offset buf)))
                 (rv-emit-jal buf +rv-x0+ 0) pos))
             (call-scan ()
               (push (rv-current-offset buf) scan-calls)
               (rv-emit-jal buf +rv-ra+ 0))
             (scan-range (lo-reg hi-reg step)
               ;; for (a0 = lo; a0 < hi; a0 += step) scan(a0), cursor in s7
               (rv-emit-mv buf +rv-s7+ lo-reg)
               (let* ((top (rv-current-offset buf))
                      (out (fwd #'rv-emit-bgeu +rv-s7+ hi-reg)))
                 (rv-emit-mv buf +rv-a0+ +rv-s7+)
                 (call-scan)
                 (rv-emit-addi buf +rv-s7+ +rv-s7+ step)
                 (jmp-back top)
                 (here out)))
             (size-rule (subtag-reg count-reg out-reg)
               ;; OUT = the object's bytes, 16-aligned.  A header word, then COUNT 4-byte lanes
               ;; (packed singles #x12), COUNT bytes (#x11, and the
               ;; narrow string #x13) or COUNT words (everything else); and, RV64 only, the packed
               ;; (unsigned-byte 32) #x17 and double #x18 vectors, whose lanes start at 16 on
               ;; every 64-bit target (compiled code names the offset), so 16 bytes and then the lanes.  The allocators must agree: %MAKE-U32-VECTOR and
               ;; %MAKE-F64-VECTOR in build-riscv64-cli.lisp.  Clobbers t3; OUT-REG may be
               ;; COUNT-REG, not SUBTAG-REG.
               (let ((ends nil))
                 (flet ((rule (subtag shift header)
                          (rv-emit-addi buf +rv-t3+ +rv-x0+ subtag)
                          (let ((not-it (fwd #'rv-emit-bne subtag-reg +rv-t3+)))
                            (rv-emit-slli buf out-reg count-reg shift)
                            (rv-emit-addi buf out-reg out-reg header)
                            (push (jmp-fwd) ends)
                            (here not-it))))
                   (rule #x12 2 w)
                   (rule #x11 0 w)
                   (rule #x13 0 w)
                   (when *riscv-64-bit*
                     (rule #x17 2 16)
                     (rule #x18 3 16)))
                 (rv-emit-addi buf out-reg count-reg 1)
                 (rv-emit-slli buf out-reg out-reg wsh)
                 (dolist (pos ends) (rv-patch-jal-here buf pos))
                 (rv-emit-addi buf out-reg out-reg 15)
                 (rv-emit-andi buf out-reg out-reg -16)))
             (leaf-branches (subtag-reg target-list-cell)
               ;; beq subtag, <leaf>, SKIP -- positions pushed for patching
               (dolist (st '(#x10 #x11 #x12 #x13 #x14 #x16 #x17 #x18
                              #x60 #x64 #x65 #x66))
                 (rv-emit-addi buf +rv-t3+ +rv-x0+ st)
                 (push (fwd #'rv-emit-beq subtag-reg +rv-t3+)
                       (car target-list-cell)))))
      ;; ---- save x1..x31 (not sp) ----
      (rv-emit-addi buf +rv-sp+ +rv-sp+ (- frame))
      (loop for r from 1 to 31 unless (= r +rv-sp+)
            do (rv-emit-store-word buf r +rv-sp+ (* r w)))
      ;; ---- geometry ----
      (rv-emit-li buf +rv-t0+ +rv-hosted-gc-meta+)
      ;; Fields are 8 bytes apart on BOTH widths (gc.lisp's layout; see
      ;; boot-linux-riscv32.lisp), so these offsets are not multiples of W.
      (rv-emit-load-word buf +rv-s1+ +rv-t0+ 0)            ; from_start
      (rv-emit-load-word buf +rv-s3+ +rv-t0+ 8)            ; to_start
      (rv-emit-load-word buf +rv-t2+ +rv-t0+ 16)           ; space_size
      (rv-emit-add buf +rv-s2+ +rv-s1+ +rv-t2+)            ; from_end
      (rv-emit-add buf +rv-s4+ +rv-s3+ +rv-t2+)            ; to_end
      (rv-emit-mv buf +rv-s5+ +rv-s3+)                     ; object free (up)
      (rv-emit-mv buf +rv-s6+ +rv-s4+)                     ; cons low (down)
      ;; ---- roots: stack (from the save frame) ----
      (rv-emit-load-word buf +rv-s11+ +rv-t0+ 24)          ; stack_base
      (rv-emit-mv buf +rv-t2+ +rv-sp+)
      (scan-range +rv-t2+ +rv-s11+ w)
      ;; ---- roots: the low convention block ----
      (rv-emit-li buf +rv-t2+ +rv-hosted-convention-base+)
      (rv-emit-li buf +rv-s11+ (rv-hosted-root-block-end))
      (scan-range +rv-t2+ +rv-s11+ w)
      ;; ---- roots: the handler-frame EXTENSION's live frames ----
      ;; [ext, ext + (depth - 256) * 96): a frame holds V4..V11, heap
      ;; pointers a LONGJMP restores, and the low-block scan above does not
      ;; reach the extension (THE HANDLER-FRAME STACK HAS NO SILENT CEILING).
      (rv-emit-li buf +rv-t0+ *rv-hstack-depth-addr*)
      (rv-emit-load-word buf +rv-t3+ +rv-t0+ 0)
      (rv-emit-addi buf +rv-t3+ +rv-t3+ (- *rv-hstack-max-depth*))
      (let ((none (fwd #'rv-emit-bge +rv-x0+ +rv-t3+)))   ; depth <= 256
        (rv-emit-li buf +rv-t0+ +rv-hstack-ext-addr+)
        (rv-emit-load-word buf +rv-t2+ +rv-t0+ 0)
        (let ((unreserved (fwd #'rv-emit-beq +rv-t2+ +rv-x0+)))
          (rv-emit-mv buf +rv-s11+ +rv-t2+)
          (rv-emit-frame-addr buf +rv-s11+ +rv-t3+)
          (scan-range +rv-t2+ +rv-s11+ w)
          (here unreserved))
        (here none))
      ;; ---- Cheney: a5 = object scan (up), a6 = cons scan (down) ----
      (rv-emit-mv buf +rv-a5+ +rv-s3+)
      (rv-emit-mv buf +rv-a6+ +rv-s4+)
      (let* ((ch (rv-current-offset buf))
             (to-obj (fwd #'rv-emit-bltu +rv-a5+ +rv-s5+))
             (to-cons (fwd #'rv-emit-bltu +rv-s6+ +rv-a6+))
             (done (jmp-fwd)))
        ;; -- one object at a5 --
        (here to-obj)
        (rv-emit-load-word buf +rv-t0+ +rv-a5+ 0)          ; header
        (rv-emit-srli buf +rv-a7+ +rv-t0+ 8)               ; count
        (rv-emit-andi buf +rv-a4+ +rv-t0+ #xFF)            ; subtag
        (size-rule +rv-a4+ +rv-a7+ +rv-t4+)
        ;; next object start kept in s7? no -- s7 is the slot cursor; use a3
        (rv-emit-add buf +rv-a3+ +rv-a5+ +rv-t4+)
        (let ((skips (list nil)))
          (leaf-branches +rv-a4+ skips)
          ;; slots a5+w .. a5+(count+1)*w ; end in a4 (subtag no longer needed)
          (rv-emit-addi buf +rv-a4+ +rv-a7+ 1)
          (rv-emit-slli buf +rv-a4+ +rv-a4+ wsh)
          (rv-emit-add buf +rv-a4+ +rv-a4+ +rv-a5+)
          (rv-emit-addi buf +rv-t2+ +rv-a5+ w)
          ;; scan-range clobbers a0,s7 and scan clobbers t*,a1-a2 only: a3/a4
          ;; survive, but scan-range compares against a register we pass.
          (scan-range +rv-t2+ +rv-a4+ w)
          (dolist (p (car skips)) (here p)))
        (rv-emit-mv buf +rv-a5+ +rv-a3+)
        (jmp-back ch)
        ;; -- one cons below a6 --
        (here to-cons)
        (rv-emit-addi buf +rv-a6+ +rv-a6+ -16)
        (rv-emit-mv buf +rv-a0+ +rv-a6+)
        (call-scan)
        (rv-emit-addi buf +rv-a0+ +rv-a6+ w)
        (call-scan)
        (jmp-back ch)
        (rv-patch-jal-here buf done))
      ;; ---- clear both bitmaps over the evacuated semispace [s1, s2) ----
      ;; Byte-exact: every semispace boundary is a multiple of 128 bytes from
      ;; the heap base, i.e. of 8 granules.  Without this the bits of dead
      ;; objects survive and the validation decays over collections (the x64 /
      ;; aarch64 bitmap-saturation lesson).
      (multiple-value-bind (start cons base) (rv-hosted-bitmaps)
        (dolist (bmp (list start cons))
          (rv-emit-li buf +rv-t3+ base)
          (rv-emit-sub buf +rv-t5+ +rv-s1+ +rv-t3+)
          (rv-emit-srli buf +rv-t5+ +rv-t5+ 7)
          (rv-emit-li buf +rv-t3+ bmp)
          (rv-emit-add buf +rv-t5+ +rv-t5+ +rv-t3+)     ; first byte
          (rv-emit-sub buf +rv-t6+ +rv-s2+ +rv-s1+)
          (rv-emit-srli buf +rv-t6+ +rv-t6+ 7)
          (rv-emit-add buf +rv-t6+ +rv-t6+ +rv-t5+)     ; one past the last
          (let* ((top (rv-current-offset buf))
                 (out (fwd #'rv-emit-bgeu +rv-t5+ +rv-t6+)))
            (rv-emit-sb buf +rv-x0+ +rv-t5+ 0)
            (rv-emit-addi buf +rv-t5+ +rv-t5+ 1)
            (jmp-back top)
            (here out))))
      ;; ---- swap the semispaces, count the collection ----
      (rv-emit-li buf +rv-t0+ +rv-hosted-gc-meta+)
      (rv-emit-store-word buf +rv-s3+ +rv-t0+ 0)
      (rv-emit-store-word buf +rv-s1+ +rv-t0+ 8)
      (rv-emit-load-word buf +rv-t2+ +rv-t0+ 32)           ; gc_count
      (rv-emit-addi buf +rv-t2+ +rv-t2+ 1)
      (rv-emit-store-word buf +rv-t2+ +rv-t0+ 32)
      ;; ---- new VA / VL, written into the save frame so the restore installs
      ;;      them; refuse to return with less than the margin free ----
      (rv-emit-sub buf +rv-t0+ +rv-s2+ +rv-s1+)
      (rv-emit-gc-margin buf +rv-t2+ +rv-t0+ +rv-t3+)
      (rv-emit-sub buf +rv-t2+ +rv-s6+ +rv-t2+)
      (push (fwd #'rv-emit-bgeu +rv-s5+ +rv-t2+) exhausted)
      ;; ... nor without room for the allocation that came here (its T2, :GC-CHECK's bytes)
      (rv-emit-load-word buf +rv-t0+ +rv-sp+ (* +rv-t2+ w))
      (rv-emit-add buf +rv-t0+ +rv-t0+ +rv-s5+)
      (push (fwd #'rv-emit-bgeu +rv-t0+ +rv-t2+) exhausted)
      (rv-emit-store-word buf +rv-s5+ +rv-sp+ (* +rv-s8+ w))
      (rv-emit-store-word buf +rv-t2+ +rv-sp+ (* +rv-s9+ w))
      ;; ---- restore and return through t1 ----
      (loop for r from 1 to 31 unless (= r +rv-sp+)
            do (rv-emit-load-word buf r +rv-sp+ (* r w)))
      (rv-emit-addi buf +rv-sp+ +rv-sp+ frame)
      (rv-emit-jalr buf +rv-x0+ +rv-t1+ 0)
      ;; ---- heap exhausted after a full collection ----
      ;; HOSTED, SAY SO: this was a bare EBREAK (SIGTRAP, exit 133, not a
      ;; word) -- what any runaway recursion ends in here, since the
      ;; interpreter keeps its frames on the heap.  x86-64's text and 137.
      (dolist (p exhausted) (here p))
      (if *riscv-linux-mode*
          (rv-emit-fatal buf (format nil "~%Modus: heap exhausted -- the live data does not fit the heap after a full collection~%") 137)
          (progn (rv-emit-addi buf +rv-a7+ +rv-x0+ #x0F0)
                 (rv-emit-ebreak buf)))
      ;; ================= SCAN(a0 = slot address) =================
      ;; Forward the word at a0 if it points into from-space.  Uses t0-t6,
      ;; a1, a2 only.  State: s1/s2 from bounds, s5 object free, s6 cons low.
      (dolist (c scan-calls) (rv-patch-jal-here buf c))
      (let ((rets nil))
        (rv-emit-load-word buf +rv-t0+ +rv-a0+ 0)
        (rv-emit-andi buf +rv-t2+ +rv-t0+ 15)              ; tag
        (rv-emit-addi buf +rv-t3+ +rv-x0+ 1)
        (let ((is-ptr (fwd #'rv-emit-beq +rv-t2+ +rv-t3+)))
          (rv-emit-addi buf +rv-t3+ +rv-x0+ 9)
          (push (fwd #'rv-emit-bne +rv-t2+ +rv-t3+) rets)
          (here is-ptr))
        (rv-emit-andi buf +rv-t4+ +rv-t0+ -16)             ; address
        (push (fwd #'rv-emit-bltu +rv-t4+ +rv-s1+) rets)
        (push (fwd #'rv-emit-bgeu +rv-t4+ +rv-s2+) rets)
        ;; A REAL START of the right KIND, or not a root at all (see the
        ;; allocation-bitmaps header).  t3/t5/t6 are free here.
        (rv-emit-addi buf +rv-t3+ +rv-x0+ 1)
        (let ((cons-p (fwd #'rv-emit-beq +rv-t2+ +rv-t3+)))
          (rv-emit-bitmap-bit buf +rv-t4+ :start :test +rv-t3+ +rv-t5+ +rv-t6+)
          (let ((checked (jmp-fwd)))
            (here cons-p)
            (rv-emit-bitmap-bit buf +rv-t4+ :cons :test +rv-t3+ +rv-t5+ +rv-t6+)
            (rv-patch-jal-here buf checked)))
        (push (fwd #'rv-emit-beq +rv-t3+ +rv-x0+) rets)
        (rv-emit-load-word buf +rv-t5+ +rv-t4+ 0)          ; first word
        (rv-emit-andi buf +rv-t6+ +rv-t5+ 15)
        (rv-emit-addi buf +rv-t3+ +rv-x0+ 15)
        (let* ((not-fwd (fwd #'rv-emit-bne +rv-t6+ +rv-t3+))
               ;; ...AND it names a copy made THIS collection: an object in
               ;; [s3, s5) or a cons in [s6, s4).  A cons's car can be an odd
               ;; RAW word (the interpreter's operand stack holds raw machine
               ;; words as values); a nibble-only test took one for a forward
               ;; and never copied the cons -- see translate-i386's
               ;; I386-EMIT-GCNATIVE-FWD-TEST.
               (below (progn (rv-emit-andi buf +rv-t6+ +rv-t5+ -16)
                             (fwd #'rv-emit-bltu +rv-t6+ +rv-s3+)))
               (isobj (fwd #'rv-emit-bltu +rv-t6+ +rv-s5+))
               (gap (fwd #'rv-emit-bltu +rv-t6+ +rv-s6+))
               (above (fwd #'rv-emit-bgeu +rv-t6+ +rv-s4+)))
          (here isobj)
          ;; already forwarded: new pointer = (fwd & ~15) | tag
          (rv-emit-andi buf +rv-t5+ +rv-t5+ -16)
          (rv-emit-or buf +rv-t5+ +rv-t5+ +rv-t2+)
          (rv-emit-store-word buf +rv-t5+ +rv-a0+ 0)
          (rv-emit-jalr buf +rv-x0+ +rv-ra+ 0)
          (here not-fwd) (here below) (here gap) (here above))
        (rv-emit-addi buf +rv-t3+ +rv-x0+ 1)
        (let ((is-cons (fwd #'rv-emit-beq +rv-t2+ +rv-t3+)))
          ;; -- object: header in t5 --
          (rv-emit-srli buf +rv-a1+ +rv-t5+ 8)
          (rv-emit-andi buf +rv-a2+ +rv-t5+ #xFF)
          (size-rule +rv-a2+ +rv-a1+ +rv-a1+)
          ;; gates: a "header" whose object cannot lie inside from-space is not
          ;; an object (a false conservative root) -- leave the slot alone.
          (rv-emit-add buf +rv-t3+ +rv-t4+ +rv-a1+)
          (push (fwd #'rv-emit-bltu +rv-s2+ +rv-t3+) rets)
          (push (fwd #'rv-emit-bltu +rv-t3+ +rv-t4+) rets)   ; wrapped
          ;; room below the cons frontier, else to-space overflow: loud
          (rv-emit-add buf +rv-t3+ +rv-s5+ +rv-a1+)
          (let ((ovf (fwd #'rv-emit-bltu +rv-s6+ +rv-t3+)))
            ;; copy a1 bytes t4 -> s5
            (rv-emit-mv buf +rv-a2+ +rv-t4+)
            (rv-emit-mv buf +rv-t6+ +rv-s5+)
            (rv-emit-add buf +rv-t3+ +rv-t4+ +rv-a1+)
            (let* ((cl (rv-current-offset buf))
                   (cd (fwd #'rv-emit-bgeu +rv-a2+ +rv-t3+)))
              (rv-emit-load-word buf +rv-t5+ +rv-a2+ 0)
              (rv-emit-store-word buf +rv-t5+ +rv-t6+ 0)
              (rv-emit-addi buf +rv-a2+ +rv-a2+ w)
              (rv-emit-addi buf +rv-t6+ +rv-t6+ w)
              (jmp-back cl)
              (here cd))
            (rv-emit-bitmap-bit buf +rv-s5+ :start :set +rv-t3+ +rv-t5+ +rv-t6+)
            (rv-emit-ori buf +rv-t5+ +rv-s5+ 15)
            (rv-emit-store-word buf +rv-t5+ +rv-t4+ 0)      ; forward
            (rv-emit-ori buf +rv-t5+ +rv-s5+ 9)
            (rv-emit-store-word buf +rv-t5+ +rv-a0+ 0)      ; update slot
            (rv-emit-add buf +rv-s5+ +rv-s5+ +rv-a1+)
            (rv-emit-jalr buf +rv-x0+ +rv-ra+ 0)
            ;; -- cons --
            (here is-cons)
            (rv-emit-addi buf +rv-t3+ +rv-s6+ -16)
            (let ((ovf2 (fwd #'rv-emit-bltu +rv-t3+ +rv-s5+)))
              (rv-emit-mv buf +rv-s6+ +rv-t3+)
              (rv-emit-load-word buf +rv-t5+ +rv-t4+ 0)
              (rv-emit-store-word buf +rv-t5+ +rv-s6+ 0)
              (rv-emit-load-word buf +rv-t5+ +rv-t4+ w)
              (rv-emit-store-word buf +rv-t5+ +rv-s6+ w)
              (rv-emit-bitmap-bit buf +rv-s6+ :cons :set +rv-t3+ +rv-t5+ +rv-t6+)
              (rv-emit-ori buf +rv-t5+ +rv-s6+ 15)
              (rv-emit-store-word buf +rv-t5+ +rv-t4+ 0)
              (rv-emit-ori buf +rv-t5+ +rv-s6+ 1)
              (rv-emit-store-word buf +rv-t5+ +rv-a0+ 0)
              (rv-emit-jalr buf +rv-x0+ +rv-ra+ 0)
              ;; -- to-space overflow: cannot happen if from-space fit --
              (here ovf) (here ovf2)
              (if *riscv-linux-mode*
                  (rv-emit-fatal buf (format nil "~%Modus: collector to-space overflow~%") 137)
                  (progn (rv-emit-addi buf +rv-a7+ +rv-x0+ #x0F1)
                         (rv-emit-ebreak buf))))))
        (dolist (r rets) (here r))
        (rv-emit-jalr buf +rv-x0+ +rv-ra+ 0)))))

(defun rv-emit-longjmp-to-armed (buf no-handler-fn)
  "Unwind to the innermost armed handler-case with V0 = T: TRAP #x0511's body,
   shared with the signal handler #x0520 installs.  Word 0 of the jmpbuf == 0
   is the \"nothing armed\" sentinel; NO-HANDLER-FN emits what happens then."
  (rv-emit-window-addr buf +rv-t0+ *rv-jmpbuf-addr*)
  (rv-emit-load-word buf +rv-t1+ +rv-t0+ 0)
  (let ((to-nohandler (rv-current-offset buf)))
    (rv-emit-beq buf +rv-t1+ +rv-x0+ 0)              ; patched
    (rv-emit-window-addr buf +rv-t2+ *rv-longjmp-scratch-addr*)
    (dotimes (i +rv-jmpbuf-words+)
      (rv-emit-load-word buf +rv-t3+ +rv-t0+ (* 8 i))
      (rv-emit-store-word buf +rv-t3+ +rv-t2+ (* 8 i)))
    (rv-emit-handler-pop buf)
    ;; Restore from the scratch copy.  V0 is loaded LAST but one so
    ;; nothing below clobbers it, and t2 holds the jump target.
    (rv-emit-window-addr buf +rv-t0+ *rv-longjmp-scratch-addr*)
    (dotimes (i 8)
      (rv-emit-load-word buf (rv-resolve-vreg (+ 4 i))
                         +rv-t0+ (* 8 (+ 3 i))))
    (rv-emit-load-word buf +rv-t2+ +rv-t0+ 16)       ; resume ip
    (rv-emit-load-word buf +rv-fp+ +rv-t0+ 8)
    (rv-emit-load-word buf +rv-sp+ +rv-t0+ 0)
    (rv-emit-li buf +rv-a0+ (ct-t-value))               ; second return: T
    (rv-emit-jalr buf +rv-x0+ +rv-t2+ 0)
    (rv-patch-branch-here buf to-nohandler)
    (funcall no-handler-fn)))

(defvar *rv-fn-starts* nil
  "Set of bytecode offsets that begin a function, for the translation in
   progress; see the alignment note in TRANSLATE-MVM-TO-RISCV.")

;;; THE RUNTIME NATIVE TIER (mvm/jit-riscv-native.lisp) bakes this file into the image and
;;; needs two things from the image's own translation:
;;;   - an EXPORT TABLE of the routines at the end of the native code, which are not functions,
;;;     written in front of %NRV-EXPORT-TABLE;
;;;   - a ROOT WORD at +RV-NATIVE-CONST-ROOT+ for the vector of constants runtime code loads,
;;;     inside the low block the collector scans whole.
(defparameter *riscv-native-tier* nil)
(defvar *riscv-export-marker-offset* nil
  "Bytecode offset of %NRV-EXPORT-TABLE in the module being translated, or NIL.")
(defconstant +rv-native-const-root+ #x10000FB8
  "The word hosted x64 keeps its JIT bump pointer in; no other hosted RISC-V code uses it.")

(defun rv-emit-native-exports (buf)
  "\"modusRXL\", a count, and each routine's distance from the magic: the collector and the
   handler stack's two slow paths, then the shared routines.  Fixed size; pass 1, which does
   not know where they are, writes zeros.  With threads, translate-riscv-threads.lisp's
   others too."
  (let ((magic (rv-current-offset buf))
        (routines (list* *rv-gc-collector-offset* *rv-hstack-push-slow-offset*
                         *rv-hstack-pop-slow-offset*
                         (append
                          (if (vectorp *rv-shared-offsets*)
                              (coerce *rv-shared-offsets* 'list)
                              '(0 0 0))
                          (and *rv-tls-window*
                               (list *rv-guard-offset* *rv-clamp-offset* *rv-safepoint-offset*
                                     *rv-safe-enter-offset* *rv-safe-leave-offset*))))))
    (rv-emit-u32 buf #x75646F6D)                  ; "modu"
    (rv-emit-u32 buf #x4C585273)                  ; "sRXL"
    (rv-emit-u32 buf (length routines))
    (dolist (r routines)
      (rv-emit-u32 buf (if (integerp r) (logand (- r magic) #xFFFFFFFF) 0)))))

(defun rv-thread-routine-offsets ()
  "The offsets, in RV-EMIT-THREAD-ROUTINES' order."
  (list *rv-gc-collector-offset* *rv-guard-offset* *rv-clamp-offset* *rv-safepoint-offset*
        *rv-safe-enter-offset* *rv-safe-leave-offset*))

(defun rv-set-thread-routine-offsets (v)
  "V: a list in that order, or one value for all."
  (flet ((n (i) (if (consp v) (nth i v) v)))
    (setf *rv-gc-collector-offset* (n 0) *rv-guard-offset* (n 1) *rv-clamp-offset* (n 2)
          *rv-safepoint-offset* (n 3) *rv-safe-enter-offset* (n 4) *rv-safe-leave-offset* (n 5))))

(defun rv-align-function-start (buf mvm-pc)
  "Pad BUF with NOPs to a 16-byte boundary if MVM-PC begins a function.
   Depends only on the buffer offset, so both passes pad identically."
  (when (and *riscv-native-tier* (eql mvm-pc *riscv-export-marker-offset*))
    (rv-emit-native-exports buf))
  (when (and *rv-fn-starts* (gethash mvm-pc *rv-fn-starts*))
    (loop until (zerop (mod (+ (rv-current-offset buf) (call-pad-bytes)) 16))
          do (rv-emit-nop buf))))

(defun rv-emit-call-pad (buf mvm-pc)
  "If MVM-PC begins a function and the image has call pads (compiler.lisp, CALL PADS): two LUIs
   of x0, which are hints, 'KP' and the notes in their immediates."
  (when (and (plusp (call-pad-bytes)) *rv-fn-starts* (gethash mvm-pc *rv-fn-starts*))
    (multiple-value-bind (prepack fixed) (call-pad-notes mvm-pc)
      (rv-emit-lui buf +rv-x0+ #x4B50)
      (rv-emit-lui buf +rv-x0+ (logior (ash fixed 8) prepack)))))

(defun translate-mvm-to-riscv (bytecode function-table)
  "Translate MVM bytecode to RISC-V native code.
   BYTECODE is a vector of (unsigned-byte 8) containing MVM instructions.
   FUNCTION-TABLE is a hash-table mapping function indices to MVM bytecode offsets,
   or NIL if not needed.

   Returns an rv-buffer containing the native RISC-V machine code.

   Passes:
     Decode all MVM instructions; choose the fused compares (RV-PLAN-FUNCTION).
     Pass 1: measure native code sizes, every branch long, building a map from
             MVM bytecode offsets to native code offsets; choose the short
             branches (RV-PLAN-SHORT), and measure again with them.
     Pass 2: Emit native code using the label map for branch resolution."
  (setf *riscv-li-const-patches* nil
        *call-pad-bytes* (if *riscv-native-tier* 8 0)
        *rv-marks-base* 0 *rv-marks* (rv-make-marks 0 (length bytecode)))
  (let* ((label-map (make-hash-table :test 'eql))
         (native-fn-table (make-hash-table :test 'eql))
         (mvm-len (length bytecode))
         ;; Collect decoded instructions: (mvm-pc opcode operands . next-pc)
         (insns nil))

    ;; ---- Decode pass: collect all instructions ----
    (let ((pos 0))
      (loop while (< pos mvm-len)
            do (let* ((decoded (decode-instruction bytecode pos))
                      (opcode (car decoded))
                      (operands (cadr decoded))
                      (new-pos (cddr decoded)))
                 (push (list* pos opcode operands new-pos) insns)
                 (setf pos new-pos))))
    (setf insns (nreverse insns))

    ;; FUNCTION ENTRIES ARE 16-ALIGNED.  :fn-addr ORs +tag-function+ (3) into
    ;; the entry address, and with 4-byte alignment only, an entry at 12 mod 16
    ;; made a function pointer whose low nibble is F -- the collector's
    ;; FORWARDING tag.  A cons whose CAR was such a pointer looked already
    ;; forwarded, so the collector rewrote the reference to (car & ~15) | 1, a
    ;; pointer into CODE, and never copied the cell: RV32 lost the last cell of
    ;; *GF-STUB-CLOSURES* at its first collection, and from then on every
    ;; FUNCTIONP (so every list print, every new toplevel form) died in MEMBER.
    ;; x64 and i386 align entries to 16 for exactly this reason.  (Paired with
    ;; cross.lisp, which starts the native code itself on a 16-byte boundary.)
    (let ((fn-starts (make-hash-table :test 'eql)))
      (when function-table
        (maphash (lambda (idx off) (declare (ignore idx)) (setf (gethash off fn-starts) t))
                 function-table))
      (setf *rv-fn-starts* fn-starts)
      (let ((start 0))
        (dolist (insn insns)
          (when (and (gethash (car insn) fn-starts) (< start (car insn)))
            (rv-plan-function bytecode start (car insn))
            (setf start (car insn))))
        (rv-plan-function bytecode start mvm-len)))

    ;; ---- Pass 1: Measure native code sizes ----
    ;; Emit into a temporary buffer to measure sizes, build label-map.  The
    ;; handler stack's slow paths are not placed yet: their calls measure as
    ;; the fixed-size AUIPC+JALR pass 2 emits.
    (setf *rv-hstack-push-slow-offset* :measure
          *rv-hstack-pop-slow-offset* :measure
          *rv-shared-offsets* :measure)
    (when *rv-tls-window* (rv-set-thread-routine-offsets :measure))
    (dotimes (pass 2)
      (let ((measure-buf (make-rv-buffer)))
        (dolist (insn insns)
          (destructuring-bind (mvm-pc opcode operands . next-pc) insn
            (rv-align-function-start measure-buf mvm-pc)
            (setf (gethash mvm-pc label-map) (rv-current-offset measure-buf))
            (rv-emit-call-pad measure-buf mvm-pc)
            ;; Pass next-pc for branch offset computation (MVM offsets are from end of insn)
            (translate-mvm-insn-riscv measure-buf opcode operands next-pc
                                      :label-map label-map
                                      :function-table native-fn-table)))
        ;; Record end position
        (setf (gethash mvm-len label-map) (rv-current-offset measure-buf)))
      ;; a site recorded while measuring is not where pass 2 puts it
      (setf *riscv-li-const-patches* nil)
      (when (eql pass 0)
        (rv-plan-short bytecode 0 mvm-len (lambda (pc) (gethash pc label-map)) label-map)))
    ;; Pass 1's end is where pass 2 will emit the handler stack's slow paths
    ;; (the pop's, hosted only, then the push's) and the shared routines, and
    ;; the hosted collector follows them.
    (let ((end (gethash mvm-len label-map)) (stubs 0))
      (multiple-value-bind (push pop shared)
          (let ((b (make-rv-buffer)))
            (multiple-value-prog1 (rv-emit-hstack-stubs b nil)
              (setf stubs (rv-current-offset b))))
        (setf *rv-hstack-pop-slow-offset* (and pop (+ end pop))
              *rv-hstack-push-slow-offset* (+ end push)
              *rv-shared-offsets* (map 'vector (lambda (o) (+ end o)) shared)))
      (setf *rv-gc-collector-offset* (and *riscv-linux-mode* (+ end stubs)))
      (when *rv-tls-window*
        (rv-set-thread-routine-offsets
         (mapcar (lambda (o) (+ o end stubs)) (rv-emit-thread-routines (make-rv-buffer))))))

    ;; Build native function table from MVM function table
    ;; Key by bytecode offset (which is what CALL operands use)
    (when function-table
      (maphash (lambda (idx mvm-offset)
                 (declare (ignore idx))
                 (let ((native-offset (gethash mvm-offset label-map)))
                   (when native-offset
                     (setf (gethash mvm-offset native-fn-table) native-offset))))
               function-table))

    ;; ---- Pass 2: Emit final native code with resolved branches ----
    (let ((final-buf (make-rv-buffer)))
      (dolist (insn insns)
        (destructuring-bind (mvm-pc opcode operands . next-pc) insn
          (rv-align-function-start final-buf mvm-pc)
          ;; PASS 1'S MAP IS THE AUTHORITY.  This used to REWRITE the entry with
          ;; pass 2's position, which quietly mixes the two passes: a BACKWARD
          ;; branch then resolves against a pass-2 offset while a FORWARD branch
          ;; (whose target pass 2 has not reached yet) resolves against pass 1's.
          ;; That is only harmless while every instruction measures identically in
          ;; both passes — exactly the property a variable-size emitter breaks.
          ;;
          ;; So instead of rewriting, CHECK.  A size that differs between passes is
          ;; now a NAMED BUILD FAILURE carrying the opcode, rather than a wild
          ;; branch 92 KB into another function discovered by reading a 31 MB
          ;; instruction trace.  That is how op-call's distance-dependent sizing was
          ;; found, and it cost hours; this assertion would have printed it.
          (let ((expected (gethash mvm-pc label-map))
                (actual (rv-current-offset final-buf)))
            (unless (eql expected actual)
              (error "riscv two-pass size mismatch at mvm-pc ~D (opcode #x~2,'0X): ~
                      pass 1 measured offset ~D, pass 2 is at ~D (delta ~D).  Some ~
                      emitter's SIZE depends on a value that differs between the ~
                      passes — most often a DISTANCE, since pass 1 builds the label ~
                      and function maps while measuring."
                     mvm-pc opcode expected actual (- actual expected))))
          (rv-emit-call-pad final-buf mvm-pc)
          ;; Pass next-pc for branch offset computation (MVM offsets are from end of insn)
          (translate-mvm-insn-riscv final-buf opcode operands next-pc
                                    :label-map label-map
                                    :function-table native-fn-table
                                    :pass2 t)))
      (setf (gethash mvm-len label-map) (rv-current-offset final-buf))
      (multiple-value-bind (push pop shared) (rv-emit-hstack-stubs final-buf native-fn-table)
        (assert (and (eql push *rv-hstack-push-slow-offset*)
                     (eql pop *rv-hstack-pop-slow-offset*)
                     (equalp shared *rv-shared-offsets*)) ()
                "riscv: handler-stack slow paths expected at ~S/~S, emitted at ~S/~S"
                *rv-hstack-push-slow-offset* *rv-hstack-pop-slow-offset* push pop))
      (when *rv-tls-window*
        (assert (equal (rv-emit-thread-routines final-buf) (rv-thread-routine-offsets)) ()
                "riscv: the thread routines are not where pass 1 put them")
        (rv-set-thread-routine-offsets nil))
      (when (and *riscv-linux-mode* (not *rv-tls-window*))
        (assert (eql (rv-current-offset final-buf) *rv-gc-collector-offset*) ()
                "riscv: hosted collector expected at ~D, the slow paths ended at ~D"
                *rv-gc-collector-offset* (rv-current-offset final-buf))
        (if *rv-inplace-gc*
            (rv-emit-inplace-collector final-buf)
            (rv-emit-gc-collector final-buf)))
      (setf *rv-gc-collector-offset* nil
            *rv-shared-offsets* nil *rv-marks* nil
            *rv-hstack-push-slow-offset* nil
            *rv-hstack-pop-slow-offset* nil)
      ;; Re-derive the function map from PASS 2's positions and RETURN it.
      ;; This map was already being built (from pass 1) and then dropped on
      ;; the floor: the second value was never returned, so cross.lisp fell
      ;; into its proportional-estimate branch and GUESSED each function's
      ;; native offset from its bytecode offset.  With one function the guess
      ;; is 0 and happens to be right; with two it lands mid-prologue and the
      ;; image executes garbage.  Keyed by bytecode offset, which is the form
      ;; cross.lisp looks up second (the aarch64 shape).
      (let ((fn-map (make-hash-table :test 'eql)))
        (when function-table
          (maphash (lambda (idx mvm-offset)
                     (declare (ignore idx))
                     (let ((native-offset (gethash mvm-offset label-map)))
                       (when native-offset
                         (setf (gethash mvm-offset fn-map) native-offset))))
                   function-table))
        (values final-buf fn-map)))))

;;; HOST ONLY from here (the native tier bakes this file up to RISCV-NATIVE-STATE-NAME-P).

(defun riscv-native-state-name-p (name)
  "Per-translation state, not configuration: the native tier binds these."
  (member name '("*RISCV-LI-CONST-PATCHES*" "*RISCV-UNIMPL-OPS*" "*RISCV-GENARITH-OFFSETS*"
                 "*RISCV-EXPORT-MARKER-OFFSET*" "*RV-LOCALS-BYTES*" "*RV-FN-STARTS*"
                 "*RV-IMAGE-HEAP-GEOMETRY*" "*RV-GC-COLLECTOR-OFFSET*" "*RV-HSTACK-PUSH-SLOW-OFFSET*"
                 "*RV-HSTACK-POP-SLOW-OFFSET*" "*RV-GUARD-OFFSET*" "*RV-CLAMP-OFFSET*"
                 "*RV-SAFEPOINT-OFFSET*" "*RV-SAFE-ENTER-OFFSET*" "*RV-SAFE-LEAVE-OFFSET*"
                 "*RV-SHARED-OFFSETS*" "*RV-FUSED*" "*RV-SHORT*" "*RV-LAST-CMP-RS1*"
                 "*RV-LAST-CMP-RS2*")
          :test #'string=))

(defun riscv-native-dumpable-p (v)
  (typecase v
    ((or number character string symbol) t)
    (cons (and (riscv-native-dumpable-p (car v)) (riscv-native-dumpable-p (cdr v))))
    (simple-vector (every #'riscv-native-dumpable-p v))
    (t nil)))

(defun riscv-native-coinit-text ()
  "Source text for jit-riscv-native.lisp's %NRV-COINIT body: SETQs giving the image's emitter
   the configuration this image was translated with (a DEFVAR's initial value never runs in
   the image).  Every bound *RV-...* and *RISCV-...* special that is configuration and
   readable data.  Called by cross.lisp's LATE-SOURCE-FILL, when the host's values are final."
  (let ((forms nil) (skipped nil) (pkg (find-package :modus.mvm)))
    (do-symbols (s pkg)
      (let ((n (symbol-name s)))
        (when (and (eq (symbol-package s) pkg) (boundp s) (not (constantp s))
                   (or (and (> (length n) 4) (string= "*RV-" n :end2 4))
                       (and (> (length n) 7) (string= "*RISCV-" n :end2 7)))
                   (not (riscv-native-state-name-p n)))
          (if (riscv-native-dumpable-p (symbol-value s))
              (push (cons n (let ((*package* (find-package :keyword)))
                              (format nil "'~S" (symbol-value s))))
                    forms)
              (push n skipped)))))
    (setq forms (sort forms #'string< :key #'car))
    (format t "~&;; riscv native tier: ~D emitter settings carried into the image~@[; not data: ~{~A~^ ~}~]~%"
            (length forms) (sort skipped #'string<))
    (with-output-to-string (o)
      (let ((*package* pkg) (*print-readably* nil) (*print-pretty* nil) (*print-base* 10)
            (*print-radix* nil) (*print-circle* nil))
        (format o "(progn")
        (dolist (f forms)
          (format o "~%    (setq ~A ~A)" (string-downcase (car f)) (cdr f)))
        (format o "~%    (setq *rv-image-heap-geometry* '~S)"
                (multiple-value-list (rv-hosted-heap-geometry)))
        (format o "~%    t)")))))

;;; ============================================================
;;; Target Descriptor Installation
;;; ============================================================

(defun riscv-translate-fn (opcode operands target buf)
  "Translation function for the RISC-V target descriptor.
   Wraps translate-mvm-insn-riscv for the target interface."
  (declare (ignore target))
  (translate-mvm-insn-riscv buf opcode operands 0
                             :label-map (make-hash-table)
                             :function-table nil))

(defun riscv-emit-prologue-fn (target buf)
  "Emit RISC-V function prologue via target descriptor."
  (declare (ignore target))
  (rv-emit-prologue buf +rv-local-frame-size+))

(defun riscv-emit-epilogue-fn (target buf)
  "Emit RISC-V function epilogue via target descriptor."
  (declare (ignore target))
  (rv-emit-epilogue buf +rv-local-frame-size+))

(defun rv-buffer-to-bytes (buf)
  "Convert a RISC-V code buffer to a simple byte vector."
  (let* ((raw (rv-buffer-bytes buf))
         (len (rv-buffer-position buf))
         (result (make-array len)))
    (dotimes (i len result)
      (setf (aref result i) (aref raw i)))))

(defun riscv-disassemble-native (buf &key (start 0) (end nil))
  "Print a hex dump of RISC-V native code for debugging.
   Each line shows one 32-bit instruction word."
  (let* ((raw (rv-buffer-bytes buf))
         (limit (or end (rv-buffer-position buf))))
    (loop for pos from start below limit by 4
          do (let ((w (logior (aref raw pos)
                              (ash (aref raw (+ pos 1)) 8)
                              (ash (aref raw (+ pos 2)) 16)
                              (ash (aref raw (+ pos 3)) 24))))
               (format t "  ~4,'0X: ~8,'0X~%" pos w)))))

(defparameter *riscv-linux-mode* nil
  "When true the target is a HOSTED Linux/RV64 ELF rather than bare metal: the
   serial traps become write(2)/read(2) and the exit trap becomes exit(2).
   Counterpart of *X64-LINUX-MODE* and *I386-LINUX-MODE*.

   RV64 USES THE asm-generic SYSCALL NUMBERS, not x86's: read is 63 and write
   is 64, where x86-64 says 0 and 1.  They are named in boot-linux-riscv.lisp
   rather than inlined here because the x86 numbers are muscle memory.")

;; +RV-LINUX-SYS-READ+ / -WRITE+ / -EXIT+ are defined with the register
;; constants at the top of this file: they are used long before this point.

(defun riscv-set-threads-mode ()
  "Hosted RV64 with native threads, after RISCV-SET-LINUX-MODE: the per-thread window, whose
   handler frames are at its end, as on AArch64."
  (setf *rv-tls-window* t
        *rv-pending-fault-addr* +rv-threads-pending-fault-addr+
        *rv-hstack-depth-addr* #x10010000
        *rv-hstack-base-addr* #x10010008
        *rv-hstack-max-depth* +rv-threads-hstack-max-depth+))

(defun riscv-set-linux-mode (on)
  "Turn hosted mode on or off, moving the convention slots with it.  Kept
   together in one function so the two cannot drift apart — an unmapped slot
   base is a SIGSEGV on the first call, not a subtle wrong answer."
  (setf *riscv-linux-mode* (and on t))
  (setf *rv-globals-base* (if on *rv-hosted-globals-base* #x80700000))
  ;; THE HANDLER STACK MOVES WITH THE MODE TOO.  Its hosted addresses are the
  ;; shared #x10000xxx contract (the hosted CLI reads #x10000180/#x10000400 as
  ;; literals), and on QEMU virt #x10000000 is the NS16550 UART -- so on bare
  ;; metal every SETJMP wrote its jmpbuf into MMIO space, and r19-handler passed
  ;; hosted and failed bare.  Bare keeps the SAME low offsets inside the DRAM
  ;; convention block at #x80700000, where #x00-#x17 are nargs/cenv/mv-count
  ;; and #x180-#xC10 is otherwise unused.
  (let ((base (if on #x10000000 #x80700000)))
    (setf *rv-jmpbuf-addr*          (+ base #x180)
          *rv-longjmp-scratch-addr* (+ base #x300)
          *rv-pending-fault-addr*   (+ base #xCB0)
          *rv-hstack-depth-addr*    (+ base #x400)
          *rv-hstack-base-addr*     (if on
                                        (+ base +rv-hosted-hstack-frames-offset+)
                                        (+ base #x408))
          *rv-hstack-max-depth*     (if on +rv-hosted-hstack-max-depth+ 21))))

(defun install-riscv-translator ()
  "Install the RISC-V translator into the target descriptor.
   Sets translate-fn, emit-prologue, and emit-epilogue on *target-riscv64*."
  (setf *riscv-64-bit* t)
  (setf (target-translate-fn *target-riscv64*) #'translate-mvm-to-riscv)
  (setf (target-emit-prologue *target-riscv64*) #'riscv-emit-prologue-fn)
  (setf (target-emit-epilogue *target-riscv64*) #'riscv-emit-epilogue-fn)
  *target-riscv64*)

(defun install-riscv32-translator ()
  "Install the SAME translator on *TARGET-RISCV32*, with *RISCV-64-BIT* off.
   The width is a property of the INSTALL, not of the call, so a build that
   installs RV32 cannot later emit an RV64 instruction by accident -- and
   INSTALL-RISCV-TRANSLATOR sets the flag back, so the two installers are
   order-independent."
  (setf *riscv-64-bit* nil)
  (setf (target-translate-fn *target-riscv32*) #'translate-mvm-to-riscv)
  (setf (target-emit-prologue *target-riscv32*) #'riscv-emit-prologue-fn)
  (setf (target-emit-epilogue *target-riscv32*) #'riscv-emit-epilogue-fn)
  *target-riscv32*)
