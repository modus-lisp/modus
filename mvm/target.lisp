;;;; target.lisp - Target Architecture Descriptors for MVM
;;;;
;;;; Each target architecture provides a descriptor that maps virtual
;;;; registers to physical registers and defines platform-specific
;;;; translation parameters.

(in-package :modus.mvm)

;;; ============================================================
;;; Target Descriptor Structure
;;; ============================================================

(defstruct target
  name            ; keyword: :x86-64, :riscv64, :aarch64, :ppc64, :i386, :68k
  word-size       ; bytes per word: 4 or 8
  endianness      ; :little or :big
  reg-map         ; vector mapping vreg → physical register keyword
  n-phys-regs     ; number of physical GPRs
  callee-saved    ; list of vregs that map to callee-saved phys regs
  arg-regs        ; list of vregs used for arguments (V0-V3)
  scratch-regs    ; list of vregs for scratch use
  max-inline-regs ; vregs above this index spill to stack
  page-size       ; memory page size (bytes)
  translate-fn    ; function: (mvm-opcode operands target buf) → native bytes
  emit-prologue   ; function: (target buf) → emit function prologue
  emit-epilogue   ; function: (target buf) → emit function epilogue
  emit-boot       ; function: (target image) → emit boot sequence
  (float-support :none) ; :native (HW FPU) | :software (Lisp soft-float) | :none
  features)       ; plist of target-specific features

;;; ============================================================
;;; x86-64 Target
;;; ============================================================
;;;
;;; Register mapping:
;;;   V0 → RSI,  V1 → RDI,  V2 → R8,   V3 → R9    (args)
;;;   V4 → RBX,  V5 → RCX,  V6 → RDX,  V7 → R10   (scratch/general)
;;;   V8 → R11,  V9-V15 → stack spill
;;;   VR → RAX   (return value)
;;;   VA → R12   (alloc pointer)
;;;   VL → R14   (alloc limit)
;;;   VN → R15   (NIL)
;;;   VSP → RSP  (stack)
;;;   VFP → RBP  (frame)

(defparameter *target-x86-64*
  (make-target
   :name :x86-64
   :word-size 8
   :endianness :little
   :reg-map #(:rsi :rdi :r8 :r9       ; V0-V3 (args)
              :rbx :rcx :rdx :r10     ; V4-V7 (general)
              :r11 nil nil nil         ; V8-V11 (V9+ spill)
              nil nil nil nil          ; V12-V15 (spill)
              :rax                     ; VR
              :r12                     ; VA
              :r14                     ; VL
              :r15                     ; VN
              :rsp                     ; VSP
              :rbp                     ; VFP
              nil)                     ; VPC (not mapped)
   :n-phys-regs 16
   :callee-saved '(4 21)   ; V4 (RBX), VFP (RBP) - R12/R14/R15 are system regs
   :arg-regs '(0 1 2 3)    ; V0-V3
   :scratch-regs '(5 6 7 8) ; V5-V8
   :max-inline-regs 8       ; V9+ spill to stack
   :page-size 4096
   :translate-fn nil         ; set by translate-x64.lisp
   :emit-prologue nil
   :emit-epilogue nil
   :emit-boot nil
   :float-support :native        ; SSE2: MOVQ/ADDSD/SUBSD/MULSD/DIVSD/UCOMISD
   :features '(:has-io-ports t :has-lapic t :has-sipi t)))

;;; ============================================================
;;; RISC-V 64-bit Target
;;; ============================================================
;;;
;;; Register mapping:
;;;   V0 → a0, V1 → a1, V2 → a2, V3 → a3   (args)
;;;   V4 → s0, V5 → s1, V6 → s2, V7 → s3    (callee-saved)
;;;   V8 → s4, V9 → s5, V10 → s6, V11 → s7   (callee-saved)
;;;   V12-V15 → stack spill
;;;   VR → a0   (return)
;;;   VA → s8   (alloc pointer)
;;;   VL → s9   (alloc limit)
;;;   VN → s10  (NIL)
;;;   VSP → sp  (stack)
;;;   VFP → fp  (frame = s0 alias)

(defparameter *target-riscv64*
  (make-target
   :name :riscv64
   :word-size 8
   :endianness :little
   ;; V4 IS s11, NOT s0.  s0 IS THE FRAME POINTER on RISC-V (x8, fp and s0 are
   ;; one register), so a V4 mapped to s0 would alias VFP and any function using
   ;; both would read its frame pointer as a local.  translate-riscv.lisp's
   ;; *RISCV-REG-MAP* has always said s11 and carries that comment; THIS table
   ;; said s0 and disagreed with it.  Nothing broke, because only the TRANSLATOR
   ;; emits code and the compiler reads this map only to decide whether a vreg is
   ;; in a register at all (both answers are non-NIL) — but two maps that
   ;; disagree is a trap for whoever next derives a fact from this one.
   ;; THE TRANSLATOR IS THE AUTHORITY.
   :reg-map #(:a0 :a1 :a2 :a3        ; V0-V3 (args) = x10-x13
              :s11 :s1 :s2 :s3       ; V4-V7 (callee-saved) = x27,x9,x18,x19
              :s4 :s5 :s6 :s7        ; V8-V11 (callee-saved) = x20-x23
              nil nil nil nil         ; V12-V15 (spill)
              :a0                     ; VR (aliases V0)
              :s8                     ; VA = x24
              :s9                     ; VL = x25
              :s10                    ; VN = x26
              :sp                     ; VSP = x2
              :fp                     ; VFP = x8 (alias of s0)
              nil)                    ; VPC
   :n-phys-regs 32
   :callee-saved '(4 5 6 7 8 9 10 11)
   :arg-regs '(0 1 2 3)
   :scratch-regs '(5 6 7 8)  ; t0-t3 available as temporaries
   :max-inline-regs 11
   :page-size 4096
   :translate-fn nil
   :emit-prologue nil
   :emit-epilogue nil
   :emit-boot nil
   :features '(:has-sbi t :has-plic t)))

;;; ============================================================
;;; RISC-V 32 Target (RV32I/M) — the EMBEDDED RISC-V
;;; ============================================================
;;;
;;; Same register map, same translator, 4-byte words.  RV32 is not a smaller
;;; RV64: SLLI's shift-amount field is 5 bits rather than 6, AMOSWAP.D and the
;;; whole *W instruction family do not exist, and the object/cons granule is a
;;; word pair (8 bytes, not 16).  TRANSLATE-RISCV.LISP derives all of that from
;;; *RISCV-64-BIT*, which INSTALL-RISCV32-TRANSLATOR sets.
(defparameter *target-riscv32*
  (make-target
   :name :riscv32
   :word-size 4
   :endianness :little
   ;; V4 IS s11, NOT s0.  s0 IS THE FRAME POINTER on RISC-V (x8, fp and s0 are
   ;; one register), so a V4 mapped to s0 would alias VFP and any function using
   ;; both would read its frame pointer as a local.  translate-riscv.lisp's
   ;; *RISCV-REG-MAP* has always said s11 and carries that comment; THIS table
   ;; said s0 and disagreed with it.  Nothing broke, because only the TRANSLATOR
   ;; emits code and the compiler reads this map only to decide whether a vreg is
   ;; in a register at all (both answers are non-NIL) — but two maps that
   ;; disagree is a trap for whoever next derives a fact from this one.
   ;; THE TRANSLATOR IS THE AUTHORITY.
   :reg-map #(:a0 :a1 :a2 :a3        ; V0-V3 (args) = x10-x13
              :s11 :s1 :s2 :s3       ; V4-V7 (callee-saved) = x27,x9,x18,x19
              :s4 :s5 :s6 :s7        ; V8-V11 (callee-saved) = x20-x23
              nil nil nil nil         ; V12-V15 (spill)
              :a0                     ; VR (aliases V0)
              :s8                     ; VA = x24
              :s9                     ; VL = x25
              :s10                    ; VN = x26
              :sp                     ; VSP = x2
              :fp                     ; VFP = x8 (alias of s0)
              nil)                    ; VPC
   :n-phys-regs 32
   :callee-saved '(4 5 6 7 8 9 10 11)
   :arg-regs '(0 1 2 3)
   :scratch-regs '(5 6 7 8)
   :max-inline-regs 11
   :page-size 4096
   :translate-fn nil
   :emit-prologue nil
   :emit-epilogue nil
   :emit-boot nil
   :features '(:32-bit t :has-sbi t :has-plic t)))

;;; ============================================================
;;; AArch64 Target
;;; ============================================================
;;;
;;; Register mapping:
;;;   V0 → x0, V1 → x1, V2 → x2, V3 → x3    (args)
;;;   V4 → x19, V5 → x20, V6 → x21, V7 → x22  (callee-saved)
;;;   V8 → x23, V9-V15 → stack spill
;;;   VR → x0   (return)
;;;   VA → x24  (alloc pointer)
;;;   VL → x25  (alloc limit)
;;;   VN → x26  (NIL)
;;;   VSP → sp  (stack)
;;;   VFP → x29 (frame pointer = fp)

(defparameter *target-aarch64*
  (make-target
   :name :aarch64
   :word-size 8
   :endianness :little
   :reg-map #(:x0 :x1 :x2 :x3       ; V0-V3 (args)
              :x19 :x20 :x21 :x22   ; V4-V7 (callee-saved)
              :x23 nil nil nil        ; V8-V11
              nil nil nil nil         ; V12-V15 (spill)
              :x0                     ; VR (aliases V0)
              :x24                    ; VA
              :x25                    ; VL
              :x26                    ; VN
              :sp                     ; VSP
              :x29                    ; VFP (fp)
              nil)                    ; VPC
   :n-phys-regs 31
   :callee-saved '(4 5 6 7 8)
   :arg-regs '(0 1 2 3)
   :scratch-regs '(5 6 7 8)
   :max-inline-regs 8
   :page-size 4096
   :translate-fn nil
   :emit-prologue nil
   :emit-epilogue nil
   :emit-boot nil
   :features '(:has-gic t :has-psci t)))

;;; ============================================================
;;; PowerPC 64-bit Target
;;; ============================================================
;;;
;;; Register mapping:
;;;   V0 → r3, V1 → r4, V2 → r5, V3 → r6    (args)
;;;   V4 → r14, V5 → r15, V6 → r16, V7 → r17  (callee-saved)
;;;   V8 → r18, V9-V15 → stack spill
;;;   VR → r3   (return)
;;;   VA → r19  (alloc pointer)
;;;   VL → r20  (alloc limit)
;;;   VN → r21  (NIL)
;;;   VSP → r1  (stack)
;;;   VFP → r31 (frame pointer)

(defparameter *target-ppc64*
  (make-target
   :name :ppc64
   :word-size 8
   :endianness :big
   :reg-map #(:r3 :r4 :r5 :r6       ; V0-V3 (args)
              :r14 :r15 :r16 :r17   ; V4-V7 (callee-saved)
              :r18 nil nil nil        ; V8-V11
              nil nil nil nil         ; V12-V15 (spill)
              :r3                     ; VR (aliases V0)
              :r19                    ; VA
              :r20                    ; VL
              :r21                    ; VN
              :r1                     ; VSP (stack)
              :r31                    ; VFP (frame)
              nil)                    ; VPC
   :n-phys-regs 32
   :callee-saved '(4 5 6 7 8)
   :arg-regs '(0 1 2 3)
   :scratch-regs '(5 6 7 8)
   :max-inline-regs 8
   :page-size 4096
   :translate-fn nil
   :emit-prologue nil
   :emit-epilogue nil
   :emit-boot nil
   :features '(:has-openfirmware t)))

;;; ============================================================
;;; PowerPC 32-bit Target
;;; ============================================================
;;;
;;; Same register mapping as PPC64 (r3-r6 args, r14-r18 callee-saved,
;;; r19/r20/r21 system, r1 stack, r31 frame) but with 4-byte words.

(defparameter *target-ppc32*
  (make-target
   :name :ppc32
   :word-size 4
   :endianness :big
   :reg-map #(:r3 :r4 :r5 :r6       ; V0-V3 (args)
              :r14 :r15 :r16 :r17   ; V4-V7 (callee-saved)
              :r18 nil nil nil        ; V8-V11
              nil nil nil nil         ; V12-V15 (spill)
              :r3                     ; VR (aliases V0)
              :r19                    ; VA
              :r20                    ; VL
              :r21                    ; VN
              :r1                     ; VSP (stack)
              :r31                    ; VFP (frame)
              nil)                    ; VPC
   :n-phys-regs 32
   :callee-saved '(4 5 6 7 8)
   :arg-regs '(0 1 2 3)
   :scratch-regs '(5 6 7 8)
   :max-inline-regs 8
   :page-size 4096
   :translate-fn nil
   :emit-prologue nil
   :emit-epilogue nil
   :emit-boot nil
   :features '(:32-bit t)))

;;; ============================================================
;;; i386 Target
;;; ============================================================
;;;
;;; Register mapping (only 8 GPRs!):
;;;   V0 → ESI, V1 → EDI, V2 → stack, V3 → stack  (args, V2-V3 always spill)
;;;   V4 → EBX, V5-V15 → stack spill
;;;   VR → EAX  (return)
;;;   VA → stack slot (no dedicated alloc register!)
;;;   VL → stack slot
;;;   VN → stack slot (NIL address in memory)
;;;   VSP → ESP (stack)
;;;   VFP → EBP (frame)
;;;
;;; The i386 target is the hardest: with only 8 GPRs, most virtual
;;; registers spill to stack. The translator must be clever about
;;; register allocation.

(defparameter *target-i386*
  (make-target
   :name :i386
   :word-size 4
   :endianness :little
   :reg-map #(:esi :edi nil nil       ; V0-V3 (V2-V3 spill)
              :ebx nil nil nil        ; V4 only
              nil nil nil nil         ; V8-V11 (spill)
              nil nil nil nil         ; V12-V15 (spill)
              :eax                    ; VR
              nil                     ; VA (spill)
              nil                     ; VL (spill)
              nil                     ; VN (spill)
              :esp                    ; VSP
              :ebp                    ; VFP
              nil)                    ; VPC
   :n-phys-regs 8
   :callee-saved '(4)    ; V4 (EBX)
   :arg-regs '(0 1)      ; Only V0-V1 in registers
   :scratch-regs nil
   :max-inline-regs 4     ; V5+ always spill
   :page-size 4096
   :translate-fn nil
   :emit-prologue nil
   :emit-epilogue nil
   :emit-boot nil
   :features '(:has-io-ports t :32-bit t)))

;;; ============================================================
;;; Motorola 68000 Target
;;; ============================================================
;;;
;;; Register mapping (split D0-D7 data, A0-A7 address):
;;;   V0 → D0, V1 → D1, V2 → D2, V3 → D3    (args, data regs)
;;;   V4 → D4, V5 → D5, V6 → D6, V7 → D7    (callee-saved)
;;;   V8-V15 → stack spill
;;;   VR → D0   (return, aliases V0)
;;;   VA → A2   (alloc pointer, address reg)
;;;   VL → A3   (alloc limit, address reg)
;;;   VN → A4   (NIL, address reg)
;;;   VSP → A7  (stack pointer = SP)
;;;   VFP → A6  (frame pointer = FP)
;;;
;;; Address registers (A0-A5) used for alloc/NIL/frame.
;;; Data registers (D0-D7) for computation.
;;; A0-A1 available as scratch for address operations.

(defparameter *target-68k*
  (make-target
   :name :68k
   :word-size 4
   :endianness :big
   ;; D0/D1 are reserved as the translator's scratch — see *68k-vreg-map*.
   :reg-map #(:d2 :d3 :d4 :d5       ; V0-V3 (args, data regs)
              :d6 :d7 nil nil       ; V4-V5 (callee-saved), V6-V7 spill
              nil nil nil nil         ; V8-V11 (spill)
              nil nil nil nil         ; V12-V15 (spill)
              :d2                     ; VR (aliases V0)
              :a2                     ; VA (address reg)
              :a3                     ; VL (address reg)
              :a4                     ; VN (address reg)
              :a7                     ; VSP (SP)
              :a6                     ; VFP (FP)
              nil)                    ; VPC
   :n-phys-regs 16  ; 8 data + 8 address
   :callee-saved '(4 5)
   :arg-regs '(0 1 2 3)
   :scratch-regs nil
   :max-inline-regs 6
   :page-size 4096
   :translate-fn nil
   :emit-prologue nil
   :emit-epilogue nil
   :emit-boot nil
   :features '(:split-register-file t :has-68k-addressing t)))

;;; ============================================================
;;; ARM32 (ARMv5)
;;; ============================================================

(defparameter *target-arm32*
  (make-target
   :name :arm32
   :word-size 4
   :endianness :little
   :reg-map #(:r0 :r1 :r2 :r3       ; V0-V3 (args)
              :r4 :r5 :r6 :r7       ; V4-V7 (callee-saved)
              nil nil nil nil         ; V8-V11 (spill)
              nil nil nil nil         ; V12-V15 (spill)
              :r0                     ; VR (aliases V0)
              :r9                     ; VA (alloc pointer)
              :r10                    ; VL (alloc limit)
              :r8                     ; VN (NIL)
              :r13                    ; VSP (SP)
              :r11                    ; VFP (FP)
              nil)                    ; VPC
   :n-phys-regs 16
   :callee-saved '(4 5 6 7)
   :arg-regs '(0 1 2 3)
   :scratch-regs nil
   :max-inline-regs 8
   :page-size 4096
   :translate-fn nil
   :emit-prologue nil
   :emit-epilogue nil
   :emit-boot nil
   :features '(:no-hw-divide t :32-bit t)))

;;; ============================================================
;;; ARMv7-A (Cortex-A7/A8/A9/A15)
;;; ============================================================
;;;
;;; Same register mapping and A32 encoding as ARM32 (ARMv5), but with
;;; hardware divide (SDIV/UDIV), MOVW/MOVT, DMB, LDREX/STREX.

(defparameter *target-armv7*
  (make-target
   :name :armv7
   :word-size 4
   :endianness :little
   :reg-map #(:r0 :r1 :r2 :r3       ; V0-V3 (args)
              :r4 :r5 :r6 :r7       ; V4-V7 (callee-saved)
              nil nil nil nil         ; V8-V11 (spill)
              nil nil nil nil         ; V12-V15 (spill)
              :r0                     ; VR (aliases V0)
              :r9                     ; VA (alloc pointer)
              :r10                    ; VL (alloc limit)
              :r8                     ; VN (NIL)
              :r13                    ; VSP (SP)
              :r11                    ; VFP (FP)
              nil)                    ; VPC
   :n-phys-regs 16
   :callee-saved '(4 5 6 7)
   :arg-regs '(0 1 2 3)
   :scratch-regs nil
   :max-inline-regs 8
   :page-size 4096
   :translate-fn nil
   :emit-prologue nil
   :emit-epilogue nil
   :emit-boot nil
   :features '(:no-hw-divide nil :32-bit t)))

;;; ============================================================
;;; ARMv7-A RPi (raspi2b — Cortex-A7, DWC2 USB, PL011 UART)
;;; ============================================================
;;;
;;; Same ISA as ARMv7 (virt) but different UART base (0x3F201000).
;;; Uses same translator with RPi-specific UART address.

(defparameter *target-armv7-rpi*
  (make-target
   :name :armv7-rpi
   :word-size 4
   :endianness :little
   :reg-map #(:r0 :r1 :r2 :r3       ; V0-V3 (args)
              :r4 :r5 :r6 :r7       ; V4-V7 (callee-saved)
              nil nil nil nil         ; V8-V11 (spill)
              nil nil nil nil         ; V12-V15 (spill)
              :r0                     ; VR (aliases V0)
              :r9                     ; VA (alloc pointer)
              :r10                    ; VL (alloc limit)
              :r8                     ; VN (NIL)
              :r13                    ; VSP (SP)
              :r11                    ; VFP (FP)
              nil)                    ; VPC
   :n-phys-regs 16
   :callee-saved '(4 5 6 7)
   :arg-regs '(0 1 2 3)
   :scratch-regs nil
   :max-inline-regs 8
   :page-size 4096
   :translate-fn nil
   :emit-prologue nil
   :emit-epilogue nil
   :emit-boot nil
   :features '(:no-hw-divide nil :32-bit t)))

;;; ============================================================
;;; Target Registry
;;; ============================================================

(defparameter *targets* (make-hash-table :test 'eq))

(defun register-target (target)
  "Register a target descriptor"
  (setf (gethash (target-name target) *targets*) target))

(defun find-target (name)
  "Find a target descriptor by name"
  (gethash name *targets*))

;; Register all built-in targets
(register-target *target-x86-64*)
(register-target *target-riscv64*)
(register-target *target-riscv32*)
(register-target *target-aarch64*)
(register-target *target-ppc64*)
(register-target *target-ppc32*)
(register-target *target-i386*)
(register-target *target-68k*)
(register-target *target-arm32*)
(register-target *target-armv7*)
(register-target *target-armv7-rpi*)

(defun list-targets ()
  "List all registered target names"
  (let (names)
    (maphash (lambda (k v) (declare (ignore v)) (push k names)) *targets*)
    (sort names #'string< :key #'symbol-name)))

;;; ============================================================
;;; Target Query Functions
;;; ============================================================

(defun target-vreg-to-phys (target vreg)
  "Map a virtual register to its physical register on TARGET.
   Returns NIL if the vreg spills to stack."
  (let ((map (target-reg-map target)))
    (when (< vreg (length map))
      (aref map vreg))))

(defun target-vreg-spills-p (target vreg)
  "Does this virtual register spill to stack on TARGET?"
  (null (target-vreg-to-phys target vreg)))

(defun target-spill-offset (target vreg)
  "Return the stack frame offset for a spilled virtual register.
   Spill slots start after saved callee registers."
  (let ((max-inline (target-max-inline-regs target))
        (word (target-word-size target)))
    (when (> vreg max-inline)
      (* (- vreg max-inline) word))))

(defun target-64-bit-p (target)
  "Is this a 64-bit target?"
  (= (target-word-size target) 8))

(defun target-big-endian-p (target)
  "Is this a big-endian target?"
  (eq (target-endianness target) :big))

;;; ============================================================
;;; Target numeric width (WS5 Phase 2b)
;;; ============================================================
;;;
;;; A tagged fixnum is value<<1 in one machine word, so the magnitude is
;;; (word_bits - 2) bits: 62 on a 64-bit target, 30 on a 32-bit one.  Before
;;; this, the whole numeric tower hardcoded 62-bit magic numbers, which is why
;;; a 32-bit target could not have a working bignum path and crypto-32.lisp /
;;; crypto-w32.lisp / 32bit-overrides.lisp had to be hand-forked (all three
;;; since deleted; so is the later crypto-32-fast.lisp -- docs/w32.md).
;;;
;;; DESIGN INVARIANT: a bignum LIMB is exactly a non-negative fixnum.  So the
;;; limb mask IS +fixnum-max+ and the limb width IS +fixnum-bits+ — ONE
;;; constant, not two that happen to coincide.  A small (2-slot) bignum is
;;; lo + hi*2^bits, giving 2*bits of capacity by construction: 124 bits at 62,
;;; 60 bits at 30.  Values past that already route to the LSB-first
;;; big-bignum limb list, which scales with limb width automatically — so no
;;; representation change is needed to move the width.
;;;
;;; TWO CONSUMERS, deliberately served differently:
;;;   HOST side  — compile-integer's literal decomposition needs the TARGET's
;;;                width, which varies per build.  These defparameters.
;;;   IN-IMAGE   — the bignum core needs a FOLDED literal.  Served by the
;;;                defconstant block WIDTH-CONSTANTS-SOURCE generates, which
;;;                compile-source-to-module prepends to every compilation.
;;; The in-image half must be literals: the in-image DEFCONSTANT handler
;;; EVALs the value form, so a host-only helper there would break
;;; `modus --compile` (the self-host path).

(defparameter *target-big-endian-p* nil
  "Endianness of the target being compiled FOR.  Set by BUILD-IMAGE from the
   target descriptor, alongside the numeric width.")

(defparameter +target-soft-float+ 0
  "1 when the target has NO FPU (68LC040, 68EC0x0): the compiler lowers every
   float intrinsic to a call into mvm/softfloat.lisp instead of an FPU opcode.
   Set by the build (MODUS_68K_SOFT_FLOAT=1); folded and injected like
   +TARGET-BIG-ENDIAN+ so the image's own compiler does the same.  An integer
   for the same reason: a NIL-valued constant never folds.")

(defparameter +target-w32+ 0
  "1 when the target is W32-capable (COMPILE-TARGET-W32-CAPABLE), else 0: the
   running-on twin an image's own compiler folds, as +TARGET-BIG-ENDIAN+ is.
   An integer for the same reason.  docs/w32.md.")

(defparameter +target-tail-calls+ 0
  "1 when the compiler emits TAILCALL on the target (COMPILE-TARGET-TAIL-CALLS):
   a call in tail position tears its frame down and jumps.  Only back ends
   whose TAILCALL is exercised by test/tail-calls.lisp are listed in
   MAKE-COMPILE-TARGET-FOR; every other target compiles a tail call as a CALL
   and a RET, as all of them always did.  Folded like +TARGET-W32+, so an
   image's own compiler does the same; an integer for the same reason.")

(defparameter +target-big-endian+ 0
  "1 on a big-endian target, else 0: *TARGET-BIG-ENDIAN-P* as a FOLDED constant, for code that must know the
   target's byte order AFTER the image is built -- the in-image compiler.
   Set with it by SET-TARGET-FIXNUM-BITS-FOR, and spelled with pluses for the
   same reason +FIXNUM-BITS+ is: the host folds the value into the code it
   compiles, so an image's own compiler carries its target's answer.
   *TARGET-BIG-ENDIAN-P* is a special; the image inherits only its NIL
   default, so on the first big-endian CL image (68k) every runtime-compiled
   :u32 MEM-REF split little-endian -- a store of #x12345678 read back as the
   bytes 78 56 34 12.  An INTEGER, not T/NIL: the compiler's constant table
   cannot tell a NIL-valued constant from an absent one, so NIL never folded
   and every little-endian image read it as an (unbound) global instead.")

(defparameter *target-fixnum-bits* 62
  "Magnitude bits in a tagged fixnum on the target being compiled FOR.
   Set by BUILD-IMAGE from the target's word size; 62 for 64-bit, 30 for
   32-bit.  Everything else derives from this one knob.")

;;; MULTIPLE-VALUE TRANSFER SLOTS — PER TARGET, and they have to be.
;;;
;;; These were a pair of DEFCONSTANTs in compiler.lisp fixed at #x10000090 /
;;; #x10000098, and three separate families of code baked that literal:
;;; compiler.lisp's own MULTIPLE-VALUE-BIND / VALUES / NTH-VALUE expansions,
;;; five hand-written sites in shared CL source (prelude, cl-eval, cl-clos,
;;; gc), and each back end's :set-mv-count.
;;;
;;; #x10000090 IS NOT MEMORY ON EVERY TARGET.  On QEMU riscv virt it is inside
;;; the NS16550 UART's MMIO window (+riscv-uart-base+ = #x10000000), and on
;;; ppc32 it is outside the 64 MB the boot TLBs map (stack top #x03F00000).
;;; The two back ends therefore pointed their :set-mv-count somewhere mapped,
;;; which made the writer and the readers disagree — documented at the time as
;;; "multiple values are not yet correct there".
;;;
;;; That latent divergence became a boot failure when the compiler started
;;; clamping the MV count at every single-valued tail leaf: the emitted
;;; `(setf (mem-ref #x10000090 :u64) 1)' now runs on the ordinary return path,
;;; so `(defun down (n) (if (< n 1) 42 (down (1- n))))' stored into UART
;;; registers on riscv64 and took a data-storage exception on ppc32, while the
;;; six targets whose slot really is RAM carried on passing.
;;;
;;; One value per target, set by SET-TARGET-FIXNUM-BITS-FOR and injected into
;;; every compilation by WIDTH-CONSTANTS-SOURCE, so all three families read the
;;; same number by construction rather than by everyone remembering.
(defparameter +mv-count-addr+  #x10000090
  "Address of the multiple-values COUNT slot for the target being compiled.")
(defparameter +mv-values-addr+ #x10000098
  "Base of the multiple-values vector; the count slot's word plus one.")

;;; THE POINTER TAGS, per target (TARGET-TAG-SCHEME).  Every pointer tag is odd
;;; (a fixnum's low bit is 0).  The 16-byte scheme -- cons 1, function 3,
;;; immediate 5, object 9, forward 15, T = #xDEAD1009 -- reads four tag bits,
;;; so every heap object and cons sits on a 16-byte granule.
;;; *68K-TAGS3* (MODUS_68K_TAGS3): 68k's 32-bit scheme instead -- cons 1,
;;; function 3, immediate 5, object 7, T = #xDEAD1007 -- three tag bits, so
;;; objects and conses sit on an 8-byte granule (a cons is its two words, not
;;; half of a 16-byte cell).  Forwarding is kept in the collector's kind map.
(defvar *68k-tags3* nil)
;;; *68K-NIL-PAGE*: where NIL's page is on 68k, NIL = page + 1 and T = the next
;;; page + the object tag.  NIL means #xDEAD0000, the page every hosted port
;;; maps; a board with no MMU and no RAM there (the 68k Mac) puts it in RAM.
(defvar *68k-nil-page* nil)

(defparameter +tag-cons+      1)
(defparameter +tag-function+  3)
(defparameter +tag-object+    9)
(defparameter +tag-immediate+ 5)
(defparameter +tag-forward+   15)
(defparameter +t-value+       #xDEAD1009)
(defparameter +nil-value+     #xDEAD0001)

(defparameter +fixnum-bits+      62)
(defparameter +fixnum-max+       4611686018427387903)
(defparameter +fixnum-min+       -4611686018427387903)
(defparameter +fixnum-limit+     4611686018427387904)
(defparameter +fixnum-neg-limit+ -4611686018427387904)
(defparameter +fixnum-half+      2305843009213693952)
(defparameter +fixnum-neg-half+  -2305843009213693952)
(defparameter +fixnum-half-max+  2305843009213693951)
(defparameter +fixnum-signed-bits+ 63
  "Signed width of the largest fixnum: +fixnum-bits+ magnitude bits plus the
   sign.  A NAMED constant rather than (+ +fixnum-bits+ 1) at each use so the
   width tests in compiler.lisp compare against a leaf, as they did against the
   literal 63 they replace -- an arithmetic form there makes the compiler's
   ANF pass mint temporaries and renumbers every later generated name.")
(defparameter +fixnum-bits-1+    61
  "+fixnum-bits+ - 1; see +fixnum-signed-bits+ for why it is named.")
(defparameter +limb-bits+        62)
(defparameter +limb-bits-1+      61)
(defparameter +limb-split-bits+  30)
(defparameter +neg-limb-bits+    -62)
(defparameter +neg-limb-bits-1+  -61)
(defparameter +fixnum-read-guard+ 230584300921369395)
(defparameter +small-bignum-bits+ 124)
(defparameter +half-limb-bits+     31)
(defparameter +neg-half-limb-bits+ -31)
(defparameter +half-limb-mask+     2147483647)

;;; ---- NAME-HASH width (FIXED, not per-target) -------------------------
;;; The dual-FNV-1a symbol hash is 29 bits WIDE ON EVERY TARGET.  This is the
;;; one width constant that deliberately does NOT follow +fixnum-bits+.
;;;
;;; WHY IT MUST FIT THE NARROWEST TOWER.  The same name is hashed on BOTH
;;; sides of the build boundary and the two results have to be the same
;;; number: at BUILD time the hash is baked in as a literal (which :li
;;; truncates to the target word, 32 bits on i386, and which the function
;;; table stores with MVM-EMIT-U32 — cross.lisp:332 — so it has only 32 bits
;;; for it anyway); at RUN time the image recomputes it with target
;;; arithmetic, where anything wider than a fixnum becomes a BIGNUM.  The
;;; historical 60-bit hash satisfied neither on a 30-bit tower, so every
;;; hash-keyed table missed: *sym-name-table* missed, SYMBOL-NAME returned "",
;;; NAME-EQ (which compares the hashes of two NAMES) matched nothing, the
;;; in-image compiler stopped recognising even QUOTE, and (eval 42) recursed
;;; until the stack was gone.  Measured on i386, probe 7 t8/t10/t11/t13.
;;;
;;; WHY NOT PARAMETERISE IT PER TARGET.  Because the compiler's special-form
;;; dispatch compares op-name against ~274 BAKED hash literals; a width that
;;; varied would need all of them generated per target (or the whole cond
;;; restructured into a dispatch table).  Fixing the width at the narrowest
;;; value makes the literals a ONE-TIME regeneration and leaves nothing to
;;; parameterise — no per-target divergence and no hot-path cost.
;;;
;;; WHY 29.  It must fit the narrowest fixnum tower we intend to support as a
;;; TAGGED word.  The narrowest today is 32-bit/i386, whose fixnums hold 30
;;; bits; the hash travels as value<<1, so a full 30-bit hash would set bit 31
;;; and read as negative.  29 keeps the tagged word comfortably positive.
;;; A 16-BIT TARGET WOULD NEED A DIFFERENT APPROACH ENTIRELY: ~14-bit fixnums
;;; leave 2^13 hash values, where collisions across ~16k symbols are not
;;; theoretical but certain, and the whole hash-as-identity scheme would have
;;; to be replaced rather than narrowed.
;;;
;;; COLLISION HEADROOM.  2^29 = 536,870,912 values.  Measured over the real
;;; corpora rather than estimated — see the commit that introduced this.
;;;
;;; The split is 15 high bits of FNV-a and 14 low bits of FNV-b.  These stay
;;; DEFPARAMETERs, and SET-TARGET-FIXNUM-BITS still assigns them, so the width
;;; is greppable and documented in one place even though the value is fixed.
(defparameter +name-hash-bits+     29)
(defparameter +name-hash-shift+    14)
(defparameter +name-hash-hi-mask+  32767)
(defparameter +name-hash-lo-mask+  16383)

;;; ============================================================
;;; THE COMPILATION'S TARGET: compiling-for, not running-on (W32 M1)
;;; ============================================================
;;;
;;; The width names above (+FIXNUM-BITS+ ... +NIL-VALUE+) mean two different
;;; things depending on who reads them:
;;;
;;;   RUNNING-ON  -- runtime code (prelude, the bignum core, cl-*): the machine
;;;                  it is executing on.  In an image they are FOLDED literals
;;;                  (WIDTH-CONSTANTS-SOURCE), which is exactly right.
;;;   COMPILING-FOR -- the compiler deciding what to emit: the target of the
;;;                  compilation in progress.  On the host these were the
;;;                  DEFPARAMETERs, set per build.  In an image they were the
;;;                  SAME folded literals -- the image's OWN target -- so a
;;;                  self-hosted x64 compiler emitted 62-bit fixnum decisions
;;;                  and little-endian :u32 splits for any target.
;;;
;;; So compiler-side code reads the CT- functions (compiler.lisp) instead.  Each returns
;;; the field of *COMPILE-TARGET*, the descriptor BUILD-IMAGE binds for the
;;; whole compilation; with none bound it returns the running-on value, which
;;; is the right answer for every compilation that targets the machine it runs
;;; on (MVM-EVAL, COMPILE, the JIT, a host build that never calls BUILD-IMAGE).
;;; These functions are the ONE sanctioned place compiler-side code names a
;;; running-on constant; build-checks.lisp's ratchet forbids the bare names in
;;; the compiler-side files.  A reader is a zero-argument call, not an
;;; arithmetic form: see +FIXNUM-SIGNED-BITS+ for why that matters.
;;;
;;; Every field is computed by MAKE-COMPILE-TARGET-FOR from the target
;;; descriptor alone -- never from the width constants -- so an image can make
;;; a descriptor for a target other than its own.  The host DEFPARAMETERs are
;;; then SET FROM the descriptor (SET-TARGET-FIXNUM-BITS-FOR), so on the host
;;; the two cannot disagree.

;;; *COMPILE-TARGET*, the COMPILE-TARGET struct and the CT- readers live in
;;; mvm/compiler.lisp ("THE COMPILATION'S TARGET"): every image that has a
;;; compiler bakes compiler.lisp, and only some bake this file.

(defun make-compile-target-for (target &optional (soft-float 0))
  "The COMPILE-TARGET for TARGET (a TARGET struct).  SOFT-FLOAT (0/1) is a
   build knob, not a property of the architecture, so the caller says it."
  (let* ((bits (- (* 8 (target-word-size target)) 2))
         (half (floor bits 2))
         (k68 (eq (target-name target) :68k))
         (three (and *68k-tags3* k68))
         (page (or (and k68 *68k-nil-page*) #xDEAD0000))
         (otag (if three 7 9)))
    (multiple-value-bind (mvc mvv) (mv-slot-addrs-for target)
      (make-compile-target
       :name (target-name target) :word-size (target-word-size target)
       :fixnum-bits bits
       :fixnum-max (- (ash 1 bits) 1) :fixnum-min (- (- (ash 1 bits) 1))
       :fixnum-limit (ash 1 bits) :fixnum-neg-limit (- (ash 1 bits))
       :fixnum-half (ash 1 (- bits 1)) :fixnum-neg-half (- (ash 1 (- bits 1)))
       :fixnum-half-max (- (ash 1 (- bits 1)) 1)
       :fixnum-signed-bits (+ bits 1) :fixnum-bits-1 (- bits 1)
       :limb-bits bits :limb-bits-1 (- bits 1) :limb-split-bits (- half 1)
       :neg-limb-bits (- bits) :neg-limb-bits-1 (- (- bits 1))
       :fixnum-read-guard (floor (ash 1 (- bits 1)) 10)
       :small-bignum-bits (* 2 bits)
       :half-limb-bits half :neg-half-limb-bits (- half)
       :half-limb-mask (- (ash 1 half) 1)
       :big-endian (if (eq (target-endianness target) :big) 1 0)
       :soft-float soft-float
       :has-fpd (and (member (target-name target) '(:x86-64 :aarch64)) t)
       ;; W32 (docs/w32.md): the 32-bit ports whose translators implement every
       ;; W32 opcode -- all of them, ppc32 included since PPC32-TRANSLATE-W32;
       ;; no 64-bit target ever is (C1).
       :w32-capable (and (member (target-name target) '(:i386 :riscv32 :arm32 :armv7 :armv7-rpi :68k :ppc32)) t)
       ;; TAILCALL (+TARGET-TAIL-CALLS+): the back ends whose tail call is tested
       :tail-calls (and (member (target-name target) '(:x86-64)) t)
       :mv-count-addr mvc :mv-values-addr mvv
       :tag-cons 1 :tag-function 3 :tag-object otag :tag-immediate 5
       :tag-forward 15 :t-value (+ page #x1000 otag) :nil-value (+ page 1)))))

(defun set-target-fixnum-bits (bits)
  "Set the target fixnum width and recompute every derived constant.
   BITS is (word-size * 8) - 2."
  (setf *target-fixnum-bits*   bits
        +fixnum-bits+          bits
        +fixnum-max+           (- (ash 1 bits) 1)
        +fixnum-min+           (- (- (ash 1 bits) 1))
        +fixnum-limit+         (ash 1 bits)
        +fixnum-neg-limit+     (- (ash 1 bits))
        +fixnum-half+          (ash 1 (- bits 1))
        +fixnum-neg-half+      (- (ash 1 (- bits 1)))
        +fixnum-half-max+      (- (ash 1 (- bits 1)) 1)
        +fixnum-signed-bits+   (+ bits 1)
        +fixnum-bits-1+        (- bits 1)
        +limb-bits+            bits
        +limb-bits-1+          (- bits 1)
        +limb-split-bits+      (- (floor bits 2) 1)
        +neg-limb-bits+        (- bits)
        +neg-limb-bits-1+      (- (- bits 1))
        ;; reader's safe-accumulate bound for small radices
        +fixnum-read-guard+    (floor (ash 1 (- bits 1)) 10)
        ;; 2-slot bignum capacity: lo + hi*2^bits
        +small-bignum-bits+    (* 2 bits)
        ;; HALF-LIMB width.  The bignum multiply splits every limb into two
        ;; halves so that half x half still fits a fixnum; the half is
        ;; therefore bits/2 wide, and its mask 2^(bits/2)-1 is also the
        ;; largest operand bignum-mul's native fast path may accept (the
        ;; square of anything bigger is not a fixnum).  62 bits -> 31 and
        ;; 2147483647, exactly the literals these were hardcoded to; 30 bits
        ;; -> 15 and 32767.  Hardcoding them was silently wrong on any tower
        ;; narrower than 62: two 31-bit halves have a 62-bit product, which on
        ;; a 30-bit tower is a BIGNUM, so the schoolbook loop recursed back
        ;; into the multiply it was implementing.
        +half-limb-bits+       (floor bits 2)
        +neg-half-limb-bits+   (- (floor bits 2))
        +half-limb-mask+       (- (ash 1 (floor bits 2)) 1)
        ;; NAME-HASH width is FIXED at 29 on every target — see the
        ;; defparameter block above.  Assigned here (rather than left alone)
        ;; so this function stays the single place the widths are set, and so
        ;; a future narrower tower has one obvious thing to revisit.
        +name-hash-bits+       29
        +name-hash-shift+      14
        +name-hash-hi-mask+    32767
        +name-hash-lo-mask+    16383)
  ;; COMPUTE-NAME-HASH holds its two FNV streams in 16 BITS, not 32, so that
  ;; the whole computation stays in fixnums on a 30-bit tower (a 32-bit state
  ;; is a bignum there, and it was allocating once per character on the
  ;; compiler's hottest path).  That reduction is bit-identical ONLY because
  ;; the output takes <= 16 LOW bits from each stream and FNV's low half is a
  ;; closed system mod 2^16.  Widen the hash past that and the high halves —
  ;; which are no longer computed — start being read.  Fail loudly here rather
  ;; than silently returning a different number.
  (assert (and (<= +name-hash-shift+ 16)
               (<= (integer-length +name-hash-hi-mask+) 16)
               (<= (integer-length +name-hash-lo-mask+) 16))
          () "name-hash width ~D exceeds the 16-bit-state reduction in ~
              COMPUTE-NAME-HASH; restore 32-bit streams before widening."
          +name-hash-bits+)
  bits)

(defun set-target-tag-scheme-for (target)
  "The pointer tags of TARGET: the 16-byte scheme, or 68k's 3-bit one."
  (let* ((k68 (eq (target-name target) :68k))
         (three (and *68k-tags3* k68))
         (page (or (and k68 *68k-nil-page*) #xDEAD0000)))
    (setf +tag-cons+ 1 +tag-function+ 3 +tag-immediate+ 5
          +tag-object+ (if three 7 9)
          +tag-forward+ 15
          +nil-value+ (+ page 1)
          +t-value+ (+ page #x1000 (if three 7 9)))))

(defun set-target-fixnum-bits-for (target)
  "Make TARGET's COMPILE-TARGET, set the host width parameters FROM it, and
   return it (BUILD-IMAGE binds it as *COMPILE-TARGET*).  The host parameters
   are still set because host-side code that runs outside a compilation --
   translators, build scripts -- reads them; the check below makes the two
   one fact."
  (let ((ct (make-compile-target-for target +target-soft-float+)))
    (set-target-tag-scheme-for target)
    (setf +target-big-endian+   (compile-target-big-endian ct)
          *target-big-endian-p* (= 1 (compile-target-big-endian ct)))
    ;; The fpd-* (unboxed double) ops exist in the interpreter and the x86-64 /
    ;; aarch64 translators only; an image for one of those may use them in its
    ;; BAKED code too, not just in code it compiles at runtime.
    (setf *target-has-fpd-p* (compile-target-has-fpd ct))
    (setf +target-w32+ (if (compile-target-w32-capable ct) 1 0))
    (setf +target-tail-calls+ (if (compile-target-tail-calls ct) 1 0))
    (setf +mv-count-addr+  (compile-target-mv-count-addr ct)
          +mv-values-addr+ (compile-target-mv-values-addr ct))
    (set-target-fixnum-bits (compile-target-fixnum-bits ct))
    ;; That the two agree is checked on the HOST (build-checks.lisp CHECK J),
    ;; not here: in an image these names are folded constants of the image's
    ;; own target, which the SETFs above cannot change -- exactly why the
    ;; compiler reads the descriptor -- so a check here would fail in modus-sh.
    ct))

(defun target-object-tag (target)
  "The low-nibble TAG this target's translator puts on an object pointer.

   THE AUTHORITY IS THE TRANSLATOR'S :ALLOC-OBJ / :OBJ-REF PAIR, not this table —
   these values are transcribed from it and a translator that changes its tag
   must change this too.  Measured from each file:

     9  every port (+TAG-OBJECT+, the shared value)

   RISC-V AND ARM32 ARE NOT BEING SLOPPY.  Tag 9 needs the low FOUR bits free,
   i.e. 16-byte object alignment; RV32's allocation granule is a word PAIR, which
   is EIGHT bytes, so 9 does not fit and 2 does.  The divergence is a
   consequence of 32-bit word sizes, not a preference."
  (case (target-name target)
    ;; EVERY PORT IS 9 NOW.  RISC-V (both widths) and arm32 used 2 because
    ;; 9 needs 16-byte objects; the shared compiler needs every pointer tag
    ;; odd, so both moved to 9 with a 16-byte granule (rv-object-tag,
    ;; +arm32-object-tag+).  Kept as a function so a port can diverge again
    ;; only by saying so here.
    ;; 68k's 3-bit scheme diverges (SET-TARGET-TAG-SCHEME-FOR): the answer
    ;; is the current target's parameter.
    (t +tag-object+)))

(defun target-object-data-offset (target)
  "Bytes from an object's RAW (untagged) base to the first data slot.

   Two words on x64 and AArch64 — a header word and a PADDING word, so data
   starts at raw+16 — and ONE word everywhere else, where the first slot follows
   the header immediately.  Transcribed from each translator's :obj-ref slot
   arithmetic, which is the authority:

     x64      (* idx 8) + 7 from the TAGGED pointer, tag 9  ->  raw + 16 + idx*8
     i386     (* (1+ idx) 4) after stripping the tag        ->  raw +  4 + idx*4
     ppc      (* (1+ idx) ws) after stripping the tag       ->  raw + ws + idx*ws
     riscv    (* (1+ idx) ws) - 2 from the tagged pointer   ->  raw + ws + idx*ws
     arm32    2 + idx*4 from the tagged pointer, tag 2      ->  raw +  4 + idx*4

   THIS MATTERED BECAUSE THE CONSTANT POOL BAKED x64's LAYOUT FOR EVERYONE.  A
   pooled string read on RISC-V came back with length 0: the reader looked for the
   header one word before where the pool had put it, and for the tag 9 the pool
   had OR'd in rather than the 2 the target uses."
  (let ((ws (target-word-size target)))
    (case (target-name target)
      ((:x86-64 :aarch64 :rpi) (* 2 ws))
      (t ws))))

(defun ppc-linux-mode-p ()
  "T when the PPC back end is in hosted mode.  Looked up by name rather than
   referenced directly because target.lisp is loaded BEFORE the translators, so
   *PPC-LINUX-MODE* does not exist yet when this file is read."
  (and (find-package "MODUS.MVM")
       (let ((sym (find-symbol "*PPC-LINUX-MODE*" "MODUS.MVM")))
         (and sym (boundp sym) (symbol-value sym) t))))

(defun mv-slot-addrs-for (target)
  "The (COUNT VALUES) multiple-value slot addresses for TARGET.

   #x10000090 is the historical pair and is correct wherever that address is
   ordinary RAM — x86-64, AArch64, i386, ARM32 (RAM from 0 on raspi2b), PPC64
   and 68k.  The two exceptions are not preferences, they are memory maps:

     riscv64  #x10000090 is inside the NS16550 UART MMIO window at
              +riscv-uart-base+ #x10000000.  Moved into DRAM, alongside the
              other convention slots the RISC-V back end keeps at #x80700000.
     ppc32    #x10000090 is past the 64 MB boot-ppc32.lisp's TLBs map (its
              stack top is #x03F00000).  Moved into the mapped low region,
              alongside the PPC convention slots at #x00900000.

   A target absent from this table gets the historical pair, which is the right
   default: it is what every working image already used."
  (case (target-name target)
    ;; riscv64 BARE only.  #x80700010 is DRAM on virt; under hosted Linux it is
    ;; not mapped, and the hosted port uses the shared pair inside its mmap'd
    ;; heap.  *RISCV-LINUX-MODE* is the only thing that distinguishes them here:
    ;; RESOLVE-TARGET-ARCH maps :linux-riscv to :riscv64, so (target-name ...)
    ;; cannot tell bare from hosted.
    (:riscv64 (if (and (find-package "MODUS.MVM")
                       (let ((sym (find-symbol "*RISCV-LINUX-MODE*" "MODUS.MVM")))
                         (and sym (boundp sym) (symbol-value sym))))
                  (values #x10000090 #x10000098)
                  (values #x80700010 #x80700018)))
    ;; OpenRISC on the HX3302B (the RV32 translator's or1k mode): the slots of
    ;; translate-or1k.lisp's convention block, inside its 2 MiB of RAM.
    (:riscv32 (let ((sym (and (find-package "MODUS.MVM")
                              (find-symbol "*RV-OR1K*" "MODUS.MVM"))))
                (if (and sym (boundp sym) (symbol-value sym))
                    (values #x021E0010 #x021E0018)
                    (values #x10000090 #x10000098))))
    ;; ppc32/ppc64 BARE vs HOSTED, the same split riscv64 has and for the same
    ;; reason: RESOLVE-TARGET-ARCH maps :linux-ppc32 to :ppc32, so (target-name
    ;; ...) cannot tell them apart, and the bare addresses are not mapped under
    ;; Linux.  The hosted pair is the shared one, inside the mmap'd heap.
    ((:ppc32 :ppc64)
     (if (ppc-linux-mode-p)
         (values #x10000090 #x10000098)
         (if (eq (target-name target) :ppc32)
             (values #x00900020 #x00900028)
             (values #x10000090 #x10000098))))
    (t        (values #x10000090 #x10000098))))

(defun width-constants-source ()
  "The width DEFCONSTANT block, as source text, with the CURRENT target's
   values baked in as literals.

   compile-source-to-module prepends this to every compilation, so no build
   script can forget it — there is no path that compiles baked source with a
   missing or host-inherited width.  That matters: a missing constant would
   NOT fail loudly, because compile-variable-ref falls through to a global
   SYMBOL-VALUE read returning NIL, which would silently miscompile the whole
   numeric tower.  Making the injection unconditional and central removes that
   failure mode by construction rather than relying on every script."
  (format nil
    "(defconstant +fixnum-bits+ ~D)~%(defconstant +fixnum-max+ ~D)~%~
     (defconstant +fixnum-min+ ~D)~%(defconstant +fixnum-limit+ ~D)~%~
     (defconstant +fixnum-neg-limit+ ~D)~%(defconstant +fixnum-half+ ~D)~%~
     (defconstant +fixnum-neg-half+ ~D)~%(defconstant +fixnum-half-max+ ~D)~%~
     (defconstant +fixnum-signed-bits+ ~D)~%(defconstant +fixnum-bits-1+ ~D)~%~
     (defconstant +limb-bits+ ~D)~%(defconstant +limb-bits-1+ ~D)~%~
     (defconstant +limb-split-bits+ ~D)~%(defconstant +neg-limb-bits+ ~D)~%~
     (defconstant +neg-limb-bits-1+ ~D)~%(defconstant +fixnum-read-guard+ ~D)~%~
     (defconstant +small-bignum-bits+ ~D)~%~
     (defconstant +half-limb-bits+ ~D)~%~
     (defconstant +neg-half-limb-bits+ ~D)~%~
     (defconstant +half-limb-mask+ ~D)~%~
     (defconstant +name-hash-bits+ ~D)~%~
     (defconstant +name-hash-shift+ ~D)~%~
     (defconstant +name-hash-hi-mask+ ~D)~%~
     (defconstant +name-hash-lo-mask+ ~D)~%~
     (defconstant +mv-count-addr+ ~D)~%~
     (defconstant +mv-values-addr+ ~D)~%~
     (defconstant +target-big-endian+ ~D)~%~
     (defconstant +target-soft-float+ ~D)~%~
     (defconstant +target-w32+ ~D)~%~
     (defconstant +target-tail-calls+ ~D)~%~
     (defconstant +tag-cons+ ~D)~%(defconstant +tag-function+ ~D)~%~
     (defconstant +tag-object+ ~D)~%(defconstant +tag-immediate+ ~D)~%~
     (defconstant +tag-forward+ ~D)~%(defconstant +t-value+ ~D)~%~
     (defconstant +nil-value+ ~D)~%"
    ;; THE COMPILATION'S target (CT-*), not this image's: in an image the bare
    ;; names are this image's own folded values, so a child build would have
    ;; inherited the parent's widths.  The name-hash widths are the same on
    ;; every target (see their defparameter block).
    (ct-fixnum-bits) (ct-fixnum-max) (ct-fixnum-min) (ct-fixnum-limit) (ct-fixnum-neg-limit)
    (ct-fixnum-half) (ct-fixnum-neg-half) (ct-fixnum-half-max)
    (ct-fixnum-signed-bits) (ct-fixnum-bits-1) (ct-limb-bits) (ct-limb-bits-1)
    (ct-limb-split-bits) (ct-neg-limb-bits) (ct-neg-limb-bits-1) (ct-fixnum-read-guard)
    (ct-small-bignum-bits) (ct-half-limb-bits) (ct-neg-half-limb-bits)
    (ct-half-limb-mask)
    29 14 32767 16383
    (ct-mv-count-addr) (ct-mv-values-addr) (ct-target-big-endian) (ct-target-soft-float)
    (if (ct-w32-capable-p) 1 0)
    (if (ct-tail-calls-p) 1 0)
    (ct-tag-cons) (ct-tag-function) (ct-tag-object) (ct-tag-immediate) (ct-tag-forward)
    (ct-t-value) (ct-nil-value)))
