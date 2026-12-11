;;;; mvm.lisp - Modus Virtual Machine Instruction Set
;;;;
;;;; The MVM is a portable virtual ISA that sits between the Lisp compiler
;;;; and native code. Inspired by Genera's Ivory processor but designed for
;;;; AOT register-machine translation rather than hardware interpretation.
;;;;
;;;; Design principles:
;;;;   - Register-based (matches RISC targets and Modus calling convention)
;;;;   - Typed operations (MVM-CAR traps on non-cons, MVM-ADD handles fixnum fast path)
;;;;   - GC cooperation is architectural (allocation, write barriers, preemption)
;;;;   - ~50 instructions (vs Ivory's 256)
;;;;
;;;; Instruction encoding:
;;;;   [opcode:8] [operands:variable]
;;;;   Registers: 4-bit encoding (V0-V15 + specials)
;;;;   Immediates: 8/16/32/64-bit
;;;;   Branch offsets: 16-bit signed

(in-package :cl-user)

;;; MODUS-INT: the image's internal package, SB-INT's role (user decision
;;; 2026-10-29).  Its old name MODUS.MVM stays as a nickname, so every
;;; MODUS.MVM:: reference and (in-package :modus.mvm) keeps reading here.  The
;;; PRIMARY name is what a baked symbol records as its home (compile-quote
;;; hashes PACKAGE-NAME), so a running image -- where %INIT-PACKAGES creates
;;; MODUS-INT -- gives every baked internal symbol a real home package.
(defpackage :modus-int
  (:nicknames :modus.mvm)
  (:use :cl)
  (:export
   ;; Called by the x64 translator (MODUS.MVM.X64, which uses this package)
   #:%mvm-resolve-runtime-fn
   ;; Virtual registers
   #:+vreg-v0+ #:+vreg-v1+ #:+vreg-v2+ #:+vreg-v3+
   #:+vreg-v4+ #:+vreg-v5+ #:+vreg-v6+ #:+vreg-v7+
   #:+vreg-v8+ #:+vreg-v9+ #:+vreg-v10+ #:+vreg-v11+
   #:+vreg-v12+ #:+vreg-v13+ #:+vreg-v14+ #:+vreg-v15+
   #:+vreg-vr+ #:+vreg-va+ #:+vreg-vl+ #:+vreg-vn+
   #:+vreg-vsp+ #:+vreg-vfp+ #:+vreg-vpc+
   ;; Opcodes
   #:+op-nop+ #:+op-break+
   #:+op-mov+ #:+op-li+ #:+op-li-const+ #:+op-li-addr+ #:+op-li-taddr+ #:+op-push+ #:+op-pop+
   #:+op-add+ #:+op-sub+ #:+op-mul+ #:+op-mul-checked+ #:+op-add-checked+ #:+op-sub-checked+ #:+op-div+ #:+op-mod+
   #:+op-neg+ #:+op-inc+ #:+op-dec+
   #:+op-and+ #:+op-or+ #:+op-xor+
   #:+op-shl+ #:+op-shr+ #:+op-sar+ #:+op-shlv+ #:+op-sarv+ #:+op-ldb+
   #:+op-cmp+ #:+op-test+ #:+op-cmp-imm+ #:+op-test-imm+
   #:+op-add-imm+ #:+op-and-imm+ #:+op-or-imm+ #:+op-xor-imm+
   #:+op-br+ #:+op-beq+ #:+op-bne+ #:+op-blt+ #:+op-bge+
   #:+op-ble+ #:+op-bgt+ #:+op-bnull+ #:+op-bnnull+
   #:+op-adds+ #:+op-subs+ #:+op-bvs+
   #:+op-car+ #:+op-cdr+ #:+op-cons+ #:+op-setcar+ #:+op-setcdr+
   #:+op-consp+ #:+op-atom+
   #:+op-alloc-obj+ #:+op-obj-ref+ #:+op-obj-set+
   #:+op-obj-tag+ #:+op-obj-subtag+
   #:+op-aref+ #:+op-aset+ #:+op-array-len+
   #:+op-load+ #:+op-store+ #:+op-fence+
   #:+op-call+ #:+op-call-ind+ #:+op-ret+ #:+op-tailcall+
   #:+op-alloc-cons+ #:+op-gc-check+ #:+op-gc-check-n+ #:+op-gc-check-r+
   #:+op-write-barrier+ #:+op-mcgc-collect+
   #:+op-save-ctx+ #:+op-restore-ctx+ #:+op-yield+ #:+op-safepoint+ #:+op-atomic-xchg+
   #:+op-io-read+ #:+op-io-write+ #:+op-halt+
   #:+op-cli+ #:+op-sti+ #:+op-percpu-ref+ #:+op-percpu-set+
   #:+op-fn-addr+
   #:+frame-enter-sized+ #:+frame-legacy-slots+ #:+frame-max-slots+
   #:frame-enter-code-p #:frame-enter-nparams #:frame-enter-slots
   #:encode-frame-enter #:function-frame-slots
   #:+op-mul26lo+ #:+op-mul26hi+
   #:+op-w32-li+ #:+op-w32-add+ #:+op-w32-sub+ #:+op-w32-mul+ #:+op-w32-mulhu+ #:+op-w32-and+ #:+op-w32-or+ #:+op-w32-xor+ #:+op-w32-not+ #:+op-w32-shl+ #:+op-w32-shr+ #:+op-w32-sar+ #:+op-w32-rotl+ #:+op-w32-ltu+ #:+op-w32-lts+ #:+op-w32-eq+ #:+op-w32-from-fix+ #:+op-w32-hi16+ #:+op-w32-lo16+ #:+op-w32-join+ #:+op-w32-load+ #:+op-w32-store+
   #:+op-mulsplit-lo+ #:+op-mulsplit-hi+
   #:+op-mul64lo+ #:+op-mul64hi+ #:+op-acc128+
   #:+op-sap-new+ #:+op-sap-ref8+ #:+op-sap-ref32+ #:+op-sap-ref64+
   #:+op-sap-set8+ #:+op-sap-set32+ #:+op-sap-set64+ #:+op-sap-addr+
   #:+op-set-mv-count+
   #:+op-alloc-string+
   #:+op-alloc-u8+ #:+op-u8-ref+ #:+op-u8-set+
   #:+op-set-cenv+ #:+op-get-cenv+
   #:+op-set-nargs+ #:+op-get-nargs+
   #:+op-trap+
   #:+op-fadd+ #:+op-fsub+ #:+op-fmul+ #:+op-fdiv+
   #:+op-itof+ #:+op-ftoi+ #:+op-fcmp+
   ;; Instruction metadata
   #:*opcode-table* #:opcode-info #:make-opcode-info
   #:opcode-info-code #:opcode-info-name #:opcode-info-operands #:opcode-info-description
   ;; Encoding/decoding
   #:encode-instruction #:decode-instruction #:decode-instruction-mv
   #:make-mvm-buffer #:make-mvm-buffer-sized #:mvm-buffer-reserve #:mvm-buffer-take-bytes #:mvm-buffer-bytes #:mvm-buffer-used-bytes #:mvm-buffer-position #:mvm-buffer-labels
   #:mvm-emit-byte #:mvm-emit-u16 #:mvm-emit-u32 #:mvm-emit-u64
   #:mvm-emit-s16 #:mvm-emit-s32
   ;; Labels
   #:mvm-make-label #:*mvm-label-counter*
   #:mvm-emit-label #:mvm-emit-branch-to-label #:mvm-fixup-labels
   ;; Instruction constructors
   #:mvm-nop #:mvm-break
   #:mvm-mov #:mvm-li #:mvm-li-halves #:mvm-li-const #:mvm-push #:mvm-pop
   #:mvm-add #:mvm-sub #:mvm-mul #:mvm-mul-checked #:mvm-add-checked #:mvm-sub-checked #:mvm-div #:mvm-mod
   #:mvm-neg #:mvm-inc #:mvm-dec
   #:mvm-fadd #:mvm-fsub #:mvm-fmul #:mvm-fdiv
   #:mvm-itof #:mvm-ftoi #:mvm-fcmp
   #:mvm-and #:mvm-or #:mvm-xor
   #:mvm-shl #:mvm-shr #:mvm-sar #:mvm-shlv #:mvm-sarv #:mvm-ldb
   #:mvm-cmp #:mvm-test #:mvm-cmp-imm #:mvm-test-imm #:%imm32-signed
   #:mvm-br #:mvm-beq #:mvm-bne #:mvm-blt #:mvm-bge
   #:mvm-ble #:mvm-bgt #:mvm-bnull #:mvm-bnnull
   #:mvm-adds #:mvm-subs #:mvm-bvs
   #:mvm-car #:mvm-cdr #:mvm-cons #:mvm-setcar #:mvm-setcdr
   #:mvm-consp #:mvm-atom
   #:mvm-alloc-obj #:mvm-obj-ref #:mvm-obj-set
   #:mvm-obj-tag #:mvm-obj-subtag
   #:mvm-aref #:mvm-aset #:mvm-array-len
   #:+op-alloc-array+ #:mvm-alloc-array
   #:mvm-alloc-u8 #:mvm-u8-ref #:mvm-u8-set
   #:+op-alloc-f32+ #:+op-f32-ref+ #:+op-f32-set+
   #:mvm-alloc-f32 #:mvm-f32-ref #:mvm-f32-set
   #:+op-f32-load+ #:+op-f32-store+ #:+op-fround32+ #:+op-fsqrt+ #:mvm-fsqrt
   #:+op-fp-op1+ #:+op-fp-op2+ #:+op-fp-cmp+ #:+op-fp-toi+
   #:mvm-fp-op1 #:mvm-fp-op2 #:mvm-fp-cmp #:mvm-fp-toi #:+op-fpd-scale+ #:mvm-fpd-scale #:+op-fpd-li+ #:+op-fp-li+ #:mvm-fpd-li #:mvm-fp-li #:+op-fp-spill+ #:+op-fp-reload+ #:mvm-fp-spill #:mvm-fp-reload
   #:mvm-f32-load #:mvm-f32-store #:mvm-fround32
   #:+op-fp-unbox+ #:+op-fp-box+ #:+op-fp-lane-load+ #:+op-fp-lane-store+
   #:+op-fp-add+ #:+op-fp-sub+ #:+op-fp-mul+ #:+op-fp-div+
   #:mvm-fp-unbox #:mvm-fp-box #:mvm-fp-lane-load #:mvm-fp-lane-store
   #:mvm-fp-add #:mvm-fp-sub #:mvm-fp-mul #:mvm-fp-div
   #:+op-fpd-lane-load+ #:+op-fpd-lane-store+ #:mvm-fpd-lane-load #:mvm-fpd-lane-store
   #:+op-u64-bin+ #:+op-u64-sh+ #:+op-u64-from-fix+ #:+op-u64-to-gpr+ #:+op-u64-li+
   #:+op-u64-lane-load+ #:+op-u64-lane-store+ #:+op-u64-cmp+ #:+op-u64-cast+
   #:mvm-u64-bin #:mvm-u64-sh #:mvm-u64-from-fix #:mvm-u64-to-gpr #:mvm-u64-li
   #:mvm-u64-lane-load #:mvm-u64-lane-store #:mvm-u64-cmp #:mvm-u64-cast
   #:+op-fpd-unbox+ #:+op-fpd-box+ #:+op-fpd-add+ #:+op-fpd-sub+ #:+op-fpd-mul+ #:+op-fpd-div+ #:+op-fpd-itof+ #:+op-fpd-lt+ #:+op-fpd-le+
   #:mvm-fpd-unbox #:mvm-fpd-box #:mvm-fpd-add #:mvm-fpd-sub #:mvm-fpd-mul #:mvm-fpd-div #:mvm-fpd-itof #:mvm-fpd-lt #:mvm-fpd-le
   #:+op-v4-lane-load+ #:+op-v4-lane-store+ #:+op-v4-dup+ #:+op-v4-dup-lane-load+
   #:+op-v4-add+ #:+op-v4-sub+ #:+op-v4-mul+ #:+op-v4-div+
   #:mvm-v4-lane-load #:mvm-v4-lane-store #:mvm-v4-dup #:mvm-v4-dup-lane-load
   #:mvm-v4-add #:mvm-v4-sub #:mvm-v4-mul #:mvm-v4-div
   #:+op-fp-mov+ #:mvm-fp-mov
   #:+op-vi-ld+ #:+op-vi-st+ #:+op-vi-dup+ #:+op-vi-un+ #:+op-vi-shift+
   #:+op-vi-bin+ #:+op-vi-movi+ #:+op-vi-umov+ #:+op-vi-lane+
   #:+op-bulk-move+ #:+op-bulk-fill+ #:mvm-bulk-move #:mvm-bulk-fill
   #:+op-kernel+ #:mvm-kernel
   #:mvm-vi-ld #:mvm-vi-st #:mvm-vi-dup #:mvm-vi-un #:mvm-vi-shift
   #:mvm-vi-bin #:mvm-vi-movi #:mvm-vi-umov #:mvm-vi-lane
   #:mvm-load #:mvm-store #:mvm-fence
   #:mvm-call #:mvm-call-ind #:mvm-ret #:mvm-tailcall
   #:mvm-alloc-cons #:mvm-gc-check #:mvm-gc-check-n #:mvm-gc-check-r
   #:mvm-write-barrier #:mvm-mcgc-collect
   #:mvm-save-ctx #:mvm-restore-ctx #:mvm-yield #:mvm-safepoint #:mvm-atomic-xchg
   #:mvm-io-read #:mvm-io-write #:mvm-halt
   #:mvm-cli #:mvm-sti #:mvm-percpu-ref #:mvm-percpu-set
   #:mvm-fn-addr
   #:mvm-trap #:mvm-rdtsc
   #:mvm-mul26lo #:mvm-mul26hi
   #:mvm-w32-li #:mvm-w32-add #:mvm-w32-sub #:mvm-w32-mul #:mvm-w32-mulhu #:mvm-w32-and #:mvm-w32-or #:mvm-w32-xor #:mvm-w32-not #:mvm-w32-shl #:mvm-w32-shr #:mvm-w32-sar #:mvm-w32-rotl #:mvm-w32-ltu #:mvm-w32-lts #:mvm-w32-eq #:mvm-w32-from-fix #:mvm-w32-hi16 #:mvm-w32-lo16 #:mvm-w32-join #:mvm-w32-load #:mvm-w32-store
   #:mvm-mulsplit-lo #:mvm-mulsplit-hi
   #:mvm-mul64lo #:mvm-mul64hi #:mvm-acc128
   #:mvm-sap-new #:mvm-sap-ref8 #:mvm-sap-ref32 #:mvm-sap-ref64
   #:mvm-sap-set8 #:mvm-sap-set32 #:mvm-sap-set64 #:mvm-sap-addr
   ;; Tagging (from compiler.lisp, shared across modules)
   #:+tag-fixnum+ #:+tag-cons+ #:+tag-object+ #:+tag-immediate+ #:+tag-forward+
   #:+fixnum-shift+ #:tag-fixnum #:+mvm-nil+ #:+mvm-t+
   ;; Target descriptors (from target.lisp)
   #:target #:make-target #:target-name #:target-word-size #:target-endianness
   #:target-reg-map #:target-n-phys-regs #:target-callee-saved
   #:target-arg-regs #:target-scratch-regs #:target-max-inline-regs
   #:target-page-size #:target-translate-fn #:target-emit-prologue
   #:target-emit-epilogue #:target-emit-boot #:target-features
   #:*target-x86-64* #:*target-riscv64* #:*target-aarch64*
   #:*target-ppc64* #:*target-i386* #:*target-68k* #:*target-riscv32*
   #:register-target #:find-target #:list-targets
   #:target-vreg-to-phys #:target-vreg-spills-p #:target-spill-offset
   ;; Compiler (from compiler.lisp)
   #:compiled-module #:make-compiled-module
   #:compiled-module-bytecode #:compiled-module-function-table
   #:compiled-module-constant-table
   #:function-info #:make-function-info
   #:function-info-name #:function-info-param-count
   #:function-info-bytecode-offset #:function-info-bytecode-length
   #:mvm-compile-toplevel #:mvm-compile-function #:mvm-compile-all
   #:register-mvm-bootstrap-macros #:mvm-define-macro
   #:disassemble-module #:disassemble-mvm #:test-mvm-compiler
   ;; Interpreter (from interp.lisp)
   #:mvm-interpret #:mvm-run-function #:mvm-interp-test
   ;; Cross-compilation (from cross.lisp)
   #:mvm-module #:make-mvm-module
   #:mvm-module-name #:mvm-module-bytecode #:mvm-module-function-table
   #:mvm-module-constant-table #:mvm-module-source-text
   #:mvm-function-info #:make-mvm-function-info
   #:mvm-function-info-name #:mvm-function-info-name-hash
   #:mvm-function-info-native-offset #:mvm-function-info-native-length
   #:kernel-image #:kernel-image-image-bytes #:kernel-image-entry-point
   #:kernel-image-native-code #:kernel-image-boot-code
   #:compile-source-to-module #:translate-module-to-native
   #:assemble-kernel-image #:build-image #:write-kernel-image
   #:test-cross-compilation #:read-all-forms #:read-all-forms-with-locations #:compute-name-hash
   #:compiled-module-to-mvm-module
   ;; Translator installers
   #:install-riscv-translator #:install-aarch64-translator
   #:install-ppc-translator #:install-68k-translator))

(in-package :modus.mvm)

;;; ============================================================
;;; Virtual Register Definitions
;;; ============================================================
;;;
;;; 16 virtual GPRs + special registers.
;;; Each architecture maps these to physical registers; extras spill.
;;;
;;; V0-V3:  argument registers
;;; V4-V15: general purpose
;;; VR:     return value
;;; VA:     alloc pointer
;;; VL:     alloc limit
;;; VN:     NIL constant
;;; VSP:    stack pointer
;;; VFP:    frame pointer
;;; VPC:    virtual program counter

;; GPR registers (4-bit encoded, 0-15)
(defconstant +vreg-v0+  0)
(defconstant +vreg-v1+  1)
(defconstant +vreg-v2+  2)
(defconstant +vreg-v3+  3)
(defconstant +vreg-v4+  4)
(defconstant +vreg-v5+  5)
(defconstant +vreg-v6+  6)
(defconstant +vreg-v7+  7)
(defconstant +vreg-v8+  8)
(defconstant +vreg-v9+  9)
(defconstant +vreg-v10+ 10)
(defconstant +vreg-v11+ 11)
(defconstant +vreg-v12+ 12)
(defconstant +vreg-v13+ 13)
(defconstant +vreg-v14+ 14)
(defconstant +vreg-v15+ 15)

;; Special registers (encoded in 5-bit space, 16-22)
(defconstant +vreg-vr+  16)   ; Return value
(defconstant +vreg-va+  17)   ; Alloc pointer
(defconstant +vreg-vl+  18)   ; Alloc limit
(defconstant +vreg-vn+  19)   ; NIL constant
(defconstant +vreg-vsp+ 20)   ; Stack pointer
(defconstant +vreg-vfp+ 21)   ; Frame pointer
(defconstant +vreg-vpc+ 22)   ; Virtual program counter

(defparameter *vreg-names*
  #("V0" "V1" "V2" "V3" "V4" "V5" "V6" "V7"
    "V8" "V9" "V10" "V11" "V12" "V13" "V14" "V15"
    "VR" "VA" "VL" "VN" "VSP" "VFP" "VPC"))

(defun vreg-name (reg)
  "Return printable name for virtual register"
  (if (< reg (length *vreg-names*))
      (aref *vreg-names* reg)
      (format nil "V?~D" reg)))

(defun vreg-gpr-p (reg)
  "Is REG a general-purpose register (V0-V15)?"
  (<= 0 reg 15))

(defun vreg-special-p (reg)
  "Is REG a special register?"
  (>= reg 16))

(defun vreg-arg-p (reg)
  "Is REG an argument register (V0-V3)?"
  (<= 0 reg 3))

;;; ============================================================
;;; Opcode Definitions
;;; ============================================================
;;;
;;; Operand types:
;;;   :reg    - 5-bit register encoding (packed into bytes)
;;;   :imm8   - 8-bit immediate
;;;   :imm16  - 16-bit immediate
;;;   :imm32  - 32-bit immediate
;;;   :imm64  - 64-bit immediate
;;;   :off32  - 32-bit signed branch offset
;;;   :width  - 2-bit memory width (0=u8, 1=u16, 2=u32, 3=u64)

;; Special / NOP
(defconstant +op-nop+    #x00)
(defconstant +op-break+  #x01)
(defconstant +op-trap+   #x02)  ; (trap code:imm16)

;; Data movement
(defconstant +op-mov+    #x10)  ; (mov Vd Vs) - 2 reg operands
(defconstant +op-li+     #x11)  ; (li Vd imm64) - reg + 64-bit immediate
(defconstant +op-push+   #x12)  ; (push Vs) - 1 reg operand
(defconstant +op-pop+    #x13)  ; (pop Vd) - 1 reg operand
(defconstant +op-li-const+ #x14) ; (li-const Vd idx:imm64) - load tagged address
                                 ; of constant-pool entry [idx]; resolved at
                                 ; image-assembly time once pool address known.
                                 ; Wire-compatible with LI in encoded size (10 B),
                                 ; differs only in semantics: translator emits a
                                 ; placeholder absolute load and records a patch.
(defconstant +op-li-addr+ #x15)  ; (li-addr Vd addr:imm64) - LI of an address in
                                 ; the image's own layout (raw word).  Wire- and
                                 ; value-identical to LI; the mark lets the AArch64
                                 ; translator form it PC-relative (*a64-pcrel*).
(defconstant +op-li-taddr+ #x16) ; (li-taddr Vd addr:imm64) - the same address as
                                 ; a FIXNUM: loads addr<<1.  Emitted only by a
                                 ; PC-relative AArch64 build (compiler.lisp
                                 ; PCREL-LAYOUT-ADDR-P); no other back-end has it.

;; Arithmetic (tagged fixnum fast path)
(defconstant +op-add+    #x20)  ; (add Vd Va Vb) - 3 reg
(defconstant +op-sub+    #x21)  ; (sub Vd Va Vb) - 3 reg
(defconstant +op-mul+    #x22)  ; (mul Vd Va Vb) - 3 reg
(defconstant +op-div+    #x23)  ; (div Vd Va Vb) - 3 reg
(defconstant +op-mod+    #x24)  ; (mod Vd Va Vb) - 3 reg
(defconstant +op-neg+    #x25)  ; (neg Vd Vs) - 2 reg
(defconstant +op-inc+    #x26)  ; (inc Vd) - 1 reg
(defconstant +op-dec+    #x27)  ; (dec Vd) - 1 reg

;; Bitwise
(defconstant +op-and+    #x28)  ; (and Vd Va Vb) - 3 reg
(defconstant +op-or+     #x29)  ; (or Vd Va Vb) - 3 reg
(defconstant +op-xor+    #x2A)  ; (xor Vd Va Vb) - 3 reg
(defconstant +op-shl+    #x2B)  ; (shl Vd Vs imm8) - 2 reg + imm8
(defconstant +op-shr+    #x2C)  ; (shr Vd Vs imm8) - 2 reg + imm8
(defconstant +op-sar+    #x2D)  ; (sar Vd Vs imm8) - 2 reg + imm8
(defconstant +op-shlv+   #x2F)  ; (shlv Vd Vs Vc) - 3 reg, shift left by register
(defconstant +op-sarv+   #x32)  ; (sarv Vd Vs Vc) - 3 reg, arithmetic shift right by register
(defconstant +op-ldb+    #x2E)  ; (ldb Vd Vs pos:imm8 size:imm8) - 2 reg + 2 imm8

;; Comparison
(defconstant +op-cmp+    #x30)  ; (cmp Va Vb) - 2 reg (sets flags)
(defconstant +op-test+   #x31)  ; (test Va Vb) - 2 reg (AND, sets flags)
;; The IMMEDIATE forms: compare / AND-test register Va's tagged word with a
;; 32-bit immediate, SIGN-EXTENDED to the word.  The operand is encoded as
;; :imm32 (decoded unsigned -- :off32 means "branch offset" to every
;; branch-target scanner); each consumer sign-extends it.  A constant operand
;; used to take a temp register of its own, and on x64 (9 physical vregs) the
;; temps of a nested expression spill, so (logand x 1)-style tag tests became
;; a stack store, a reload through RAX and a push/pop around it.
(defconstant +op-cmp-imm+  #x33)  ; (cmp-imm Va imm32) - sets flags as CMP
(defconstant +op-test-imm+ #x34)  ; (test-imm Va imm32) - sets flags as TEST
;; IMMEDIATE OPERANDS (%IR-FOLD-IMMEDIATES): the word of an even (fixnum-tagged)
;; constant in place of a register an LI filled -- the constant was
;; rematerialized at every use, two to four instructions each (aarch64 only).
(defconstant +op-add-imm+ #x35)   ; (add-imm Vd Va imm32) - Va + sign-extended imm32
(defconstant +op-and-imm+ #x36)   ; (and-imm Vd Va imm64) - Va AND imm64
(defconstant +op-or-imm+  #x37)   ; (or-imm Vd Va imm64)
(defconstant +op-xor-imm+ #x38)   ; (xor-imm Vd Va imm64)

;; Branch
(defconstant +op-br+     #x40)  ; (br off32) - unconditional
(defconstant +op-beq+    #x41)  ; (beq off32) - branch if equal
(defconstant +op-bne+    #x42)  ; (bne off32) - branch if not equal
(defconstant +op-blt+    #x43)  ; (blt off32) - branch if less than
(defconstant +op-bge+    #x44)  ; (bge off32) - branch if greater or equal
(defconstant +op-ble+    #x45)  ; (ble off32) - branch if less or equal
(defconstant +op-bgt+    #x46)  ; (bgt off32) - branch if greater than
(defconstant +op-bnull+  #x47)  ; (bnull Vs off32) - branch if nil
(defconstant +op-bnnull+ #x48)  ; (bnnull Vs off32) - branch if non-nil

;; List operations (tagged, type-checking)
(defconstant +op-car+    #x50)  ; (car Vd Vs) - 2 reg
(defconstant +op-cdr+    #x51)  ; (cdr Vd Vs) - 2 reg
(defconstant +op-cons+   #x52)  ; (cons Vd Va Vb) - 3 reg (allocating)
(defconstant +op-setcar+  #x53) ; (setcar Vd Vs) - 2 reg (with write barrier)
(defconstant +op-setcdr+  #x54) ; (setcdr Vd Vs) - 2 reg (with write barrier)
(defconstant +op-consp+  #x55)  ; (consp Vd Vs) - 2 reg (type check → boolean)
(defconstant +op-atom+   #x56)  ; (atom Vd Vs) - 2 reg

;; Object operations
(defconstant +op-alloc-obj+  #x60)  ; (alloc-obj Vd size:imm16 subtag:imm8) - reg + imm16 + imm8
(defconstant +op-obj-ref+    #x61)  ; (obj-ref Vd Vobj idx:imm8) - 2 reg + imm8
(defconstant +op-obj-set+    #x62)  ; (obj-set Vobj idx:imm8 Vs) - 2 reg + imm8
(defconstant +op-obj-tag+    #x63)  ; (obj-tag Vd Vs) - 2 reg
(defconstant +op-obj-subtag+ #x64)  ; (obj-subtag Vd Vs) - 2 reg
(defconstant +op-aref+       #x65)  ; (aref Vd Vobj Vidx) - 3 reg, variable-index array load
(defconstant +op-aset+       #x66)  ; (aset Vobj Vidx Vs) - 3 reg, variable-index array store
(defconstant +op-array-len+  #x67)  ; (array-len Vd Vobj) - 2 reg, extract element count
(defconstant +op-alloc-array+ #x68) ; (alloc-array Vd Vcount) - 2 reg, dynamic array allocation

;; Memory (raw, for drivers/hardware)
(defconstant +op-load+   #x70)  ; (load Vd Vaddr width:imm8) - 2 reg + width
(defconstant +op-store+  #x71)  ; (store Vaddr Vs width:imm8) - 2 reg + width
(defconstant +op-fence+  #x72)  ; (fence) - no operands

;; Function calling
(defconstant +op-call+      #x80)  ; (call target:imm32) - function index/offset
(defconstant +op-call-ind+  #x81)  ; (call-ind Vs) - 1 reg
(defconstant +op-ret+       #x82)  ; (ret) - no operands
(defconstant +op-tailcall+  #x83)  ; (tailcall target:imm32) - function index/offset

;; GC and allocation
(defconstant +op-alloc-cons+    #x88)  ; (alloc-cons Vd) - 1 reg
(defconstant +op-gc-check+      #x89)  ; (gc-check) - no operands
(defconstant +op-write-barrier+ #x8A)  ; (write-barrier Vobj) - 1 reg
(defconstant +op-mcgc-collect+  #x8B)  ; (mcgc-collect) - no operands; force a page GC
(defconstant +op-gc-check-n+    #x8C)  ; (gc-check-n nbytes:imm32) - SIZE-AWARE check
;;; +op-gc-check-n+ is the size-aware form of +op-gc-check+ and exists because
;;; the size-BLIND one is a latent heap-overrun.  Plain :gc-check compares the
;;; allocation pointer against the limit BEFORE an allocation whose size it
;;; does not know, so the alloc that follows a passing check can overshoot the
;;; limit by up to that object's entire size.  That is the only reason the
;;; 16 MB +linux-*-gc-guard+ bands exist, and a single allocation larger than
;;; the guard still runs off the end of the mmap — already the root cause of a
;;; three-symptom bug on the bare-metal Pi.
;;;
;;; The sized form lets a translator test the POST-allocation pointer
;;; (`add scratch, VA, nbytes; cmp scratch, VL`), which SBCL does on both x86
;;; and arm64 (src/compiler/x86/alloc.lisp, src/compiler/arm64/macros.lisp —
;;; they fuse the bump into the check).  See ALLOC-CHECK-PLAN.md.
;;;
;;; NBYTES is the FULL allocation size in bytes, already 16-byte aligned —
;;; i.e. what the allocator will actually advance VA by, not the slot count.
;;; imm32 rather than imm16 because a big-bignum limb array can exceed 64 KB.
;;;
;;; SUPERSET PROPERTY (do not break this): for any nbytes > 0, VA+nbytes >= VL
;;; whenever VA >= VL, so this check fires strictly more often than the
;;; unsized one.  Emitting it can therefore never MISS a collection the old
;;; check would have caught, which is what makes it safe to land while the
;;; guard bands are still in place.
(defconstant +op-gc-check-r+    #x8D)  ; (gc-check-r Vcount kind:imm8)
;;; The RUNTIME-size sibling of +op-gc-check-n+, for allocations whose size is
;;; only known at run time — :alloc-array/:alloc-string (per-slot) and
;;; :alloc-u8/:sap-new (per-byte).  These are exactly the "single allocation
;;; larger than the guard still overruns" residual CLAUDE.md documents: a
;;; >16MB string blows past the x64/i386 guard band, and on the un-guarded
;;; aarch64-Linux heap a >512-byte one did.
;;;
;;; Vcount holds the element count in the SAME representation the following
;;; allocator expects — the conventions differ PER OPCODE and getting this
;;; wrong under-checks (half the size), violating the superset property:
;;;   KIND 0 (:alloc-array/:alloc-string): count is UNTAGGED — the compiler
;;;     SAR's it before the check (translate-x64 +op-alloc-array+ docstring:
;;;     "Vcount: UNTAGGED element count (compiler SAR'd it)").
;;;     bytes ~ count*8 + 32  (>= align16((count+2)*8))
;;;   KIND 1 (:alloc-u8): count is TAGGED — that allocator untags it itself.
;;;     bytes ~ count/2 + 32  (>= align16(count/2 + 16))
;;; :sap-new is NOT covered: its two compiler sites disagree about tagging
;;; AND emit no :gc-check at all today (a pre-existing unchecked-allocation
;;; gap — see the task list).
;;; Both formulas OVERESTIMATE by up to 16 bytes rather than align exactly —
;;; an overestimate preserves the superset property at less translator cost
;;; (no AND-immediate, which aarch64 encodes awkwardly).

;; Actor/concurrency
(defconstant +op-save-ctx+    #x90)  ; (save-ctx) - no operands
(defconstant +op-restore-ctx+ #x91)  ; (restore-ctx) - no operands
(defconstant +op-yield+       #x92)  ; (yield) - no operands
(defconstant +op-safepoint+   #x97)  ; (safepoint) - a YIELD that may also PARK
(defconstant +op-atomic-xchg+ #x93)  ; (atomic-xchg Vd Vaddr Vs) - 3 reg

;; System/platform
(defconstant +op-io-read+    #xA0)  ; (io-read Vd port:imm16 width:imm8)
(defconstant +op-io-write+   #xA1)  ; (io-write port:imm16 Vs width:imm8)
(defconstant +op-halt+       #xA2)  ; (halt) - no operands
(defconstant +op-cli+        #xA3)  ; (cli) - disable interrupts
(defconstant +op-sti+        #xA4)  ; (sti) - enable interrupts
(defconstant +op-percpu-ref+ #xA5)  ; (percpu-ref Vd offset:imm16) - reg + imm16
(defconstant +op-percpu-set+ #xA6)  ; (percpu-set offset:imm16 Vs) - imm16 + reg
(defconstant +op-fn-addr+   #xA7)  ; (fn-addr Vd target:imm32) - load tagged function address

;; W32: native 32-bit words on the 30-bit targets (docs/w32.md, spec 4.4).
;; A W32 operand is an UNTAGGED 32-bit machine word in an ordinary GPR vreg.
;; Emitted only when the compilation's target is w32-capable (CT-W32-CAPABLE-P)
;; -- never on a 64-bit target -- and only where no GC point separates a raw
;; word from its last use (spec C3).  Semantics: interp.lisp, %W32-BINOP & co.
(defconstant +op-w32-li+ #x69)  ; Vd = imm32 (raw word)
(defconstant +op-w32-add+ #x6A)  ; (a + b) mod 2^32
(defconstant +op-w32-sub+ #x6B)  ; (a - b) mod 2^32
(defconstant +op-w32-mul+ #x6C)  ; (a * b) mod 2^32
(defconstant +op-w32-mulhu+ #x6D)  ; floor(a*b / 2^32), unsigned
(defconstant +op-w32-and+ #x6E)  ; a AND b
(defconstant +op-w32-or+ #x6F)  ; a OR b
(defconstant +op-w32-xor+ #x73)  ; a XOR b
(defconstant +op-w32-not+ #x74)  ; NOT a
(defconstant +op-w32-shl+ #x75)  ; (a << n) mod 2^32, n 0..31
(defconstant +op-w32-shr+ #x76)  ; a >> n logical, n 0..31
(defconstant +op-w32-sar+ #x77)  ; a >> n arithmetic, n 0..31
(defconstant +op-w32-rotl+ #x78)  ; rotate left by n, n 0..31
(defconstant +op-w32-ltu+ #x79)  ; tagged fixnum 1/0: a < b unsigned
(defconstant +op-w32-lts+ #x7A)  ; tagged fixnum 1/0: a < b signed
(defconstant +op-w32-eq+ #x7B)  ; tagged fixnum 1/0: a = b
(defconstant +op-w32-from-fix+ #x7C)  ; tagged fixnum Vs -> its value mod 2^32
(defconstant +op-w32-hi16+ #x7D)  ; tagged fixnum of bits 31..16
(defconstant +op-w32-lo16+ #x7E)  ; tagged fixnum of bits 15..0
(defconstant +op-w32-join+ #x7F)  ; Vhi, Vlo tagged fixnums 0..65535 -> hi*2^16+lo
(defconstant +op-w32-load+ #x84)  ; 32 bits at raw Vaddr+off, CPU order, raw
(defconstant +op-w32-store+ #x85)  ; (w32-store Vaddr Vs off): 32 raw bits at raw Vaddr+off

;; Wide multiply with 26-bit split (for crypto field arithmetic on 32-bit targets)
(defconstant +op-mul26lo+  #xA8)  ; (mul26lo Vd Va Vb) - low 26 bits of untag(Va)*untag(Vb), tagged
(defconstant +op-mul26hi+  #xA9)  ; (mul26hi Vd Va Vb) - bits 26+ of untag(Va)*untag(Vb), tagged

;; Wide multiply split at an IMMEDIATE bit K (64-bit targets).  The product is
;; the full SIGNED 128-bit untag(Va)*untag(Vb); LO is its bits [0,K) and HI is
;; the product arithmetically shifted right by K, both retagged.  This is what
;; radix-2^51 / 2^52 field arithmetic (X25519, Ed25519, secp256k1) needs to keep
;; every limb product a pair of FIXNUMS instead of a ~110-bit bignum.  Contract:
;; 1 <= K <= 62 and HI fits a fixnum; LO always does.
(defconstant +op-mulsplit-lo+ #x9E) ; (mulsplit-lo Vd Va Vb k) - bits [0,k) of the product, tagged
(defconstant +op-mulsplit-hi+ #x9F) ; (mulsplit-hi Vd Va Vb k) - product >> k (arithmetic), tagged

;; Raw 64-bit multiply (for donna64 crypto on 64-bit targets)
;; All values are raw u64 (no tag/untag) — use with mem-ref :u64
(defconstant +op-mul64lo+  #xAA)  ; (mul64lo Vd Va Vb) - low 64 bits of Va*Vb, raw
(defconstant +op-mul64hi+  #xAB)  ; (mul64hi Vd Va Vb) - high 64 bits of Va*Vb, raw
(defconstant +op-acc128+   #xAC)  ; (acc128 Vaddr Vlo Vhi) - mem128[Vaddr] += Vhi:Vlo
(defconstant +op-mul-checked+ #xAD)  ; tagged * with bignum overflow promotion
(defconstant +op-add-checked+ #xAE)  ; tagged + with bignum overflow promotion
(defconstant +op-sub-checked+ #xAF)  ; tagged - with bignum overflow promotion

;; SAP (System Area Pointer) — raw address wrapper for FFI
(defconstant +op-sap-new+    #xB0)  ; (sap-new Vd Vaddr) - alloc SAP, store raw addr
(defconstant +op-sap-ref8+   #xB1)  ; (sap-ref8 Vd Vsap Voff) - load u8 → tagged
(defconstant +op-sap-ref32+  #xB2)  ; (sap-ref32 Vd Vsap Voff) - load u32 → tagged
(defconstant +op-sap-ref64+  #xB3)  ; (sap-ref64 Vd Vsap Voff) - load u64 → raw
(defconstant +op-sap-set8+   #xB4)  ; (sap-set8 Vsap Voff Vval) - store byte (val tagged)
(defconstant +op-sap-set32+  #xB5)  ; (sap-set32 Vsap Voff Vval) - store u32 (val tagged)
(defconstant +op-sap-set64+  #xB6)  ; (sap-set64 Vsap Voff Vval) - store u64 (val raw)
(defconstant +op-sap-addr+   #xB7)  ; (sap-addr Vd Vsap) - extract raw addr → Vd
(defconstant +op-set-mv-count+ #xB8) ; (set-mv-count imm8) - store count to MV-COUNT
(defconstant +op-alloc-string+ #xB9) ; (alloc-string Vd Vs) - allocate string with size in Vs
(defconstant +op-set-cenv+   #xBA)  ; (set-cenv Vs) - set closure-env register from Vs
(defconstant +op-get-cenv+   #xBB)  ; (get-cenv Vd) - read closure-env register into Vd
(defconstant +op-set-nargs+  #xBC)  ; (set-nargs imm8) - set nargs reg (RAX) before call
(defconstant +op-get-nargs+  #xBD)  ; (get-nargs Vd) - read nargs reg into Vd (callee entry)

;; IEEE 64-bit float arithmetic.  Operands are tagged float OBJECTS
;; (subtag #x60, FOUR slots: the IEEE double split into 16-bit chunks
;; 63..48 / 47..32 / 31..16 / 15..0, each stored as a tagged fixnum, so every
;; slot word is positive, low-bit-0 and fits a 32-bit machine word — see #201
;; and docs/i386-float-blocker.md).  Result is a freshly-allocated float
;; object via the bump allocator (R12 on x64).
;; Per-arch translators choose lowering: x64 uses SSE2 (movq/addsd/...);
;; other archs may emit a call to a software-float runtime helper or
;; emit-an-error if no float support is wired up.
(defconstant +op-fadd+   #xBE)  ; (fadd  Vd Va Vb) - Va + Vb, float-typed result
(defconstant +op-fsub+   #xBF)  ; (fsub  Vd Va Vb) - Va - Vb
(defconstant +op-fmul+   #xC0)  ; (fmul  Vd Va Vb) - Va * Vb
(defconstant +op-fdiv+   #xC1)  ; (fdiv  Vd Va Vb) - Va / Vb
(defconstant +op-itof+   #xC2)  ; (itof  Vd Vs)    - tagged integer → float object
(defconstant +op-ftoi+   #xC3)  ; (ftoi  Vd Vs)    - float → tagged integer (truncate)
(defconstant +op-fcmp+   #xC4)  ; (fcmp  Va Vb)    - sets flags (UCOMISD-style)
;; Overflow-detecting integer arithmetic.  Same operand shape as their
;; non-checking variants but SET the V (overflow) flag.  Pair with :bvs.
(defconstant +op-adds+   #xC5)  ; (adds  Vd Va Vb) - Vd = Va+Vb, sets V on signed overflow
(defconstant +op-subs+   #xC6)  ; (subs  Vd Va Vb) - Vd = Va-Vb, sets V on signed overflow
(defconstant +op-bvs+    #xC7)  ; (bvs   off32)    - branch if V set (last :adds/:subs overflowed)

;; Byte-packed (unsigned-byte 8) vector (subtag #x11).  Payload is N raw
;; bytes at raw+16; object size = align16(16 + N).  See runtime/tags.lisp
;; +subtag-u8-vector+.
(defconstant +op-alloc-u8+ #xC8) ; (alloc-u8 Vd Vs) - allocate u8 vector, N bytes = Vs (tagged fixnum)
(defconstant +op-u8-ref+   #xC9) ; (u8-ref Vd Varr Vidx) - load byte at raw+16+idx → tagged fixnum
(defconstant +op-u8-set+   #xCA) ; (u8-set Varr Vidx Vval) - store low byte of Vval (tagged) at raw+16+idx
;; Packed single-float vector (subtag #x12): header count = ELEMENTS, 4 bytes
;; each at raw+16, object size = align16(16 + 4N).  f32-ref/f32-set move the
;; raw IEEE32 bits as a tagged fixnum; boxing to/from a single-float object is
;; the runtime's (%bits->single / %single->bits) until floats are unboxed.
(defconstant +op-alloc-f32+ #xCB) ; (alloc-f32 Vd Vs) - allocate f32 vector of N elements = Vs (tagged)
(defconstant +op-f32-ref+   #xCC) ; (f32-ref Vd Varr Vidx) - load 32 bits at raw+16+4*idx → tagged fixnum
(defconstant +op-f32-set+   #xCD) ; (f32-set Varr Vidx Vval) - store low 32 bits of Vval (tagged) at raw+16+4*idx
;; Native lane <-> boxed float conversions (no Lisp-side bit twiddling):
(defconstant +op-f32-load+  #xCE) ; (f32-load Vd Varr Vidx) - lane → fcvt s→d → fresh boxed single-float (#x64)
(defconstant +op-f32-store+ #xCF) ; (f32-store Varr Vidx Vval) - boxed float payload → fcvt d→s → lane
(defconstant +op-fround32+  #xD0) ; (fround32 Vd Vs) - boxed float → rounded to single precision → fresh boxed single
;; Unboxed single-float register class (SIMD plan, layer 1b part 2b).  An
;; FP vreg F0..F5 is an index into a SEPARATE pool: xmm2..xmm7 on x64,
;; s2..s7 on aarch64 (both caller-saved and clear of the fadd scratch
;; xmm0/1, d0/1).  Values are UNBOXED IEEE single-precision; every op
;; rounds to single, which is CL single-float semantics.  FP vregs live only
;; inside a call-free expression tree (a call clobbers them).
(defconstant +op-fp-unbox+      #xD1) ; (fp-unbox Fd Vsrc)         boxed float → single in Fd
(defconstant +op-fp-box+        #xD2) ; (fp-box Vd Fs)             single in Fs → fresh boxed single-float (allocates)
(defconstant +op-fp-lane-load+  #xD3) ; (fp-lane-load Fd Varr Vidx) packed f32 lane → Fd (no conversion)
(defconstant +op-fp-lane-store+ #xD4) ; (fp-lane-store Varr Vidx Fs) Fs → packed f32 lane
(defconstant +op-fp-add+        #xD5) ; (fp-add Fd Fa Fb)          single-precision arithmetic
(defconstant +op-fp-sub+        #xD6)
(defconstant +op-fp-mul+        #xD7)
(defconstant +op-fp-div+        #xD8)
;; f32x4 VECTOR class (SIMD plan, layer 2a): the same FP vregs F0..F5 hold a
;; 128-bit vector (xmm2..7 / v2..7.4s).  A vector's BOXED form is a packed
;; single-float vector of length 4 (subtag #x12), so box/unbox are lane ops.
(defconstant +op-v4-lane-load+     #xD9) ; (v4-lane-load Fd Varr Vidx)   4 lanes from index (unaligned)
(defconstant +op-v4-lane-store+    #xDA) ; (v4-lane-store Varr Vidx Fs)
(defconstant +op-v4-dup+           #xDB) ; (v4-dup Fd Fs)                scalar single in Fs → all 4 lanes
(defconstant +op-v4-dup-lane-load+ #xDC) ; (v4-dup-lane-load Fd Varr Vidx) lane idx → all 4 lanes
(defconstant +op-v4-add+           #xDD) ; (v4-<op> Fd Fa Fb)            elementwise single precision
(defconstant +op-v4-sub+           #xDE)
(defconstant +op-v4-mul+           #xDF)
(defconstant +op-v4-div+           #xE0)
(defconstant +op-fp-mov+           #xE1) ; (fp-mov Fd Fs)  full 128-bit register copy (scalar or vector)
;;; Unboxed DOUBLE-float FP register class: the single-float ops above, in double
;;; precision.  An FP vreg holds one IEEE double; nothing is live across a call.
;; PACKED DOUBLE-FLOAT VECTOR lanes (subtag #x18): 8 bytes at data + 8*idx, the tagged
;; pointer + 4*TAGGED-idx + 7.  Moved as raw bits between the vector and an FP vreg (no
;; box, no conversion); x86-64, aarch64 and the interpreter only.
(defconstant +op-fpd-lane-load+  #x98) ; (fpd-lane-load Fd Varr Vidx)  packed f64 lane -> double in Fd
(defconstant +op-fpd-lane-store+ #x99) ; (fpd-lane-store Varr Vidx Fs) double in Fs -> packed f64 lane
;; UNBOXED (UNSIGNED-BYTE 64) in an FP vreg: the raw word in the low 64 bits of an XMM / D
;; register, where no collector looks.  The interpreter holds the integer itself.  x86-64,
;; aarch64 and the interpreter only (compiler.lisp %U64-LANES-NATIVE-P).
(defconstant +op-u64-bin+        #x9A) ; (u64-bin Fd Fa Fb op)  op: 0 add 1 sub 2 xor 3 and 4 or 5 mul 6 umulh
                                       ;   7 shl 8 shr 9 ror 10 rol (count = Fb mod 64) 11 smulh; all mod 2^64
(defconstant +op-u64-sh+         #x9B) ; (u64-sh Fd Fa op n)     op: 0 shl 1 shr 2 ror, by the constant N (1..63)
(defconstant +op-u64-from-fix+   #x9C) ; (u64-from-fix Fd Vs)    Fd <- the fixnum Vs, untagged (mod 2^64)
(defconstant +op-u64-to-gpr+     #x9D) ; (u64-to-gpr Vd Fs k)    k 1: Fs as a fixnum (Fs < 2^62); 2: its high
                                       ;   32 bits, 3: its low 32 bits, 4: its low 62, 5: its top 2,
                                       ;   each a fixnum
(defconstant +op-u64-li+         #x8E) ; (u64-li Fd hi lo)       Fd <- hi:lo
(defconstant +op-u64-lane-load+  #x8F) ; (u64-lane-load Fd Varr Vidx)  packed u64 lane (#x14) -> Fd
(defconstant +op-u64-lane-store+ #x86) ; (u64-lane-store Varr Vidx Fs) Fs -> packed u64 lane
(defconstant +op-u64-cast+       #x57) ; (u64-cast Fd Fs k)       k 0: Fd <- the double whose bits are the word Fs; 1: the reverse
(defconstant +op-u64-cmp+        #x87) ; (u64-cmp Vd Fa Fb op)   fixnum 1/0: op 0 Fa = Fb, 1 Fa < Fb unsigned
(defconstant +op-fpd-unbox+ #xEB) ; (fpd-unbox Fd Vsrc)  boxed float payload -> double in Fd
(defconstant +op-fpd-box+   #xEC) ; (fpd-box Vd Fs)      double in Fs -> fresh boxed double-float (allocates)
(defconstant +op-fpd-add+   #xED) ; (fpd-add Fd Fa Fb)   double-precision arithmetic
(defconstant +op-fpd-sub+   #xEE)
(defconstant +op-fpd-mul+   #xEF)
(defconstant +op-fpd-div+   #xF0)
(defconstant +op-fpd-itof+  #xF1) ; (fpd-itof Fd Vsrc)   tagged fixnum -> double in Fd, no box
(defconstant +op-fpd-lt+    #xF2) ; (fpd-lt Vd Fa Fb)    fixnum 1 when Fa < Fb (ordered; NaN -> 0), else 0
(defconstant +op-fsqrt+     #xF4) ; (fsqrt Vd Vs)  boxed float payload -> IEEE square root -> fresh boxed DOUBLE (allocates)
(defconstant +op-fpd-le+    #xF3) ; (fpd-le Vd Fa Fb)    fixnum 1 when Fa <= Fb (ordered), else 0
;; The FP-register ops a float tree was missing, each one FP instruction (the
;; SUB byte selects it).  Without them ABS, MIN/MAX, a single-float compare, a
;; single<->double conversion and ROUND/TRUNCATE/FLOOR/CEILING all left the
;; unboxed tree for a generic call: 40-200 ns an element, where the arithmetic
;; around them was 5.
(defconstant +op-fp-op1+    #xF5) ; (fp-op1 Fd Fs sub)     0 fabs.s 1 fabs.d 2 fcvt d<-s 3 fcvt s<-d 4 fsqrt.d
(defconstant +op-fp-op2+    #xF6) ; (fp-op2 Fd Fa Fb sub)  0 fmax.s 1 fmin.s 2 fmax.d 3 fmin.d
(defconstant +op-fp-cmp+    #xF7) ; (fp-cmp Vd Fa Fb sub)  fixnum 1 when 0: Fa < Fb  1: Fa <= Fb (singles; NaN -> 0)
(defconstant +op-fpd-li+    #xFA) ; (fpd-li Fd hi lo)    Fd <- the double with IEEE bits hi:lo
(defconstant +op-fp-li+     #xFB) ; (fp-li Fd hi lo)     Fd <- that double (exactly a single) as a single
(defconstant +op-fp-spill+  #xFC) ; (fp-spill Fs slot kind)  frame slot(s) <- Fs's bits as tagged 32-bit halves
(defconstant +op-fp-reload+ #xFD) ; (fp-reload Fd slot kind) Fd <- the bits FP-SPILL left; kind 0 single, 1 double
(defconstant +op-fpd-scale+ #xF9) ; (fpd-scale Fd Vk)    Fd <- Fd * 2^k, k a fixnum in [-1022, 1023]
(defconstant +op-fp-toi+    #xF8) ; (fp-toi Vd Fs sub)     -> fixnum: 0 round-even 1 truncate 2 floor 3 ceiling (single); +4 double
;; INTEGER LANE class (SIMD plan, layer 2b — reel's kernels): the same F vregs
;; hold 16 bytes read as u8x16 / s8x16 / s16x8 / s32x4 depending on the op.  No
;; boxed form: integer vectors exist only in registers and packed u8 arrays.
;; Each opcode is one NEON instruction; the sub-operation is an :imm8 selector so
;; the family stays small (see the translator/interpreter arms for the tables).
(defconstant +op-vi-ld+    #xE2) ; (vi-ld Fd Varr Vidx width)   width 4/8/16 bytes from a u8 array at byte index
(defconstant +op-vi-st+    #xE3) ; (vi-st Varr Vidx Fs width)
(defconstant +op-vi-dup+   #xE4) ; (vi-dup Fd Vsrc kind)         fixnum → all lanes; kind 1=16b 2=8h 4=4s
(defconstant +op-vi-un+    #xE5) ; (vi-un Fd Fs op)              0 uxtl 8b→8h  1 sqxtun 8h→8b  2 sxtl 4h→4s  3 xtn 4s→4h  4 mov
(defconstant +op-vi-shift+ #xE6) ; (vi-shift Fd Fs op n)         0 sqrshrun 8h→8b #n  1 sshr 8h  2 shl 8h  3 sshr 16b  4 sshr 4s
(defconstant +op-vi-bin+   #xE7) ; (vi-bin Fd Fa Fb op)          see *vi-bin-ops*: add/sub/mul/mla/mls/sqdmulh/uabd/cmhs/and/orr/eor/bsl/sqadd/sqsub/…
(defconstant +op-vi-movi+  #xE8) ; (vi-movi Fd kind val)         immediate 0..255 into every lane; kind 1=16b 2=8h
(defconstant +op-vi-umov+  #xE9) ; (vi-umov Vd Fs kind lane)     one lane → fixnum; kind 1=b 2=h 4=s
(defconstant +op-vi-lane+  #xEA) ; (vi-lane Fd Fa Fb op lane)    8h by-element: 0 mla 1 mls 2 mul 3 sqdmulh 4 sqrdmulh, Fb.h[lane]
;; BULK MEMORY: the element loops under REPLACE and FILL as one instruction each.
;; Elements are addressed as AREF / U8-REF address them (the translator knows its
;; own layout); KIND 0 is word slots -- the tagged value is stored as it is -- and
;; KIND 1 bytes of a u8 vector.  BULK-MOVE KIND 2 (x86-64 only; aarch64 refuses it)
;; copies packed u32 elements to RAW memory at DST+DI, DST a fixnum address, each
;; with its top byte cleared: the RFB Raw pixel row (mvm/native-pixels-x64.lisp).
;; KIND 3 (x86-64 only) copies bytes of a u8 vector to raw memory the same way: the
;; socket page copy.  KIND 4 (x86-64 only) packs u32 lanes into a u8 vector as
;; 3-byte CPIXELs, the low three bytes of each: ZRLE's raw tile.  BULK-MOVE is memmove: a same-object move upward
;; copies from the top.  Native on aarch64, x64 and ppc32 (kinds 0 and 1); the
;; interpreter arm is the reference.  Only those builds' kernels emit them (see
;; *CLI-NATIVE-BULK-SOURCE* in build-cli-common.lisp), so the other 32-bit
;; translators never see them.
(defconstant +op-bulk-move+ #x94) ; (bulk-move Vdst Vdi Vsrc Vsi Vn kind)  N elements src[si..] -> dst[di..]
(defconstant +op-bulk-fill+ #x95) ; (bulk-fill Varr Vi Vn Vval kind)       N elements from Vi := Vval
;; KERNEL: a native inner loop with a fixnum result, x86-64 only (aarch64 refuses it,
;; so a function using it falls back to the interpreter there; only the x64 build's
;; mvm/native-pixels-x64.lisp emits it).  KIND 0: Vd := how many of the N u32 lanes
;; SRC[I..] equal the u32 VAL.  KIND 1: Vd := Adler-32's (B<<16)|A after the N bytes
;; of the u8 vector SRC[I..], from VAL = (B<<16)|A, A and B below 65521.  KIND 2:
;; each of the N fixnum word slots SRC[I..] := x >= VAL ? x - VAL : -1; Vd := 0.
;; KINDS 3-5, hosted x86-64 only (mvm/x64-kernels/*.s): 3, AES counter mode (SRC = J0 ++
;; round keys, I = in, VAL = out, N = BYTES<<4 | ROUNDS); 4, GHASH (SRC = H ++ Y ++ the
;; byte-reversal mask, Y updated; I = data, N = bytes); 5, CPUID leaf 1's ECX.
(defconstant +op-kernel+ #x96)    ; (kernel Vd Vsrc Vi Vval Vn kind)

;;; ============================================================
;;; Opcode Metadata Table
;;; ============================================================
;;;
;;; Format: (opcode name operand-types description)
;;; Operand types: :reg :imm8 :imm16 :imm32 :imm64 :off32 :width

(defstruct opcode-info
  code          ; numeric opcode
  name          ; symbolic name (keyword)
  operands      ; list of operand type keywords
  description)  ; human-readable description

(defparameter *opcode-table* (make-hash-table :test 'eql))

;; mvm-eval QUOTE constant pool (in-image runtime compile ONLY).  compile-quote
;; under *mvm-eval-runtime-p* registers each quoted VALUE here (via
;; %e2-const-register in compiler.lisp) and emits `:li-const dest idx`; the
;; interpreter's op-LI-CONST loads the ORIGINAL object back, preserving QUOTE
;; identity (CLHS: quote returns its object) exactly like the tree-walker.
;; Defined HERE because mvm.lisp loads before both compiler.lisp and
;; interp.lisp in the host AND in-image source orders.  Lazy init in
;; %e2-const-register (defvar init-thunks don't run in-image — CLAUDE.md
;; limitation 7).
(defvar *e2-const-pool* nil
  "In-image mvm-eval quote pool: a simple vector, idx -> original quoted value
   (compiler.lisp %E2-CONST-REGISTER / %E2-CONST-REF).")
(defvar *e2-const-count* 0
  "Next free index in *e2-const-pool*.")

(defmacro defopcode (name code operands description)
  `(setf (gethash ,code *opcode-table*)
         (make-opcode-info :code ,code :name ,name
                           :operands ',operands
                           :description ,description)))

;; Special
(defopcode :nop    #x00 ()                    "No operation")
(defopcode :break  #x01 ()                    "Debugger breakpoint")
(defopcode :trap   #x02 (:imm16)              "Software trap")

;; Data movement
(defopcode :mov    #x10 (:reg :reg)           "Register to register move")
(defopcode :li     #x11 (:reg :imm64)         "Load 64-bit immediate (tagged)")
(defopcode :push   #x12 (:reg)                "Push register to stack")
(defopcode :pop    #x13 (:reg)                "Pop from stack to register")
(defopcode :li-const #x14 (:reg :imm64)       "Load tagged addr of constant-pool[idx]")
(defopcode :li-addr #x15 (:reg :imm64)        "Load a layout address (raw)")
(defopcode :li-taddr #x16 (:reg :imm64)       "Load a layout address as a fixnum")

;; Arithmetic
(defopcode :add    #x20 (:reg :reg :reg)      "Add tagged fixnums")
(defopcode :sub    #x21 (:reg :reg :reg)      "Subtract tagged fixnums")
(defopcode :mul    #x22 (:reg :reg :reg)      "Multiply tagged fixnums")
(defopcode :div    #x23 (:reg :reg :reg)      "Truncating divide tagged fixnums")
(defopcode :mod    #x24 (:reg :reg :reg)      "Modulus tagged fixnums")
(defopcode :neg    #x25 (:reg :reg)           "Negate tagged fixnum")
(defopcode :inc    #x26 (:reg)                "Increment tagged fixnum")
(defopcode :dec    #x27 (:reg)                "Decrement tagged fixnum")

;; Bitwise
(defopcode :band   #x28 (:reg :reg :reg)      "Bitwise AND")
(defopcode :bor    #x29 (:reg :reg :reg)      "Bitwise OR")
(defopcode :bxor   #x2A (:reg :reg :reg)      "Bitwise XOR")
(defopcode :shl    #x2B (:reg :reg :imm8)     "Shift left by immediate")
(defopcode :shr    #x2C (:reg :reg :imm8)     "Logical shift right by immediate")
(defopcode :sar    #x2D (:reg :reg :imm8)     "Arithmetic shift right by immediate")
(defopcode :shlv   #x2F (:reg :reg :reg)      "Shift left by register (VALUE-level: Vc holds a tagged count; aarch64 untags it, x64 arm still shifts by the raw word — unused there)")
(defopcode :sarv   #x32 (:reg :reg :reg)      "Arithmetic shift right by register")
(defopcode :ldb    #x2E (:reg :reg :imm8 :imm8) "Bit field extract (pos, size)")

;; Comparison
(defopcode :cmp    #x30 (:reg :reg)           "Compare two tagged values")
(defopcode :test   #x31 (:reg :reg)           "Test (AND without storing)")
(defopcode :cmp-imm  #x33 (:reg :imm32)       "Compare a tagged value with a sign-extended imm32")
(defopcode :test-imm #x34 (:reg :imm32)       "Test (AND) with a sign-extended imm32")
(defopcode :add-imm #x35 (:reg :reg :imm32)    "Add a sign-extended imm32 word")
(defopcode :and-imm #x36 (:reg :reg :imm64)    "AND with an imm64 word")
(defopcode :or-imm  #x37 (:reg :reg :imm64)    "OR with an imm64 word")
(defopcode :xor-imm #x38 (:reg :reg :imm64)    "XOR with an imm64 word")

;; Branch
(defopcode :br     #x40 (:off32)              "Unconditional branch")
(defopcode :beq    #x41 (:off32)              "Branch if equal")
(defopcode :bne    #x42 (:off32)              "Branch if not equal")
(defopcode :blt    #x43 (:off32)              "Branch if less than")
(defopcode :bge    #x44 (:off32)              "Branch if greater or equal")
(defopcode :ble    #x45 (:off32)              "Branch if less or equal")
(defopcode :bgt    #x46 (:off32)              "Branch if greater than")
(defopcode :bnull  #x47 (:reg :off32)         "Branch if nil")
(defopcode :bnnull #x48 (:reg :off32)         "Branch if non-nil")

;; List operations
(defopcode :car    #x50 (:reg :reg)           "Load car (trap on non-cons)")
(defopcode :cdr    #x51 (:reg :reg)           "Load cdr (trap on non-cons)")
(defopcode :cons   #x52 (:reg :reg :reg)      "Allocate cons cell")
(defopcode :setcar #x53 (:reg :reg)           "Set car (with write barrier)")
(defopcode :setcdr #x54 (:reg :reg)           "Set cdr (with write barrier)")
(defopcode :consp  #x55 (:reg :reg)           "Type check cons → boolean")
(defopcode :atom   #x56 (:reg :reg)           "Type check atom → boolean")

;; Object operations
(defopcode :alloc-obj  #x60 (:reg :imm16 :imm8)  "Allocate object with header")
(defopcode :obj-ref    #x61 (:reg :reg :imm8)     "Load object slot")
(defopcode :obj-set    #x62 (:reg :imm8 :reg)     "Store object slot")
(defopcode :obj-tag    #x63 (:reg :reg)            "Extract 4-bit tag")
(defopcode :obj-subtag #x64 (:reg :reg)            "Extract 8-bit subtag from header")
(defopcode :aref      #x65 (:reg :reg :reg)        "Variable-index array load")
(defopcode :aset      #x66 (:reg :reg :reg)        "Variable-index array store")
(defopcode :array-len #x67 (:reg :reg)             "Extract array element count")
(defopcode :alloc-array #x68 (:reg :reg)           "Dynamic array allocation from register count")

;; Memory
(defopcode :load   #x70 (:reg :reg :imm8)     "Raw memory read (width in imm8)")
(defopcode :store  #x71 (:reg :reg :imm8)     "Raw memory write (width in imm8)")
(defopcode :fence  #x72 ()                    "Full memory barrier")

;; Function calling
(defopcode :call     #x80 (:imm32)            "Call function by index/offset")
(defopcode :call-ind #x81 (:reg)              "Indirect call via register")
(defopcode :ret      #x82 ()                  "Return from function")
(defopcode :tailcall #x83 (:imm32)            "Tail call optimization")

;; GC
(defopcode :alloc-cons    #x88 (:reg)         "Bump-allocate cons cell")
(defopcode :gc-check      #x89 ()             "Check allocation limit, GC if needed")
(defopcode :gc-check-n    #x8C (:imm32)       "Size-aware check: GC if VA+nbytes would pass VL")
(defopcode :gc-check-r    #x8D (:reg :imm8)   "Runtime-size check: GC if VA+f(count,kind) would pass VL")
(defopcode :write-barrier #x8A (:reg)         "Mark card table dirty")
(defopcode :mcgc-collect  #x8B ()             "Force a page GC (MCGC pinning); nop if pinning off")

;; Actor/concurrency
(defopcode :save-ctx    #x90 (:reg)           "Save actor context (addr in reg, result in reg)")
(defopcode :restore-ctx #x91 (:reg)           "Restore actor context (addr in reg, never returns)")
(defopcode :yield       #x92 ()               "Preemption check point")
(defopcode :safepoint   #x97 ()               "Loop back-edge that may park for stop-the-world (a YIELD where no raw word is live)")
(defopcode :atomic-xchg #x93 (:reg :reg :reg) "Atomic exchange for spinlocks")

;; System
(defopcode :io-read    #xA0 (:reg :imm16 :imm8)  "I/O port read")
(defopcode :io-write   #xA1 (:imm16 :reg :imm8)  "I/O port write")
(defopcode :halt       #xA2 ()                    "Halt CPU")
(defopcode :cli        #xA3 ()                    "Disable interrupts")
(defopcode :sti        #xA4 ()                    "Enable interrupts")
(defopcode :percpu-ref #xA5 (:reg :imm16)         "Per-CPU data read")
(defopcode :percpu-set #xA6 (:imm16 :reg)         "Per-CPU data write")
(defopcode :fn-addr   #xA7 (:reg :imm32)          "Load tagged function address")

;; W32 (docs/w32.md)
(defopcode :w32-li #x69 (:reg :imm32) "W32: Vd = imm32 (raw word)")
(defopcode :w32-add #x6A (:reg :reg :reg) "W32: (a + b) mod 2^32")
(defopcode :w32-sub #x6B (:reg :reg :reg) "W32: (a - b) mod 2^32")
(defopcode :w32-mul #x6C (:reg :reg :reg) "W32: (a * b) mod 2^32")
(defopcode :w32-mulhu #x6D (:reg :reg :reg) "W32: floor(a*b / 2^32), unsigned")
(defopcode :w32-and #x6E (:reg :reg :reg) "W32: a AND b")
(defopcode :w32-or #x6F (:reg :reg :reg) "W32: a OR b")
(defopcode :w32-xor #x73 (:reg :reg :reg) "W32: a XOR b")
(defopcode :w32-not #x74 (:reg :reg) "W32: NOT a")
(defopcode :w32-shl #x75 (:reg :reg :imm8) "W32: (a << n) mod 2^32, n 0..31")
(defopcode :w32-shr #x76 (:reg :reg :imm8) "W32: a >> n logical, n 0..31")
(defopcode :w32-sar #x77 (:reg :reg :imm8) "W32: a >> n arithmetic, n 0..31")
(defopcode :w32-rotl #x78 (:reg :reg :imm8) "W32: rotate left by n, n 0..31")
(defopcode :w32-ltu #x79 (:reg :reg :reg) "W32: tagged fixnum 1/0: a < b unsigned")
(defopcode :w32-lts #x7A (:reg :reg :reg) "W32: tagged fixnum 1/0: a < b signed")
(defopcode :w32-eq #x7B (:reg :reg :reg) "W32: tagged fixnum 1/0: a = b")
(defopcode :w32-from-fix #x7C (:reg :reg) "W32: tagged fixnum Vs -> its value mod 2^32")
(defopcode :w32-hi16 #x7D (:reg :reg) "W32: tagged fixnum of bits 31..16")
(defopcode :w32-lo16 #x7E (:reg :reg) "W32: tagged fixnum of bits 15..0")
(defopcode :w32-join #x7F (:reg :reg :reg) "W32: Vhi, Vlo tagged fixnums 0..65535 -> hi*2^16+lo")
(defopcode :w32-load #x84 (:reg :reg :imm8) "W32: 32 bits at raw Vaddr+off, CPU order, raw")
(defopcode :w32-store #x85 (:reg :reg :imm8) "W32: (w32-store Vaddr Vs off): 32 raw bits at raw Vaddr+off")

;; Wide multiply with 26-bit split (crypto field arithmetic)
(defopcode :mul26lo  #xA8 (:reg :reg :reg)        "Low 26 bits of wide multiply, tagged")
(defopcode :mul26hi  #xA9 (:reg :reg :reg)        "High bits (>>26) of wide multiply, tagged")
(defopcode :mulsplit-lo #x9E (:reg :reg :reg :imm8) "Bits [0,k) of the signed 128-bit product, tagged")
(defopcode :mulsplit-hi #x9F (:reg :reg :reg :imm8) "Signed 128-bit product >> k, tagged")
(defopcode :mul64lo  #xAA (:reg :reg :reg)        "Low 64 bits of raw multiply")
(defopcode :mul64hi  #xAB (:reg :reg :reg)        "High 64 bits of raw multiply")
(defopcode :acc128   #xAC (:reg :reg :reg)        "128-bit accumulate: mem[Va] += Vc:Vb")
(defopcode :mul-checked #xAD (:reg :reg :reg)     "Multiply, promote to bignum on overflow")
(defopcode :add-checked #xAE (:reg :reg :reg)     "Add, promote to bignum on overflow")
(defopcode :sub-checked #xAF (:reg :reg :reg)     "Subtract, promote to bignum on overflow")

;; SAP (System Area Pointer) operations
(defopcode :sap-new    #xB0 (:reg :reg)              "Allocate SAP with raw address")
(defopcode :sap-ref8   #xB1 (:reg :reg :reg)         "Load u8 from SAP+off → tagged")
(defopcode :sap-ref32  #xB2 (:reg :reg :reg)         "Load u32 from SAP+off → tagged")
(defopcode :sap-ref64  #xB3 (:reg :reg :reg)         "Load raw u64 from SAP+off")
(defopcode :sap-set8   #xB4 (:reg :reg :reg)         "Store byte to SAP+off")
(defopcode :sap-set32  #xB5 (:reg :reg :reg)         "Store u32 to SAP+off")
(defopcode :sap-set64  #xB6 (:reg :reg :reg)         "Store raw u64 to SAP+off")
(defopcode :sap-addr   #xB7 (:reg :reg)              "Extract raw address from SAP")
(defopcode :set-mv-count #xB8 (:imm8)                "Set MV count to imm8 (tagged store to MV-COUNT-ADDR)")
(defopcode :alloc-string #xB9 (:reg :reg)            "Allocate string (subtag #x31) with size in reg")
(defopcode :set-cenv     #xBA (:reg)                 "Set closure-env register from Vs (R13 on x64)")
(defopcode :get-cenv     #xBB (:reg)                 "Read closure-env register into Vd (R13 on x64)")
(defopcode :set-nargs    #xBC (:imm8)                "Set nargs register (RAX) to imm8 — caller side, before :call-indirect")
(defopcode :get-nargs    #xBD (:reg)                 "Read nargs register (RAX) into Vd — callee side, first prologue op")

;; IEEE 64-bit float arithmetic (optional — lowering is per-architecture).
(defopcode :fadd  #xBE (:reg :reg :reg) "IEEE float add  (allocates float result)")
(defopcode :fsub  #xBF (:reg :reg :reg) "IEEE float sub  (allocates float result)")
(defopcode :fmul  #xC0 (:reg :reg :reg) "IEEE float mul  (allocates float result)")
(defopcode :fdiv  #xC1 (:reg :reg :reg) "IEEE float div  (allocates float result)")
(defopcode :itof  #xC2 (:reg :reg)      "Tagged integer → IEEE float object")
(defopcode :ftoi  #xC3 (:reg :reg)      "IEEE float → tagged integer (truncate)")
(defopcode :fcmp  #xC4 (:reg :reg)      "IEEE float compare (sets flags)")
(defopcode :adds  #xC5 (:reg :reg :reg) "Add tagged fixnums, set V on signed overflow")
(defopcode :subs  #xC6 (:reg :reg :reg) "Sub tagged fixnums, set V on signed overflow")
(defopcode :bvs   #xC7 (:off32)         "Branch if last :adds/:subs overflowed")

;; Byte-packed (unsigned-byte 8) vector (subtag #x11).
(defopcode :alloc-u8 #xC8 (:reg :reg)      "Allocate u8 vector (subtag #x11), N bytes in reg")
(defopcode :u8-ref   #xC9 (:reg :reg :reg) "Load byte from u8 vector → tagged fixnum")
(defopcode :u8-set   #xCA (:reg :reg :reg) "Store byte into u8 vector (value tagged fixnum)")

;; Packed single-float vector (subtag #x12), raw IEEE32 bits in and out.
(defopcode :alloc-f32 #xCB (:reg :reg)      "Allocate f32 vector (subtag #x12), N elements in reg")
(defopcode :f32-ref   #xCC (:reg :reg :reg) "Load 32-bit lane from f32 vector → tagged fixnum bits")
(defopcode :f32-set   #xCD (:reg :reg :reg) "Store low 32 bits of tagged fixnum into f32 vector lane")
(defopcode :f32-load  #xCE (:reg :reg :reg) "Lane of f32 vector → fresh boxed single-float (allocates)")
(defopcode :f32-store #xCF (:reg :reg :reg) "Boxed float → single precision → f32 vector lane")
(defopcode :fround32  #xD0 (:reg :reg)      "Boxed float rounded to single precision → fresh boxed single (allocates)")
(defopcode :fsqrt     #xF4 (:reg :reg)      "Boxed float payload → correctly rounded square root → fresh boxed double (allocates)")
(defopcode :fp-op1    #xF5 (:reg :reg :imm8)       "FP unary: fabs.s / fabs.d / fcvt d<-s / fcvt s<-d")
(defopcode :fp-op2    #xF6 (:reg :reg :reg :imm8)  "FP binary: fmax/fmin, single and double")
(defopcode :fp-cmp    #xF7 (:reg :reg :reg :imm8)  "single compare -> fixnum 1/0 (lt, le; NaN unordered)")
(defopcode :fp-toi    #xF8 (:reg :reg :imm8)       "FP -> tagged fixnum: round-even / truncate / floor / ceiling")
(defopcode :fpd-scale #xF9 (:reg :reg)             "Double times 2^k, k a fixnum in the normal exponent range")
(defopcode :fp-spill  #xFC (:reg :imm8 :imm8)      "Frame slot(s) <- FP vreg bits, tagged halves: kind 0 single (one slot), 1 double (two), 2 four-lane vector (four)")
(defopcode :fp-reload #xFD (:reg :imm8 :imm8)      "FP vreg <- the bits FP-SPILL left in frame slot(s)")
(defopcode :fpd-li    #xFA (:reg :imm32 :imm32)    "FP vreg <- double literal from its IEEE bits (hi, lo)")
(defopcode :fp-li     #xFB (:reg :imm32 :imm32)    "FP vreg <- single literal, given as its (exact) double's bits")
(defopcode :fp-unbox      #xD1 (:reg :reg)      "Boxed float → unboxed single in FP vreg")
(defopcode :fp-box        #xD2 (:reg :reg)      "Unboxed single in FP vreg → fresh boxed single-float (allocates)")
(defopcode :fp-lane-load  #xD3 (:reg :reg :reg) "Packed f32 lane → FP vreg")
(defopcode :fp-lane-store #xD4 (:reg :reg :reg) "FP vreg → packed f32 lane")
(defopcode :fp-add        #xD5 (:reg :reg :reg) "FP vreg single add")
(defopcode :fp-sub        #xD6 (:reg :reg :reg) "FP vreg single sub")
(defopcode :fp-mul        #xD7 (:reg :reg :reg) "FP vreg single mul")
(defopcode :fp-div        #xD8 (:reg :reg :reg) "FP vreg single div")
(defopcode :v4-lane-load     #xD9 (:reg :reg :reg) "4 packed f32 lanes → FP vreg (unaligned)")
(defopcode :v4-lane-store    #xDA (:reg :reg :reg) "FP vreg → 4 packed f32 lanes")
(defopcode :v4-dup           #xDB (:reg :reg)      "scalar single in FP vreg → all 4 lanes")
(defopcode :v4-dup-lane-load #xDC (:reg :reg :reg) "one packed f32 lane → all 4 lanes of FP vreg")
(defopcode :v4-add           #xDD (:reg :reg :reg) "f32x4 add")
(defopcode :v4-sub           #xDE (:reg :reg :reg) "f32x4 sub")
(defopcode :v4-mul           #xDF (:reg :reg :reg) "f32x4 mul")
(defopcode :v4-div           #xE0 (:reg :reg :reg) "f32x4 div")
(defopcode :fp-mov           #xE1 (:reg :reg)      "FP vreg copy (128-bit)")
(defopcode :fpd-unbox        #xEB (:reg :reg)      "Boxed float -> unboxed double in FP vreg")
(defopcode :fpd-lane-load    #x98 (:reg :reg :reg) "Packed f64 lane -> double in FP vreg")
(defopcode :fpd-lane-store   #x99 (:reg :reg :reg) "Double in FP vreg -> packed f64 lane")
(defopcode :u64-bin          #x9A (:reg :reg :reg :imm8) "u64 in FP vregs: binary op mod 2^64")
(defopcode :u64-sh           #x9B (:reg :reg :imm8 :imm8) "u64 in FP vreg: shift / rotate by a constant")
(defopcode :u64-from-fix     #x9C (:reg :reg)      "Tagged fixnum -> u64 in FP vreg")
(defopcode :u64-to-gpr       #x9D (:reg :reg :imm8) "u64 in FP vreg -> fixnum (whole / high 32 / low 32)")
(defopcode :u64-li           #x8E (:reg :imm32 :imm32) "FP vreg <- u64 literal (hi, lo)")
(defopcode :u64-lane-load    #x8F (:reg :reg :reg) "Packed u64 lane -> u64 in FP vreg")
(defopcode :u64-lane-store   #x86 (:reg :reg :reg) "u64 in FP vreg -> packed u64 lane")
(defopcode :u64-cmp          #x87 (:reg :reg :reg :imm8) "GPR <- fixnum 1/0: u64 Fa = / < Fb")
(defopcode :u64-cast         #x57 (:reg :reg :imm8) "FP <- FP reinterpreted: 0 word->double, 1 double->word")
(defopcode :fpd-box          #xEC (:reg :reg)      "Unboxed double in FP vreg -> fresh boxed double-float (allocates)")
(defopcode :fpd-add          #xED (:reg :reg :reg) "FP vreg double add")
(defopcode :fpd-sub          #xEE (:reg :reg :reg) "FP vreg double sub")
(defopcode :fpd-mul          #xEF (:reg :reg :reg) "FP vreg double mul")
(defopcode :fpd-div          #xF0 (:reg :reg :reg) "FP vreg double div")
(defopcode :fpd-itof         #xF1 (:reg :reg)      "Tagged fixnum -> unboxed double in FP vreg")
(defopcode :fpd-lt           #xF2 (:reg :reg :reg) "GPR <- fixnum 1 if FP Fa < Fb (NaN unordered), else 0")
(defopcode :fpd-le           #xF3 (:reg :reg :reg) "GPR <- fixnum 1 if FP Fa <= Fb (NaN unordered), else 0")
(defopcode :vi-ld    #xE2 (:reg :reg :reg :imm8)       "u8 array bytes → FP vreg lanes (width 4/8/16)")
(defopcode :vi-st    #xE3 (:reg :reg :reg :imm8)       "FP vreg lanes → u8 array bytes (width 4/8/16)")
(defopcode :vi-dup   #xE4 (:reg :reg :imm8)            "fixnum → every lane (kind 1/2/4 bytes)")
(defopcode :vi-un    #xE5 (:reg :reg :imm8)            "lane unary: uxtl/sqxtun/sxtl/xtn/mov")
(defopcode :vi-shift #xE6 (:reg :reg :imm8 :imm8)      "lane shift by immediate: sqrshrun/sshr/shl")
(defopcode :vi-bin   #xE7 (:reg :reg :reg :imm8)       "lane binary op (table)")
(defopcode :vi-movi  #xE8 (:reg :imm8 :imm8)           "immediate byte → every lane")
(defopcode :vi-umov  #xE9 (:reg :reg :imm8 :imm8)      "one lane → fixnum")
(defopcode :vi-lane  #xEA (:reg :reg :reg :imm8 :imm8) "s16x8 by-element mla/mls/mul/sqdmulh/sqrdmulh")
(defopcode :bulk-move #x94 (:reg :reg :reg :reg :reg :imm8) "memmove N elements (kind 0 words, 1 bytes, 2 u32 / 3 bytes to raw memory, 4 u32 to CPIXELs)")
(defopcode :bulk-fill #x95 (:reg :reg :reg :reg :imm8)      "N elements := value (kind 0 words, 1 bytes)")
(defopcode :kernel    #x96 (:reg :reg :reg :reg :reg :imm8) "native loop with a result (kind 0 u32 run, 1 adler-32)")

;;; ============================================================
;;; Memory Width Constants
;;; ============================================================

(defconstant +width-u8+  0)
(defconstant +width-u16+ 1)
(defconstant +width-u32+ 2)
(defconstant +width-u64+ 3)

;;; ---- THREAD-LOCAL WIDTHS (bit 2 = "this address is in the per-thread
;;; window") -------------------------------------------------------------
;;;
;;; LOAD/STORE carry their width in an imm8, so widths 4..7 are the same four
;;; widths with one extra bit of meaning: the address operand names a slot in
;;; the PER-THREAD window (the multiple-value buffer, the handler-frame stack,
;;; the nargs slot), not a process-global one.  A back-end that has no notion
;;; of thread-local storage MUST mask the bit off and behave exactly as it does
;;; for 0..3 — which is what every back-end but hosted x86-64 does today, and
;;; is also what hosted x86-64 does when its window flag is off.  That is the
;;; property that keeps every non-threaded image byte-identical: the compiler
;;; can emit the wider code unconditionally and nothing downstream changes
;;; until a back-end opts in.
;;;
;;; WHY A WIDTH BIT AND NOT A NEW OPCODE.  The address is already in a register
;;; by the time LOAD/STORE runs, so a back-end that wants a segment override
;;; needs one prefix byte at exactly this instruction and nothing else — no new
;;; opcode number to allocate across four translators, one interpreter and the
;;; bytecode assembler, and no second copy of the addressing logic to keep in
;;; step with the first.
(defconstant +width-tls-bit+ 4)
(defconstant +width-u8-tls+  4)
(defconstant +width-u16-tls+ 5)
(defconstant +width-u32-tls+ 6)
(defconstant +width-u64-tls+ 7)

;;; ---- CONVENTION-REGION BIT (bit 3 = "this address is a VIRTUAL address in
;;; the runtime-data region") ------------------------------------------------
;;;
;;; The address operand provably names a word of the runtime-data region
;;; [+CONV-REGION-BASE+, +CONV-REGION-END+) (compiler.lisp, THE CONVENTION
;;; REGION).  The compiler has already rebased it to the region's real place,
;;; so no back-end needs to act on the bit today; it records intent, for the
;;; audit and for a base-register back-end should one ever be needed.  Unlike
;;; the TLS bit it
;;; is NOT masked by every back-end: 68k/arm32/ppc/riscv decode the width with
;;; a bare ECASE.  So the compiler only sets it when *CONV-RELATIVE* is on,
;;; and only builds whose back-end masks or implements it turn that on
;;; (hosted AArch64).  Bits 2 and 3 compose: 8..15 are 0..7 plus this bit.
(defconstant +width-conv-bit+ 8)

;;; ============================================================
;;; Bytecode Buffer
;;; ============================================================

(defstruct mvm-buffer
  ;; 128MB fixed-size, position tracks fill.  Raised from 64MB
  ;; 2026-06-10: the flet capture-transform fix turns every capturing
  ;; flet/labels into closure functions, growing the ANSI image's
  ;; native code past the old cap (INVALID-ARRAY-INDEX at 67108864 in
  ;; wrap-in-elf64-le).  Linux x64 layout headroom: image loads at
  ;; 0x400000; even 128MB tops out at ~0x8400000, well below the BSS
  ;; block at 0x10000000.
  (bytes (make-array 134217728 :element-type '(unsigned-byte 8)))  (labels (make-hash-table :test 'eql))     ; label-id → position
  (fixups nil)                               ; list of (position label-id offset-from)
  (position 0))

(defun mvm-emit-byte (buf byte)
  "Emit a single byte to the MVM bytecode buffer, growing it on demand.
   The bounds check is load-bearing: the in-image mvm-eval path compiles into
   a persistent 64K-element buffer (mvm-eval.lisp — the host 128MB default
   blows the in-image heap), and in-image AREF stores have NO bounds check.
   Without the grow, a single form whose compiled bytecode exceeds the
   capacity (asdf's big with-upgradability blocks pass 64KB) silently
   word-stores PAST the array — clobbering the buffer's own labels
   hash-table and the mvm-buffer struct allocated right after it.  That
   was the asdf-gauntlet form-76 'silent exit(0)' / form-104 'SIGSEGV
   calling a zero-filled object from APPLY' heap corruption (reproduced
   bit-identically with the GC disabled — never a GC bug)."
  (let ((pos (mvm-buffer-position buf))
        (bytes (mvm-buffer-bytes buf)))
    (when (>= pos (length bytes))
      (let ((grown (make-array (* 2 (length bytes)) :element-type '(unsigned-byte 8))))
        (dotimes (i pos)
          (setf (aref grown i) (aref bytes i)))
        (setf (mvm-buffer-bytes buf) grown)
        (setq bytes grown)))
    (setf (aref bytes pos) (logand byte #xFF))
    (setf (mvm-buffer-position buf) (+ pos 1))))

(defun mvm-buffer-used-bytes (buf)
  "Return a new array containing only the bytes emitted so far."
  (let* ((n (mvm-buffer-position buf))
         (src (mvm-buffer-bytes buf))
         (result (make-array n :element-type '(unsigned-byte 8))))
    (dotimes (i n result)
      (setf (aref result i) (aref src i)))))

;;; SIZED BUFFERS.  MAKE-MVM-BUFFER's default is a 128 MB array, so every
;;; buffer the image pipeline made -- the constant pool, the NFN table, the
;;; source blob, the boot stub, the final image, the ELF wrapper -- cost 128 MB
;;; however little it held, and a hosted builder needs room for each one twice
;;; over (a copying collector).  A caller that knows about how much it will emit
;;; says so; MVM-EMIT-BYTE still grows the array if the guess is short, and only
;;; the used prefix is ever read, so the size cannot change what is emitted.
(defun make-mvm-buffer-sized (n)
  "An MVM buffer whose byte array starts at N bytes (at least 1 KB)."
  (make-mvm-buffer :bytes (make-array (max n 1024) :element-type '(unsigned-byte 8))))

(defun mvm-buffer-reserve (buf need cap)
  "Make BUF's array hold at least NEED bytes, growing it to twice its size (at
   least NEED, at most CAP) and keeping what was emitted.  For a caller that
   knows the final size CAP but should not hold an array that size yet."
  (let ((bytes (mvm-buffer-bytes buf)))
    (when (> need (length bytes))
      (let ((new (make-array (min cap (max need (* 2 (length bytes))))
                             :element-type '(unsigned-byte 8))))
        (replace new bytes :end2 (mvm-buffer-position buf))
        (setf (mvm-buffer-bytes buf) new)))
    buf))

(defun mvm-buffer-take-bytes (buf)
  "The bytes emitted into BUF so far, for a caller that is done with BUF: the
   array itself when it is exactly full (no copy), else a copy of the prefix,
   as MVM-BUFFER-USED-BYTES.  BUF must not be emitted into afterwards, and after
   a copy it no longer holds its array: a caller's local still naming BUF would
   otherwise keep a whole image's worth of bytes live (an 82 MB final buffer
   through every wrap of the macOS CLI)."
  (if (= (mvm-buffer-position buf) (length (mvm-buffer-bytes buf)))
      (mvm-buffer-bytes buf)
      (let ((used (mvm-buffer-used-bytes buf)))
        (setf (mvm-buffer-bytes buf) (make-array 0 :element-type '(unsigned-byte 8)))
        used)))

(defun mvm-emit-u16 (buf val)
  "Emit a 16-bit value (little-endian)"
  (mvm-emit-byte buf (logand val #xFF))
  (mvm-emit-byte buf (logand (ash val -8) #xFF)))

(defun mvm-emit-s16 (buf val)
  "Emit a 16-bit signed value (little-endian): its two's-complement bytes,
   which the byte masks below take straight from a negative VAL."
  (mvm-emit-u16 buf val))

(defun mvm-emit-s32 (buf val)
  "Emit a 32-bit signed value (little-endian).  Not through (logand val
   #xFFFFFFFF): that mask is a bignum on a 30-bit tower, and the image's own
   compiler emits immediates on one."
  (mvm-emit-u32 buf val))

(defun mvm-emit-u32 (buf val)
  "Emit a 32-bit value (little-endian)"
  (mvm-emit-byte buf (logand val #xFF))
  (mvm-emit-byte buf (logand (ash val -8) #xFF))
  (mvm-emit-byte buf (logand (ash val -16) #xFF))
  (mvm-emit-byte buf (logand (ash val -24) #xFF)))

(defun mvm-emit-u64 (buf val)
  "Emit a 64-bit value (little-endian).  MVM-EMIT-U32 takes each byte with a
   shift and #xFF, so no #xFFFFFFFF mask -- a bignum on a 30-bit tower, where
   every LI the image's compiler emitted built several."
  (mvm-emit-u32 buf val)
  (mvm-emit-u32 buf (ash val -32)))

;;; ============================================================
;;; Register Encoding
;;; ============================================================
;;;
;;; Registers are packed into bytes as pairs where possible.
;;; A single register uses 1 byte (5 bits used, 3 reserved).
;;; Two registers pack into 2 bytes: [reg1:5 | reg2_hi:3] [reg2_lo:2 | pad:6]
;;; For simplicity, use 1 byte per register with 5 bits used.

(defun mvm-emit-reg (buf reg)
  "Emit a register operand (1 byte, 5 bits used)"
  (mvm-emit-byte buf (logand reg #x1F)))

(defun mvm-emit-reg-pair (buf reg1 reg2)
  "Emit two registers packed into 2 bytes"
  (mvm-emit-byte buf (logand reg1 #x1F))
  (mvm-emit-byte buf (logand reg2 #x1F)))

(defun mvm-emit-reg-triple (buf reg1 reg2 reg3)
  "Emit three registers in 3 bytes"
  (mvm-emit-byte buf (logand reg1 #x1F))
  (mvm-emit-byte buf (logand reg2 #x1F))
  (mvm-emit-byte buf (logand reg3 #x1F)))

;;; ============================================================
;;; Instruction Encoding Functions
;;; ============================================================

;;; THE INSTRUCTION SINK.  A back end that translates a module as it is compiled
;;; (the native 68k tier, mvm/jit-68k-native.lisp) needs each instruction as
;;; DECODE-INSTRUCTION would return it -- (PC OPCODE OPERANDS . NEXT-PC) -- and
;;; decoding the bytecode the compiler has just encoded is pure overhead, with
;;; bignums on a 30-bit tower for every 32- and 64-bit immediate.  While
;;; *INSN-SINK* is a cons, ENCODE-INSTRUCTION and MVM-LI-HALVES also push each
;;; instruction onto its CDR as (PC OPCODE OPERANDS NEXT-PC), operands
;;; normalised as the decoder reads them back.  NIL (the default, and every build): no cost but the test.
(defvar *insn-sink* nil)

(defun %insn-norm (type v)
  "V as DECODE-INSTRUCTION-MV returns an operand of TYPE once encoded."
  (case type
    (:reg (logand v #x1F))
    ((:imm8 :width) (logand v #xFF))
    (:imm16 (logand v #xFFFF))
    ;; the common case first: already in range, no arithmetic (no bignum)
    (:imm32 (if (and (>= v 0) (< v 536870912)) v (mod v 4294967296)))
    (:imm64 (if (and (>= v 0) (< v 536870912)) v (mod v 18446744073709551616)))
    (t v)))                                ; :off32 -- the decoder's signed value

(defun %insn-sink-add (pos opcode spec operands next)
  (let ((norm nil))
    (loop for op-type in spec for op-val in operands
          do (push (%insn-norm op-type op-val) norm))
    (rplacd *insn-sink* (cons (list pos opcode (nreverse norm) next) (cdr *insn-sink*)))))

(defvar *insn-no-bytes* nil
  "T while the sink is on: ENCODE-INSTRUCTION and MVM-LI-HALVES record each
   instruction and advance the position, but write NO bytes.  mvm-eval sets it
   for a DEFUN module the native 68k tier translates from the captured
   instructions; the bytes are made from those instructions only if something
   needs them (%BC-FILL-FROM-INSNS, mvm-eval's %BC-ENSURE-BYTES).")

(defvar *opcode-spec-vec* nil
  "OPCODE -> its operand types, a vector over 0..255 built from *OPCODE-TABLE*
   on first use: ENCODE-INSTRUCTION's lookup ran once per instruction, and on
   the Mac a GETHASH there was ~4% of a DEFUN.  (A DEFVAR's value never runs
   in-image: built lazily, as *E2-CONST-POOL* is.)")
(defvar *opcode-size-vec* nil "OPCODE -> its encoded size in bytes.")

(defun %operand-size (ty)
  (case ty ((:reg :imm8 :width) 1) (:imm16 2) ((:imm32 :off32) 4) (:imm64 8) (t 0)))

(defun %opcode-vecs ()
  (let ((specs (make-array 256 :initial-element nil))
        (sizes (make-array 256 :initial-element 1))
        (shared nil))
    (maphash (lambda (code info)
               (when (and (integerp code) (>= code 0) (< code 256))
                 ;; equal operand lists share one (a frozen core keeps only these)
                 (let ((spec (let ((o (opcode-info-operands info)))
                               (or (car (member o shared :test (function equal)))
                                   (progn (setq shared (cons o shared)) o))))
                       (n 1))
                   (dolist (ty spec) (setq n (+ n (%operand-size ty))))
                   (setf (aref specs code) spec)
                   (setf (aref sizes code) n))))
             *opcode-table*)
    (setq *opcode-size-vec* sizes)
    (setq *opcode-spec-vec* specs)))

(defun %opcode-spec (opcode)
  (let ((v *opcode-spec-vec*))
    (aref (if (simple-vector-p v) v (%opcode-vecs)) opcode)))

(defun %opcode-size (opcode)
  (let ((v *opcode-size-vec*))
    (unless (simple-vector-p v) (%opcode-vecs) (setq v *opcode-size-vec*))
    (aref v opcode)))

(defun %encode-operands (buf spec operands)
  (loop for op-type in spec
        for op-val in operands
        do (ecase op-type
             (:reg    (mvm-emit-reg buf op-val))
             (:imm8   (mvm-emit-byte buf op-val))
             (:imm16  (mvm-emit-u16 buf op-val))
             (:imm32  (mvm-emit-u32 buf op-val))
             (:imm64  (mvm-emit-u64 buf op-val))
             (:off32  (mvm-emit-s32 buf op-val))
             (:width  (mvm-emit-byte buf op-val)))))

(defun encode-instruction (buf opcode &rest operands)
  "Encode an MVM instruction into the bytecode buffer.
   OPCODE is the numeric opcode. OPERANDS are the raw values
   matching the opcode's operand specification."
  (let ((spec (%opcode-spec opcode)))
    (if *insn-sink*
        (let* ((pos (mvm-buffer-position buf)) (next (+ pos (%opcode-size opcode))))
          (%insn-sink-add pos opcode spec operands next)
          (if *insn-no-bytes*
              (setf (mvm-buffer-position buf) next)
              (progn (mvm-emit-byte buf opcode) (%encode-operands buf spec operands))))
        (progn (mvm-emit-byte buf opcode) (%encode-operands buf spec operands)))))

(defun %bc-fill-from-insns (bc insns start end)
  "Write into byte vector BC the bytes of each captured instruction (PC OPCODE
   OPERANDS NEXT-PC) of INSNS whose PC is in [START, END): what encoding them
   wrote, since a captured instruction's operands are its encoded operands as
   DECODE-INSTRUCTION reads them back (*INSN-SINK*)."
  (let ((buf (make-mvm-buffer :bytes bc :labels nil :position 0)))
    (dolist (i insns)
      (let ((pc (first i)))
        (when (and (>= pc start) (< pc end))
          (setf (mvm-buffer-position buf) pc)
          (mvm-emit-byte buf (second i))
          (%encode-operands buf (%opcode-spec (second i)) (third i)))))
    bc))

;;; ============================================================
;;; Instruction Decoding
;;; ============================================================

(defun decode-u16 (bytes pos)
  "Decode a 16-bit little-endian value"
  (logior (aref bytes pos)
          (ash (aref bytes (1+ pos)) 8)))

(defun decode-s16 (bytes pos)
  "Decode a 16-bit signed little-endian value"
  (let ((val (decode-u16 bytes pos)))
    (if (>= val #x8000)
        (- val #x10000)
        val)))

;;; DECODE-S32 branches on the top byte BEFORE it builds the value.
;;; On a 30-bit fixnum tower (68k, and every 32-bit port) a fixnum is below
;;; 2^29, so the constants #x80000000 / #x100000000 and any (ash b3 24) with
;;; b3 >= 32 are bignums -- and the old shape compared every operand against one
;;; and built every negative offset (b3 = #xFF) through four bignum operations
;;; to arrive at, say, -12.  Profiled on the Mac, that was ~20% of a DEFUN.
;;; A signed offset that fits in 30 bits now never touches a bignum; wider
;;; ones take the general path.  (DECODE-U32 already made a bignum only when
;;; the value is one: the NIL marker #xFFFFFFF0 as an imm32, 32-bit masks.)
;;; Results are identical on every target: test/decode-s32.lisp checks every
;;; top byte against the old definition.

(defun %decode-lo24 (bytes pos)
  (logior (aref bytes pos)
          (ash (aref bytes (+ pos 1)) 8)
          (ash (aref bytes (+ pos 2)) 16)))

(defun decode-u32 (bytes pos)
  "Decode a 32-bit little-endian value"
  (logior (%decode-lo24 bytes pos) (ash (aref bytes (+ pos 3)) 24)))

(defun decode-s32 (bytes pos)
  "Decode a 32-bit signed little-endian value"
  (let ((b3 (aref bytes (+ pos 3))))
    (cond ((< b3 #x20)
           (logior (%decode-lo24 bytes pos) (ash b3 24)))
          ((>= b3 #xE1)                   ; (ash -31 24) > -2^29: a fixnum
           (+ (%decode-lo24 bytes pos) (ash (- b3 256) 24)))
          (t
           (let ((val (logior (%decode-lo24 bytes pos) (ash b3 24))))
             (if (>= val #x80000000)
                 (- val #x100000000)
                 val))))))

(defun decode-u64 (bytes pos)
  "Decode a 64-bit little-endian value"
  (logior (decode-u32 bytes pos)
          (ash (decode-u32 bytes (+ pos 4)) 32)))

(defun decode-instruction-mv (bytes pos)
  "Decode an MVM instruction at POS in BYTES.
   Returns (VALUES opcode operands new-pos) where operands is a list — with NO
   wrapper cons.  The x64 hot path (the main translate loop AND scan-branch-
   targets, which BOTH decode every instruction) calls this directly to avoid
   allocating the two wrapper conses per instruction — ~2 conses x 2 decodes per
   instruction, a meaningful chunk of self-compile GC pressure."
  (when (>= pos (length bytes))
    (return-from decode-instruction-mv (values 0 nil (1+ pos))))  ; NOP, advance past OOB
  (let* ((opcode (aref bytes pos))
         ;; the spec vector when it is built (a board's freeze may drop the table)
         (spec (if (simple-vector-p *opcode-spec-vec*)
                   (aref *opcode-spec-vec* opcode)
                   (let ((info (gethash opcode *opcode-table*)))
                     (if info (opcode-info-operands info) nil))))
         (cur (1+ pos))
         (operands nil))
    (dolist (op-type spec)
      (ecase op-type
        (:reg
         (push (logand (aref bytes cur) #x1F) operands)
         (incf cur 1))
        (:imm8
         (push (aref bytes cur) operands)
         (incf cur 1))
        (:imm16
         (push (decode-u16 bytes cur) operands)
         (incf cur 2))
        (:imm32
         (push (decode-u32 bytes cur) operands)
         (incf cur 4))
        (:imm64
         (push (decode-u64 bytes cur) operands)
         (incf cur 8))
        (:off32
         (push (decode-s32 bytes cur) operands)
         (incf cur 4))
        (:width
         (push (aref bytes cur) operands)
         (incf cur 1))))
    (values opcode (nreverse operands) cur)))

(defun decode-instruction (bytes pos)
  "Decode an MVM instruction at POS in BYTES.
   Returns a (opcode operands . new-pos) cons (operands is a list).  This cons
   shape is what the non-x64 translators and the fixpoint decoders consume; the
   x64 hot path uses decode-instruction-mv to skip the wrapper cons."
  (multiple-value-bind (opcode operands new-pos) (decode-instruction-mv bytes pos)
    (cons opcode (cons operands new-pos))))

;;; ============================================================
;;; Frame-enter: parameter count and frame size
;;; ============================================================
;;; FRAME-ENTER is TRAP code N < #x100 (N = parameter count), which leaves
;;; the frame size to the back end: every port reserved a fixed 128 slots.
;;; A SIZED frame-enter is TRAP #x8000 | units<<8 | N, where the function
;;; addresses frame slots [0, units*8).  The slot index is an imm8 operand
;;; of OBJ-REF/OBJ-SET on VFP, so no function can address past slot 255 and
;;; 32 units (256 slots) covers every encodable frame.

(defconstant +frame-enter-sized+ #x8000)
(defconstant +frame-legacy-slots+ 128)
(defconstant +frame-max-slots+ 256)

(defun frame-enter-code-p (code)
  (or (< code #x100) (>= code +frame-enter-sized+)))

(defun frame-enter-nparams (code)
  (if (>= code +frame-enter-sized+) (logand code #xFF) code))

(defun frame-enter-slots (code)
  "Frame slots a FRAME-ENTER trap CODE reserves: 128 for the unsized form."
  (if (>= code +frame-enter-sized+)
      (* 8 (logand (ash code -8) #x3F))
      +frame-legacy-slots+))

(defun encode-frame-enter (nparams slots)
  "The FRAME-ENTER trap code for NPARAMS parameters and SLOTS frame slots."
  (logior +frame-enter-sized+ (ash (ash (+ slots 7) -3) 8) nparams))

(defun function-frame-slots (bytes offset)
  "Frame slots of the function whose bytecode starts at OFFSET: read from its
   leading FRAME-ENTER, or 128 when it has none or an unsized one."
  (if (and (< (+ offset 2) (length bytes))
           (= (aref bytes offset) +op-trap+))
      (let ((code (decode-u16 bytes (1+ offset))))
        (if (frame-enter-code-p code) (frame-enter-slots code) +frame-legacy-slots+))
      +frame-legacy-slots+))

;;; ============================================================
;;; Convenience Instruction Constructors
;;; ============================================================
;;; These emit specific instructions to a bytecode buffer.

;; Special
(defun mvm-nop (buf)
  (encode-instruction buf +op-nop+))

(defun mvm-break (buf)
  (encode-instruction buf +op-break+))

(defun mvm-trap (buf code)
  (encode-instruction buf +op-trap+ code))

(defun mvm-rdtsc (buf)
  "Read timestamp counter, return 64-bit cycles in VR (RAX)."
  (encode-instruction buf +op-trap+ #x0310))

;; Data movement
(defun mvm-mov (buf vd vs)
  (encode-instruction buf +op-mov+ vd vs))

(defun mvm-li (buf vd imm64)
  (encode-instruction buf +op-li+ vd imm64))

(defun mvm-li-halves (buf vd lo32 hi32)
  "Emit an op-li whose 8-byte immediate is given as two 32-bit halves (LO then
   HI, little-endian) instead of one 64-bit integer.  Byte-identical to mvm-li
   for the combined word, but the caller never forms (value<<1) as a single
   integer — which overflows the in-image 62-bit fixnum range (and triggers
   lossy bignum-word arithmetic) for |value| >= 2^61.  See compiler.lisp
   emit-li-tagged."
  (when *insn-sink*
    ;; the decoder's value: lo | hi << 32 -- a bignum only when HI is not 0
    (let* ((pos (mvm-buffer-position buf))
           (lo (%insn-norm :imm32 lo32)) (hi (%insn-norm :imm32 hi32)))
      (rplacd *insn-sink* (cons (list pos +op-li+
                                      (list (logand vd #x1F)
                                            (if (eql hi 0) lo (logior lo (ash hi 32))))
                                      (+ pos 10))
                                (cdr *insn-sink*)))))
  (if (and *insn-sink* *insn-no-bytes*)
      (setf (mvm-buffer-position buf) (+ (mvm-buffer-position buf) 10))
      (progn
        (mvm-emit-byte buf +op-li+)
        (mvm-emit-reg buf vd)
        (mvm-emit-u32 buf lo32)
        (mvm-emit-u32 buf hi32))))

(defun mvm-li-const (buf vd idx)
  "Emit a li-const instruction (load tagged addr of constant-pool[idx]).
   Wire-format mirrors LI: 1 opcode + 1 reg + 8-byte immediate.  The
   immediate is the constant-pool index; the translator emits a
   placeholder absolute-address load and records a fixup that the
   image-assembly stage patches with the real tagged pool address."
  (encode-instruction buf +op-li-const+ vd idx))

;;; LAYOUT ADDRESSES IN BYTECODE ARE LINK-TIME ADDRESSES.  A PC-relative
;;; layout is mapped at a different SLIDE in every process (iOS slides the
;;; whole image on every launch), and bytecode outlives the process that
;;; compiled it: a snapshot carries it to another launch (lib/save-image.lisp).
;;; So LI-ADDR / LI-TADDR encode the address with this process's slide taken
;;; off, and every consumer adds the slide of the process that runs it: the
;;; interpreter when it executes one, the AArch64 translator when it forms it.
;;; *LAYOUT-SLIDE* is that slide -- 0 at image build, measured by the layout
;;; co-init at boot, moved by a relocating restore.

(defvar *layout-slide* 0
  "This process's layout slide: where the PC-relative layout is mapped, less
   where it was linked.  See LAYOUT ADDRESSES IN BYTECODE above.")

(defun %layout-slide ()
  "*LAYOUT-SLIDE*, or 0 where nothing set it (a defvar initform does not run
   in-image)."
  (let ((s *layout-slide*)) (if (integerp s) s 0)))

(defun mvm-li-addr (buf vd addr)
  (encode-instruction buf +op-li-addr+ vd (- addr (%layout-slide))))

(defun mvm-li-taddr (buf vd addr)
  (encode-instruction buf +op-li-taddr+ vd (- addr (%layout-slide))))

(defun mvm-push (buf vs)
  (encode-instruction buf +op-push+ vs))

(defun mvm-pop (buf vd)
  (encode-instruction buf +op-pop+ vd))

;; Arithmetic
(defun mvm-add (buf vd va vb)
  (encode-instruction buf +op-add+ vd va vb))

(defun mvm-sub (buf vd va vb)
  (encode-instruction buf +op-sub+ vd va vb))

(defun mvm-mul (buf vd va vb)
  (encode-instruction buf +op-mul+ vd va vb))

(defun mvm-mul-checked (buf vd va vb)
  (encode-instruction buf +op-mul-checked+ vd va vb))

(defun mvm-add-checked (buf vd va vb)
  (encode-instruction buf +op-add-checked+ vd va vb))

(defun mvm-sub-checked (buf vd va vb)
  (encode-instruction buf +op-sub-checked+ vd va vb))

(defun mvm-div (buf vd va vb)
  (encode-instruction buf +op-div+ vd va vb))

(defun mvm-mod (buf vd va vb)
  (encode-instruction buf +op-mod+ vd va vb))

(defun mvm-neg (buf vd vs)
  (encode-instruction buf +op-neg+ vd vs))

(defun mvm-inc (buf vd)
  (encode-instruction buf +op-inc+ vd))

(defun mvm-dec (buf vd)
  (encode-instruction buf +op-dec+ vd))

;; IEEE float arithmetic (optional — see +op-fadd+ etc.).
(defun mvm-fadd (buf vd va vb) (encode-instruction buf +op-fadd+ vd va vb))
(defun mvm-fsub (buf vd va vb) (encode-instruction buf +op-fsub+ vd va vb))
(defun mvm-fmul (buf vd va vb) (encode-instruction buf +op-fmul+ vd va vb))
(defun mvm-fdiv (buf vd va vb) (encode-instruction buf +op-fdiv+ vd va vb))
(defun mvm-itof (buf vd vs)    (encode-instruction buf +op-itof+ vd vs))
(defun mvm-ftoi (buf vd vs)    (encode-instruction buf +op-ftoi+ vd vs))
(defun mvm-fcmp (buf va vb)    (encode-instruction buf +op-fcmp+ va vb))

;; Overflow-detecting arithmetic — pair with mvm-bvs.
(defun mvm-adds (buf vd va vb) (encode-instruction buf +op-adds+ vd va vb))
(defun mvm-subs (buf vd va vb) (encode-instruction buf +op-subs+ vd va vb))
(defun mvm-bvs  (buf offset)   (encode-instruction buf +op-bvs+  offset))

;; Bitwise
(defun mvm-and (buf vd va vb)
  (encode-instruction buf +op-and+ vd va vb))

(defun mvm-or (buf vd va vb)
  (encode-instruction buf +op-or+ vd va vb))

(defun mvm-xor (buf vd va vb)
  (encode-instruction buf +op-xor+ vd va vb))

(defun mvm-shl (buf vd vs amt)
  (encode-instruction buf +op-shl+ vd vs amt))

(defun mvm-shr (buf vd vs amt)
  (encode-instruction buf +op-shr+ vd vs amt))

(defun mvm-sar (buf vd vs amt)
  (encode-instruction buf +op-sar+ vd vs amt))

(defun mvm-shlv (buf vd vs vc)
  (encode-instruction buf +op-shlv+ vd vs vc))

(defun mvm-sarv (buf vd vs vc)
  (encode-instruction buf +op-sarv+ vd vs vc))

(defun mvm-ldb (buf vd vs pos size)
  (encode-instruction buf +op-ldb+ vd vs pos size))

;; Comparison
(defun mvm-cmp (buf va vb)
  (encode-instruction buf +op-cmp+ va vb))

(defun mvm-test (buf va vb)
  (encode-instruction buf +op-test+ va vb))

(defun mvm-cmp-imm (buf va imm)
  (encode-instruction buf +op-cmp-imm+ va (logand imm #xFFFFFFFF)))

(defun mvm-add-imm (buf vd va imm)
  (encode-instruction buf +op-add-imm+ vd va (logand imm #xFFFFFFFF)))
(defun mvm-and-imm (buf vd va imm)
  (encode-instruction buf +op-and-imm+ vd va imm))   ; bytes of a negative word as MVM-LI
(defun mvm-or-imm (buf vd va imm)
  (encode-instruction buf +op-or-imm+ vd va imm))   ; bytes of a negative word as MVM-LI
(defun mvm-xor-imm (buf vd va imm)
  (encode-instruction buf +op-xor-imm+ vd va imm))   ; bytes of a negative word as MVM-LI

(defun mvm-test-imm (buf va imm)
  (encode-instruction buf +op-test-imm+ va (logand imm #xFFFFFFFF)))

(defun %imm32-signed (u)
  "The :imm32 operand U of CMP-IMM / TEST-IMM as the signed value it encodes."
  ;; LOGBITP, not (>= u #x80000000): on a 30-bit tower that constant is a
  ;; bignum and every call compared against it
  (if (logbitp 31 u) (- u #x100000000) u))

;; Branch
(defun mvm-br (buf offset)
  (encode-instruction buf +op-br+ offset))

(defun mvm-beq (buf offset)
  (encode-instruction buf +op-beq+ offset))

(defun mvm-bne (buf offset)
  (encode-instruction buf +op-bne+ offset))

(defun mvm-blt (buf offset)
  (encode-instruction buf +op-blt+ offset))

(defun mvm-bge (buf offset)
  (encode-instruction buf +op-bge+ offset))

(defun mvm-ble (buf offset)
  (encode-instruction buf +op-ble+ offset))

(defun mvm-bgt (buf offset)
  (encode-instruction buf +op-bgt+ offset))

(defun mvm-bnull (buf vs offset)
  (encode-instruction buf +op-bnull+ vs offset))

(defun mvm-bnnull (buf vs offset)
  (encode-instruction buf +op-bnnull+ vs offset))

;; List operations
(defun mvm-car (buf vd vs)
  (encode-instruction buf +op-car+ vd vs))

(defun mvm-cdr (buf vd vs)
  (encode-instruction buf +op-cdr+ vd vs))

(defun mvm-cons (buf vd va vb)
  (encode-instruction buf +op-cons+ vd va vb))

(defun mvm-setcar (buf vd vs)
  (encode-instruction buf +op-setcar+ vd vs))

(defun mvm-setcdr (buf vd vs)
  (encode-instruction buf +op-setcdr+ vd vs))

(defun mvm-consp (buf vd vs)
  (encode-instruction buf +op-consp+ vd vs))

(defun mvm-atom (buf vd vs)
  (encode-instruction buf +op-atom+ vd vs))

;; Object operations
(defun mvm-alloc-obj (buf vd size subtag)
  (encode-instruction buf +op-alloc-obj+ vd size subtag))

(defun mvm-obj-ref (buf vd vobj idx)
  (encode-instruction buf +op-obj-ref+ vd vobj idx))

(defun mvm-obj-set (buf vobj idx vs)
  (encode-instruction buf +op-obj-set+ vobj idx vs))

(defun mvm-obj-tag (buf vd vs)
  (encode-instruction buf +op-obj-tag+ vd vs))

(defun mvm-obj-subtag (buf vd vs)
  (encode-instruction buf +op-obj-subtag+ vd vs))

(defun mvm-aref (buf vd vobj vidx)
  (encode-instruction buf +op-aref+ vd vobj vidx))

(defun mvm-aset (buf vobj vidx vs)
  (encode-instruction buf +op-aset+ vobj vidx vs))

(defun mvm-array-len (buf vd vobj)
  (encode-instruction buf +op-array-len+ vd vobj))

(defun mvm-alloc-array (buf vd vcount)
  (encode-instruction buf +op-alloc-array+ vd vcount))

(defun mvm-alloc-u8 (buf vd vs)
  (encode-instruction buf +op-alloc-u8+ vd vs))

(defun mvm-u8-ref (buf vd varr vidx)
  (encode-instruction buf +op-u8-ref+ vd varr vidx))

(defun mvm-u8-set (buf varr vidx vval)
  (encode-instruction buf +op-u8-set+ varr vidx vval))

(defun mvm-alloc-f32 (buf vd vs)
  (encode-instruction buf +op-alloc-f32+ vd vs))

(defun mvm-f32-ref (buf vd varr vidx)
  (encode-instruction buf +op-f32-ref+ vd varr vidx))

(defun mvm-f32-set (buf varr vidx vval)
  (encode-instruction buf +op-f32-set+ varr vidx vval))

(defun mvm-f32-load (buf vd varr vidx)
  (encode-instruction buf +op-f32-load+ vd varr vidx))

(defun mvm-f32-store (buf varr vidx vval)
  (encode-instruction buf +op-f32-store+ varr vidx vval))

(defun mvm-fround32 (buf vd vs)
  (encode-instruction buf +op-fround32+ vd vs))
(defun mvm-fsqrt (buf vd vs)
  (encode-instruction buf +op-fsqrt+ vd vs))

(defun mvm-fp-unbox (buf fd vsrc)
  (encode-instruction buf +op-fp-unbox+ fd vsrc))
(defun mvm-fp-box (buf vd fs)
  (encode-instruction buf +op-fp-box+ vd fs))
(defun mvm-fp-lane-load (buf fd varr vidx)
  (encode-instruction buf +op-fp-lane-load+ fd varr vidx))
(defun mvm-fp-lane-store (buf varr vidx fs)
  (encode-instruction buf +op-fp-lane-store+ varr vidx fs))
(defun mvm-fp-add (buf fd fa fb) (encode-instruction buf +op-fp-add+ fd fa fb))
(defun mvm-fp-sub (buf fd fa fb) (encode-instruction buf +op-fp-sub+ fd fa fb))
(defun mvm-fp-mul (buf fd fa fb) (encode-instruction buf +op-fp-mul+ fd fa fb))
(defun mvm-fp-div (buf fd fa fb) (encode-instruction buf +op-fp-div+ fd fa fb))
(defun mvm-fpd-unbox (buf fd vs) (encode-instruction buf +op-fpd-unbox+ fd vs))
(defun mvm-fpd-box (buf vd fs) (encode-instruction buf +op-fpd-box+ vd fs))
(defun mvm-fpd-lane-load (buf fd varr vidx) (encode-instruction buf +op-fpd-lane-load+ fd varr vidx))
(defun mvm-fpd-lane-store (buf varr vidx fs) (encode-instruction buf +op-fpd-lane-store+ varr vidx fs))
(defun mvm-u64-bin (buf fd fa fb op) (encode-instruction buf +op-u64-bin+ fd fa fb op))
(defun mvm-u64-sh (buf fd fa op n) (encode-instruction buf +op-u64-sh+ fd fa op n))
(defun mvm-u64-from-fix (buf fd vs) (encode-instruction buf +op-u64-from-fix+ fd vs))
(defun mvm-u64-to-gpr (buf vd fs k) (encode-instruction buf +op-u64-to-gpr+ vd fs k))
(defun mvm-u64-li (buf fd hi lo) (encode-instruction buf +op-u64-li+ fd hi lo))
(defun mvm-u64-lane-load (buf fd varr vidx) (encode-instruction buf +op-u64-lane-load+ fd varr vidx))
(defun mvm-u64-lane-store (buf varr vidx fs) (encode-instruction buf +op-u64-lane-store+ varr vidx fs))
(defun mvm-u64-cmp (buf vd fa fb op) (encode-instruction buf +op-u64-cmp+ vd fa fb op))
(defun mvm-u64-cast (buf fd fs k) (encode-instruction buf +op-u64-cast+ fd fs k))
(defun mvm-fpd-add (buf fd fa fb) (encode-instruction buf +op-fpd-add+ fd fa fb))
(defun mvm-fpd-sub (buf fd fa fb) (encode-instruction buf +op-fpd-sub+ fd fa fb))
(defun mvm-fpd-mul (buf fd fa fb) (encode-instruction buf +op-fpd-mul+ fd fa fb))
(defun mvm-fpd-div (buf fd fa fb) (encode-instruction buf +op-fpd-div+ fd fa fb))
(defun mvm-fpd-itof (buf fd vs) (encode-instruction buf +op-fpd-itof+ fd vs))
(defun mvm-fpd-lt (buf vd fa fb) (encode-instruction buf +op-fpd-lt+ vd fa fb))
(defun mvm-fpd-le (buf vd fa fb) (encode-instruction buf +op-fpd-le+ vd fa fb))
(defun mvm-fp-op1 (buf fd fs sub) (encode-instruction buf +op-fp-op1+ fd fs sub))
(defun mvm-fp-op2 (buf fd fa fb sub) (encode-instruction buf +op-fp-op2+ fd fa fb sub))
(defun mvm-fp-cmp (buf vd fa fb sub) (encode-instruction buf +op-fp-cmp+ vd fa fb sub))
(defun mvm-fp-toi (buf vd fs sub) (encode-instruction buf +op-fp-toi+ vd fs sub))
(defun mvm-fpd-scale (buf fd vk) (encode-instruction buf +op-fpd-scale+ fd vk))
(defun mvm-fpd-li (buf fd hi lo) (encode-instruction buf +op-fpd-li+ fd hi lo))
(defun mvm-fp-spill (buf fs slot kind) (encode-instruction buf +op-fp-spill+ fs slot kind))
(defun mvm-fp-reload (buf fd slot kind) (encode-instruction buf +op-fp-reload+ fd slot kind))
(defun mvm-fp-li (buf fd hi lo) (encode-instruction buf +op-fp-li+ fd hi lo))

(defun mvm-v4-lane-load (buf fd varr vidx) (encode-instruction buf +op-v4-lane-load+ fd varr vidx))
(defun mvm-v4-lane-store (buf varr vidx fs) (encode-instruction buf +op-v4-lane-store+ varr vidx fs))
(defun mvm-v4-dup (buf fd fs) (encode-instruction buf +op-v4-dup+ fd fs))
(defun mvm-v4-dup-lane-load (buf fd varr vidx) (encode-instruction buf +op-v4-dup-lane-load+ fd varr vidx))
(defun mvm-v4-add (buf fd fa fb) (encode-instruction buf +op-v4-add+ fd fa fb))
(defun mvm-v4-sub (buf fd fa fb) (encode-instruction buf +op-v4-sub+ fd fa fb))
(defun mvm-v4-mul (buf fd fa fb) (encode-instruction buf +op-v4-mul+ fd fa fb))
(defun mvm-v4-div (buf fd fa fb) (encode-instruction buf +op-v4-div+ fd fa fb))
(defun mvm-fp-mov (buf fd fs) (encode-instruction buf +op-fp-mov+ fd fs))

(defun mvm-vi-ld (buf fd varr vidx width) (encode-instruction buf +op-vi-ld+ fd varr vidx width))
(defun mvm-vi-st (buf varr vidx fs width) (encode-instruction buf +op-vi-st+ varr vidx fs width))
(defun mvm-vi-dup (buf fd vsrc kind) (encode-instruction buf +op-vi-dup+ fd vsrc kind))
(defun mvm-vi-un (buf fd fs op) (encode-instruction buf +op-vi-un+ fd fs op))
(defun mvm-vi-shift (buf fd fs op n) (encode-instruction buf +op-vi-shift+ fd fs op n))
(defun mvm-vi-bin (buf fd fa fb op) (encode-instruction buf +op-vi-bin+ fd fa fb op))
(defun mvm-vi-movi (buf fd kind val) (encode-instruction buf +op-vi-movi+ fd kind val))
(defun mvm-vi-umov (buf vd fs kind lane) (encode-instruction buf +op-vi-umov+ vd fs kind lane))
(defun mvm-vi-lane (buf fd fa fb op lane) (encode-instruction buf +op-vi-lane+ fd fa fb op lane))
(defun mvm-bulk-move (buf vd vdi vs vsi vn kind) (encode-instruction buf +op-bulk-move+ vd vdi vs vsi vn kind))
(defun mvm-bulk-fill (buf va vi vn vv kind) (encode-instruction buf +op-bulk-fill+ va vi vn vv kind))
(defun mvm-kernel (buf vd vs vi vv vn kind) (encode-instruction buf +op-kernel+ vd vs vi vv vn kind))

;; Memory
(defun mvm-load (buf vd vaddr width)
  (encode-instruction buf +op-load+ vd vaddr width))

(defun mvm-store (buf vaddr vs width)
  (encode-instruction buf +op-store+ vaddr vs width))

(defun mvm-fence (buf)
  (encode-instruction buf +op-fence+))

;; Function calling
(defun mvm-call (buf target)
  (encode-instruction buf +op-call+ target))

(defun mvm-call-ind (buf vs)
  (encode-instruction buf +op-call-ind+ vs))

(defun mvm-ret (buf)
  (encode-instruction buf +op-ret+))

(defun mvm-tailcall (buf target)
  (encode-instruction buf +op-tailcall+ target))

;; GC
(defun mvm-alloc-cons (buf vd)
  (encode-instruction buf +op-alloc-cons+ vd))

(defun mvm-gc-check (buf)
  (encode-instruction buf +op-gc-check+))

(defun mvm-gc-check-n (buf nbytes)
  "Size-aware allocation check.  NBYTES is the FULL 16-byte-aligned allocation
   size the allocator will advance VA by.  See +op-gc-check-n+."
  (encode-instruction buf +op-gc-check-n+ nbytes))

(defun mvm-gc-check-r (buf vcount kind)
  "Runtime-size allocation check.  VCOUNT holds the tagged element count;
   KIND 0 = slots, 1 = bytes.  See +op-gc-check-r+."
  (encode-instruction buf +op-gc-check-r+ vcount kind))

(defun mvm-mcgc-collect (buf)
  (encode-instruction buf +op-mcgc-collect+))

(defun mvm-write-barrier (buf vobj)
  (encode-instruction buf +op-write-barrier+ vobj))

;; Actor/concurrency
(defun mvm-save-ctx (buf reg)
  (encode-instruction buf +op-save-ctx+ reg))

(defun mvm-restore-ctx (buf reg)
  (encode-instruction buf +op-restore-ctx+ reg))

(defun mvm-yield (buf)
  (encode-instruction buf +op-yield+))

(defun mvm-safepoint (buf)
  (encode-instruction buf +op-safepoint+))

(defun mvm-atomic-xchg (buf vd vaddr vs)
  (encode-instruction buf +op-atomic-xchg+ vd vaddr vs))

;; System
(defun mvm-io-read (buf vd port width)
  (encode-instruction buf +op-io-read+ vd port width))

(defun mvm-io-write (buf port vs width)
  (encode-instruction buf +op-io-write+ port vs width))

(defun mvm-halt (buf)
  (encode-instruction buf +op-halt+))

(defun mvm-cli (buf)
  (encode-instruction buf +op-cli+))

(defun mvm-sti (buf)
  (encode-instruction buf +op-sti+))

(defun mvm-percpu-ref (buf vd offset)
  (encode-instruction buf +op-percpu-ref+ vd offset))

(defun mvm-percpu-set (buf offset vs)
  (encode-instruction buf +op-percpu-set+ offset vs))

(defun mvm-fn-addr (buf vd target)
  (encode-instruction buf +op-fn-addr+ vd target))

(defun mvm-w32-li (buf vd imm)
  (encode-instruction buf +op-w32-li+ vd imm))

(defun mvm-w32-add (buf vd va vb)
  (encode-instruction buf +op-w32-add+ vd va vb))

(defun mvm-w32-sub (buf vd va vb)
  (encode-instruction buf +op-w32-sub+ vd va vb))

(defun mvm-w32-mul (buf vd va vb)
  (encode-instruction buf +op-w32-mul+ vd va vb))

(defun mvm-w32-mulhu (buf vd va vb)
  (encode-instruction buf +op-w32-mulhu+ vd va vb))

(defun mvm-w32-and (buf vd va vb)
  (encode-instruction buf +op-w32-and+ vd va vb))

(defun mvm-w32-or (buf vd va vb)
  (encode-instruction buf +op-w32-or+ vd va vb))

(defun mvm-w32-xor (buf vd va vb)
  (encode-instruction buf +op-w32-xor+ vd va vb))

(defun mvm-w32-not (buf vd vs)
  (encode-instruction buf +op-w32-not+ vd vs))

(defun mvm-w32-shl (buf vd vs n)
  (encode-instruction buf +op-w32-shl+ vd vs n))

(defun mvm-w32-shr (buf vd vs n)
  (encode-instruction buf +op-w32-shr+ vd vs n))

(defun mvm-w32-sar (buf vd vs n)
  (encode-instruction buf +op-w32-sar+ vd vs n))

(defun mvm-w32-rotl (buf vd vs n)
  (encode-instruction buf +op-w32-rotl+ vd vs n))

(defun mvm-w32-ltu (buf vd va vb)
  (encode-instruction buf +op-w32-ltu+ vd va vb))

(defun mvm-w32-lts (buf vd va vb)
  (encode-instruction buf +op-w32-lts+ vd va vb))

(defun mvm-w32-eq (buf vd va vb)
  (encode-instruction buf +op-w32-eq+ vd va vb))

(defun mvm-w32-from-fix (buf vd vs)
  (encode-instruction buf +op-w32-from-fix+ vd vs))

(defun mvm-w32-hi16 (buf vd vs)
  (encode-instruction buf +op-w32-hi16+ vd vs))

(defun mvm-w32-lo16 (buf vd vs)
  (encode-instruction buf +op-w32-lo16+ vd vs))

(defun mvm-w32-join (buf vd va vb)
  (encode-instruction buf +op-w32-join+ vd va vb))

(defun mvm-w32-load (buf vd vaddr off)
  (encode-instruction buf +op-w32-load+ vd vaddr off))

(defun mvm-w32-store (buf vaddr vs off)
  (encode-instruction buf +op-w32-store+ vaddr vs off))

(defun mvm-mul26lo (buf vd va vb)
  (encode-instruction buf +op-mul26lo+ vd va vb))

(defun mvm-mul26hi (buf vd va vb)
  (encode-instruction buf +op-mul26hi+ vd va vb))

(defun mvm-mulsplit-lo (buf vd va vb k)
  (encode-instruction buf +op-mulsplit-lo+ vd va vb k))

(defun mvm-mulsplit-hi (buf vd va vb k)
  (encode-instruction buf +op-mulsplit-hi+ vd va vb k))

(defun mvm-mul64lo (buf vd va vb)
  (encode-instruction buf +op-mul64lo+ vd va vb))

(defun mvm-mul64hi (buf vd va vb)
  (encode-instruction buf +op-mul64hi+ vd va vb))

(defun mvm-acc128 (buf vaddr vlo vhi)
  (encode-instruction buf +op-acc128+ vaddr vlo vhi))

;; SAP operations
(defun mvm-sap-new (buf vd vaddr)
  (encode-instruction buf +op-sap-new+ vd vaddr))
(defun mvm-sap-ref8 (buf vd vsap voff)
  (encode-instruction buf +op-sap-ref8+ vd vsap voff))
(defun mvm-sap-ref32 (buf vd vsap voff)
  (encode-instruction buf +op-sap-ref32+ vd vsap voff))
(defun mvm-sap-ref64 (buf vd vsap voff)
  (encode-instruction buf +op-sap-ref64+ vd vsap voff))
(defun mvm-sap-set8 (buf vsap voff vval)
  (encode-instruction buf +op-sap-set8+ vsap voff vval))
(defun mvm-sap-set32 (buf vsap voff vval)
  (encode-instruction buf +op-sap-set32+ vsap voff vval))
(defun mvm-sap-set64 (buf vsap voff vval)
  (encode-instruction buf +op-sap-set64+ vsap voff vval))
(defun mvm-sap-addr (buf vd vsap)
  (encode-instruction buf +op-sap-addr+ vd vsap))

(defun mvm-set-mv-count (buf count)
  "Emit SET-MV-COUNT with immediate count value."
  (encode-instruction buf +op-set-mv-count+ count))

;;; ============================================================
;;; Disassembler
;;; ============================================================

(defun disassemble-mvm (bytes &key (start 0) (end nil))
  "Disassemble MVM bytecode, printing human-readable instructions"
  (let ((limit (or end (length bytes)))
        (pos start))
    (loop while (< pos limit)
          do (let ((ipos pos))
               (let* ((decoded (decode-instruction bytes pos))
                      (opcode (car decoded))
                      (operands (cadr decoded))
                      (new-pos (cddr decoded)))
                 (let ((info (and (hash-table-p *opcode-table*) (gethash opcode *opcode-table*))))
                   (if info
                       (format t "  ~4D: ~A~{ ~A~}~%"
                               ipos
                               (opcode-info-name info)
                               (loop for op in operands
                                     for spec in (opcode-info-operands info)
                                     collect (case spec
                                               (:reg (vreg-name op))
                                               (:off32 (format nil "@~D" (+ new-pos op)))
                                               (otherwise (format nil "~D" op)))))
                       (format t "  ~4D: UNKNOWN(#x~2,'0X)~{ ~D~}~%"
                               ipos opcode operands)))
                 (setf pos new-pos))))))

;;; ============================================================
;;; Label Support for Bytecode Emission
;;; ============================================================

(defvar *mvm-label-counter* 0)

(defun mvm-make-label ()
  "Create a new unique label ID for bytecode"
  (incf *mvm-label-counter*))

(defun mvm-emit-label (buf label-id)
  "Record the current position as the target of LABEL-ID"
  (setf (gethash label-id (mvm-buffer-labels buf))
        (mvm-buffer-position buf)))

(defun mvm-emit-branch-to-label (buf opcode label-id)
  "Emit a branch instruction with a placeholder offset, recording a fixup"
  (let ((insn-start (mvm-buffer-position buf)))
    (mvm-emit-byte buf opcode)
    ;; For bnull/bnnull, the register operand is already emitted by caller
    ;; Record fixup: (position-of-offset label-id offset-from-position)
    (push (list (mvm-buffer-position buf) label-id
                (+ (mvm-buffer-position buf) 4))  ; offset relative to end of s32
          (mvm-buffer-fixups buf))
    (mvm-emit-s32 buf 0)))  ; placeholder

(defun mvm-fixup-labels (buf)
  "Resolve all branch label references in the bytecode buffer"
  (let ((bytes (mvm-buffer-bytes buf)))
    (dolist (fixup (mvm-buffer-fixups buf))
      (destructuring-bind (offset-pos label-id rel-from) fixup
        (let* ((target (gethash label-id (mvm-buffer-labels buf)))
               (rel (- target rel-from))
               (urel (if (minusp rel) (logand rel #xFFFFFFFF) rel)))
          (unless target
            (error "MVM: Undefined label ~D" label-id))
          (setf (aref bytes offset-pos) (logand urel #xFF))
          (setf (aref bytes (+ offset-pos 1)) (logand (ash urel -8) #xFF))
          (setf (aref bytes (+ offset-pos 2)) (logand (ash urel -16) #xFF))
          (setf (aref bytes (+ offset-pos 3)) (logand (ash urel -24) #xFF)))))))

;;; ============================================================
;;; Instruction Size Calculation
;;; ============================================================

(defun instruction-size (opcode)
  "Return the encoded size in bytes for the given opcode"
  (when (simple-vector-p *opcode-size-vec*)
    (return-from instruction-size (aref *opcode-size-vec* opcode)))
  (let ((info (gethash opcode *opcode-table*)))
    (if info
        (+ 1 (loop for op-type in (opcode-info-operands info)
                    sum (ecase op-type
                          (:reg 1)
                          (:imm8 1)
                          (:imm16 2)
                          (:imm32 4)
                          (:imm64 8)
                          (:off32 4)
                          (:width 1))))
        1)))  ; unknown opcode = 1 byte
